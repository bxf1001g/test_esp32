/*
  Relay Cellular Firebase Control (A7672X) + CALL/SMS + Normalized Phones + ACK Replies
  FULL VERSION
  --------------------------------------------------------------
  Features:
    - Cellular HTTPS (AT commands) to Firebase RTDB
    - Path: /devices/{deviceId}/relay  (value: "ON" or "OFF")
    - Schedules: /devices/{deviceId}/schedules
    - Authorized numbers: /devices/{deviceId}/authorized_numbers
      (array or object; numbers stored without country code or any format,
       firmware normalizes & matches last 10 digits)
    - Call control (toggle / force ON / force OFF)
    - SMS commands: ON, OFF, TOGGLE, STATE
    - Confirmation SMS replies (configurable) for CALL & SMS
    - Debug commands over Serial:
        ON / OFF / TOGGLE / STATE
        ID / TIME / SCHEDULES
        PAIR:dev_xxx
        SMSDUMP
        SENDAT:<raw AT command>
    - Time sync via CNTP (UTC) for schedules & ACK timestamps
    - Insecure TLS (authmode=0) currently (no certificate verification)

  SECURITY NOTE:
    Your RTDB rules are public right now. Lock them & add tokens before deploying in production.

  HOW TO USE:
    1. Flash this sketch (configure pins, device ID, relay logic).
    2. In Firebase, create /devices/<deviceId>/relay = "OFF" initially.
    3. Add /devices/<deviceId>/authorized_numbers as an array or object containing up to 5 numbers (e.g. ["9573233111","9440183516"]).
    4. Optionally add schedules inside /devices/<deviceId>/schedules keyed by push IDs:
         {
           "pushKey123": {
             "action":"ON",
             "time": 1755047760000,  // epoch milliseconds UTC
             "repeatType":"daily",   // once|daily|weekly|monthly
             "isActive": true,
             "repeatDays": [1,3,5]   // optional
           }
         }
    5. Call from an authorized number -> relay toggles (or per CALL_ACTION_MODE) and an ACK SMS returns.
    6. Send SMS (e.g. ON) -> relay updates & ACK returns.

  NOTE ON TIMESTAMPS:
    Store schedule["time"] as Unix epoch milliseconds. The code compares UTC hour & minute.
*/

#define TINY_GSM_MODEM_A7672X
#define TINY_GSM_RX_BUFFER 1024
// #define DUMP_AT_COMMANDS
#define LOG_UNHANDLED_URC 0   // set to 1 to log unknown modem URCs

#include <TinyGsmClient.h>

#ifdef DUMP_AT_COMMANDS
  #include <StreamDebugger.h>
#endif
#include <EEPROM.h>
#include <ArduinoJson.h>
#include <vector>
// Using simplified versions of helper files with fixed function signatures to avoid conflicts
#include "network_helpers_simple.h" // Advanced network diagnostic and recovery functions (simplified version)
#include "restart_functions_simple.h" // System restart management functions (simplified version)

#ifndef FORCE_SIMCOM_HTTP
#define FORCE_SIMCOM_HTTP 1
#endif

#if defined(FORCE_SIMCOM_HTTP)
#warning "SIMCom HTTP AT engine forced. TinyGSM path disabled."
#endif

// --- A7672S hardware bring-up options (adjust to your board wiring) ---
// If you can drive PWRKEY from the ESP32, set the proper GPIO here.
// If not wired, leave as -1 and we'll skip the PWRKEY pulse.
#ifndef MODEM_PWRKEY_PIN
#define MODEM_PWRKEY_PIN -1
#endif

// Most SIMCom modules use active-low PWRKEY
#ifndef MODEM_PWRKEY_ACTIVE_LOW
#define MODEM_PWRKEY_ACTIVE_LOW 1
#endif

// Some A76xx firmwares need a longer first AT handshake; use generous timeouts
#ifndef AT_HANDSHAKE_TIMEOUT_MS
#define AT_HANDSHAKE_TIMEOUT_MS 12000UL
#endif

// Optional: disable legacy SAPBR fallback (SIM800-era) on A76xx
#ifndef USE_SAPBR_FALLBACK
#define USE_SAPBR_FALLBACK 0
#endif

// Forward decls for new helpers
static bool waitForATReady(uint32_t timeoutMs = AT_HANDSHAKE_TIMEOUT_MS);
static bool ensureModemReady();
#include <time.h>
#include <sys/time.h>
#include <stdlib.h>
#include <SPIFFS.h>  // <-- added
#include "rtc_backup.h" // <-- RTC backup for offline operation
#include "pzem_manager.h" // <-- PZEM power monitoring manager

// RTC backup instance
RTCBackup rtcBackup;

// Logging levels
#define LOG_DEBUG 0
#define LOG_INFO 1
#define LOG_WARNING 2
#define LOG_ERROR 3

// Current log level (0=debug, 1=info, 2=warning, 3=error)
const int CURRENT_LOG_LEVEL = LOG_INFO;

// Log message function with variable arguments
void log_message(int level, const char* format, ...) {
  if (level < CURRENT_LOG_LEVEL) return;
  
  char buffer[256];
  va_list args;
  va_start(args, format);
  vsnprintf(buffer, sizeof(buffer), format, args);
  va_end(args);
  
  const char* levelStr = "";
  switch (level) {
    case LOG_DEBUG:   levelStr = "DEBUG"; break;
    case LOG_INFO:    levelStr = "INFO"; break;
    case LOG_WARNING: levelStr = "WARNING"; break;
    case LOG_ERROR:   levelStr = "ERROR"; break;
    default:          levelStr = "UNKNOWN"; break;
  }
  
  Serial.print("[");
  Serial.print(levelStr);
  Serial.print("] ");
  Serial.println(buffer);
}

// ---- Timezone ----
// Set device timezone to IST (UTC+05:30). POSIX TZ uses inverse sign for east of GMT.
static const char* TZ_INFO = "IST-5:30"; // India Standard Time, no DST
void applyTimeZone() {
  setenv("TZ", TZ_INFO, 1);
  tzset();
  Serial.print("[TIME] TZ set to ");
  Serial.println(TZ_INFO);
}

/*
  HTTP Response Cleaner
  
  Handles SIMCom modem's chunked delivery pattern and removes interleaved 
  modem messages like "+HTTPREAD: xxx" from HTTP response content.
*/
// Cleans modem response strings by removing interleaved modem messages
// Also attempts to fix truncated JSON responses
String cleanHttpResponse(const String &input) {
  if (input.length() == 0) return input;
  
  String result;
  result.reserve(input.length()); // Pre-allocate to avoid reallocations
  
  int i = 0;
  const int len = input.length();
  
  while (i < len) {
    // Check for "+HTTPREAD:" marker (common interleaved message)
    if (i + 9 < len && 
        input[i] == '+' && 
        input.substring(i, i + 9) == "+HTTPREAD") {
      
      // Skip the entire line containing +HTTPREAD
      int lineEnd = input.indexOf('\n', i);
      if (lineEnd < 0) lineEnd = len;
      i = lineEnd + 1;
      continue;
    }
    
    // Check for other known modem URC patterns that might interfere with JSON
    if (i + 1 < len && input[i] == '+') {
      bool knownUrc = false;
      
      // List of known URC prefixes that might be interleaved and should be removed
      const char* urcPrefixes[] = {
        "+CME:", "+CMS:", "+HTTPACTION:", "+CGREG:", "+CEREG:", "+CSQ:", "+HTTP"
      };
      
      for (const char* prefix : urcPrefixes) {
        int prefixLen = strlen(prefix);
        if (i + prefixLen <= len && 
            input.substring(i, i + prefixLen) == prefix) {
          
          int lineEnd = input.indexOf('\n', i);
          if (lineEnd < 0) lineEnd = len;
          i = lineEnd + 1;
          knownUrc = true;
          break;
        }
      }
      
      if (knownUrc) continue;
    }
    
    // Copy normal character to output
    result += input[i++];
  }
  
  // Try to fix incomplete/truncated JSON
  if (result.startsWith("{") && !isBalancedJSON(result)) {
    Serial.println("[JSON] Detected unbalanced JSON, attempting repair");
    return repairTruncatedJSON(result);
  }
  
  return result;
}

// Check if a JSON string has balanced braces
bool isBalancedJSON(const String &json) {
  int depth = 0;
  bool inQuotes = false;
  bool escaped = false;
  
  for (size_t i = 0; i < json.length(); i++) {
    char c = json[i];
    
    if (escaped) {
      escaped = false;
      continue;
    }
    
    if (c == '\\' && !escaped) {
      escaped = true;
      continue;
    }
    
    if (c == '"' && !escaped) {
      inQuotes = !inQuotes;
      continue;
    }
    
    if (!inQuotes) {
      if (c == '{') depth++;
      else if (c == '}') {
        depth--;
        if (depth < 0) return false; // Unbalanced closing brace
      }
    }
  }
  
  return (depth == 0 && !inQuotes);
}

// Try to repair a truncated JSON object
String repairTruncatedJSON(const String &truncated) {
  // If it's already valid, return as is
  DynamicJsonDocument testDoc(16384);
  DeserializationError testErr = deserializeJson(testDoc, truncated);
  if (!testErr) return truncated;
  
  Serial.println("[JSON] Attempting to repair truncated JSON");
  
  String result = truncated;
  int depth = 0;
  bool inQuotes = false;
  bool escaped = false;
  
  // Count unbalanced braces
  for (size_t i = 0; i < truncated.length(); i++) {
    char c = truncated[i];
    
    if (escaped) {
      escaped = false;
      continue;
    }
    
    if (c == '\\' && !escaped) {
      escaped = true;
      continue;
    }
    
    if (c == '"' && !escaped) {
      inQuotes = !inQuotes;
      continue;
    }
    
    if (!inQuotes) {
      if (c == '{') depth++;
      else if (c == '}') depth--;
    }
  }
  
  // If we're still in quotes, close them
  if (inQuotes) {
    result += '"';
  }
  
  // Close any unclosed properties - crude but might help
  if (result.endsWith(",") || result.endsWith(":")) {
    result += "null";
  }
  
  // Add missing closing braces
  while (depth > 0) {
    result += "}";
    depth--;
  }
  
  // Test if repair worked
  testErr = deserializeJson(testDoc, result);
  if (!testErr) {
    Serial.println("[JSON] Successfully repaired JSON");
    return result;
  }
  
  // If all else fails, try to extract complete objects
  Serial.println("[JSON] Advanced repair failed, trying to extract complete objects");
  
  int openBrace = truncated.indexOf('{');
  if (openBrace < 0) return "{}"; // No JSON at all
  
  // Find the last complete object we can extract
  int pos = openBrace + 1;
  int objectStart = openBrace;
  int lastComplete = -1;
  depth = 1; // We start after the first '{'
  
  while (pos < (int)truncated.length()) {
    char c = truncated[pos];
    
    if (c == '{') depth++;
    else if (c == '}') {
      depth--;
      if (depth == 0) {
        lastComplete = pos;
        // Found a complete object, keep searching for more
      }
    }
    pos++;
  }
  
  if (lastComplete > 0) {
    // We found at least one complete object
    String extracted = truncated.substring(openBrace, lastComplete + 1);
    testErr = deserializeJson(testDoc, extracted);
    if (!testErr) {
      Serial.println("[JSON] Extracted valid object from truncated JSON");
      return extracted;
    }
  }
  
  // Last resort - return empty object
  Serial.println("[JSON] Could not repair JSON, returning empty object");
  return "{}";
}

// ================== PHONE NORMALIZATION CONFIG ==================
#define LOCAL_MSISDN_LENGTH 10
#define NORMALIZE_USE_LAST_N true
#define ACCEPT_FULL_MATCH_AS_WELL false
#define STRIP_LEADING_ZERO_IF_LONG true
// =================================================================

// ================== ACK / CONFIRMATION CONFIG ===================
#define SEND_SMS_ACK true
#define ACK_ON_CALL  true
#define ACK_ON_SMS   true
// Placeholders: %STATE% %ACTION% %SOURCE% %TIME%
#define ACK_TEMPLATE "Relay:%STATE% Action:%ACTION% Time:%TIME%"
// ================================================================

// Firebase & Device
#define FIREBASE_HOST "relay-test1001-default-rtdb.asia-southeast1.firebasedatabase.app"
#define DEVICE_ID     "dev_1ojrhc3r8"

// EEPROM
#define EEPROM_SIZE 128
#define ID_ADDR 0
#define ID_MAX_LEN 32
// Store relay logic at a separate address
#define EEPROM_ADDR_RELAY_LOGIC 64
#define EEPROM_ADDR_HTTP_PUT_VERB 65  // stores 0xFF unknown, 3 or 4 for HTTPACTION verb

// Timing
// Deprecated: frequent polling (we use RTDB streaming instead)
const unsigned long POLL_INTERVAL_MS            = 0;     // disabled
const unsigned long SCHEDULE_CHECK_INTERVAL_MS  = 60000; // default cadence (online or first minute offline)
const unsigned long OFFLINE_FAST_CHECK_INTERVAL_MS = 30000; // after 1 minute offline, check every 30s
const unsigned long OFFLINE_FAST_CHECK_AFTER_MS = 60000; // start fast checks after 60s offline
const unsigned long SCHEDULE_GRACE_WINDOW_SEC   = 180;   // allow +/- 3 minutes around scheduled time
const unsigned long AUTH_REFRESH_INTERVAL_MS    = 300000;
const unsigned long TIME_BACKUP_INTERVAL_MS     = 300000;  // backup time every 5 minutes
const unsigned long MANUAL_OVERRIDE_WINDOW_MS   = 60000;   // ignore schedules for 1 minute after manual/app change

#if defined(FORCE_SIMCOM_HTTP)
// When FORCE_SIMCOM_HTTP is enabled we disable SSE streaming (see #if !defined(FORCE_SIMCOM_HTTP)).
// That means relay state changes written by the app will not reach the device unless we poll.
// Provide a lightweight fallback polling interval (5s) to keep relay responsive.
const unsigned long RELAY_HTTP_POLL_INTERVAL_MS = 5000UL;
#endif

// Relay
const int RELAY_PIN = 27;
bool RELAY_ACTIVE_HIGH = true;

// PZEM-004T v3 power monitoring with OLED display
// PZEM on UART2 for 3-phase power monitoring (R,Y,B)
// OLED display SH1106 128x64 on I2C pins 22/21
// Working setup reported: UART2 RX=21, TX=22 for PZEM
#define PZEM_RX_PIN 21   // UART2 RX (GPIO21)
#define PZEM_TX_PIN 22   // UART2 TX (GPIO22)
#define PZEM_R_ADDR 0x01
#define PZEM_Y_ADDR 0x05
#define PZEM_B_ADDR 0x03
#define OLED_SCL_PIN 33
#define OLED_SDA_PIN 32
#define POWER_CUTOFF_VOLTAGE 60.0

// PZEM Manager instance
PZEMManager pzemManager;
// Global UART for PZEM (avoid local object lifetime issues)
HardwareSerial PZEMSerial(2);

// Last power data publish time
unsigned long lastPowerPublish = 0;
const unsigned long POWER_PUBLISH_INTERVAL_MS = 60000;  // Publish power data every 60 seconds

// Modem pins (UART1)
static const int MODEM_TX      = 17;  // Modem TX now on GPIO17
static const int MODEM_RX      = 16;  // Modem RX now on GPIO16
static const int MODEM_PWR_PIN = 26;

// TLS (currently insecure)
static const bool USE_INSECURE_SSL = true;
// Cellular APN (set if your SIM requires a specific APN; leave empty to use SIM default)
#define CELLULAR_APN "airtelgprs.com"  // e.g., "airtelgprs.com" or "jionet"
// Optional APN auth (leave empty if your carrier doesn't need it)
#define CELLULAR_APN_USER ""
#define CELLULAR_APN_PASS ""

// Call & SMS
#define CALL_ACTION_MODE 0   // 0=TOGGLE  1=ON  2=OFF
#define MAX_AUTH_NUMBERS 5

// State
unsigned long lastPoll = 0; // unused when streaming enabled
unsigned long lastScheduleCheck = 0;
unsigned long lastAuthRefresh = 0;
unsigned long lastVersionPoll = 0; // unused when streaming enabled
unsigned long lastTimeBackup = 0; // for backing up time to flash
unsigned long lastManualChangeMs = 0; // last manual/app relay change timestamp
static unsigned long nextNetworkAttemptAt = 0; // backoff timestamp for network retries
// Track offline duration and bring-up state
static unsigned long offlineSinceMs = 0;         // 0 means considered online/unknown
static bool inNetworkBringup = false;            // true while bringUpData/ensureCellular is running
static bool usingFastOfflineChecks = false;      // for logging mode switches
bool cellularConnected = false;                  // Flag for tracking cellular connectivity

// Cache for IP checks to avoid spamming AT+CGPADDR when already online
static unsigned long lastIPCheckMs = 0;
static bool lastIPKnown = false;
static String lastIPAddress;

String lastKnownState = "UNKNOWN";
char deviceId[ID_MAX_LEN] = {0};
bool timeInitialized = false;

std::vector<String> authorizedNumbers;
std::vector<String> authorizedOriginalRaw;
volatile bool httpBusy = false;

// New: local schedules cache + version (use 64-bit)
long long currentSchedulesVersion = -1;            // <-- added
String localSchedulesJson;                         // <-- added

// Modem serial
HardwareSerial SerialAT(1);
#ifdef DUMP_AT_COMMANDS
StreamDebugger dbg(SerialAT, Serial);
TinyGsm modem(dbg);
#else
TinyGsm modem(SerialAT);
#endif

// Secure client for HTTPS (declare after modem)
#if !defined(FORCE_SIMCOM_HTTP)
TinyGsmClientSecure netClient(modem);
TinyGsmClientSecure netRelay(modem); // SSE stream for relay
TinyGsmClientSecure netVers(modem);  // SSE stream for schedules_version
#endif

// Streaming diagnostics and fallback
static unsigned long lastRelayFallbackPoll = 0;
static const unsigned long RELAY_FALLBACK_POLL_MS = 5000; // fallback poll when SSE not connected
static const unsigned long VERSION_FALLBACK_POLL_MS = 10000; // faster poll when SSE is down

// Forward Declarations
void pollFirebase(bool force=false);
bool fetchRemote(String &val);
bool pushRemote(const String &val);
int  parseRelayValue(const String &raw);
void driveRelay(const String &state);

String buildRelayPath();
String buildSchedulesPath();
String buildAuthorizedNumbersPath();
bool publishPowerData();

void saveDeviceId(const char* id);
bool ensureCellular();
bool haveIP();
bool bringUpData();
void logNetworkStatus();

bool initTime();
String getCurrentTime();

void checkSchedules(bool forceCheck = false);
bool isScheduleActive(JsonObject schedule);

// New: schedule sync helpers
String buildSchedulesVersionPath();                // <-- added
bool   fetchSchedulesVersion(long long &outVersion);     // <-- added
bool   fetchSchedulesJson(String &json);           // <-- added
bool   fsInit();                                   // <-- added
bool   loadSchedulesFromFS(String &json);          // <-- added
bool   saveSchedulesToFS(const String &json);      // <-- added
void   syncSchedulesIfNeeded(bool force=false);    // <-- added
void   dumpSchedules(bool pretty=true, size_t maxBytes=8192); // <-- added
bool   validateJsonAndReport(const String &jsonStr, const char *source = "unspecified"); // <-- added for schedule fixes

// Streaming (SSE) helpers
void maintainRelayStream();
void maintainVersionStream();
bool sseReadFrame(TinyGsmClientSecure &cli, String &eventType, String &dataJson);

// Schedule tick helper to run checks during long network waits
static inline unsigned long getDesiredScheduleIntervalMs() {
  if (offlineSinceMs != 0) {
    unsigned long elapsed = millis() - offlineSinceMs;
    if (elapsed >= OFFLINE_FAST_CHECK_AFTER_MS) return OFFLINE_FAST_CHECK_INTERVAL_MS;
  }
  return SCHEDULE_CHECK_INTERVAL_MS;
}
void maybeScheduleTick() {
  unsigned long now = millis();
  if (strlen(deviceId) && now - lastScheduleCheck >= getDesiredScheduleIntervalMs()) {
    checkSchedules(false);
  }
}

// AT / HTTP helpers (prototypes)
bool readLine(String &out, uint32_t timeoutMs = 800);
void flushInput();
void sendAT(const String &cmd);
bool waitOK(uint32_t timeoutMs = 5000);
void passthroughAT(const String &raw);
void smsDumpAll();
#if !defined(FORCE_SIMCOM_HTTP)
static bool httpRequest(const String &method, const String &path, const String &payload, int &outStatus, String &outBody);
#endif
#if defined(FORCE_SIMCOM_HTTP)
static uint8_t loadHttpPutVerb();
static void    saveHttpPutVerb(uint8_t verb);
static int     httpPutWithFallback(const char* jsonPayload, int len);
#endif
bool httpGetPath(const String &path, String &body);
bool httpPutPath(const String &path, const String &jsonBody);
// SIMCom HTTP engine helpers (A7672X)
bool httpInit();
void httpTerm();
bool httpOpenUrl(const String &fullUrl);
bool httpActionGet(int &status, int &dataLen, uint32_t timeoutMs=60000);
bool httpActionPut(int &status, int &dataLen, uint32_t timeoutMs=60000);
bool httpReadExplicit(int dataLen, String &out);
String buildFullUrl(const String &path);
// A7672X TLS config
void configureInsecureTLS();

// Download a HTTPS URL directly to SPIFFS (A7672X).
#if !defined(FORCE_SIMCOM_HTTP)
bool downloadFileHttps(const String &url,
                       const char *destPath,
                       size_t maxBytes = 5 * 1024 * 1024,
                       uint32_t connectTimeoutMs = 15000,
                       uint32_t ioIdleMs = 8000) {
  if (!ensureCellular()) return false;
  if (!url.startsWith("https://")) {
    Serial.println("[DL] Only https:// URLs supported");
    return false;
  }

  // Parse URL -> host and path
  // https://host[:port]/path?query
  int hostStart = 8; // after https://
  int pathStart = url.indexOf('/', hostStart);
  String host = (pathStart > 0) ? url.substring(hostStart, pathStart)
                                : url.substring(hostStart);
  String path = (pathStart > 0) ? url.substring(pathStart) : "/";

  // Strip :port if present (we use 443)
  int colon = host.indexOf(':');
  if (colon >= 0) host = host.substring(0, colon);

  // Open destination file
  File f = SPIFFS.open(destPath, "w");
  if (!f) {
    Serial.println("[DL] Open dest file failed");
    return false;
  }

  // Use a dedicated client to avoid contention with others
  TinyGsmClientSecure dl(modem);

  // Connect
  uint32_t t0 = millis();
  if (!dl.connect(host.c_str(), 443)) {
    Serial.println("[DL] TLS connect failed");
    f.close();
    return false;
  }

  // Send GET request
  String req;
  req.reserve(256);
  req += "GET " + path + " HTTP/1.1\r\n";
  req += "Host: " + host + "\r\n";
  req += "Connection: close\r\n";
  req += "User-Agent: A7672X-Relay/1.0\r\n";
  req += "Accept: */*\r\n\r\n";
  dl.print(req);

  // Helper to read a single header line (CRLF terminated)
  auto readHeaderLine = [&](String &line, uint32_t toMs) -> bool {
    line = "";
    uint32_t start = millis();
    while (millis() - start < toMs) {
      while (dl.available()) {
        char c = (char)dl.read();
        if (c == '\r') continue;
        if (c == '\n') return true;
        line += c;
      }
      delay(2);
    }
    return line.length() > 0;
  };

  // Parse status line
  String line;
  if (!readHeaderLine(line, connectTimeoutMs)) {
    Serial.println("[DL] No status line");
    dl.stop(); f.close();
    return false;
  }
  if (!line.startsWith("HTTP/1.1 200")) {
    Serial.print("[DL] Bad status: ");
    Serial.println(line);
    dl.stop(); f.close();
    return false;
  }

  // Parse headers
  bool chunked = false;
  long contentLen = -1;
  while (true) {
    if (!readHeaderLine(line, connectTimeoutMs)) {
      Serial.println("[DL] Header timeout");
      dl.stop(); f.close();
      return false;
    }
    if (line.length() == 0) break; // end headers

    String low = line; low.toLowerCase();
    if (low.startsWith("transfer-encoding:")) {
      if (low.indexOf("chunked") >= 0) chunked = true;
    } else if (low.startsWith("content-length:")) {
      int p = line.indexOf(':');
      if (p > 0) {
        String lenStr = line.substring(p + 1);
        lenStr.trim();
        contentLen = lenStr.toInt();
      }
    }
  }

  if (contentLen > 0 && (size_t)contentLen > maxBytes) {
    Serial.println("[DL] Content too large");
    dl.stop(); f.close();
    SPIFFS.remove(destPath);
    return false;
  }

  size_t written = 0;
  uint8_t buf[1024];

  auto writeWithGuard = [&](const uint8_t *data, size_t len) -> bool {
    if (written + len > maxBytes) return false;
    size_t n = f.write(data, len);
    if (n != len) return false;
    written += n;
    return true;
  };

  if (chunked) {
    // Chunked transfer decoding
    while (true) {
      // Read chunk size line (hex)
      if (!readHeaderLine(line, ioIdleMs)) {
        Serial.println("[DL] Chunk size timeout");
        dl.stop(); f.close();
        SPIFFS.remove(destPath);
        return false;
      }
      line.trim();
      long chunkSize = strtol(line.c_str(), nullptr, 16);
      if (chunkSize <= 0) {
        // read trailing CRLF after 0-size chunk headers if any
        // consume header trailer lines until blank
        do {
          if (!readHeaderLine(line, ioIdleMs)) break;
        } while (line.length() > 0);
        break;
      }

      long remaining = chunkSize;
      while (remaining > 0) {
        uint32_t idle = millis();
        while (!dl.available() && millis() - idle < ioIdleMs) delay(2);
        int avail = dl.available();
        if (avail <= 0) {
          Serial.println("[DL] Chunk read timeout");
          dl.stop(); f.close();
          SPIFFS.remove(destPath);
          return false;
        }
        int toRead = (int)min<long>(remaining, min(avail, (int)sizeof(buf)));
        int got = dl.read(buf, toRead);
        if (got <= 0) {
          Serial.println("[DL] Read error");
          dl.stop(); f.close();
          SPIFFS.remove(destPath);
          return false;
        }
        if (!writeWithGuard(buf, got)) {
          Serial.println("[DL] Size limit exceeded");
          dl.stop(); f.close();
          SPIFFS.remove(destPath);
          return false;
        }
        remaining -= got;
      }
      // Consume CRLF after each chunk
      for (int i = 0; i < 2; ++i) {
        uint32_t idle = millis();
        while (!dl.available() && millis() - idle < ioIdleMs) delay(2);
        if (dl.available()) (void)dl.read();
      }
    }
  } else {
    // Content-Length or close-delimited body
    long remain = contentLen;
    uint32_t idle = millis();
    while (true) {
      while (!dl.available()) {
        if (!dl.connected()) break;
        if (millis() - idle > ioIdleMs) break;
        delay(2);
      }
      int avail = dl.available();
      if (avail <= 0) {
        if (!dl.connected()) break;
        if (millis() - idle > ioIdleMs) break;
        continue;
      }
      int toRead = avail;
      if (remain >= 0) toRead = (int)min<long>(toRead, remain);
      toRead = min<int>(toRead, sizeof(buf));
      int got = dl.read(buf, toRead);
      if (got <= 0) break;
      idle = millis();
      if (!writeWithGuard(buf, got)) {
        Serial.println("[DL] Size limit exceeded");
        dl.stop(); f.close();
        SPIFFS.remove(destPath);
        return false;
      }
      if (remain >= 0) {
        remain -= got;
        if (remain <= 0) break;
      }
    }
  }

  dl.stop();
  f.flush();
  f.close();
  Serial.print("[DL] Saved ");
  Serial.print(written);
  Serial.print(" bytes to ");
  Serial.println(destPath);
  return true;
}
#endif
void setup() {
  Serial.begin(115200);
  EEPROM.begin(EEPROM_SIZE);

  // Initialize relay GPIO and set a safe default state (OFF)
  pinMode(RELAY_PIN, OUTPUT);
  driveRelay("OFF");
  lastKnownState = "OFF";
  Serial.println("[RELAY] GPIO initialized on pin 27, default -> OFF");

  // Load relay logic configuration (active HIGH/LOW) from EEPROM
  {
    uint8_t v = EEPROM.read(EEPROM_ADDR_RELAY_LOGIC);
    if (v == 0xFF) {
      // Not set yet; keep default true
    } else {
      RELAY_ACTIVE_HIGH = (v != 0);
    }
    Serial.print("[RELAY] Active logic: "); Serial.println(RELAY_ACTIVE_HIGH ? "HIGH" : "LOW");
  }

  // New: init flash FS and load cached schedules
  fsInit();                                        // <-- added
  if (loadSchedulesFromFS(localSchedulesJson)) {
    Serial.print("[FS] Loaded cached schedules bytes="); 
    Serial.println(localSchedulesJson.length());
  }

  // Initialize RTC backup system and try restoring time immediately (offline-first)
  rtcBackup.begin();
  if (!timeInitialized) {
    if (rtcBackup.restoreTime()) {
      // Apply timezone so localtime() works for schedules
      applyTimeZone();
    }
  }

  saveDeviceId(DEVICE_ID);
  Serial.print("[DEVICE] Using device ID: "); Serial.println(deviceId);
  
  // Initialize PZEM Manager with power monitoring modules
  Serial.println("[PZEM] Initializing power monitoring system...");
  // Initialize hardware serial for PZEM (UART2)
  PZEMSerial.begin(9600, SERIAL_8N1, PZEM_RX_PIN, PZEM_TX_PIN);
  
  // Configure PZEM settings
  PZEMConfig pzemConfig;
  pzemConfig.rxPin = PZEM_RX_PIN;
  pzemConfig.txPin = PZEM_TX_PIN;
  pzemConfig.addressR = PZEM_R_ADDR;
  pzemConfig.addressY = PZEM_Y_ADDR;
  pzemConfig.addressB = PZEM_B_ADDR;
  pzemConfig.cutoffVoltage = POWER_CUTOFF_VOLTAGE;
  pzemConfig.publishInterval = POWER_PUBLISH_INTERVAL_MS;
  
  // Configure OLED display
  OLEDConfig oledConfig;
  oledConfig.enabled = true;
  oledConfig.sclPin = OLED_SCL_PIN;
  oledConfig.sdaPin = OLED_SDA_PIN;
  
  // Initialize PZEM manager
  pzemManager.begin(PZEMSerial, pzemConfig, oledConfig);
  Serial.println("[PZEM] Power monitoring initialized");

  SerialAT.begin(115200, SERIAL_8N1, MODEM_RX, MODEM_TX);
  pinMode(MODEM_PWR_PIN, OUTPUT);
  digitalWrite(MODEM_PWR_PIN, LOW);
  delay(800);
  digitalWrite(MODEM_PWR_PIN, HIGH);
  delay(3000);

  Serial.println("[SETUP] Initializing modem with basic AT commands");
  flushInput(); sendAT("ATV1"); waitOK(1200);
  flushInput(); sendAT("ATE0"); waitOK(1200);
  flushInput(); sendAT("ATQ0"); waitOK(1200);

  // Run an early schedule check before potentially long network bring-up
  checkSchedules(true); // Force an offline check if time is available

  // Important: First establish cellular connection before any other operations
  Serial.println("[SETUP] Establishing cellular connection...");
  if(ensureCellular()) {
    Serial.println("[CELL] Successfully connected to network");
  } else {
    Serial.println("[CELL] IP not ready yet, will retry later");
  }

  // Set up SMS handling
  Serial.println("[SETUP] Initializing SMS handling");
  setupSMS();

  // Configure TLS only AFTER ensuring cellular connection
  Serial.println("[SETUP] Configuring TLS settings");
  configureInsecureTLS();

  // Initialize time synchronization
  Serial.println("[SETUP] Initializing time...");
  if (initTime()) {
    log_message(LOG_INFO, "Time initialized from NTP server.");
    applyTimeZone();
  // Re-run schedules with accurate NTP time
  checkSchedules(true);
  } else {
    log_message(LOG_WARNING, "NTP time sync failed. Trying to restore from backup...");
    if (rtcBackup.restoreTime()) {
      timeInitialized = true;
      log_message(LOG_INFO, "Time successfully restored from backup.");
      applyTimeZone();
    } else {
      log_message(LOG_ERROR, "Time init failed and no backup available.");
    }
  }

  fetchAuthorizedNumbers(true);
  // Initial fetch to seed state, then switch to streaming
  String initial;
  if (fetchRemote(initial)) {
    lastKnownState = initial;
    driveRelay(lastKnownState);
  }

  // New: initial schedules sync (download once if possible)
  syncSchedulesIfNeeded(true);                     // <-- added
  if (localSchedulesJson.length() == 0 && haveIP()) {
    // Try direct fetch once to fill cache even without version change
    String fresh;
    if (fetchSchedulesJson(fresh)) {
      DynamicJsonDocument doc(16384);
      if (!deserializeJson(doc, fresh.c_str(), fresh.length())) {
        localSchedulesJson = fresh; saveSchedulesToFS(localSchedulesJson);
        Serial.println("[SCH] Boot fetch filled cache.");
      }
    }
  }

  // Start streaming listeners (relay + schedules version)
  #if !defined(FORCE_SIMCOM_HTTP)
  maintainRelayStream();
  maintainVersionStream();
  #endif

  // Run from local copy; no online GET here
  checkSchedules(true); // Force check on boot

  Serial.println(F("Commands: ON, OFF, TOGGLE, STATE, ID, TIME, TIMESYNC, SCHEDULES, PAIR:dev_xxx, SMSDUMP, SENDAT:<cmd>"));
  Serial.println(F("Extra: SCHDUMP (print cached schedules.json), SCHDETAIL (show active schedules with times)"));
  Serial.println(F("Extra: RELAYLOGIC:HIGH|LOW (set active level), RELAYTEST (pulse ON 2s then OFF)"));
}

// ---------- Loop ----------
void loop() {
  unsigned long now = millis();
  processModemURC();
  
  // Check if a restart has been scheduled (from network recovery or other issues)
  checkScheduledRestart();
  
  // Update PZEM readings and display
  pzemManager.update();
  
  // Check for power outage/restore notifications (edge-triggered)
  if (pzemManager.shouldSendCutNotification() || pzemManager.shouldSendRestoreNotification()) {
    bool isCutEvent = pzemManager.isPowerCut();
    PowerStatus status = pzemManager.getPowerStatus();
    String notificationMsg;

    if (isCutEvent) {
      switch (status) {
        case POWER_CUT_R: notificationMsg = "Power outage on R phase"; break;
        case POWER_CUT_Y: notificationMsg = "Power outage on Y phase"; break;
        case POWER_CUT_B: notificationMsg = "Power outage on B phase"; break;
        case POWER_CUT_MULTI: notificationMsg = "Multi-phase power outage"; break;
        default: notificationMsg = "Power issue"; break;
      }
    } else {
      notificationMsg = "Power restored";
    }

    if (ensureCellular()) {
      String timestamp = timeInitialized ? getCurrentTime() : String(millis() / 1000) + "s";
      String prefix = isCutEvent ? "POWER ALERT: " : "POWER OK: ";

      for (size_t i=0; i < authorizedNumbers.size(); i++) {
        sendSMS(normalizeNumber(authorizedNumbers[i]), prefix + notificationMsg + " (" + timestamp + ")");
        delay(500);
      }

      // Post notification to Firebase
      int statusInt = isCutEvent ? (int)status : 0; // 0 = POWER_OK
      String notifJson = "{\"message\":\"" + (prefix + notificationMsg) +
                         "\",\"timestamp\":" + String(timeInitialized ? time(NULL) : millis()/1000) +
                         ",\"status\":" + String(statusInt) + "}";
      httpPutPath(buildPowerNotificationPath(), notifJson);
    }
  }
  
  // Publish power data to Firebase if connected
  if (ensureCellular() && strlen(deviceId)) {
    if (now - lastPowerPublish >= POWER_PUBLISH_INTERVAL_MS) {
      lastPowerPublish = now;
      bool success = publishPowerData(); // Use dedicated function to publish data
      if (success) {
        log_message(LOG_INFO, "Power data published to Firebase");
      } else {
        log_message(LOG_WARNING, "Failed to publish power data to Firebase");
      }
    }
  }

  // Schedule checks first (offline-safe)
  if(strlen(deviceId)) {
    // Determine dynamic interval based on offline duration
    unsigned long interval = SCHEDULE_CHECK_INTERVAL_MS;
    if (offlineSinceMs != 0) {
      unsigned long offlineFor = now - offlineSinceMs;
      if (offlineFor >= OFFLINE_FAST_CHECK_AFTER_MS) {
        interval = OFFLINE_FAST_CHECK_INTERVAL_MS;
        if (!usingFastOfflineChecks) {
          usingFastOfflineChecks = true;
          Serial.println("[SCH] Offline >60s: switching to 30s schedule checks");
        }
      } else {
        if (usingFastOfflineChecks) usingFastOfflineChecks = false;
      }
    } else if (usingFastOfflineChecks) {
      // Back online -> revert flag
      usingFastOfflineChecks = false;
    }

    if (now - lastScheduleCheck >= interval) {
      checkSchedules(false);                         // uses local cache only
    }
  }

#if defined(FORCE_SIMCOM_HTTP)
  // Fallback: with streaming disabled we must poll the relay path periodically.
  if (strlen(deviceId)) {
    if (now - lastPoll >= RELAY_HTTP_POLL_INTERVAL_MS) {
      pollFirebase(false); // updates lastKnownState & drives relay if changed
    }
  }
#endif

  // Maintain RTDB streaming connections
  if(strlen(deviceId)) {
  #if !defined(FORCE_SIMCOM_HTTP)
  maintainRelayStream();
  maintainVersionStream();
  #endif
  }

  // Version changes are pushed via streaming; no version polling

  // Backup the RTC time periodically if time is initialized
  if(timeInitialized && (now - lastTimeBackup >= TIME_BACKUP_INTERVAL_MS)) {
    rtcBackup.saveTime();
    lastTimeBackup = now;
    log_message(LOG_INFO, "RTC time periodically backed up to flash");
  }

  if(now - lastAuthRefresh >= AUTH_REFRESH_INTERVAL_MS)
    fetchAuthorizedNumbers(false);

  if(Serial.available()) {
    String cmd = Serial.readStringUntil('\n');
    cmd.trim();

    if(cmd.startsWith("PAIR:") || cmd.startsWith("pair:")) {
      String id = cmd.substring(5);
      id.trim();
      if(id.length() && id.length()<ID_MAX_LEN) {
        saveDeviceId(id.c_str());
        Serial.print("[DEVICE] Paired with ID: "); Serial.println(deviceId);
        delay(300);
        fetchAuthorizedNumbers(true);
        pollFirebase(true);
      }
      return;
    }

    if(cmd.startsWith("SENDAT:")) {
      String raw = cmd.substring(7); raw.trim();
      passthroughAT(raw);
      return;
    }

    cmd.toUpperCase();
    if (cmd=="ON"||cmd=="OFF"||cmd=="TOGGLE"||cmd=="STATE") {
      executeRelayCommand(cmd,"SERIAL", "");
    } else if (cmd=="ID") {
      Serial.print("[DEVICE] Current ID: ");
      Serial.println(strlen(deviceId)? deviceId : "NOT SET");
    } else if (cmd=="TIME") {
      if(!timeInitialized) initTime();
      Serial.print("[TIME] ");
      Serial.println(timeInitialized ? getCurrentTime() : "Not initialized");
    } else if (cmd=="TIMESYNC") {
      Serial.println("[TIME] Forcing time sync...");
      if (initTime()) {
        Serial.print("[TIME] Synced: ");
        Serial.println(getCurrentTime());
        // Also backup the time immediately
        rtcBackup.saveTime();
        lastTimeBackup = millis();
        // Re-apply timezone after sync
        applyTimeZone();
      } else {
        Serial.println("[TIME] Sync failed");
        // Try to restore from backup
        if (rtcBackup.restoreTime()) {
          Serial.print("[TIME] Restored from backup: ");
          Serial.println(getCurrentTime());
          // Re-apply timezone after restore
          applyTimeZone();
        }
      }
    } else if (cmd=="SCHEDULES") {
      checkSchedules(true); // Force check from serial command
    } else if (cmd=="SCHDUMP") {
      dumpSchedules(true);
    } else if (cmd=="SCHDETAIL") {
      // Show detailed schedule information including time comparisons
      Serial.println("[SCH] Detailed schedule information:");
      Serial.print("[TIME] Current time: ");
      Serial.println(getCurrentTime());
      
      // Parse cached schedules
      if (localSchedulesJson.length() < 2) {
        Serial.println("[SCH] No cached schedules available");
        return;
      }
      
      DynamicJsonDocument doc(8192);
      DeserializationError err = deserializeJson(doc, localSchedulesJson);
      if (err) {
        Serial.print("[SCH] JSON parse error: ");
        Serial.println(err.c_str());
        return;
      }
      
  time_t now; time(&now);
  struct tm curr; localtime_r(&now, &curr);
  Serial.printf("[SCH] Current time: %04d-%02d-%02d %02d:%02d:%02d Local\n", 
                   curr.tm_year+1900, curr.tm_mon+1, curr.tm_mday,
                   curr.tm_hour, curr.tm_min, curr.tm_sec);
      
      int index = 0;
      for (JsonPair kv : doc.as<JsonObject>()) {
        index++;
        JsonObject schedule = kv.value().as<JsonObject>();
        String id = kv.key().c_str();
        const char* action = schedule["action"].as<const char*>();
        bool active = schedule["isActive"].as<bool>();
        
        if (!active) {
          Serial.printf("[SCH] #%d: %s - INACTIVE (%s)\n", index, id.c_str(), action);
          continue;
        }
        
        unsigned long long ms = schedule["time"].as<unsigned long long>();
        time_t schedSec = (time_t)(ms/1000ULL);
  struct tm schedUTC; localtime_r(&schedSec, &schedUTC);
        
        const char* rpt = schedule["repeatType"] | "";
        
  Serial.printf("[SCH] #%d: %s - %s, %s at %02d:%02d (Local), ", 
                     index, id.c_str(), action, rpt,
                     schedUTC.tm_hour, schedUTC.tm_min);
        
        // Check time match
        bool timeMatch = (curr.tm_hour == schedUTC.tm_hour && curr.tm_min == schedUTC.tm_min);
        
        // Check if recently executed
        bool recentlyRun = false;
        if (schedule.containsKey("lastLocalRunAt")) {
          unsigned long long lr = schedule["lastLocalRunAt"].as<unsigned long long>();
          if (lr > 0ULL) {
            unsigned long long nowMs = (unsigned long long)now * 1000ULL;
            unsigned long long diffMs = (nowMs > lr ? nowMs - lr : lr - nowMs);
            if (diffMs < 300000ULL) {  // 5 minutes
              recentlyRun = true;
              Serial.printf("last run %llu ms ago\n", diffMs);
            } else {
              Serial.println("not recently run");
            }
          } else {
            Serial.println("never run");
          }
        } else {
          Serial.println("no run history");
        }
        
        // Show whether it would execute now
        if (timeMatch && !recentlyRun) {
          Serial.printf("[SCH] #%d: WOULD EXECUTE NOW\n", index);
        }
      }
    } else if (cmd=="SCHRESYNC") {
      // Force re-sync of schedules regardless of version
      Serial.println("[SCH] Forcing re-sync...");
      long long v;
      if (fetchSchedulesVersion(v)) {
        String fresh;
        if (fetchSchedulesJson(fresh)) {
          DynamicJsonDocument doc(1024);
          DeserializationError err = deserializeJson(doc, fresh);
          if (!err) {
            localSchedulesJson = fresh;
            if (!saveSchedulesToFS(localSchedulesJson)) {
              Serial.println("[SCH] Failed to save schedules to FS.");
            }
            currentSchedulesVersion = v;
            Serial.printf("[SCH] Re-synced schedules. version=%lld\n", (long long)currentSchedulesVersion);
          } else {
            Serial.print("[SCH] Invalid JSON on re-sync: "); Serial.println(err.c_str());
          }
        } else {
          Serial.println("[SCH] Fetch schedules JSON failed.");
        }
      } else {
        Serial.println("[SCH] Fetch version failed.");
      }
    } else if (cmd=="SMSDUMP") {
      smsDumpAll();
    } else if (cmd=="SCHCLEAR") {
      if (!SPIFFS.begin(true)) { Serial.println("[FS] Not mounted."); return; }
      if (SPIFFS.exists("/schedules.json")) {
        if (SPIFFS.remove("/schedules.json")) {
          localSchedulesJson = "";
          Serial.println("[FS] schedules.json removed.");
        } else {
          Serial.println("[FS] Failed to remove schedules.json.");
        }
      } else {
        Serial.println("[FS] schedules.json not found.");
      }
    } else if (cmd.startsWith("RELAYLOGIC:")) {
      String mode = cmd.substring(String("RELAYLOGIC:").length());
      mode.trim(); mode.toUpperCase();
      if (mode == "HIGH") {
        RELAY_ACTIVE_HIGH = true;
        EEPROM.write(EEPROM_ADDR_RELAY_LOGIC, 1); EEPROM.commit();
        Serial.println("[RELAY] Logic set to ACTIVE HIGH and saved.");
      } else if (mode == "LOW") {
        RELAY_ACTIVE_HIGH = false;
        EEPROM.write(EEPROM_ADDR_RELAY_LOGIC, 0); EEPROM.commit();
        Serial.println("[RELAY] Logic set to ACTIVE LOW and saved.");
      } else {
        Serial.println("[RELAY] Usage: RELAYLOGIC:HIGH or RELAYLOGIC:LOW");
      }
    } else if (cmd=="RELAYTEST") {
      Serial.println("[RELAY] Test: ON for 2 seconds, then OFF");
      driveRelay("ON"); delay(2000); driveRelay("OFF");
    } else if (cmd=="POWER" || cmd=="POWERSTATUS") {
      PowerData readings = pzemManager.getLastReading();
      Serial.println("======= POWER READINGS =======");
      
      Serial.print("Phase R: ");
      Serial.print(isnan(readings.voltageR) ? 0 : readings.voltageR); Serial.print("V, ");
      Serial.print(isnan(readings.currentR) ? 0 : readings.currentR); Serial.print("A, ");
      Serial.print(isnan(readings.powerR) ? 0 : readings.powerR); Serial.println("W");
      
      Serial.print("Phase Y: ");
      Serial.print(isnan(readings.voltageY) ? 0 : readings.voltageY); Serial.print("V, ");
      Serial.print(isnan(readings.currentY) ? 0 : readings.currentY); Serial.print("A, ");
      Serial.print(isnan(readings.powerY) ? 0 : readings.powerY); Serial.println("W");
      
      Serial.print("Phase B: ");
      Serial.print(isnan(readings.voltageB) ? 0 : readings.voltageB); Serial.print("V, ");
      Serial.print(isnan(readings.currentB) ? 0 : readings.currentB); Serial.print("A, ");
      Serial.print(isnan(readings.powerB) ? 0 : readings.powerB); Serial.println("W");
      
      Serial.print("Total Power: ");
      Serial.print(isnan(readings.totalPower) ? 0 : readings.totalPower); Serial.println("W");
      
      Serial.print("Total Energy: ");
      Serial.print(isnan(readings.totalEnergy) ? 0 : readings.totalEnergy); Serial.println("kWh");
      
      PowerStatus status = pzemManager.getPowerStatus();
      Serial.print("Power status: ");
      switch(status) {
        case POWER_OK: Serial.println("OK"); break;
        case POWER_CUT_R: Serial.println("PHASE R OUTAGE"); break;
        case POWER_CUT_Y: Serial.println("PHASE Y OUTAGE"); break;
        case POWER_CUT_B: Serial.println("PHASE B OUTAGE"); break;
        case POWER_CUT_MULTI: Serial.println("MULTI-PHASE OUTAGE"); break;
        default: Serial.println("UNKNOWN"); break;
      }
      Serial.println("============================");
    } else if (cmd=="RESETENERGY") {
      pzemManager.resetEnergy();
      Serial.println("[PZEM] Energy counters reset");
    } else if (cmd=="PUBLISHPOWER") {
      bool success = pzemManager.publishToFirebase();
      Serial.print("[PZEM] Power data publish ");
      Serial.println(success ? "successful" : "failed");
    } else if (cmd.length()) {
      Serial.print("[CMD] Unknown: "); Serial.println(cmd);
    }
  }
}

// ---------- Authorized Numbers ----------
String buildAuthorizedNumbersPath() {
  if(!strlen(deviceId)) return "";
  String p="/devices/"; p+=deviceId; p+="/authorized_numbers.json"; return p;
}

void fetchAuthorizedNumbers(bool force) {
  if(!ensureCellular() || !strlen(deviceId)) return;
  String path = buildAuthorizedNumbersPath();
  String body;
  if(!httpGetPath(path, body)) {
    if(force) Serial.println("[AUTH] Fetch failed.");
    return;
  }
  body.trim();
  authorizedNumbers.clear();
  authorizedOriginalRaw.clear();

  if(body=="null"||body=="{}"||body=="[]") {
    Serial.println("[AUTH] Empty list.");
    lastAuthRefresh=millis();
    return;
  }

  DynamicJsonDocument doc(1024);
  DeserializationError err = deserializeJson(doc, body);
  if(err) {
    Serial.print("[AUTH] JSON error: "); Serial.println(err.c_str());
    return;
  }

  if(doc.is<JsonArray>()) {
    for(JsonVariant v: doc.as<JsonArray>()) {
      if(authorizedNumbers.size()>=MAX_AUTH_NUMBERS) break;
      if(v.is<const char*>()) {
        String raw=v.as<const char*>(), norm=normalizeNumber(raw);
        if(norm.length()) { authorizedOriginalRaw.push_back(raw); authorizedNumbers.push_back(norm); }
      }
    }
  } else if(doc.is<JsonObject>()) {
    for(JsonPair kv: doc.as<JsonObject>()) {
      if(authorizedNumbers.size()>=MAX_AUTH_NUMBERS) break;
      if(kv.value().is<const char*>()) {
        String raw=kv.value().as<const char*>(), norm=normalizeNumber(raw);
        if(norm.length()) { authorizedOriginalRaw.push_back(raw); authorizedNumbers.push_back(norm); }
      }
    }
  } else {
    Serial.println("[AUTH] Unsupported JSON shape.");
  }

  Serial.print("[AUTH] Loaded "); Serial.print(authorizedNumbers.size()); Serial.println(" numbers:");
  for(size_t i=0;i<authorizedNumbers.size();++i) {
    Serial.print("   raw="); Serial.print(authorizedOriginalRaw[i]);
    Serial.print(" -> norm="); Serial.println(authorizedNumbers[i]);
  }
  lastAuthRefresh=millis();
}

String normalizeNumber(const String &raw) {
  String digits; digits.reserve(raw.length());
  for(char c: raw) if(c>='0'&&c<='9') digits+=c;
  if(!digits.length()) return "";
  if(STRIP_LEADING_ZERO_IF_LONG && digits.length()>LOCAL_MSISDN_LENGTH) {
    while(digits.length()>LOCAL_MSISDN_LENGTH && digits.startsWith("0"))
      digits.remove(0,1);
  }
  if(NORMALIZE_USE_LAST_N && digits.length()>LOCAL_MSISDN_LENGTH)
    digits = digits.substring(digits.length()-LOCAL_MSISDN_LENGTH);
  else if(digits.length()<LOCAL_MSISDN_LENGTH)
    return "";
  return digits;
}

bool isAuthorized(const String &number) {
  String norm=normalizeNumber(number);
  if(!norm.length()) return false;
  for(auto &n: authorizedNumbers) if(n==norm) return true;
  if(ACCEPT_FULL_MATCH_AS_WELL) {
    String full;
    for(char c:number) if(c>='0'&&c<='9') full+=c;
    for(auto &n: authorizedNumbers) if(n==full) return true;
  }
  return false;
}

// --- Minimal AT readiness probe (no PWRKEY/CFUN) ---
static bool waitForATReady(uint32_t timeoutMs) {
  // Send a single AT and wait for OK within timeout (no repeated spam)
  flushInput();
  sendAT("AT");
  return waitOK(timeoutMs);
}

static bool ensureModemReady() {
  // Quick AT probe only; do not attempt PWRKEY or CFUN toggles
  if (waitForATReady(AT_HANDSHAKE_TIMEOUT_MS)) return true;
  Serial.println("[MODEM] Not responsive to AT");
  return false;
}

// ---------- Execute Relay Command ----------
void executeRelayCommand(const String &cmdRaw, const String &source, const String &originNumber) {
  String cmd=cmdRaw; cmd.toUpperCase();
  String target=lastKnownState;
  bool stateQuery = (cmd=="STATE");

  if     (cmd=="ON")     target="ON";
  else if(cmd=="OFF")    target="OFF";
  else if(cmd=="TOGGLE") target = (lastKnownState=="ON")?"OFF":"ON";
  else if(cmd=="STATE") {/*just poll later*/}
  else {
    Serial.print("[EXEC] Unknown cmd "); Serial.println(cmd);
    return;
  }

  Serial.print("[EXEC] "); Serial.print(source);
  if(originNumber.length()) { Serial.print(" from="); Serial.print(originNumber); }
  Serial.print(" cmd="); Serial.print(cmd);
  Serial.print(" target="); Serial.println(target);

  bool success=true;
  if(stateQuery) {
    pollFirebase(true);
    target=lastKnownState;
  } else {
    if(pushRemote(target)) {
      driveRelay(target);
      lastKnownState=target;
  lastManualChangeMs = millis();
      Serial.println("[EXEC] Firebase OK");
    } else {
      Serial.println("[EXEC] Firebase FAIL");
      success=false;
    }
  }

  if(SEND_SMS_ACK && originNumber.length() && success) {
    bool allowed=false;
    if(source=="SMS"  && ACK_ON_SMS)  allowed=true;
    if(source=="CALL" && ACK_ON_CALL) allowed=true;
    if(allowed) {
      String ack = formatAckMessage(lastKnownState, cmd, source);
      sendSMS(originNumber, ack);
    }
  }
}

// ---------- ACK Formatting ----------
String formatAckMessage(const String &state, const String &action, const String &source) {
  String msg=ACK_TEMPLATE;
  String t=(timeInitialized? getCurrentTime(): "");
  msg.replace("%STATE%", state);
  msg.replace("%ACTION%", action);
  msg.replace("%SOURCE%", source);
  msg.replace("%TIME%", t);
  return msg;
}

// ---------- Call Handling ----------
void handleClipLine(const String &line) {
  int q1=line.indexOf('"'), q2=line.indexOf('"',q1+1);
  if(q1<0||q2<0) return;
  String number=line.substring(q1+1,q2);
  Serial.print("[CALL] Incoming from "); Serial.println(number);
  if(!isAuthorized(number)) {
    Serial.println("[CALL] Not authorized. Hang up.");
    hangupCall();
    return;
  }
  handleIncomingCallAction(number);
}

void handleIncomingCallAction(const String &caller) {
  String action;
  if(CALL_ACTION_MODE==0) action="TOGGLE";
  else if(CALL_ACTION_MODE==1) action="ON";
  else if(CALL_ACTION_MODE==2) action="OFF";
  else action="TOGGLE";
  executeRelayCommand(action,"CALL",caller);
  hangupCall();
}

void hangupCall() {
  flushInput(); sendAT("AT+CHUP"); waitOK(3000);
}

// ---------- SMS Handling ----------
void setupSMS() {
  flushInput(); sendAT("AT+CMGF=1"); waitOK(2000);
  flushInput(); sendAT("AT+CSCS=\"GSM\""); waitOK(2000);
  flushInput(); sendAT("AT+CPMS=\"SM\",\"SM\",\"SM\""); waitOK(3000);
  flushInput(); sendAT("AT+CNMI=2,1,0,0,0"); waitOK(3000);
  flushInput(); sendAT("AT+CLIP=1"); waitOK(2000);
  Serial.println("[SMS] Setup complete.");
}

void handleCMTILine(const String &line) {
  int comma=line.lastIndexOf(',');
  if(comma<0) return;
  int idx=line.substring(comma+1).toInt();
  if(idx<=0) return;
  readAndProcessSMS(idx);
}

void handleCMTLine(const String &line) {
  String header=line, body;
  uint32_t start=millis();
  while(millis()-start<3000UL) {
    String l;
    if(!readLine(l,700)) continue;
    if(l=="OK") break;
    if(!l.length()) break;
    body+=l+"\n";
    if(body.length()>320) break;
  }
  body.trim();
  handleDirectSMS(header, body);
}

void handleDirectSMS(const String &header, const String &body) {
  int q1=header.indexOf('"'), q2=header.indexOf('"',q1+1);
  if(q1<0||q2<0){ Serial.println("[SMS] Direct header parse fail."); return; }
  String number=header.substring(q1+1,q2);
  Serial.print("[SMS] Direct From "); Serial.print(number);
  Serial.print(" Body: "); Serial.println(body);
  if(!isAuthorized(number)) {
    Serial.println("[SMS] Not authorized.");
    return;
  }
  String cmdLine=body; cmdLine.trim();
  int sp=cmdLine.indexOf(' ');
  String cmd=(sp>0)? cmdLine.substring(0,sp):cmdLine;
  cmd.trim(); cmd.toUpperCase();
  if(cmd=="ON"||cmd=="OFF"||cmd=="TOGGLE"||cmd=="STATE")
    executeRelayCommand(cmd,"SMS",number);
  else {
    Serial.println("[SMS] Unknown command.");
    if(SEND_SMS_ACK && ACK_ON_SMS) sendSMS(number,"ERR:UNKNOWN_CMD");
  }
}

void readAndProcessSMS(int index) {
  flushInput(); sendAT("AT+CMGR="+String(index));
  String header, body;
  uint32_t start=millis(); bool gotHeader=false;
  while(millis()-start<5000UL) {
    String l;
    if(!readLine(l,800)) continue;
    if(l.startsWith("+CMGR:")) { header=l; gotHeader=true; continue; }
    if(gotHeader && l!="OK" && !l.startsWith("AT+CMGR=")) body+=l+"\n";
    if(l=="OK") break;
  }
  flushInput(); sendAT("AT+CMGD="+String(index)); waitOK(3000);
  body.trim();
  if(!gotHeader){ Serial.println("[SMS] No header."); return; }

  int q1=header.indexOf('"');
  while(q1>=0 && q1<header.length()) {
    if(q1+1 < (int)header.length()) {
      char c=header[q1+1];
      if(c=='+' || (c>='0'&&c<='9')) break;
    }
    q1=header.indexOf('"', q1+1);
  }
  int q2=header.indexOf('"', q1+1);
  if(q1<0||q2<0){ Serial.println("[SMS] Header parse fail."); return; }
  String number=header.substring(q1+1,q2);

  Serial.print("[SMS] From "); Serial.print(number);
  Serial.print(" Body: "); Serial.println(body);

  if(!isAuthorized(number)) {
    Serial.println("[SMS] Not authorized.");
    return;
  }

  String cmdLine=body; cmdLine.trim();
  int sp=cmdLine.indexOf(' ');
  String cmd=(sp>0)? cmdLine.substring(0,sp):cmdLine;
  cmd.trim(); cmd.toUpperCase();

  if(cmd=="ON"||cmd=="OFF"||cmd=="TOGGLE"||cmd=="STATE") {
    executeRelayCommand(cmd,"SMS",number);
  }
  else if (cmd=="POWER" || cmd=="ENERGY") {
    // Handle PZEM power data request
    PowerData readings = pzemManager.getLastReading();
    String reply;
    
    if (cmd=="POWER") {
      reply = "POWER: ";
      reply += "R:" + String(isnan(readings.powerR) ? 0 : readings.powerR) + "W ";
      reply += "Y:" + String(isnan(readings.powerY) ? 0 : readings.powerY) + "W ";
      reply += "B:" + String(isnan(readings.powerB) ? 0 : readings.powerB) + "W ";
      reply += "T:" + String(isnan(readings.totalPower) ? 0 : readings.totalPower) + "W";
    } else {
      reply = "ENERGY: ";
      reply += "R:" + String(isnan(readings.energyR) ? 0 : readings.energyR) + "kWh ";
      reply += "Y:" + String(isnan(readings.energyY) ? 0 : readings.energyY) + "kWh ";
      reply += "B:" + String(isnan(readings.energyB) ? 0 : readings.energyB) + "kWh ";
      reply += "T:" + String(isnan(readings.totalEnergy) ? 0 : readings.totalEnergy) + "kWh";
    }
    
    if(SEND_SMS_ACK && ACK_ON_SMS) sendSMS(number, reply);
  }
  else if (cmd=="VOLTAGE" || cmd=="V") {
    // Handle voltage data request
    PowerData readings = pzemManager.getLastReading();
    String reply = "VOLTAGE: ";
    reply += "R:" + String(isnan(readings.voltageR) ? 0 : readings.voltageR) + "V ";
    reply += "Y:" + String(isnan(readings.voltageY) ? 0 : readings.voltageY) + "V ";
    reply += "B:" + String(isnan(readings.voltageB) ? 0 : readings.voltageB) + "V";
    
    if(SEND_SMS_ACK && ACK_ON_SMS) sendSMS(number, reply);
  }
  else if (cmd=="RESETENERGY") {
    // Reset energy counters
    pzemManager.resetEnergy();
    if(SEND_SMS_ACK && ACK_ON_SMS) sendSMS(number, "Energy counters reset");
  }
  else {
    Serial.println("[SMS] Unknown command.");
    if(SEND_SMS_ACK && ACK_ON_SMS) sendSMS(number,"ERR:UNKNOWN_CMD");
  }
}

void sendSMS(const String &number, const String &text) {
  flushInput(); sendAT("AT+CMGF=1"); waitOK(1500);
  flushInput(); sendAT("AT+CMGS=\""+number+"\"");
  uint32_t start=millis(); bool prompt=false;
  while(millis()-start<5000UL) {
    String l; if(!readLine(l,700)) continue;
    if(l.startsWith(">")) { prompt=true; break; }
    if(l=="ERROR") break;
  }
  if(!prompt){ Serial.println("[SMS] No '>' prompt."); return; }
  SerialAT.print(text);
  SerialAT.write(0x1A);
  start=millis();
  while(millis()-start<15000UL) {
    String l; if(!readLine(l,1000)) continue;
    if(l.startsWith("+CMGS:")||l=="OK"){ Serial.println("[SMS] Sent."); break; }
    if(l=="ERROR"){ Serial.println("[SMS] Send fail."); break; }
  }
}

// ---------- URC Processing ----------
void processModemURC() {
  if(httpBusy) return;
  while(SerialAT.available()) {
    String l;
    if(!readLine(l,25)) break;
    if(!l.length()) break;
    if(l=="RING") continue;
    if(l.startsWith("+CLIP:")) { handleClipLine(l); continue; }
    if(l.startsWith("+CMTI:")) { handleCMTILine(l); continue; }
    if(l.startsWith("+CMT:"))  { handleCMTLine(l); continue; }
#if LOG_UNHANDLED_URC
    Serial.print("[URC?] "); Serial.println(l);
#endif
  }
}

// ---------- Relay & Firebase Poll ----------
String buildRelayPath() {
  if(!strlen(deviceId)) return "";
  String p="/devices/"; p+=deviceId; p+="/relay.json"; return p;
}
String buildSchedulesPath() {
  if(!strlen(deviceId)) return "";
  String p="/devices/"; p+=deviceId; p+="/schedules.json"; return p;
}
String buildPowerPath() {
  if(!strlen(deviceId)) return "";
  String p="/devices/"; p+=deviceId; p+="/power.json"; return p;
}
String buildPowerNotificationPath() {
  if(!strlen(deviceId)) return "";
  String p="/devices/"; p+=deviceId; p+="/powerNotifications.json"; return p;
}

// Helper function for publishing power data to Firebase
bool publishPowerData() {
  if (!ensureCellular() || !strlen(deviceId)) return false;
  
  // Get power readings
  PowerData readings = pzemManager.getLastReading();
  
  // Create JSON payload
  DynamicJsonDocument powerDoc(1024);
  powerDoc["timestamp"] = millis(); // Just use millis() as we can't rely on time sync
  
  // Only add values that are valid readings
  JsonObject phaseR = powerDoc.createNestedObject("R");
  if (!isnan(readings.voltageR)) phaseR["voltage"] = readings.voltageR;
  if (!isnan(readings.currentR)) phaseR["current"] = readings.currentR;
  if (!isnan(readings.powerR)) phaseR["power"] = readings.powerR;
  if (!isnan(readings.energyR)) phaseR["energy"] = readings.energyR;
  if (!isnan(readings.pfR)) phaseR["pf"] = readings.pfR;
  if (!isnan(readings.frequencyR)) phaseR["frequency"] = readings.frequencyR;
  
  JsonObject phaseY = powerDoc.createNestedObject("Y");
  if (!isnan(readings.voltageY)) phaseY["voltage"] = readings.voltageY;
  if (!isnan(readings.currentY)) phaseY["current"] = readings.currentY;
  if (!isnan(readings.powerY)) phaseY["power"] = readings.powerY;
  if (!isnan(readings.energyY)) phaseY["energy"] = readings.energyY;
  if (!isnan(readings.pfY)) phaseY["pf"] = readings.pfY;
  if (!isnan(readings.frequencyY)) phaseY["frequency"] = readings.frequencyY;
  
  JsonObject phaseB = powerDoc.createNestedObject("B");
  if (!isnan(readings.voltageB)) phaseB["voltage"] = readings.voltageB;
  if (!isnan(readings.currentB)) phaseB["current"] = readings.currentB;
  if (!isnan(readings.powerB)) phaseB["power"] = readings.powerB;
  if (!isnan(readings.energyB)) phaseB["energy"] = readings.energyB;
  if (!isnan(readings.pfB)) phaseB["pf"] = readings.pfB;
  if (!isnan(readings.frequencyB)) phaseB["frequency"] = readings.frequencyB;
  
  JsonObject total = powerDoc.createNestedObject("total");
  if (!isnan(readings.totalPower)) total["power"] = readings.totalPower;
  if (!isnan(readings.totalEnergy)) total["energy"] = readings.totalEnergy;
  
  // Serialize to JSON string
  String powerJson;
  serializeJson(powerDoc, powerJson);
  
  // Send to Firebase
  return httpPutPath(buildPowerPath(), powerJson);
}

void saveDeviceId(const char* id) {
  size_t len=strlen(id);
  if(!len || len>=ID_MAX_LEN) return;
  EEPROM.write(ID_ADDR,(byte)len);
  for(size_t i=0;i<len;i++) EEPROM.write(ID_ADDR+1+i,id[i]);
  EEPROM.commit();
  strcpy(deviceId,id);
}

bool ensureCellular() {
  // Simple backoff to keep loop responsive when offline
  if (millis() < nextNetworkAttemptAt) return cellularConnected = false;
  
  // If we already have an IP, we're good
  if(haveIP()) { 
    if (!cellularConnected) {
      // We just regained connection
      Serial.println("[NET] Connection restored with valid IP");
    }
    offlineSinceMs = 0;
    return cellularConnected = true; 
  }
  
  // Try to bring up data connection
  Serial.println("[NET] No IP detected, attempting to establish connection...");
  inNetworkBringup = true; // avoid schedule code using modem during bring-up
  
  // Track connection attempts for emergency recovery
  static int connectionAttempts = 0;
  connectionAttempts++;
  
  // Standard connection approach for first 3 attempts
  if (connectionAttempts <= 3) {
    Serial.println("[NET] Connection attempt " + String(connectionAttempts) + "/3...");
    
    // Call bringUpData to establish the connection (once)
    bringUpData();
    
    // Simple polling approach that worked in the original code
    unsigned long start = millis();
    while(!haveIP() && millis()-start < 30000UL) {
      delay(1500);
      maybeScheduleTick();
    }
  } 
  // After 3 failed attempts, keep retrying bringUpData at a slower pace without CFUN toggles or extra AT spam
  else {
    Serial.println("[NET] Standard connection failed after 3 attempts. Retrying bring-up without CFUN/PWRKEY...");
    bringUpData();
    delay(3000);
    connectionAttempts = 0; // Reset counter and continue normal attempts
  }
  
  // Check if we're online
  bool ok = haveIP();
  if (!ok) {
    Serial.println("[NET] Failed to get IP. Network status:");
    logNetworkStatus();
    
    // Calculate progressive backoff time based on how long we've been offline
    unsigned long backoffTime = 30000UL; // Start with 30 seconds
    if (offlineSinceMs > 0) {
      unsigned long offlineTime = millis() - offlineSinceMs;
      if (offlineTime > 3600000UL) {  // If offline for more than 1 hour
        backoffTime = 300000UL;  // 5 minutes
      } else if (offlineTime > 600000UL) {  // If offline for more than 10 minutes
        backoffTime = 120000UL;  // 2 minutes
      } else if (offlineTime > 300000UL) {  // If offline for more than 5 minutes
        backoffTime = 60000UL;  // 1 minute
      }
    }
    
    // Back off before next attempt
    nextNetworkAttemptAt = millis() + backoffTime;
    if (offlineSinceMs == 0) offlineSinceMs = millis();
    cellularConnected = false;
    
    // If offline for too long, schedule a device restart
    if (offlineSinceMs > 0 && millis() - offlineSinceMs > 3600000UL) {  // 1 hour
      Serial.println("[NET] Offline for too long, scheduling restart");
      // Will restart the device after 60 more seconds
      scheduleRestart(60000UL);
    }
  } else {
    // Online now; reset offline tracking and attempt counter
    Serial.println("[NET] Successfully connected with IP");
    cellularConnected = true;
    offlineSinceMs = 0;
    connectionAttempts = 0;
  }
  
  inNetworkBringup = false;
  return ok;
}

bool haveIP() {
  // Rate-limit IP probing when we recently confirmed IP
  unsigned long now = millis();
  if (lastIPKnown && (now - lastIPCheckMs) < 3000UL) {
    return true;
  }

  // Check IP using CGPADDR only (old, reliable flow)
  flushInput(); sendAT("AT+CGPADDR=1");
  uint32_t t0=millis();
  String acc;
  while(millis()-t0<3000) {
    String line; if(!readLine(line,500)) continue;
    acc+=line+"\n";
    if(line=="OK"||line=="ERROR") break;
  }
  int p=acc.indexOf("+CGPADDR:");
  if(p>=0) {
    int c=acc.indexOf(',',p);
    if(c>0) {
      int nl=acc.indexOf('\n',c);
      String ip=acc.substring(c+1,nl>0?nl:acc.length());
      ip.trim();
      if(ip.length()>=7 && ip!="0.0.0.0") {
        // Log only on state/IP change
        if (!lastIPKnown || ip != lastIPAddress) {
          Serial.print("[NET] Found IP: ");
          Serial.println(ip);
        }
        lastIPKnown = true;
        lastIPAddress = ip;
        lastIPCheckMs = now;
        return true;
      }
    }
  }
  // No CNACT probing; stick to CGPADDR for IP presence
  if (lastIPKnown) {
    Serial.println("[NET] Lost IP address");
  } else {
    // Avoid spamming the log when still offline; print only sometimes
    static unsigned long lastNoIpLog = 0;
    if (now - lastNoIpLog > 5000UL) {
      Serial.println("[NET] No valid IP address found");
      lastNoIpLog = now;
    }
  } 
  lastIPKnown = false;
  lastIPAddress = "";
  lastIPCheckMs = now;
  return false;
}

// Try to activate data context on SIMCom A76xx (use PDP context 1)
bool bringUpData() {
  Serial.println("[NET] Bringing up data context (CGDCONT -> CGACT -> CGPADDR)...");

  // SIM present? (non-fatal if check fails)
  flushInput(); sendAT("AT+CPIN?");
  uint32_t t0 = millis();
  bool simReady = false;
  while (millis() - t0 < 7000UL) {
    String line; if(!readLine(line, 600)) continue;
    if (line.indexOf("+CPIN: READY") >= 0) { simReady = true; }
    if(line=="OK"||line=="ERROR") break;
  }
  if(!simReady) Serial.println("[NET] WARNING: SIM not READY (will try anyway)");

  // Configure APN and activate PDP using old, proven flow
  String apn = String(CELLULAR_APN); apn.trim();
  if (apn.length()) {
    Serial.print("[NET] APN: "); Serial.println(apn);
    flushInput(); sendAT("AT+CGDCONT=1,\"IP\",\"" + apn + "\"");
    waitOK(6000);
  }

  // Activate PDP context 1
  flushInput(); sendAT("AT+CGACT=1,1"); waitOK(20000);

  // Poll CGPADDR for up to ~30s like the old code did
  unsigned long start = millis();
  while (millis() - start < 30000UL) {
    if (haveIP()) { Serial.println("[NET] IP ready via CGACT/CGPADDR"); return true; }
    delay(1200);
    maybeScheduleTick();
  }

#if USE_SAPBR_FALLBACK
  // Optional legacy fallback (generally not needed on A76xx)
  flushInput(); sendAT("AT+SAPBR=3,1,\"CONTYPE\",\"GPRS\""); waitOK(2000);
  if (apn.length()) { flushInput(); sendAT("AT+SAPBR=3,1,\"APN\",\"" + apn + "\""); waitOK(2000); }
  flushInput(); sendAT("AT+SAPBR=1,1"); waitOK(12000);
  if (haveIP()) { Serial.println("[NET] IP ready via SAPBR"); return true; }
#endif

  Serial.println("[NET] Data bring-up failed (no IP from CGACT/CGPADDR)");
  return false;
}

void logNetworkStatus() {
  Serial.println("[NET] ---- Network Diagnostic Information ----");
  
  // SIM state
  Serial.println("[NET] SIM status:");
  flushInput(); sendAT("AT+CPIN?");
  uint32_t t0=millis();
  while(millis()-t0<2000){ String l; if(!readLine(l,500)) continue; Serial.println("[NET] "+l); if(l=="OK"||l=="ERROR") break; }
  
  // Signal quality
  Serial.println("[NET] Signal quality:");
  flushInput(); sendAT("AT+CSQ"); t0=millis();
  while(millis()-t0<2000){ String l; if(!readLine(l,500)) continue; Serial.println("[NET] "+l); if(l=="OK"||l=="ERROR") break; }
  
  // Network registration
  Serial.println("[NET] Network registration:");
  flushInput(); sendAT("AT+CEREG?"); t0=millis();
  while(millis()-t0<2000){ String l; if(!readLine(l,500)) continue; Serial.println("[NET] "+l); if(l=="OK"||l=="ERROR") break; }
  
  // GPRS attach state
  Serial.println("[NET] GPRS attachment:");
  flushInput(); sendAT("AT+CGATT?"); t0=millis();
  while(millis()-t0<2000){ String l; if(!readLine(l,500)) continue; Serial.println("[NET] "+l); if(l=="OK"||l=="ERROR") break; }
  
  // PDP context configuration
  Serial.println("[NET] PDP context configuration:");
  flushInput(); sendAT("AT+CGDCONT?"); t0=millis();
  while(millis()-t0<2000){ String l; if(!readLine(l,500)) continue; Serial.println("[NET] "+l); if(l=="OK"||l=="ERROR") break; }
  
  // PDP context activation
  Serial.println("[NET] PDP context activation:");
  flushInput(); sendAT("AT+CGACT?"); t0=millis();
  while(millis()-t0<2000){ String l; if(!readLine(l,500)) continue; Serial.println("[NET] "+l); if(l=="OK"||l=="ERROR") break; }
  
  Serial.println("[NET] IP address:");
  flushInput(); sendAT("AT+CGPADDR=1"); t0=millis();
  while(millis()-t0<2000){ String l; if(!readLine(l,500)) continue; Serial.println("[NET] "+l); if(l=="OK"||l=="ERROR") break; }
  
  Serial.println("[NET] ----------------------------------");
  // Current IP
  flushInput(); sendAT("AT+CGPADDR=1"); t0=millis();
  while(millis()-t0<2000){ String l; if(!readLine(l,500)) continue; Serial.println("[DBG] "+l); if(l=="OK"||l=="ERROR") break; }
}

bool initTime() {
  flushInput(); sendAT("AT+CNTP=\"pool.ntp.org\",0"); waitOK(3000);
  flushInput(); sendAT("AT+CNTP");
  uint32_t start=millis();
  while(millis()-start<20000UL) {
    String l; if(!readLine(l,2000)) continue;
    if(l.startsWith("+CNTP:")) break;
    if(l=="OK") break;
  maybeScheduleTick();
  }
  flushInput(); sendAT("AT+CCLK?");
  String cclk; start=millis();
  while(millis()-start<3000UL) {
    String l; if(!readLine(l,600)) continue;
    if(l.startsWith("+CCLK:")) cclk=l;
    if(l=="OK"||l=="ERROR") break;
  maybeScheduleTick();
  }
  if(!cclk.length()){ timeInitialized=false; return false; }
  int q1=cclk.indexOf('"'), q2=cclk.indexOf('"',q1+1);
  if(q1<0||q2<0){ timeInitialized=false; return false; }
  String ts=cclk.substring(q1+1,q2);
  if(ts.length()<17){ timeInitialized=false; return false; }

  int yy=ts.substring(0,2).toInt();
  int MM=ts.substring(3,5).toInt();
  int dd=ts.substring(6,8).toInt();
  int HH=ts.substring(9,11).toInt();
  int mm=ts.substring(12,14).toInt();
  int ss=ts.substring(15,17).toInt();

  struct tm t{};
  t.tm_year=(yy+2000)-1900;
  t.tm_mon=MM-1;
  t.tm_mday=dd;
  t.tm_hour=HH;
  t.tm_min=mm;
  t.tm_sec=ss;
  time_t epoch=mktime(&t);
  if(epoch<100000){ timeInitialized=false; return false; }
  struct timeval tv={epoch,0};
  settimeofday(&tv,nullptr);
  timeInitialized=true;
  
  // Backup time immediately after setting it
  rtcBackup.saveTime();
  lastTimeBackup = millis();
  log_message(LOG_INFO, "Time initialized and backed up to flash");
  
  return true;
}

String getCurrentTime() {
  time_t now; time(&now);
  struct tm t; localtime_r(&now,&t);
  char buf[28];
  snprintf(buf,sizeof(buf),"%04d-%02d-%02d %02d:%02d:%02d",
           t.tm_year+1900,t.tm_mon+1,t.tm_mday,
           t.tm_hour,t.tm_min,t.tm_sec);
  return String(buf);
}

void pollFirebase(bool force) {
  lastPoll=millis();
  if(!strlen(deviceId)) return;
  String remote;
  if(!fetchRemote(remote)) return;
  if(remote!=lastKnownState) {
    Serial.print("[POLL] "); Serial.print(lastKnownState);
    Serial.print(" -> "); Serial.println(remote);
    driveRelay(remote);
    lastKnownState=remote;
  } else if(force) {
    Serial.print("[POLL] Same: "); Serial.println(remote);
  }
}

bool fetchRemote(String &val) {
  if(!ensureCellular()) return false;
  String body;
  if(!httpGetPath(buildRelayPath(), body)) return false;
  int parsed=parseRelayValue(body);
  if(parsed==1) val="ON";
  else if(parsed==0) val="OFF";
  else return false;
  return true;
}

bool pushRemote(const String &val) {
  if(val!="ON"&&val!="OFF") return false;
  if(!ensureCellular()) return false;
  return httpPutPath(buildRelayPath(), "\""+val+"\"");
}

int parseRelayValue(const String &rawIn) {
  String s=rawIn; s.trim();
  if(s.startsWith("\"") && s.endsWith("\"") && s.length()>=2) {
    s.remove(0,1); s.remove(s.length()-1);
  }
  s.toUpperCase();
  if(s=="ON"||s=="1"||s=="TRUE") return 1;
  if(s=="OFF"||s=="0"||s=="FALSE") return 0;
  return -1;
}

void driveRelay(const String &state) {
  bool on=(state=="ON");
  digitalWrite(RELAY_PIN,(on==RELAY_ACTIVE_HIGH)?HIGH:LOW);
  Serial.print("[RELAY] -> "); Serial.print(state);
  Serial.print(" (logic="); Serial.print(RELAY_ACTIVE_HIGH?"HIGH":"LOW"); Serial.println(")");
}

// ---------- Schedules ----------
void checkSchedules(bool forceCheck) {
  lastScheduleCheck = millis();
  
  // Always log the current time when checking schedules
  log_message(LOG_INFO, "Checking schedules at %s (forced: %s)", 
              getCurrentTime().c_str(), forceCheck ? "yes" : "no");
  
  if(!strlen(deviceId)||!timeInitialized) {
    log_message(LOG_DEBUG, "Schedule check skipped: %s", 
                !strlen(deviceId) ? "No device ID" : "Time not initialized");
    return;
  }

  // Verify time is valid
  time_t now = time(nullptr);
  if (now < 1609459200) {  // Jan 1, 2021 as minimum valid time
    log_message(LOG_ERROR, "Schedule check skipped: Invalid time (%lld)", (long long)now);
    
    // Try to restore time from backup if available and time is invalid
    if (rtcBackup.restoreTime()) {
      log_message(LOG_INFO, "Time restored from backup during schedule check");
      // Get fresh time
      time(&now);
    } else {
      return;
    }
  }

  // Use local cached JSON (no HTTP here)
  if (localSchedulesJson.length() < 2) {
    // Try to load schedules from filesystem if not in memory
    if (loadSchedulesFromFS(localSchedulesJson)) {
      log_message(LOG_INFO, "Loaded schedules from filesystem (%d bytes)", localSchedulesJson.length());
    } else {
      log_message(LOG_ERROR, "No schedules available in memory or filesystem");
      return;
    }
  }
  
  if (localSchedulesJson.length() < 2) {
    log_message(LOG_ERROR, "Still no schedules available after reload attempt");
    return;
  }

  DynamicJsonDocument doc(8192);
  DeserializationError err=deserializeJson(doc, localSchedulesJson.c_str(), localSchedulesJson.length());
  if(err) {
    log_message(LOG_ERROR, "Local JSON error: %s", err.c_str());
    // Try to repair local JSON by reloading from filesystem
    if (loadSchedulesFromFS(localSchedulesJson)) {
      err = deserializeJson(doc, localSchedulesJson.c_str(), localSchedulesJson.length());
      if (err) {
        log_message(LOG_ERROR, "Still JSON error after reload: %s", err.c_str());
        return;
      }
    } else {
      return;
    }
  }
  
  if(!doc.is<JsonObject>()) {
    log_message(LOG_ERROR, "Schedules JSON is not an object");
    return;
  }

  bool anyChanged=false;
  unsigned long long nowMs = (unsigned long long) (time(nullptr)) * 1000ULL;
  for(JsonPair kv: doc.as<JsonObject>()) {
    JsonObject schedule=kv.value().as<JsonObject>();
    if(isScheduleActive(schedule)) {
      // Respect a recent manual/app change only when online.
      // When offline, schedules should always run.
      if (!inNetworkBringup && haveIP() && (millis() - lastManualChangeMs < MANUAL_OVERRIDE_WINDOW_MS)) {
        log_message(LOG_INFO, "Skipping schedule due to recent manual change (%lu ms ago)", (unsigned long)(millis() - lastManualChangeMs));
        continue;
      }
      const char* action=schedule["action"];
      if(action && (!strcmp(action,"ON")||!strcmp(action,"OFF"))) {
        // Drive relay even if cloud write fails (offline safe)
        bool pushed = false;
        if (!inNetworkBringup && haveIP()) {
          pushed = pushRemote(action);
        }
        driveRelay(action);
        lastKnownState=action;
  // Update device-local run marker to avoid duplicate runs this minute
  // Note: we intentionally do NOT rely on app-provided lastRunAt
  schedule["lastLocalRunAt"] = nowMs;
        anyChanged = true;
        
        // Get schedule ID for better logging
        String scheduleId = schedule["id"].as<const char*>() ? schedule["id"].as<String>() : "unknown";
        
        log_message(LOG_INFO, "Schedule %s applied: %s (push %s, network: %s)", 
                   scheduleId.c_str(), action, 
                   pushed ? "OK" : "FAIL", 
                   haveIP() ? "ONLINE" : "OFFLINE");
        
        Serial.print("[SCH] Applied "); Serial.print(action);
        Serial.print(" (push "); Serial.print(pushed ? "OK" : "FAIL");
        Serial.println(")");
      }
    }
  }
  if (anyChanged) {
    String updated;
    serializeJson(doc, updated);
    localSchedulesJson = updated;
    saveSchedulesToFS(localSchedulesJson);
  }
}

bool isScheduleActive(JsonObject schedule) {
  String scheduleId = schedule["id"].as<const char*>() ? schedule["id"].as<String>() : "unknown";
  
  if(!schedule["isActive"].as<bool>()) {
    log_message(LOG_DEBUG, "Schedule %s not active", scheduleId.c_str());
    return false;
  }
  
  if(!schedule.containsKey("time")) {
    log_message(LOG_DEBUG, "Schedule %s missing time field", scheduleId.c_str());
    return false;
  }

  time_t now; time(&now);
  struct tm curr; localtime_r(&now,&curr); // use local time (IST)
  
  log_message(LOG_DEBUG, "Checking schedule %s at %02d:%02d:%02d Local", 
              scheduleId.c_str(), curr.tm_hour, curr.tm_min, curr.tm_sec);

  unsigned long long ms = schedule["time"].as<unsigned long long>();
  time_t schedSec = (time_t)(ms/1000ULL);
  struct tm baseLocal; localtime_r(&schedSec,&baseLocal);

  const char* rpt=schedule["repeatType"] | "";
  if(!rpt[0]) return false;

  // De-dupe: use device-local marker, ignore app-provided lastRunAt
  if (schedule.containsKey("lastLocalRunAt")) {
    unsigned long long lr = schedule["lastLocalRunAt"].as<unsigned long long>();
    if (lr > 0ULL) {
      unsigned long long nowMs = (unsigned long long)now * 1000ULL;
      unsigned long long diffMs = (nowMs > lr ? nowMs - lr : lr - nowMs);
      
      // Show detailed logging for recent executions
      if (diffMs < 300000ULL) { // 5 minutes
        log_message(LOG_INFO, "Schedule %s ran %llu ms ago (threshold: 59000ms)", 
                   scheduleId.c_str(), diffMs);
      }
      
      // Prevent re-execution within the same minute
      if (diffMs < 59000ULL) {
        log_message(LOG_DEBUG, "Schedule %s skipped: ran too recently (%llu ms ago)", 
                    scheduleId.c_str(), diffMs);
        return false;
      }
    }
  }

  // Build today's target time based on repeat type
  struct tm target = curr; // start with today
  target.tm_hour = baseLocal.tm_hour;
  target.tm_min  = baseLocal.tm_min;
  target.tm_sec  = baseLocal.tm_sec;

  bool eligibleDay = false;
  if(!strcmp(rpt,"once")) {
    eligibleDay = (curr.tm_year==baseLocal.tm_year && curr.tm_mon==baseLocal.tm_mon && curr.tm_mday==baseLocal.tm_mday);
  } else if(!strcmp(rpt,"daily")) {
    eligibleDay = true;
  } else if(!strcmp(rpt,"weekly")) {
    int cd = curr.tm_wday==0?7:curr.tm_wday;
    if(schedule.containsKey("repeatDays") && schedule["repeatDays"].is<JsonArray>()) {
      for(int d: schedule["repeatDays"].as<JsonArray>()) if(d==cd) { eligibleDay=true; break; }
    } else {
      // No days specified -> treat as daily (backward compatible)
      eligibleDay = true;
    }
  } else if(!strcmp(rpt,"monthly")) {
    int dom = curr.tm_mday;
    if(schedule.containsKey("repeatDays") && schedule["repeatDays"].is<JsonArray>()) {
      for(int d: schedule["repeatDays"].as<JsonArray>()) if(d==dom) { eligibleDay=true; break; }
    } else {
      // No days specified -> treat as daily (backward compatible)
      eligibleDay = true;
    }
  }

  if (!eligibleDay) {
    log_message(LOG_DEBUG, "Schedule %s not eligible today", scheduleId.c_str());
    return false;
  }

  // Now apply grace window around today's target time
  time_t nowLocalSec = mktime(&curr);
  time_t targetSec   = mktime(&target);
  long diffSec = (long)difftime(nowLocalSec, targetSec); // positive if now >= target
  // Only fire when target time has passed but within the grace window
  if (diffSec < 0 || diffSec > (long)SCHEDULE_GRACE_WINDOW_SEC) {
    log_message(LOG_DEBUG, "Schedule %s outside window: now=%02d:%02d target=%02d:%02d diff=%lds", 
                scheduleId.c_str(), curr.tm_hour, curr.tm_min, target.tm_hour, target.tm_min, diffSec);
    return false;
  }

  log_message(LOG_INFO, "Schedule %s within window (diff=%lds)", scheduleId.c_str(), diffSec);
  return true;
}

// ---------- Schedule sync (version + cache) ----------
String buildSchedulesVersionPath() {
  if(!strlen(deviceId)) return "";
  String p="/devices/"; p+=deviceId; p+="/schedules_version.json"; return p;
}

bool fetchSchedulesVersion(long long &outVersion) {
  outVersion = -1;
  String body;
  if(!ensureCellular()) return false;
  if(!httpGetPath(buildSchedulesVersionPath(), body)) return false;
  body.trim();
  if(body=="null"||!body.length()) return true;
  // Parse 64-bit epoch millis
  const char* s = body.c_str();
  char* endp = nullptr;
  long long v = strtoll(s, &endp, 10);
  if (endp==s) return false; // parse fail
  outVersion = v;
  return true;
}

bool fetchSchedulesJson(String &json) {
  json="";
  if(!ensureCellular()) return false;
  
  String rawResponse;
  if(!httpGetPath(buildSchedulesPath(), rawResponse)) return false;
  
  // Clean the HTTP response before processing the JSON
  json = cleanHttpResponse(rawResponse);
  
  return json.length()>0 && json!="null" && json!="{}";
}

bool fsInit() {
  if(SPIFFS.begin(true)) { Serial.println("[FS] Mounted."); return true; }
  Serial.println("[FS] Mount failed.");
  return false;
}

bool loadSchedulesFromFS(String &json) {
  File f = SPIFFS.open("/schedules.json","r");
  if(!f) return false;
  json = f.readString();
  f.close();
  if (json.length() == 0) return false;
  // Validate JSON before accepting
  DynamicJsonDocument doc(16384);
  DeserializationError err = deserializeJson(doc, json.c_str(), json.length());
  if (err) {
    Serial.print("[FS] Cached schedules invalid: "); Serial.println(err.c_str());
    return false;
  }
  return true;
}

bool saveSchedulesToFS(const String &json) {
  // Atomic write via temp file + rename
  const char* tmpPath = "/schedules.json.tmp";
  const char* path    = "/schedules.json";
  File f = SPIFFS.open(tmpPath, "w");
  if(!f) return false;
  size_t n = f.print(json);
  f.flush();
  f.close();
  if (n != json.length()) {
    SPIFFS.remove(tmpPath);
    return false;
  }
  // Replace existing
  SPIFFS.remove(path);
  if (!SPIFFS.rename(tmpPath, path)) {
    // Fallback: try writing directly (last resort)
    File f2 = SPIFFS.open(path, "w");
    if (!f2) { SPIFFS.remove(tmpPath); return false; }
    size_t n2 = f2.print(json);
    f2.flush();
    f2.close();
    SPIFFS.remove(tmpPath);
    return n2 == json.length();
  }
  return true;
}

void syncSchedulesIfNeeded(bool force) {
  lastVersionPoll = millis();
  long long v;
  if(!fetchSchedulesVersion(v)) {
    if(force && localSchedulesJson.length()==0) {
      Serial.println("[SCH] No schedules available (first sync).");
    }
    return;
  }
  
  if(!force && v==currentSchedulesVersion) return;

  // Try to fetch schedules up to 3 times if JSON is invalid
  String fresh;
  bool jsonValid = false;
  int maxRetries = 3;
  
  for (int attempt = 0; attempt < maxRetries && !jsonValid; attempt++) {
    // Clear previous attempt data
    fresh = "";
    
    if (attempt > 0) {
      Serial.printf("[SCH] Retrying schedules download (attempt %d/%d)\n", attempt+1, maxRetries);
      delay(1000); // Small delay between retries
    }
    
    // Fetch the JSON
    if (!fetchSchedulesJson(fresh) || fresh.length() < 2) {
      Serial.println("[SCH] Failed to fetch schedules JSON");
      continue; // Try again
    }
    
    // First try to validate as-is
    if (validateJsonAndReport(fresh, "cloud")) {
      jsonValid = true;
      break; // Success!
    }
    
    // First level cleaning - remove interleaved messages
    Serial.println("[SCH] Initial JSON invalid, applying standard cleaning...");
    String cleaned = cleanHttpResponse(fresh);
    
    if (validateJsonAndReport(cleaned, "cleaned")) {
      fresh = cleaned;
      jsonValid = true;
      break; // Success!
    }
    
    // Second level cleaning - aggressive replacements
    Serial.println("[SCH] Standard cleaning failed, trying aggressive cleaning...");
    String aggressive = cleaned;
    
    // Replace common corruption patterns
    aggressive.replace("\r\n+HTTPREAD:", "");
    aggressive.replace("+HTTPREAD:", "");
    aggressive.replace("+HTTP", "");
    
    // Remove any control characters except CR/LF
    for (size_t i = 0; i < aggressive.length(); i++) {
      char c = aggressive[i];
      if ((c < 32 || c > 126) && c != '\r' && c != '\n') {
        aggressive[i] = ' ';
      }
    }
    
    if (validateJsonAndReport(aggressive, "aggressive")) {
      fresh = aggressive;
      jsonValid = true;
      break; // Success!
    }
    
    // Last resort - try JSON repair on the cleaned version
    Serial.println("[SCH] Aggressive cleaning failed, attempting JSON repair...");
    String repaired = repairTruncatedJSON(cleaned);
    
    if (validateJsonAndReport(repaired, "repaired")) {
      fresh = repaired;
      jsonValid = true;
      Serial.println("[SCH] Repair successful!");
      break; // Success!
    }
  }
  
  // If we still don't have valid JSON after all attempts, give up
  if (!jsonValid) {
    Serial.println("[SCH] Failed to get valid schedules JSON after multiple attempts");
    return;
  }
  
  // Success! Valid JSON is in 'fresh'
  localSchedulesJson = fresh;
  
  // Save to filesystem
  if (!saveSchedulesToFS(localSchedulesJson)) {
    Serial.println("[SCH] Failed to save schedules to FS.");
  } else {
    Serial.println("[SCH] Successfully saved schedules to filesystem");
  }
  
  // Update version
  currentSchedulesVersion = v;
  Serial.printf("[SCH] Synced schedules. version=%lld, JSON length=%d bytes\n", 
                (long long)currentSchedulesVersion, localSchedulesJson.length());
  
  // Debug: Count schedule entries
  DynamicJsonDocument countDoc(16384);
  DeserializationError countErr = deserializeJson(countDoc, localSchedulesJson);
  if (!countErr && countDoc.is<JsonObject>()) {
    int count = 0;
    for (JsonPair kv : countDoc.as<JsonObject>()) {
      count++;
      JsonObject schedule = kv.value().as<JsonObject>();
      const char* action = schedule["action"] | "(none)";
      bool isActive = schedule["isActive"] | false;
      Serial.printf("[SCH]   - Schedule #%d: action=%s, active=%s\n", 
                    count, action, isActive ? "yes" : "no");
    }
    Serial.printf("[SCH] Total of %d schedules found\n", count);
  }
}

// Helper function to validate JSON with a detailed report
bool validateJsonAndReport(const String &jsonStr, const char *source) {
  if (jsonStr.length() == 0) {
    Serial.printf("[JSON] Empty JSON string from %s\n", source);
    return false;
  }
  
  DynamicJsonDocument doc(16384);
  DeserializationError err = deserializeJson(doc, jsonStr);
  
  if (err) {
    Serial.printf("[JSON] Error parsing JSON from %s: %s\n", source, err.c_str());
    
    // Find potential corruption points
    int lastGoodJson = 0;
    int badPosition = -1;
    bool foundIssue = false;
    
    // Try to find where the parsing fails by checking progressively larger substrings
    for (size_t i = 50; i < jsonStr.length(); i += 50) {
      String partialJson = jsonStr.substring(0, i);
      DynamicJsonDocument testDoc(16384);
      DeserializationError testErr = deserializeJson(testDoc, partialJson);
      
      if (!testErr) {
        lastGoodJson = i;
      } else if (!foundIssue) {
        badPosition = i;
        foundIssue = true;
        break;
      }
    }
    
    if (foundIssue && badPosition > 0) {
      int contextStart = max(0, badPosition - 50);
      int contextEnd = min((int)jsonStr.length(), badPosition + 50);
      
      Serial.printf("[JSON] Problem area around position %d:\n", badPosition);
      Serial.println("---CONTEXT START---");
      Serial.println(jsonStr.substring(contextStart, contextEnd));
      Serial.println("---CONTEXT END---");
    }
    
    return false;
  }
  
  // Basic schema validation for schedules
  if (!doc.is<JsonObject>()) {
    Serial.printf("[JSON] %s JSON is not an object\n", source);
    return false;
  }
  
  // Count schedules
  int count = 0;
  bool hasValidSchedules = false;
  
  for (JsonPair kv : doc.as<JsonObject>()) {
    count++;
    JsonObject schedule = kv.value().as<JsonObject>();
    
    // Check for required fields
    if (schedule.containsKey("action") && 
        schedule.containsKey("time") && 
        schedule.containsKey("repeatType") && 
        schedule.containsKey("isActive")) {
      hasValidSchedules = true;
    }
  }
  
  Serial.printf("[JSON] %s JSON is valid with %d schedule entries\n", source, count);
  return true;
}

void dumpSchedules(bool pretty, size_t maxBytes) {
  Serial.println("[FS] Dump schedules.json:");
  Serial.print("[TIME] Current time: ");
  Serial.println(getCurrentTime());
  if (!SPIFFS.begin(true)) {
    Serial.println("[FS] Not mounted.");
    return;
  }
  File f = SPIFFS.open("/schedules.json","r");
  if (!f) {
    Serial.println("[FS] /schedules.json not found.");
    // Try immediate re-sync as a convenience
    Serial.println("[SCH] Attempting re-sync...");
    syncSchedulesIfNeeded(true);
    return;
  }
  size_t size = f.size();
  String data = f.readString();
  f.close();
  Serial.print("[FS] size="); Serial.println(size);
  if (!data.length()) { 
    Serial.println("[FS] Empty file."); 
    Serial.println("[SCH] Attempting re-sync...");
    syncSchedulesIfNeeded(true);
    return; 
  }

  if (pretty) {
    DynamicJsonDocument doc(16384);
    DeserializationError err = deserializeJson(doc, data);
    if (!err) {
      String out; serializeJsonPretty(doc, out);
      if (out.length() > maxBytes) {
        Serial.println("[FS] Pretty output truncated:");
        Serial.println(out.substring(0, maxBytes));
      } else {
        Serial.println(out);
      }
    } else {
      Serial.print("[FS] JSON parse error: "); Serial.println(err.c_str());
      if (data.length() > maxBytes) {
        Serial.println(data.substring(0, maxBytes));
        Serial.println("...<truncated>...");
      } else {
        Serial.println(data);
      }
    }
  } else {
    if (data.length() > maxBytes) {
      Serial.println(data.substring(0, maxBytes));
      Serial.println("...<truncated>...");
    } else {
      Serial.println(data);
    }
  }
  Serial.print("[SCH] current version="); Serial.println(currentSchedulesVersion);
}

// ---------------- AT/Serial helpers ----------------
bool readLine(String &out, uint32_t timeoutMs) {
  out = "";
  uint32_t t0 = millis();
  while (millis() - t0 < timeoutMs) {
    while (SerialAT.available()) {
      char c = (char)SerialAT.read();
      if (c == '\r') continue;
      if (c == '\n') {
        if (out.length()) return true; // got a line
        else continue; // skip leading blanks
      }
      out += c;
    }
    delay(2);
  }
  return out.length() > 0;
}

void flushInput() {
  while (SerialAT.available()) (void)SerialAT.read();
}

void sendAT(const String &cmd) {
  Serial.print(">> "); Serial.println(cmd);
  SerialAT.print(cmd); SerialAT.print("\r");
}

bool waitOK(uint32_t timeoutMs) {
  String l;
  uint32_t t0 = millis();
  while (millis() - t0 < timeoutMs) {
    if (readLine(l, 600)) {
      if (l == "OK") return true;
      if (l == "ERROR") return false;
    }
  }
  return false;
}

void passthroughAT(const String &raw) {
  flushInput();
  sendAT(raw);
  uint32_t t0 = millis();
  while (millis() - t0 < 3000) {
    String l; if (!readLine(l, 500)) continue;
    Serial.print("<< "); Serial.println(l);
    if (l == "OK" || l == "ERROR") break;
  }
}

void smsDumpAll() {
  flushInput(); sendAT("AT+CMGL=\"ALL\"");
  uint32_t t0 = millis();
  while (millis() - t0 < 8000) {
    String l; if (!readLine(l, 800)) continue;
    Serial.println(l);
    if (l == "OK" || l == "ERROR") break;
  }
}

// -------- SIMCom HTTP engine (reused from older working flow) --------
#if defined(FORCE_SIMCOM_HTTP)
bool httpInit() {
  httpBusy=true;
  flushInput(); sendAT("AT+HTTPTERM"); waitOK(600);
  flushInput(); sendAT("AT+HTTPINIT");
  bool ok=waitOK(20000);
  if(!ok) httpBusy=false;
  return ok;
}

void httpTerm() {
  flushInput(); sendAT("AT+HTTPTERM");
  waitOK(1200);
  httpBusy=false;
}

bool httpOpenUrl(const String &fullUrl) {
  flushInput(); sendAT("AT+HTTPPARA=\"URL\",\""+fullUrl+"\"");
  if(!waitOK()) return false;
  // Select SSL profile 0; configure insecure TLS via CSSLCFG authmode
  // Ensure HTTP uses PDP context 1
  flushInput(); sendAT("AT+HTTPPARA=\"CID\",1"); waitOK();
  // Follow redirects if any (safety)
  flushInput(); sendAT("AT+HTTPPARA=\"REDIR\",1"); waitOK();
  flushInput(); sendAT("AT+HTTPPARA=\"SSLCFG\",0"); waitOK();
  if(USE_INSECURE_SSL) {
    flushInput(); sendAT("AT+CSSLCFG=\"authmode\",0,0"); waitOK(1500);
  } else {
    flushInput(); sendAT("AT+CSSLCFG=\"authmode\",0,1"); waitOK(1500);
  }
  // Use READMODE=1 (explicit length reads)
  flushInput(); sendAT("AT+HTTPPARA=\"READMODE\",1"); waitOK();
  flushInput(); sendAT("AT+HTTPPARA=\"ACCEPT\",\"application/json\""); waitOK();
  // Force no compression to avoid gzip payloads
  flushInput(); sendAT("AT+HTTPPARA=\"USERDATA\",\"Accept-Encoding: identity\""); waitOK();
  return true;
}

bool httpActionGet(int &status, int &dataLen, uint32_t timeoutMs) {
  status=-1; dataLen=0;
  flushInput(); sendAT("AT+HTTPACTION=0");
  uint32_t start=millis();
  while(millis()-start<timeoutMs) {
    String l;
    if(!readLine(l,2500)) continue;
    if(l.startsWith("+HTTPACTION:")) {
      int c1=l.indexOf(','), c2=l.indexOf(',',c1+1);
      if(c1>0&&c2>c1) {
        status=l.substring(c1+1,c2).toInt();
        dataLen=l.substring(c2+1).toInt();
        return true;
      }
  } else if(l=="ERROR") return false;
  maybeScheduleTick();
  }
  return false;
}

bool httpActionPut(int &status, int &dataLen, uint32_t timeoutMs) {
  status=-1; dataLen=0;
  flushInput(); sendAT("AT+HTTPACTION=4");
  uint32_t start=millis();
  while(millis()-start<timeoutMs) {
    String l;
    if(!readLine(l,2500)) continue;
    if(l.startsWith("+HTTPACTION:")) {
      int c1=l.indexOf(','), c2=l.indexOf(',',c1+1);
      if(c1>0&&c2>c1) {
        status=l.substring(c1+1,c2).toInt();
        dataLen=l.substring(c2+1).toInt();
        return true;
      }
  } else if(l=="ERROR") return false;
  maybeScheduleTick();
  }
  return false;
}

// Load/save preferred PUT verb from EEPROM (returns 0xFF if unknown)
static uint8_t loadHttpPutVerb() {
  uint8_t v = EEPROM.read(EEPROM_ADDR_HTTP_PUT_VERB);
  if (v == 3 || v == 4) return v;
  return 0xFF;
}
static void saveHttpPutVerb(uint8_t verb) {
  if (verb == 3 || verb == 4) {
    EEPROM.write(EEPROM_ADDR_HTTP_PUT_VERB, verb);
    EEPROM.commit();
  }
}

// Sends HTTPDATA payload, then tries ACTION=4 first, fallback to 3; returns 4/3 on success else -1
static int httpPutWithFallback(const char* jsonPayload, int len) {
  // Prepare content type and payload window assumed already configured by caller
  // Send HTTPDATA=len,15000 and the payload
  flushInput(); sendAT("AT+HTTPDATA=" + String(len) + ",15000");
  bool ready=false; uint32_t start=millis();
  while(millis()-start<8000UL) {
    String l; if(!readLine(l,800)) continue;
    if(l=="DOWNLOAD"||l=="OK") { ready=true; break; }
    if(l=="ERROR") return -1;
  }
  if(!ready) return -1;
  SerialAT.write((const uint8_t*)jsonPayload, len);
  if(!waitOK(20000)) return -1;

  int status=0, dataLen=0;
  // First try ACTION=4 per older working code
  flushInput(); sendAT("AT+HTTPACTION=4");
  {
    uint32_t t0=millis();
    while(millis()-t0<60000UL) {
      String l; if(!readLine(l,2500)) continue;
      if(l.startsWith("+HTTPACTION:")) {
        int c1=l.indexOf(','), c2=l.indexOf(',',c1+1);
        if(c1>0&&c2>c1) { status=l.substring(c1+1,c2).toInt(); dataLen=l.substring(c2+1).toInt(); }
        break;
      }
      if(l=="ERROR") break;
      maybeScheduleTick();
    }
  }
  if(status==200) { saveHttpPutVerb(4); return 4; }

  // Fallback to ACTION=3 (some A7672X firmwares)
  status=0; dataLen=0;
  flushInput(); sendAT("AT+HTTPACTION=3");
  {
    uint32_t t0=millis();
    while(millis()-t0<60000UL) {
      String l; if(!readLine(l,2500)) continue;
      if(l.startsWith("+HTTPACTION:")) {
        int c1=l.indexOf(','), c2=l.indexOf(',',c1+1);
        if(c1>0&&c2>c1) { status=l.substring(c1+1,c2).toInt(); dataLen=l.substring(c2+1).toInt(); }
        break;
      }
      if(l=="ERROR") break;
      maybeScheduleTick();
    }
  }
  if(status==200) { saveHttpPutVerb(3); return 3; }
  return -1;
}

bool httpReadExplicit(int dataLen, String &out) {
  out = "";
  flushInput();
  
  // For larger payloads, try to read in smaller chunks to avoid truncation
  if (dataLen > 1024) {
    Serial.printf("[HTTP] Large read (%d bytes) - reading in chunks\n", dataLen);
    int chunkSize = 1024;
    int offset = 0;
    String fullPayload;
    
    while (offset < dataLen) {
      int currentChunk = min(chunkSize, dataLen - offset);
      String chunk;
      
      // Read this chunk
      sendAT("AT+HTTPREAD=" + String(offset) + "," + String(currentChunk));
      
      // Wait for +HTTPREAD: header
      uint32_t t0 = millis();
      bool headerFound = false;
      while (millis() - t0 < 5000UL) {
        String l; if (!readLine(l, 800)) continue;
        if (l.startsWith("+HTTPREAD:")) {
          headerFound = true;
          break;
        }
        if (l == "ERROR") return false;
  maybeScheduleTick();
      }
      
      if (!headerFound) {
        Serial.printf("[HTTP] No +HTTPREAD header for chunk %d\n", offset);
        break;
      }
      
      // Read the chunk
      String chunkData; chunkData.reserve(currentChunk + 32);
      int got = 0; uint32_t idle = millis();
      
      while (got < currentChunk && millis() - idle < 8000UL) {
        while (SerialAT.available()) {
          char c = (char)SerialAT.read();
          
          // Skip modem response markers that might be interleaved
          if (c == '+') {
            String marker;
            marker.reserve(15);
            marker += c;
            
            // Read potential marker without advancing 'got'
            for (int i = 0; i < 14 && millis() - idle < 200; i++) {
              if (SerialAT.available()) {
                char m = (char)SerialAT.read();
                marker += m;
                
                // If we see the end of a marker line, stop
                if (m == '\n') break;
              } else {
                delay(1);
              }
            }
            
            // Check if this is a modem URC message
            if (marker.indexOf("+HTTP") >= 0 || 
                marker.indexOf("+CME") >= 0 ||
                marker.indexOf("+CMS") >= 0) {
              Serial.printf("[HTTP] Skipped URC in chunk: %s\n", marker.substring(0, marker.indexOf('\r')).c_str());
              continue; // Skip this marker
            } else {
              // Not a marker, add it to the chunk
              chunkData += marker;
              got += marker.length();
            }
          } else {
            // Regular character
            chunkData += c;
            got++;
          }
          
          idle = millis();
          if (got >= currentChunk) break;
        }
        
        if (got >= currentChunk) break;
        delay(2);
  maybeScheduleTick();
      }
      
      // Consume trailing OK
      uint32_t t1 = millis();
      while (millis() - t1 < 1500UL) {
        String l; if (!readLine(l, 400)) continue;
        if (l == "OK" || l == "ERROR") break;
  maybeScheduleTick();
      }
      
      // Add this chunk to the full payload
      fullPayload += chunkData;
      offset += got;
      
      // If we got a short read, don't try to read more
      if (got < currentChunk) {
        Serial.printf("[HTTP] Short read in chunk: got %d, expected %d\n", got, currentChunk);
        break;
      }
    }
    
    out = fullPayload;
  } else {
    // Original single-chunk read for smaller payloads
    sendAT("AT+HTTPREAD=0,"+String(dataLen));
    
    // Wait for +HTTPREAD: header
    uint32_t t0 = millis();
    bool headerFound = false;
    
    while (millis() - t0 < 5000UL) {
      String l; if (!readLine(l, 800)) continue;
      if (l.startsWith("+HTTPREAD:")) {
        headerFound = true;
        break;
      }
      if (l == "ERROR") return false;
  maybeScheduleTick();
    }
    
    if (!headerFound) {
      Serial.println("[HTTP] No +HTTPREAD header received");
      return false;
    }
  
    // Read exactly dataLen bytes, but handle potential chunking or interleaved messages
    String payload; payload.reserve(dataLen + 32);
    int got = 0; uint32_t idle = millis();
    
    while (got < dataLen && millis() - idle < 15000UL) {
      while (SerialAT.available()) {
        char c = (char)SerialAT.read();
        
        // Check for potential start of a modem URC marker
        if (c == '+') {
          String peek = "+";
          bool isModemUrc = false;
          
          // Try to peek ahead to identify URC message
          for (int i = 0; i < 9 && millis() - idle < 100; i++) {
            if (SerialAT.available()) {
              char p = (char)SerialAT.read();
              peek += p;
              
              // Check for common URC patterns
              if (peek.startsWith("+HTTP") || peek.startsWith("+CME") || peek.startsWith("+CMS")) {
                isModemUrc = true;
                
                // Skip to end of this line
                bool foundNewline = false;
                while (!foundNewline && millis() - idle < 300) {
                  if (SerialAT.available()) {
                    char skip = (char)SerialAT.read();
                    if (skip == '\n') {
                      foundNewline = true;
                    }
                  }
                  delay(1);
                }
                
                Serial.printf("[HTTP] Skipped URC: %s\n", peek.substring(0, 10).c_str());
                break;
              }
            }
          }
          
          if (!isModemUrc) {
            // Not a modem URC, add the peek buffer to payload
            payload += peek;
            got += peek.length();
          }
        } else {
          // Regular character
          payload += c;
          got++;
        }
        
        idle = millis();
        if (got >= dataLen) break;
      }
      
      if (got >= dataLen) break;
      delay(2);
  maybeScheduleTick();
    }
  
    // Consume trailing OK (best-effort)
    uint32_t t1 = millis();
    while (millis() - t1 < 1500UL) {
      String l; if (!readLine(l, 400)) continue;
      if (l == "OK" || l == "ERROR") break;
  maybeScheduleTick();
    }
  
    out = payload;
  }
  
  // Always run the payload through the cleaner to ensure we catch any interleaved markers
  out = cleanHttpResponse(out);
  
  if (out.length() > 0) {
    Serial.printf("[HTTP] Read %d bytes (requested %d)\n", out.length(), dataLen);
  } else {
    Serial.println("[HTTP] Read returned empty data");
    return false;
  }
  
  return true;
}

// Read entire body reported by modem using READMODE=0
bool httpReadAll(String &out) {
  out = "";
  flushInput();
  sendAT("AT+HTTPREAD");
  
  // Expect +HTTPREAD: <len>
  int len = -1; uint32_t t0 = millis();
  while (millis() - t0 < 8000UL) {
    String l; if (!readLine(l, 800)) continue;
    if (l.startsWith("+HTTPREAD:")) {
      int c = l.indexOf(':');
      if (c >= 0) len = l.substring(c+1).toInt();
      break;
    }
    if (l == "ERROR") return false;
  maybeScheduleTick();
  }
  
  if (len < 0) {
    Serial.println("[HTTP] Failed to get content length from +HTTPREAD response");
    return false;
  }
  
  // Read body, accounting for potential interleaved modem messages
  String payload; payload.reserve(len + 32); // Extra space for possible modem messages
  int got = 0; uint32_t idle = millis();
  bool inModemResponse = false;
  String modemBuffer;
  
  while (got < len && millis() - idle < 15000UL) {
    while (SerialAT.available()) {
      char c = (char)SerialAT.read();
      
      // Check for start of potential modem message
      if (c == '+') {
        inModemResponse = true;
        modemBuffer = "+";
      } 
      // If we're collecting a potential modem message
      else if (inModemResponse) {
        modemBuffer += c;
        
        // Check if this is a known modem URC
        if (modemBuffer == "+HTTPREAD:" || modemBuffer.startsWith("+HTTPREAD:")) {
          // Skip to the end of this line
          bool foundNewline = false;
          uint32_t skipTimeout = millis() + 200;
          
          while (millis() < skipTimeout && !foundNewline) {
            if (SerialAT.available()) {
              char skip = (char)SerialAT.read();
              if (skip == '\n') {
                foundNewline = true;
              }
            }
            delay(1);
          }
          
          Serial.println("[HTTP] Skipped interleaved modem message: " + modemBuffer);
          inModemResponse = false;
          modemBuffer = "";
        } 
        // If this doesn't look like a modem message after 10 chars, treat as content
        else if (modemBuffer.length() >= 10 || c == '\n') {
          payload += modemBuffer;
          got += modemBuffer.length();
          inModemResponse = false;
          modemBuffer = "";
        }
      } 
      // Normal content
      else {
        payload += c;
        got++;
      }
      
      idle = millis();
    }
    
    if (got >= len) break;
    delay(2);
  maybeScheduleTick();
  }
  
  // Add any remaining modem buffer if we were processing one
  if (inModemResponse && modemBuffer.length() > 0) {
    payload += modemBuffer;
    got += modemBuffer.length();
  }
  
  // Consume trailing OK
  uint32_t t1 = millis();
  while (millis() - t1 < 1500UL) {
    String l; if (!readLine(l, 400)) continue;
    if (l == "OK" || l == "ERROR") break;
  maybeScheduleTick();
  }
  
  // Clean the response to remove any interleaved messages we didn't catch
  out = cleanHttpResponse(payload);
  
  // Consider success if we got any content, even if length doesn't match exactly
  bool ok = (out.length() > 0);
  
  if (out.length() != (size_t)len) {
    Serial.print("[HTTP] Body length mismatch: got="); Serial.print(out.length());
    Serial.print(" expected="); Serial.println(len);
    // Log the first 100 chars to help debugging
    Serial.print("[HTTP] Response start: ");
    Serial.println(out.substring(0, 100));
  }
  
  return ok;
  return ok;
}
#endif

String buildFullUrl(const String &path) {
  String url="https://"; url+=FIREBASE_HOST; url+=path; return url;
}

// ---------------- HTTPS (TinyGSM) ----------------
#if !defined(FORCE_SIMCOM_HTTP)
static bool httpRequest(const String &method,
                        const String &path,
                        const String &payload,
                        int &outStatus,
                        String &outBody) {
  outStatus = -1;
  outBody = "";

  if (!ensureCellular()) return false;
  // Keep this function for future use (socket path), but not used now.
  return false;

  if (!netClient.connect(FIREBASE_HOST, 443)) {
    Serial.println("[HTTP] connect failed");
    return false;
  }

  // Build request
  String req;
  req.reserve(256 + payload.length());
  req += method + " " + path + " HTTP/1.1\r\n";
  req += "Host: " FIREBASE_HOST "\r\n";
  if (method == "PUT" || method == "POST" || method == "PATCH") {
    req += "Content-Type: application/json\r\n";
    req += "Content-Length: " + String(payload.length()) + "\r\n";
  }
  req += "Connection: close\r\n\r\n";
  if (payload.length()) req += payload;

  netClient.print(req);

  // Read response
  String resp;
  uint32_t t0 = millis();
  while (millis() - t0 < 10000) {
    while (netClient.available()) {
      char c = (char)netClient.read();
      resp += c;
      t0 = millis();
    }
    if (!netClient.connected()) break;
    delay(5);
  }
  netClient.stop();

  int eol = resp.indexOf("\r\n");
  if (eol < 0) eol = resp.indexOf('\n');
  if (eol < 0) { Serial.println("[HTTP] bad status line"); return false; }
  String statusLine = resp.substring(0, eol);
  int sp1 = statusLine.indexOf(' ');
  int sp2 = statusLine.indexOf(' ', sp1 + 1);
  if (sp1 < 0 || sp2 < 0) { Serial.println("[HTTP] bad status parse"); return false; }
  outStatus = statusLine.substring(sp1 + 1, sp2).toInt();

  int hdrEnd = resp.indexOf("\r\n\r\n");
  if (hdrEnd < 0) hdrEnd = resp.indexOf("\n\n");
  if (hdrEnd >= 0) outBody = resp.substring(hdrEnd + ((resp[hdrEnd] == '\r') ? 4 : 2));
  else outBody = "";

  return outStatus >= 200 && outStatus < 300;
}
#endif

bool httpGetPath(const String &path, String &body) {
#if defined(FORCE_SIMCOM_HTTP)
  body = "";
  // Ensure we have a valid IP before any HTTP action
  if (!ensureCellular()) return false;
  if(!httpInit()) return false;
  if(!httpOpenUrl(buildFullUrl(path))) { httpTerm(); return false; }
  int status,len;
  if(!httpActionGet(status,len)) { httpTerm(); return false; }
  if(status!=200){ httpTerm(); return false; }
  if(len>0) {
    if(len<=8) delay(350); else delay(150);
    if (!httpReadExplicit(len, body)) { httpTerm(); return false; }
  }
  httpTerm();
  return true;
#else
  return false;
#endif
}

bool httpPutPath(const String &path, const String &jsonBody) {
#if defined(FORCE_SIMCOM_HTTP)
  // Ensure we have a valid IP before any HTTP action
  if (!ensureCellular()) return false;
  if(!httpInit()) return false;
  if(!httpOpenUrl(buildFullUrl(path))) { httpTerm(); return false; }
  flushInput(); sendAT("AT+HTTPPARA=\"CONTENT\",\"application/json\""); waitOK(1500);
  // If we already know the working verb, try only that; else use fallback helper
  int verb = loadHttpPutVerb();
  int used = -1;
  if (verb == 3 || verb == 4) {
    // Send payload then chosen verb
    used = httpPutWithFallback(jsonBody.c_str(), jsonBody.length());
    // httpPutWithFallback always tries 4 then 3; if EEPROM had the right one it will still succeed fast
  } else {
    used = httpPutWithFallback(jsonBody.c_str(), jsonBody.length());
  }
  if (used < 0) { httpTerm(); return false; }
  httpTerm();
  return true;
#else
  return false;
#endif
}

// ---------------- TLS config (A7672X) ----------------
void configureInsecureTLS() {
  Serial.println("[TLS] Configuring TLS settings (insecure mode)");
  
  // Not all modems support all these commands - we'll try them but continue if they fail
  
  // Try the most critical TLS commands first (these are more likely to work on most modems)
  
  // Disable server cert verification (development only!)
  flushInput(); sendAT("AT+CSSLCFG=\"authmode\",0,0"); 
  waitOK(2000);  // Just wait but don't error out if this fails

  // Try some devices use SSLOPT instead for certificate verification  
  flushInput(); sendAT("AT+SSLOPT=0,0");
  waitOK(2000);
  
  // Ignore RTC time validity in TLS - important for devices with no RTC
  flushInput(); sendAT("AT+CSSLCFG=\"ignorertctime\",0,1"); 
  waitOK(2000);
  
  // These are less critical settings - we'll try them but don't need to report errors
  
  // Force TLS1.2
  flushInput(); sendAT("AT+CSSLCFG=\"sslversion\",0,3"); 
  waitOK(2000);
  
  // Allow all cipher suites for maximum compatibility
  flushInput(); sendAT("AT+CSSLCFG=\"ciphersuite\",0,0XFFFF"); 
  waitOK(2000);
  
  // Enable SNI (Server Name Indication)
  flushInput(); sendAT("AT+CSSLCFG=\"sni\",0,1"); 
  waitOK(2000);
  
  Serial.println("[TLS] TLS configuration completed");
}

// --------------- RTDB Streaming (SSE) ----------------
#if !defined(FORCE_SIMCOM_HTTP)
static bool sseConnect(TinyGsmClientSecure &cli, const String &path) {
  if (!ensureCellular()) return false;
  if (cli.connected()) return true;
  Serial.print("[SSE] Connecting to "); Serial.print(path); Serial.println(" ...");
  if (!cli.connect(FIREBASE_HOST, 443)) {
    Serial.println("[SSE] TLS connect failed");
    return false;
  }
  String req;
  req.reserve(200);
  req += "GET " + path + " HTTP/1.1\r\n";
  req += "Host: " FIREBASE_HOST "\r\n";
  req += "Accept: text/event-stream\r\n";
  req += "Cache-Control: no-cache\r\n";
  req += "Connection: keep-alive\r\n\r\n";
  cli.print(req);

  // Read headers briefly
  uint32_t t0 = millis();
  String line;
  bool ok=false;
  while (millis()-t0 < 3000) {
    while (cli.available()) {
      char c=(char)cli.read();
      if (c=='\n') {
        if (line.startsWith("HTTP/1.1 200")) ok=true;
        if (line.length()==0) { // end headers
    if (ok) Serial.println("[SSE] Connected");
    else Serial.println("[SSE] Bad HTTP status for SSE");
    return ok;
        }
        line="";
      } else if (c!='\r') line+=c;
    }
  // Keep schedule checks responsive while waiting
  maybeScheduleTick();
    delay(2);
  }
  Serial.println("[SSE] Header read timeout");
  return ok;
}

bool sseReadFrame(TinyGsmClientSecure &cli, String &eventType, String &dataJson) {
  eventType = ""; dataJson = "";
  if (!cli.connected()) return false;
  // Read lines until a blank line (one event)
  String line;
  uint32_t idle=millis();
  while (millis()-idle < 300) { // allow more time to assemble a frame
    while (cli.available()) {
      char c=(char)cli.read();
      if (c=='\n') {
        // process complete line
        if (line.startsWith("event:")) {
          eventType = line.substring(6); eventType.trim();
        } else if (line.startsWith("data:")) {
          dataJson += line.substring(5); dataJson += '\n';
        } else if (line.length()==0) {
          dataJson.trim();
          return eventType.length()>0 || dataJson.length()>0;
        }
        line="";
      } else if (c!='\r') {
        line+=c;
      }
      idle=millis();
    }
  maybeScheduleTick();
    delay(2);
  }
  return false;
}

void maintainRelayStream() {
  if (!strlen(deviceId)) return;
  String path = String("/devices/") + deviceId + "/relay.json";
  if (!netRelay.connected() && !sseConnect(netRelay, path)) {
    // Fallback poll if SSE not connected
    unsigned long now = millis();
    if (now - lastRelayFallbackPoll >= RELAY_FALLBACK_POLL_MS) {
      lastRelayFallbackPoll = now;
      String val;
      if (fetchRemote(val)) {
        if (val != lastKnownState) {
          lastKnownState = val;
          driveRelay(lastKnownState);
          lastManualChangeMs = millis();
          Serial.println("[POLL-FB] Relay updated -> " + lastKnownState);
        }
      }
    }
    return;
  }

  String ev, data;
  if (!sseReadFrame(netRelay, ev, data)) return;
  if (data.length()==0) return;

  // Data is a JSON object for put events: {"path":"/", "data":"ON"}
  DynamicJsonDocument doc(512);
  if (deserializeJson(doc, data)) return;
  // Accept string ("ON"/"OFF"), boolean, or numeric (1/0)
  String s;
  if (doc["data"].is<const char*>()) {
    s = doc["data"].as<const char*>();
  } else if (doc["data"].is<bool>()) {
    s = doc["data"].as<bool>() ? "ON" : "OFF";
  } else if (doc["data"].is<long>() || doc["data"].is<int>() || doc["data"].is<double>()) {
    long n = doc["data"].as<long>();
    s = (n != 0) ? "ON" : "OFF";
  } else {
    return; // unsupported type
  }
  s.toUpperCase();
  if (s!="ON" && s!="OFF") return;
  if (s!=lastKnownState) {
    lastKnownState=s;
    driveRelay(lastKnownState);
  lastManualChangeMs = millis();
    Serial.println("[SSE] Relay updated -> "+lastKnownState);
  }
}

void maintainVersionStream() {
  if (!strlen(deviceId)) return;
  String path = String("/devices/") + deviceId + "/schedules_version.json";
  if (!netVers.connected() && !sseConnect(netVers, path)) {
    // Fallback: poll schedules_version periodically
    unsigned long now = millis();
    if (now - lastVersionPoll >= VERSION_FALLBACK_POLL_MS) {
      lastVersionPoll = now;
      long long v;
      if (fetchSchedulesVersion(v)) {
        if (v != currentSchedulesVersion) {
          String fresh;
          if (fetchSchedulesJson(fresh)) {
            // Validate before accepting/saving
            DynamicJsonDocument doc(16384);
            DeserializationError err = deserializeJson(doc, fresh.c_str(), fresh.length());
            if (err) {
              // One-shot retry after a short delay
              delay(800);
              String retryFresh;
              if (fetchSchedulesJson(retryFresh)) {
                DynamicJsonDocument doc2(16384);
                DeserializationError err2 = deserializeJson(doc2, retryFresh.c_str(), retryFresh.length());
                if (!err2) { fresh = retryFresh; err = DeserializationError::Ok; }
              }
            }
            if (!err) {
              localSchedulesJson = fresh;
              if (!saveSchedulesToFS(localSchedulesJson)) {
                Serial.println("[SCH] Failed to save schedules to FS (FB).");
              }
              currentSchedulesVersion = v;
              Serial.printf("[SCH] Synced schedules (FB). version=%lld\n", (long long)currentSchedulesVersion);
            } else {
              Serial.print("[SCH] Ignoring invalid schedules JSON (FB): "); Serial.println(err.c_str());
              // Debug hex dump
              auto printHex = [](const String &s){
                int n = s.length(); int head = min(n, 32); int tail = min(n, 32);
                Serial.print("[SCH] head("); Serial.print(head); Serial.println("):");
                for(int i=0;i<head;i++){ char c=s[i]; Serial.printf("%02X ", (uint8_t)c); }
                Serial.println();
                if(n>64){ Serial.print("[SCH] tail("); Serial.print(tail); Serial.println("):");
                  for(int i=n-tail;i<n;i++){ char c=s[i]; Serial.printf("%02X ", (uint8_t)c); }
                  Serial.println();
                }
              };
              printHex(fresh);
            }
          }
        }
      }
    }
    return;
  }
  String ev, data;
  if (!sseReadFrame(netVers, ev, data)) return;
  if (data.length()==0) return;
  // {"path":"/","data":1755975735000}
  DynamicJsonDocument doc(256);
  if (deserializeJson(doc, data)) return;
  // Accept integer or string for version, parse to 64-bit
  long long v = -1;
  if (doc["data"].is<long long>()) {
    v = doc["data"].as<long long>();
  } else if (doc["data"].is<long>()) {
    v = (long long)doc["data"].as<long>();
  } else if (doc["data"].is<const char*>()) {
    const char* s = doc["data"].as<const char*>();
    char* endp=nullptr; v = strtoll(s,&endp,10);
  } else {
    return;
  }
  // When version changes, pull fresh schedules once.
  syncSchedulesIfNeeded(true);
}
#endif
