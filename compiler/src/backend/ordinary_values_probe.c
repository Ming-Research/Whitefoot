/* Executable evidence for the ordinary linked library. The probe constructs
 * launcher values as a native caller would, then exercises ownership transfer,
 * refusal, ranges and explicit close. View operations enter their private
 * pointer-parameter C bodies; separate WF executions check the LLVM ABI. */
#if defined(__APPLE__)
#ifndef _DARWIN_C_SOURCE
#define _DARWIN_C_SOURCE 1
#endif
#elif !defined(_WIN32)
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#endif
/* The invocation factory's budget is the process cell its third word names. */
#define WF_PROBE_INPUT_BUDGET (*(uint64_t *)(uintptr_t)inputs->handles.words[2])

#include "ordinary_values.h"
#ifdef NDEBUG
#undef NDEBUG
#endif
#include <assert.h>
#include <errno.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#if defined(_WIN32)
#include <winsock2.h>
#include <ws2tcpip.h>
#include <direct.h>
#include "windows_runtime.h"
#define wf_chdir _chdir
#define wf_getcwd _getcwd
#define wf_mkdir(path) _mkdir(path)
#define wf_rmdir _rmdir
#define wf_unlink _unlink
#define wf_pid() GetCurrentProcessId()
#else
#include <arpa/inet.h>
#include <fcntl.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <locale.h>
#include <unistd.h>
#if defined(__APPLE__)
#include <xlocale.h>
#endif
#define wf_chdir chdir
#define wf_getcwd getcwd
#define wf_mkdir(path) mkdir(path, 0700)
#define wf_rmdir rmdir
#define wf_unlink unlink
#define wf_pid() getpid()
#endif
#include "sched/prim.h"
#include "runtime_test_guard.h"
#include "completion/socket_test.h"
#include "completion/bridge.h"
#include "completion/contract.h"

#ifndef WF_COMPLETION_SHUTDOWN
#error "The ordinary-values probe requires its deterministic shutdown observer"
#endif

#if defined(_WIN32)
typedef SOCKET wf_probe_socket;
#define WF_PROBE_SEND SD_SEND
#define WF_PROBE_RECEIVE SD_RECEIVE
#else
typedef int wf_probe_socket;
#define WF_PROBE_SEND SHUT_WR
#define WF_PROBE_RECEIVE SHUT_RD
#endif

static struct {
    wf_prim_wait wait;
    wf_probe_socket socket;
    int direction;
    int armed;
    int paused;
    int resume;
    int finished;
} half_close;
static _Atomic int half_close_initialized;

/* Pause immediately before one real host shutdown. The other direction then
 * completes on a different caller: it must neither close the descriptor nor
 * return its credit while this host operation is still outstanding. */
int wf_ordinary_test_shutdown(wf_probe_socket socket, int direction) {
    if (!atomic_load(&half_close_initialized)) return shutdown(socket, direction);
    wf_prim_wait_lock(&half_close.wait);
    if (half_close.armed && half_close.socket == socket
        && half_close.direction == direction) {
        half_close.armed = 0;
        half_close.paused = 1;
        wf_prim_wait_signal(&half_close.wait);
        while (!half_close.resume) wf_prim_wait_sleep(&half_close.wait);
    }
    wf_prim_wait_unlock(&half_close.wait);
    return shutdown(socket, direction);
}

static wf_probe_socket native_socket(const wf_value *value) {
#if defined(_WIN32)
    return (SOCKET)wf__windows_socket_handle((int)value->words[0]);
#else
    return (int)value->words[0];
#endif
}

typedef struct {
    wf_value owner;
    wf_value factory;
    wf_close_result result;
    int send;
} half_close_call;

static void paused_half_close(void *argument) {
    half_close_call *call = argument;
    if (call->send) wf__body_close_send(&call->result, &call->factory, &call->owner);
    else wf__body_close_receive(&call->result, &call->factory, &call->owner);
    wf_prim_wait_lock(&half_close.wait);
    half_close.finished = 1;
    wf_prim_wait_signal(&half_close.wait);
    wf_prim_wait_unlock(&half_close.wait);
}

static void check_close(wf_close_result *result) { assert(result->tag == 0); }

static void text_probe(void) {
#if defined(_WIN32)
    static const uint16_t one[] = { 'a', 'b', 'c', 0 };
    static const uint16_t good[] = { 0xd83d, 0xde00, 0 };
    static const uint16_t bad[] = { 0xd800, 0 };
    static const uint16_t empty[] = { 0 };
    const void *words[] = { one, good, bad, empty };
#else
    const void *words[] = { "abc", "\xf0\x9f\x98\x80", "\xed\xa0\x80", "" };
#endif
    wf_value args = {{(uint64_t)(uintptr_t)words, 4, 0, 0}};
    wf_value_result value;
    wf_copy_result copied;
    wf_utf8_result measured;
    unsigned char bytes[16], expected[16];
    wf_view view = {bytes, sizeof(bytes)};
    assert(wf__body_args_count(&args) == 4);
    wf__body_arg_get(&value, &args, 0);
    assert(value.tag == 0);
    memset(bytes, 7, sizeof(bytes));
    wf__body_host_copy_utf8(&copied, &value.ok.value, &view, 2, 3);
    memset(expected, 7, sizeof(expected));
    assert(copied.tag == 1 && copied.err.error.tag == 0 && copied.err.error.required == 3);
    assert(memcmp(bytes, expected, sizeof(bytes)) == 0);
    wf__body_host_copy_utf8(&copied, &value.ok.value, &view, 2, 5);
    memcpy(expected + 2, "abc", 3);
    assert(copied.tag == 0 && copied.ok.value == 5);
    assert(memcmp(bytes, expected, sizeof(bytes)) == 0);
    wf__body_arg_get(&value, &args, 1);
    wf__body_host_utf8_len(&measured, &value.ok.value);
    assert(measured.tag == 0 && measured.value == 4);
    wf__body_host_copy_utf8(&copied, &value.ok.value, &view, 5, 9);
    memcpy(expected + 5, "\xf0\x9f\x98\x80", 4);
    assert(copied.tag == 0 && copied.ok.value == 9);
    assert(memcmp(bytes, expected, sizeof(bytes)) == 0);
    wf__body_arg_get(&value, &args, 2);
    wf__body_host_copy_utf8(&copied, &value.ok.value, &view, 0, 16);
    assert(copied.tag == 1 && copied.err.error.tag == 1);
    assert(memcmp(bytes, expected, sizeof(bytes)) == 0);
    wf__body_arg_get(&value, &args, 3);
    wf__body_relative_path(&value, &value.ok.value);
    assert(value.tag == 0 && value.ok.value.words[1] == 0);
    wf__body_arg_get(&value, &args, 4);
    assert(value.tag == 1 && value.err.error == 0);
}

typedef void (*wf_probe_description)(wf_copy_result *, const wf_io_error *, wf_view *, uint64_t, uint64_t);
extern void wf_test_public_error_copy_description(wf_copy_result *, const wf_io_error *, wf_view *, uint64_t, uint64_t);

/* The independent host oracle supplies bytes, never runtime-generated text.
 * Exact, short and empty windows distinguish whole-copy behavior from a
 * truncating formatter; the whole destination also observes a stray NUL.
 * Before this addition both entry points are absent, so this probe cannot
 * link; a stub or tag-only description fails the byte comparison. */
static void description_window_probe(wf_probe_description copy,
                                     const wf_io_error *error, const char *text) {
    size_t length = strlen(text);
    assert(length > 0);
    unsigned char *bytes = malloc(length + 8);
    unsigned char *expected = malloc(length + 8);
    assert(bytes != NULL && expected != NULL);
    wf_view view = {bytes, length + 8};
    wf_copy_result copied;
    memset(bytes, 90, length + 8);
    memset(expected, 90, length + 8);
    copy(&copied, error, &view, 3, 3 + length - 1);
    assert(copied.tag == 1 && copied.err.error.tag == 0);
    assert(copied.err.error.required == length);
    assert(memcmp(bytes, expected, length + 8) == 0);
    copy(&copied, error, &view, 3, 3);
    assert(copied.tag == 1 && copied.err.error.tag == 0);
    assert(copied.err.error.required == length);
    assert(memcmp(bytes, expected, length + 8) == 0);
    copy(&copied, error, &view, 3, 3 + length);
    assert(copied.tag == 0 && copied.ok.value == 3 + length);
    memcpy(expected + 3, text, length);
    assert(memcmp(bytes, expected, length + 8) == 0);
    free(expected);
    free(bytes);
}

/* The host's own text for a nonzero code, produced independently of the
 * runtime's lookup: FormatMessageW in US English on Windows, and strerror
 * under a private C locale on POSIX. The caller frees the copy. */
static char *host_description_oracle(uint32_t code) {
#if defined(_WIN32)
    WCHAR *wide = NULL;
    DWORD length = FormatMessageW(FORMAT_MESSAGE_ALLOCATE_BUFFER
                                 | FORMAT_MESSAGE_FROM_SYSTEM
                                 | FORMAT_MESSAGE_IGNORE_INSERTS,
                                 NULL, (DWORD)code, 0x0409,
                                 (LPWSTR)&wide, 0, NULL);
    assert(length > 0 && wide != NULL);
    while (length > 0 && (wide[length - 1] == L'\r' || wide[length - 1] == L'\n')) --length;
    int count = WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, wide,
                                   (int)length, NULL, 0, NULL, NULL);
    assert(count > 0);
    char *text = malloc((size_t)count + 1);
    assert(text != NULL);
    assert(WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, wide,
                              (int)length, text, count, NULL, NULL) == count);
    text[count] = 0;
    LocalFree(wide);
    return text;
#else
    locale_t locale = newlocale(LC_ALL_MASK, "C", (locale_t)0);
    assert(locale != (locale_t)0);
#if defined(__APPLE__)
    /* Darwin has no strerror_l symbol. Snapshot its ordinary strerror
     * text under the private C locale, independently of the runtime's
     * grow-and-retry strerror_r implementation. */
    locale_t previous = uselocale(locale);
    assert(previous != (locale_t)0);
    const char *oracle = strerror((int)code);
#else
    const char *oracle = strerror_l((int)code, locale);
#endif
    assert(oracle != NULL);
    size_t length = strlen(oracle);
    char *text = malloc(length + 1);
    assert(text != NULL);
    memcpy(text, oracle, length + 1);
#if defined(__APPLE__)
    assert(uselocale(previous) != (locale_t)0);
#endif
    freelocale(locale);
    return text;
#endif
}

/* Both a too-small and an empty window, and an ample one, leave every byte
 * unchanged for a description that is unavailable. */
static void description_unavailable_probe(wf_probe_description copy,
                                          const wf_io_error *error) {
    unsigned char bytes[64], expected[64];
    wf_view view = {bytes, sizeof(bytes)};
    wf_copy_result copied;
    memset(bytes, 90, sizeof(bytes));
    memset(expected, 90, sizeof(expected));
    copy(&copied, error, &view, 3, sizeof(bytes));
    assert(copied.tag == 1 && copied.err.error.tag == 1);
    assert(memcmp(bytes, expected, sizeof(bytes)) == 0);
    copy(&copied, error, &view, 3, 3);
    assert(copied.tag == 1 && copied.err.error.tag == 1);
    assert(memcmp(bytes, expected, sizeof(bytes)) == 0);
}

static void description_probe(wf_probe_description copy) {
    static const struct { uint32_t tag; const char *text; } fixed[] = {
        {WF_IO_NOT_FOUND, "Not found"},
        {WF_IO_PERMISSION_DENIED, "Permission denied"},
        {WF_IO_ALREADY_EXISTS, "Already exists"},
        {WF_IO_NOT_DIRECTORY, "Not a directory"},
        {WF_IO_IS_DIRECTORY, "Is a directory"},
        {WF_IO_DIRECTORY_NOT_EMPTY, "Directory not empty"},
        {WF_IO_READ_ONLY, "Read-only resource"},
        {WF_IO_RESOURCE_BUSY, "Resource busy"},
        {WF_IO_INVALID_INPUT, "Invalid input"},
        {WF_IO_INVALID_PATH, "Invalid path"},
        {WF_IO_UNSUPPORTED, "Unsupported operation"},
        {WF_IO_TIMED_OUT, "Timed out"},
        {WF_IO_DEADLINE_PASSED, "Deadline passed"},
        {WF_IO_CANCELLED, "Cancelled"},
        {WF_IO_BROKEN_PIPE, "Broken pipe"},
        {WF_IO_WRITE_ZERO, "Write returned zero bytes"},
        {WF_IO_UNEXPECTED_END, "Unexpected end of input"},
        {WF_IO_CONNECTION_REFUSED, "Connection refused"},
        {WF_IO_CONNECTION_RESET, "Connection reset"},
        {WF_IO_CONNECTION_ABORTED, "Connection aborted"},
        {WF_IO_NOT_CONNECTED, "Not connected"},
        {WF_IO_ADDRESS_IN_USE, "Address in use"},
        {WF_IO_ADDRESS_UNAVAILABLE, "Address unavailable"},
        {WF_IO_RESOURCE_EXHAUSTED, "Resource exhausted"},
        {WF_IO_FILE_TOO_LARGE, "File too large"},
        {WF_IO_NO_SPACE, "No space left"},
        {WF_IO_QUOTA_EXCEEDED, "Quota exceeded"},
        {WF_IO_CROSS_DEVICE, "Cross-device operation"},
        {WF_IO_DEVICE_FAILURE, "Device failure"},
        {WF_IO_OTHER, "Other I/O error"}
    };
    for (size_t index = 0; index < sizeof(fixed) / sizeof(fixed[0]); ++index) {
        wf_io_error error = {fixed[index].tag, 0, 0};
        description_window_probe(copy, &error, fixed[index].text);
        if (error.tag == WF_IO_DEADLINE_PASSED || error.tag == WF_IO_CANCELLED) {
            /* These variants own no payload. Poison spare representation
             * bytes so a mistaken code/origin read cannot pass as code zero. */
            error.code = UINT32_MAX;
            error.origin = 255;
            description_window_probe(copy, &error, fixed[index].text);
        }
    }
#if defined(_WIN32)
    static const struct { uint32_t tag; DWORD code; } host[] = {
        {WF_IO_NO_SPACE, ERROR_DISK_FULL},
        {WF_IO_DEVICE_FAILURE, ERROR_IO_DEVICE},
        {WF_IO_PERMISSION_DENIED, ERROR_ACCESS_DENIED},
        {WF_IO_READ_ONLY, ERROR_WRITE_PROTECT},
        {WF_IO_FILE_TOO_LARGE, ERROR_FILE_TOO_LARGE}
    };
#else
    static const struct { uint32_t tag; int code; } host[] = {
        {WF_IO_NO_SPACE, ENOSPC},
        {WF_IO_DEVICE_FAILURE, EIO},
        {WF_IO_QUOTA_EXCEEDED, EDQUOT},
        {WF_IO_READ_ONLY, EROFS},
        {WF_IO_FILE_TOO_LARGE, EFBIG}
    };
#endif
    for (size_t index = 0; index < sizeof(host) / sizeof(host[0]); ++index) {
        char *text = host_description_oracle((uint32_t)host[index].code);
        wf_io_error error = {host[index].tag, (uint32_t)host[index].code, 3};
        description_window_probe(copy, &error, text);
        error.origin = 9;
        description_window_probe(copy, &error, text);
        free(text);
    }
    /* A host's unknown-code prose is not a successful description. Both an
     * ample and empty window must refuse it without touching any sentinel. */
    static const uint32_t unknown_codes[] = {INT32_MAX, UINT32_MAX};
    for (size_t index = 0; index < sizeof(unknown_codes) / sizeof(unknown_codes[0]); ++index) {
        wf_io_error unknown = {WF_IO_OTHER, unknown_codes[index], 3};
        description_unavailable_probe(copy, &unknown);
    }
}

extern void wf_test_public_error_copy_class_description(wf_copy_result *, const wf_io_error *, wf_view *, uint64_t, uint64_t);

/* [PRE-2] the class-to-code table, restated from the specification apart
 * from the runtime's own table: every class in tag order with its code on
 * this host, zero for a class whose entry is None or whose constant the host
 * C library does not define. Windows codes are the specification's numbers
 * rather than the SDK's names, so a wrong name in the runtime fails too. */
static const struct { uint32_t tag; uint32_t code; } wf_probe_class_codes[] = {
#if defined(_WIN32)
    {WF_IO_NOT_FOUND, 2},
    {WF_IO_PERMISSION_DENIED, 5},
    {WF_IO_ALREADY_EXISTS, 183},
    {WF_IO_NOT_DIRECTORY, 267},
    {WF_IO_IS_DIRECTORY, 0},
    {WF_IO_DIRECTORY_NOT_EMPTY, 145},
    {WF_IO_READ_ONLY, 19},
    {WF_IO_RESOURCE_BUSY, 170},
    {WF_IO_INVALID_INPUT, 87},
    {WF_IO_INVALID_PATH, 123},
    {WF_IO_UNSUPPORTED, 50},
    {WF_IO_TIMED_OUT, 121},
    {WF_IO_DEADLINE_PASSED, 0},
    {WF_IO_CANCELLED, 0},
    {WF_IO_BROKEN_PIPE, 109},
    {WF_IO_WRITE_ZERO, 0},
    {WF_IO_UNEXPECTED_END, 0},
    {WF_IO_CONNECTION_REFUSED, 1225},
    {WF_IO_CONNECTION_RESET, 64},
    {WF_IO_CONNECTION_ABORTED, 1235},
    {WF_IO_NOT_CONNECTED, 2250},
    {WF_IO_ADDRESS_IN_USE, 10048},
    {WF_IO_ADDRESS_UNAVAILABLE, 10049},
    {WF_IO_RESOURCE_EXHAUSTED, 4},
    {WF_IO_FILE_TOO_LARGE, 223},
    {WF_IO_NO_SPACE, 112},
    {WF_IO_QUOTA_EXCEEDED, 1816},
    {WF_IO_CROSS_DEVICE, 17},
    {WF_IO_DEVICE_FAILURE, 1117},
    {WF_IO_OTHER, 0},
#else
    {WF_IO_NOT_FOUND, ENOENT},
    {WF_IO_PERMISSION_DENIED, EACCES},
    {WF_IO_ALREADY_EXISTS, EEXIST},
    {WF_IO_NOT_DIRECTORY, ENOTDIR},
    {WF_IO_IS_DIRECTORY, EISDIR},
    {WF_IO_DIRECTORY_NOT_EMPTY, ENOTEMPTY},
    {WF_IO_READ_ONLY, EROFS},
    {WF_IO_RESOURCE_BUSY, EBUSY},
    {WF_IO_INVALID_INPUT, EINVAL},
    {WF_IO_INVALID_PATH, ENAMETOOLONG},
    {WF_IO_UNSUPPORTED, ENOTSUP},
    {WF_IO_TIMED_OUT, ETIMEDOUT},
    {WF_IO_DEADLINE_PASSED, 0},
    {WF_IO_CANCELLED, 0},
    {WF_IO_BROKEN_PIPE, EPIPE},
    {WF_IO_WRITE_ZERO, 0},
    {WF_IO_UNEXPECTED_END, 0},
    {WF_IO_CONNECTION_REFUSED, ECONNREFUSED},
    {WF_IO_CONNECTION_RESET, ECONNRESET},
    {WF_IO_CONNECTION_ABORTED, ECONNABORTED},
    {WF_IO_NOT_CONNECTED, ENOTCONN},
    {WF_IO_ADDRESS_IN_USE, EADDRINUSE},
    {WF_IO_ADDRESS_UNAVAILABLE, EADDRNOTAVAIL},
    {WF_IO_RESOURCE_EXHAUSTED, EMFILE},
    {WF_IO_FILE_TOO_LARGE, EFBIG},
    {WF_IO_NO_SPACE, ENOSPC},
#ifdef EDQUOT
    {WF_IO_QUOTA_EXCEEDED, EDQUOT},
#else
    {WF_IO_QUOTA_EXCEEDED, 0},
#endif
    {WF_IO_CROSS_DEVICE, EXDEV},
    {WF_IO_DEVICE_FAILURE, EIO},
    {WF_IO_OTHER, 0},
#endif
};

/* [PRE-2] a class's description is its host code's text whatever code and
 * origin the error carries, for every row of the class table. On Linux the
 * text for NoSpace is also glibc's exact "No space left on device". Each coded
 * class is compared with the host's own strerror or FormatMessageW text for
 * the code the table names, so a runtime table entry naming another code, a
 * body that returned the fixed table text or read the error's code fails the
 * byte comparison; a codeless class must stay unavailable even when its
 * error carries a describable code. */
static void class_description_probe(wf_probe_description copy) {
#if defined(__linux__)
    {
        wf_io_error error = {WF_IO_NO_SPACE, 0, 0};
        description_window_probe(copy, &error, "No space left on device");
    }
#endif
    _Static_assert(sizeof(wf_probe_class_codes) / sizeof(wf_probe_class_codes[0])
                   == WF_IO_OTHER + 1, "one row for every IoError class");
    const size_t rows = sizeof(wf_probe_class_codes) / sizeof(wf_probe_class_codes[0]);
    for (size_t index = 0; index < rows; ++index) {
        assert(wf_probe_class_codes[index].tag == index);
        const uint32_t code = wf_probe_class_codes[index].code;
        wf_io_error error = {wf_probe_class_codes[index].tag, 0, 0};
        if (code == 0) {
            description_unavailable_probe(copy, &error);
            error.code = wf_probe_class_codes[0].code;
            error.origin = 3;
            description_unavailable_probe(copy, &error);
            continue;
        }
        char *text = host_description_oracle(code);
        description_window_probe(copy, &error, text);
        error.code = 12345;
        error.origin = 9;
        description_window_probe(copy, &error, text);
        error.code = UINT32_MAX;
        description_window_probe(copy, &error, text);
        free(text);
    }
}

typedef void (*wf_probe_open)(wf_open_result *, wf_value *, const wf_value *, const wf_view *, uint64_t, uint64_t);
static wf_cancel_handle wf_probe_never;

typedef void (*wf_probe_read)(wf_read_result *, wf_value *, wf_value *, wf_view *, uint64_t, uint64_t, uint64_t);
extern void wf_test_public_open(wf_open_result *, wf_value *, const wf_value *, const wf_view *, uint64_t, uint64_t);
typedef void (*wf_probe_open_directory_write)(wf_open_result *, wf_value *, const wf_value *, const wf_view *, uint64_t, uint64_t);
extern void wf_test_public_open_directory_write(wf_open_result *, wf_value *, const wf_value *, const wf_view *, uint64_t, uint64_t);
extern void wf_test_public_read(wf_read_result *, wf_value *, wf_value *, wf_view *, uint64_t, uint64_t, uint64_t);
typedef void (*wf_probe_create_new_file)(wf_open_result *, wf_value *, wf_value *, const wf_view *, uint64_t, uint64_t);
extern void wf_test_public_create_new_file(wf_open_result *, wf_value *, wf_value *, const wf_view *, uint64_t, uint64_t);

static void file_probe(wf_inputs *inputs, wf_probe_open open_file, wf_probe_read read_at) {
    static const char filename[] = "ordinary-values.data";
    /* A name is name bytes on every host, so the ASCII name is shared. */
    wf_view name = {(void *)filename, sizeof(filename) - 1};
    unsigned char bytes[4096];
    unsigned char unchanged[sizeof(bytes)];
    wf_view window = {bytes, sizeof(bytes)};
    wf_open_result opened, listing;
    wf_read_result read;
    wf_close_result closed;
    wf_value receiving_factory = {{0, 0, 0, 0}};
    wf_value limited_factory = {{1, 0, 0, 0}};
    uint64_t saved = WF_PROBE_INPUT_BUDGET;
    FILE *fixture = NULL;
#if defined(_WIN32)
    assert(fopen_s(&fixture, filename, "wb") == 0);
#else
    fixture = fopen(filename, "wb");
#endif
    assert(fixture != NULL);
    assert(fwrite("hello", 1, 5, fixture) == 5);
    assert(fclose(fixture) == 0);
    /* This valid component names a regular file, so opening it as a directory
     * fails after taking the sole credit, not at the quota refusal above the
     * host call. The next successful open must consume that same credit. */
    wf__body_open_directory(&listing, &limited_factory, &inputs->cwd_read, &name, 0, name.length);
#if defined(_WIN32)
    /* NtCreateFile opens without FILE_DIRECTORY_FILE; the production kind
     * check then refuses this regular object as Unsupported, with no host
     * error code. POSIX O_DIRECTORY instead fails in the host call below. */
    if (listing.tag != 1 || listing.err.error.tag != 10)
        fprintf(stderr, "directory kind refusal: result=%u error=%u\n",
                (unsigned)listing.tag, (unsigned)listing.err.error.tag);
    assert(listing.tag == 1 && listing.err.error.tag == 10);
    assert(listing.err.error.code == 0 && listing.err.error.origin == 0);
#else
    assert(listing.tag == 1 && listing.err.error.tag == 3);
    assert(listing.err.error.code == ENOTDIR && listing.err.error.origin == 1);
#endif
    assert(limited_factory.words[0] == 1);
    open_file(&opened, &limited_factory, &inputs->cwd_read, &name, 0, name.length);
    assert(opened.tag == 0 && limited_factory.words[0] == 0);
    wf__body_close_read(&closed, &limited_factory, &opened.ok.value);
    check_close(&closed);
    assert(limited_factory.words[0] == 1);
    WF_PROBE_INPUT_BUDGET = 0;
    open_file(&opened, &inputs->handles, &inputs->cwd_read, &name, 0, name.length);
    assert(opened.tag == 1 && opened.err.error.tag == WF_IO_RESOURCE_EXHAUSTED && WF_PROBE_INPUT_BUDGET == 0);
    assert(opened.err.error.code == 0 && opened.err.error.origin == 0);
    WF_PROBE_INPUT_BUDGET = saved;
    open_file(&opened, &inputs->handles, &inputs->cwd_read, &name, 0, name.length);
    assert(opened.tag == 0 && WF_PROBE_INPUT_BUDGET == saved - 1);
    memset(bytes, 7, sizeof(bytes));
    read_at(&read, &inputs->handles, &opened.ok.value, &window, 0, 2, 9);
    memset(unchanged, 7, sizeof(unchanged));
    memcpy(unchanged + 2, "hello", 5);
    assert(read.tag == 0 && read.ok.value == 7);
    assert(memcmp(bytes, unchanged, sizeof(bytes)) == 0);
    memcpy(unchanged, bytes, sizeof(bytes));
    read_at(&read, &inputs->handles, &opened.ok.value, &window, 5, 2, 9);
    assert(read.tag == 1 && read.err.error.tag == 0);
    assert(memcmp(bytes, unchanged, sizeof(bytes)) == 0);
    read_at(&read, &inputs->handles, &opened.ok.value, &window, 0, 9, 9);
    assert(read.tag == 0 && read.ok.value == 9);
    assert(memcmp(bytes, unchanged, sizeof(bytes)) == 0);
    wf__body_close_read(&closed, &receiving_factory, &opened.ok.value);
    check_close(&closed);
    assert(WF_PROBE_INPUT_BUDGET == saved - 1 && receiving_factory.words[0] == 1);
    assert(remove(filename) == 0);
    open_file(&opened, &inputs->handles, &inputs->cwd_read, &name, 0, name.length);
    assert(opened.tag == 1 && opened.err.error.tag == 0);
    assert(WF_PROBE_INPUT_BUDGET == saved - 1);
    static const unsigned char invalid[] = { 'b','a','d','/','n','a','m','e' };
    wf_view invalid_name = {(void *)invalid, sizeof(invalid)};
    open_file(&opened, &inputs->handles, &inputs->cwd_read, &invalid_name, 0, invalid_name.length);
    assert(opened.tag == 1 && opened.err.error.tag == 9);
    assert(WF_PROBE_INPUT_BUDGET == saved - 1);
    /* Transfer the received credit back by actually opening and closing an
     * owner, without comparing the close's factory to its creator. */
    wf__body_open_directory_source(&listing, &receiving_factory, &inputs->cwd_read);
    assert(listing.tag == 0 && receiving_factory.words[0] == 0);
    wf__body_close_directory_source(&closed, &inputs->handles, &listing.ok.value);
    check_close(&closed);
    assert(WF_PROBE_INPUT_BUDGET == saved);
}

/* A listing reports each fixture entry once, as name bytes on every host,
 * and never `.` or `..`. Every successful batch consumes at least one new
 * expected entry, so at most `count` successful batches can precede EOF;
 * there is no open-ended iteration. */
struct expected_entry { const void *name; size_t bytes; unsigned kind; };
#define WF_ENTRY(name, kind) { name, sizeof(name) - 1, kind }
static const struct expected_entry ordinary_entries[] = {
    WF_ENTRY("ordinary-directory.data", 1)
};
static unsigned directory_contents(wf_value *source, int empty_first,
                                   const struct expected_entry *expected, unsigned count) {
    unsigned seen = 0;
    unsigned char bytes[4096], unchanged[sizeof(bytes)];
    wf_view window = {bytes, sizeof(bytes)};
    wf_list_result listed;
    const size_t start = 3, end = sizeof(bytes) - 8;
    memset(bytes, 0x7d, sizeof(bytes));
    memcpy(unchanged, bytes, sizeof(bytes));
    if (empty_first) {
        wf__body_directory_next(&listed, source, &window, 11, 11);
        assert(listed.result.tag == 0 && listed.next == 11 && listed.entries == 0);
        assert(memcmp(bytes, unchanged, sizeof(bytes)) == 0);
    }
    for (unsigned batch = 0; batch <= count; ++batch) {
        memset(bytes, 0x7d, sizeof(bytes));
        memcpy(unchanged, bytes, sizeof(bytes));
        wf__body_directory_next(&listed, source, &window, start, end);
        assert(listed.next >= start && listed.next <= end);
        if (listed.result.tag != 0) {
            assert(listed.result.err.error.tag == 0 && listed.next == start && listed.entries == 0);
#if defined(__APPLE__)
            /* Darwin's extended getdirentries64 writes an EOF flag in the
             * supplied window's final four bytes, including a zero-byte
             * result. The remaining bytes, and both guards, stay untouched.
             * See XNU bsd/vfs/vfs_syscalls.c::getdirentries64. */
            uint32_t eof_flags = 1;
            memcpy(unchanged + end - sizeof(eof_flags), &eof_flags, sizeof(eof_flags));
#endif
            assert(memcmp(bytes, unchanged, sizeof(bytes)) == 0);
            unsigned required = (1u << count) - 1u;
            assert((seen & required) == required);
            return seen;
        }
        assert(listed.next > start && listed.entries > 0);
        assert(memcmp(bytes, unchanged, start) == 0);
        assert(memcmp(bytes + end, unchanged + end, sizeof(bytes) - end) == 0);
        uint64_t at = start, entries = 0;
        while (at < listed.next) {
            assert(listed.next - at >= 3 && bytes[at] <= 4);
            size_t length = (size_t)bytes[at + 1] | ((size_t)bytes[at + 2] << 8);
            assert(length > 0 && length <= listed.next - at - 3);
            const unsigned char *name = bytes + at + 3;
            unsigned bit = 0;
            for (unsigned entry = 0; entry < count; ++entry) {
                if (length == expected[entry].bytes &&
                    memcmp(name, expected[entry].name, length) == 0) {
                    bit = 1u << entry;
                    assert(bytes[at] == expected[entry].kind);
                    break;
                }
            }
            assert(bit && !(seen & bit));
            seen |= bit;
            at += 3 + length;
            ++entries;
        }
        assert(at == listed.next && entries == listed.entries);
    }
    assert(!"directory source failed to reach EOF for the fixed fixture");
    return 0;
}

static void directory_probe(wf_inputs *inputs) {
    wf_open_result first, second;
    wf_close_result closed;
    uint64_t before = WF_PROBE_INPUT_BUDGET;
    FILE *fixture = NULL;
#if defined(_WIN32)
    assert(fopen_s(&fixture, "ordinary-directory.data", "wb") == 0);
#else
    fixture = fopen("ordinary-directory.data", "wb");
#endif
    assert(fixture && fclose(fixture) == 0);
    wf__body_open_directory_source(&first, &inputs->handles, &inputs->cwd_read);
    assert(first.tag == 0 && WF_PROBE_INPUT_BUDGET == before - 1);
    wf__body_open_directory_source(&second, &inputs->handles, &inputs->cwd_read);
    assert(second.tag == 0 && WF_PROBE_INPUT_BUDGET == before - 2);
    unsigned first_entries = directory_contents(&first.ok.value, 1, ordinary_entries, 1);
    unsigned second_entries = directory_contents(&second.ok.value, 0, ordinary_entries, 1);
    assert(first_entries == second_entries);
    wf__body_close_directory_source(&closed, &inputs->handles, &second.ok.value);
    check_close(&closed);
    assert(WF_PROBE_INPUT_BUDGET == before - 1);
    wf__body_close_directory_source(&closed, &inputs->handles, &first.ok.value);
    check_close(&closed);
    assert(WF_PROBE_INPUT_BUDGET == before);
    assert(remove("ordinary-directory.data") == 0);
}

#if defined(_WIN32)
/* A refused open is made this many times and its process may then hold less
 * than that many handles more: an open that kept one handle a refusal would
 * hold at least that many, and the handles Windows opens and closes on its
 * own threads are a few. */
#define REFUSALS 64u

static void refusals_kept_no_handle(DWORD before) {
    DWORD after = 0;
    assert(GetProcessHandleCount(GetCurrentProcess(), &after));
    fprintf(stderr, "handles before %lu, after %u refused opens %lu\n", (unsigned long)before, REFUSALS,
            (unsigned long)after);
    assert(after < before + REFUSALS);
}

/* Whether `relative_path` accepts the UTF-16 text, and when it does, the
 * outcome of `open_read` of it below the initial directory: 0 for a path
 * `relative_path` refuses, 1 for an open that is refused, and the first byte
 * of the file otherwise. */
static unsigned windows_path_outcome(wf_inputs *inputs, const wchar_t *text) {
    wf_value value = {{ (uint64_t)(uintptr_t)text, (uint64_t)wcslen(text), 0, 0 }};
    wf_value_result path;
    wf_open_result opened;
    wf_close_result closed;
    wf_read_result read;
    unsigned char byte = 0;
    wf_view destination = { &byte, 1 };
    const uint64_t credits = WF_PROBE_INPUT_BUDGET;
    DWORD handles_before = 0;
    wf__body_relative_path(&path, &value);
    if (path.tag != 0) return 0;
    assert(GetProcessHandleCount(GetCurrentProcess(), &handles_before));
    wf__body_open_read(&opened, &inputs->handles, &inputs->cwd_read, &path.ok.value);
    if (opened.tag != 0) {
        assert(WF_PROBE_INPUT_BUDGET == credits);
        for (unsigned i = 1; i < REFUSALS; i++) {
            wf__body_open_read(&opened, &inputs->handles, &inputs->cwd_read, &path.ok.value);
            assert(opened.tag != 0);
        }
        refusals_kept_no_handle(handles_before);
        return 1;
    }
    wf__body_read_at(&read, &inputs->handles, &opened.ok.value, &destination, 0, 0, 1);
    assert(read.tag == 0 && read.ok.value == 1);
    wf__body_close_read(&closed, &inputs->handles, &opened.ok.value); check_close(&closed);
    assert(WF_PROBE_INPUT_BUDGET == credits);
    return byte;
}

/* [PRE-2] A path of several components opens one component at a time, `/` and
 * `\` both separating them and `.` and an empty component selecting the
 * directory they are looked up in; a component `..` makes the path invalid,
 * wherever it stands, and a reparse point at any component, a directory link
 * before the last included, ends the open. The fixture is made in the initial
 * directory, which is the process's own at this point. */
static void windows_path_probe(wf_inputs *inputs) {
    static const wchar_t directory_name[] = L"\x4242", inner_name[] = L"\x4242\\inner";
    static const wchar_t dirlink_name[] = L"dirlink";
    static const wchar_t *const readable[] = {
        L"\x4242/inner", L"\x4242\\inner", L".\\\x4242//.\\inner", L"\x4242\\.\\inner"
    };
    static const wchar_t *const invalid[] = {
        L"..", L"..\\x", L"../x", L"\x4242/../\x4241", L"\x4242\\..", L"a/b/../c", L"a\\..\\b"
    };
    static const wchar_t *const refused[] = { L"dirlink/inner", L"dirlink\\inner", L".\\dirlink\\inner" };
    DWORD written = 0;
    HANDLE file = CreateFileW(inner_name, GENERIC_WRITE, 0, NULL, CREATE_NEW,
                              FILE_ATTRIBUTE_NORMAL, NULL);
    BOOLEAN linked;
    size_t index;
    assert(file != INVALID_HANDLE_VALUE);
    assert(WriteFile(file, "I", 1, &written, NULL) && written == 1);
    assert(CloseHandle(file));
    for (index = 0; index < sizeof(readable) / sizeof(readable[0]); index++)
        assert(windows_path_outcome(inputs, readable[index]) == 'I');
    for (index = 0; index < sizeof(invalid) / sizeof(invalid[0]); index++)
        assert(windows_path_outcome(inputs, invalid[index]) == 0);
    /* A component that merely starts or ends with two periods is an ordinary
     * name, found missing here. */
    assert(windows_path_outcome(inputs, L"..x") == 1);
    assert(windows_path_outcome(inputs, L"x..") == 1);
    linked = CreateSymbolicLinkW(dirlink_name, directory_name, 3u);
    if (!linked && GetLastError() == ERROR_INVALID_PARAMETER)
        linked = CreateSymbolicLinkW(dirlink_name, directory_name, 1u);
    if (!linked) fprintf(stderr, "required real Windows symlink fixture failed: %lu\n", (unsigned long)GetLastError());
    assert(linked);
    for (index = 0; index < sizeof(refused) / sizeof(refused[0]); index++)
        assert(windows_path_outcome(inputs, refused[index]) == 1);
    assert(RemoveDirectoryW(dirlink_name));
    assert(DeleteFileW(inner_name));
}

/* A saved production DirectoryRead, not the process cwd or a private NT
 * wrapper, owns these operations. This child has exclusive cwd ownership. */
static void windows_namespace_probe(wf_inputs *inputs) {
    /* The fixture is made and removed through the wide Win32 API. */
    static const wchar_t file_name[] = L"\x4241", directory_name[] = L"\x4242";
    static const wchar_t link_name[] = L"link";
    /* The same names as name bytes: U+4241 and U+4242 in UTF-8. */
    static const char file_bytes[] = "\xe4\x89\x81", directory_bytes[] = "\xe4\x89\x82";
    static const char link_bytes[] = "link", missing_bytes[] = "missing";
    static const struct expected_entry expected[] = {
        WF_ENTRY("\xe4\x89\x81", 1), WF_ENTRY("\xe4\x89\x82", 2),
        WF_ENTRY("link", 3), WF_ENTRY("ambient", 2)
    };
    HANDLE file = CreateFileW(file_name, GENERIC_WRITE, 0, NULL, CREATE_NEW,
                              FILE_ATTRIBUTE_NORMAL, NULL);
    DWORD written = 0;
    assert(file != INVALID_HANDLE_VALUE);
    assert(WriteFile(file, "N", 1, &written, NULL) && written == 1);
    assert(CloseHandle(file));
    assert(CreateDirectoryW(directory_name, NULL));
    assert(CreateDirectoryW(L"ambient", NULL));
    BOOLEAN linked = CreateSymbolicLinkW(link_name, file_name, 2u);
    if (!linked && GetLastError() == ERROR_INVALID_PARAMETER)
        linked = CreateSymbolicLinkW(link_name, file_name, 0);
    if (!linked) fprintf(stderr, "required real Windows symlink fixture failed: %lu\n", (unsigned long)GetLastError());
    assert(linked);
    assert(SetCurrentDirectoryW(L"ambient"));
    assert(GetFileAttributesW(file_name) == INVALID_FILE_ATTRIBUTES
           && GetLastError() == ERROR_FILE_NOT_FOUND);

    const uint64_t credits = WF_PROBE_INPUT_BUDGET;
    wf_open_result opened;
    wf_close_result closed;
    wf_read_result read;
    unsigned char byte = 0;
    wf_view destination = { &byte, 1 };
    wf_view name = { (void *)file_bytes, sizeof(file_bytes) - 1 };
    wf__body_open_file(&opened, &inputs->handles, &inputs->cwd_read, &name, 0, name.length);
    assert(opened.tag == 0 && WF_PROBE_INPUT_BUDGET == credits - 1);
    wf__body_read_at(&read, &inputs->handles, &opened.ok.value, &destination, 0, 0, 1);
    assert(read.tag == 0 && read.ok.value == 1 && byte == 'N');
    wf__body_close_read(&closed, &inputs->handles, &opened.ok.value); check_close(&closed);

    name.data = (void *)directory_bytes; name.length = sizeof(directory_bytes) - 1;
    wf__body_open_directory(&opened, &inputs->handles, &inputs->cwd_read, &name, 0, name.length);
    assert(opened.tag == 0);
    wf__body_close_directory(&closed, &inputs->handles, &opened.ok.value); check_close(&closed);
    wf__body_open_directory_source(&opened, &inputs->handles, &inputs->cwd_read);
    assert(opened.tag == 0);
    (void)directory_contents(&opened.ok.value, 1, expected, 4);
    wf__body_close_directory_source(&closed, &inputs->handles, &opened.ok.value); check_close(&closed);
    assert(WF_PROBE_INPUT_BUDGET == credits);

    name.data = (void *)missing_bytes; name.length = sizeof(missing_bytes) - 1;
    wf__body_open_file(&opened, &inputs->handles, &inputs->cwd_read, &name, 0, name.length);
    assert(opened.tag == 1 && opened.err.error.tag == 0);
    assert(opened.err.error.code == ERROR_FILE_NOT_FOUND && opened.err.error.origin == 1);
    assert(WF_PROBE_INPUT_BUDGET == credits);

    /* Component open must dispose its terminal reparse handle on refusal;
     * RelativePath open refuses that same link and disposes it as well [PRE-2]. */
    DWORD handles_before = 0;
    assert(GetProcessHandleCount(GetCurrentProcess(), &handles_before));
    name.data = (void *)link_bytes; name.length = sizeof(link_bytes) - 1;
    wf__body_open_file(&opened, &inputs->handles, &inputs->cwd_read, &name, 0, name.length);
    assert(opened.tag == 1 && opened.err.error.tag == 10);
    assert(opened.err.error.code == 0 && opened.err.error.origin == 0);
    assert(WF_PROBE_INPUT_BUDGET == credits);
    for (unsigned i = 1; i < REFUSALS; i++) {
        wf__body_open_file(&opened, &inputs->handles, &inputs->cwd_read, &name, 0, name.length);
        assert(opened.tag == 1);
    }
    refusals_kept_no_handle(handles_before);
    wf_value text = {{ (uint64_t)(uintptr_t)link_name, 4, 0, 0 }};
    wf_value_result path;
    wf__body_relative_path(&path, &text); assert(path.tag == 0);
    assert(GetProcessHandleCount(GetCurrentProcess(), &handles_before));
    for (unsigned i = 0; i < REFUSALS; i++) {
        wf__body_open_read(&opened, &inputs->handles, &inputs->cwd_read, &path.ok.value);
        assert(opened.tag == 1 && WF_PROBE_INPUT_BUDGET == credits);
    }
    refusals_kept_no_handle(handles_before);
    assert(SetCurrentDirectoryW(L".."));
    windows_path_probe(inputs);
    assert(DeleteFileW(link_name) && DeleteFileW(file_name));
    assert(RemoveDirectoryW(directory_name) && RemoveDirectoryW(L"ambient"));
}

/* A name holding an unpaired surrogate is listed as its WTF-8 name bytes and
 * opens by them [PRE-2]; a pair spelled as two separate surrogates is the name
 * bytes of no component, so it is refused rather than read as the pair. */
static void windows_surrogate_name_probe(wf_inputs *inputs) {
    static const wchar_t directory_wide[] = L"surrogate";
    static const wchar_t file_wide[] = {
        's','u','r','r','o','g','a','t','e','\\', 0xd800, 'x', 0
    };
    static const char directory_bytes[] = "surrogate";
    static const char file_bytes[] = "\xed\xa0\x80x";
    static const char split_pair[] = "\xed\xa0\x80\xed\xb0\x80";
    static const struct expected_entry expected[] = { WF_ENTRY("\xed\xa0\x80x", 1) };
    const uint64_t credits = WF_PROBE_INPUT_BUDGET;
    wf_open_result directory, opened;
    wf_close_result closed;
    wf_read_result read;
    unsigned char byte = 0;
    wf_view destination = { &byte, 1 };
    wf_view name = { (void *)directory_bytes, sizeof(directory_bytes) - 1 };
    DWORD written = 0;
    HANDLE file;
    assert(CreateDirectoryW(directory_wide, NULL));
    file = CreateFileW(file_wide, GENERIC_WRITE, 0, NULL, CREATE_NEW,
                       FILE_ATTRIBUTE_NORMAL, NULL);
    assert(file != INVALID_HANDLE_VALUE);
    assert(WriteFile(file, "S", 1, &written, NULL) && written == 1);
    assert(CloseHandle(file));
    wf__body_open_directory(&directory, &inputs->handles, &inputs->cwd_read, &name, 0, name.length);
    assert(directory.tag == 0);
    wf__body_open_directory_source(&opened, &inputs->handles, &directory.ok.value);
    assert(opened.tag == 0);
    (void)directory_contents(&opened.ok.value, 0, expected, 1);
    wf__body_close_directory_source(&closed, &inputs->handles, &opened.ok.value); check_close(&closed);
    name.data = (void *)file_bytes; name.length = sizeof(file_bytes) - 1;
    wf__body_open_file(&opened, &inputs->handles, &directory.ok.value, &name, 0, name.length);
    assert(opened.tag == 0);
    wf__body_read_at(&read, &inputs->handles, &opened.ok.value, &destination, 0, 0, 1);
    assert(read.tag == 0 && read.ok.value == 1 && byte == 'S');
    wf__body_close_read(&closed, &inputs->handles, &opened.ok.value); check_close(&closed);
    name.data = (void *)split_pair; name.length = sizeof(split_pair) - 1;
    wf__body_open_file(&opened, &inputs->handles, &directory.ok.value, &name, 0, name.length);
    assert(opened.tag == 1 && opened.err.error.tag == WF_IO_INVALID_PATH);
    wf__body_close_directory(&closed, &inputs->handles, &directory.ok.value); check_close(&closed);
    assert(WF_PROBE_INPUT_BUDGET == credits);
    assert(DeleteFileW(file_wide) && RemoveDirectoryW(directory_wide));
}
#endif

static uint16_t listener_port(const wf_value *listener) {
    unsigned port = wf_test_socket_port((int)listener->words[0]);
    assert(port != 0);
    return (uint16_t)port;
}

static void tcp_probe(wf_inputs *inputs) {
    wf_value address;
    wf_value other_factory = {{0, 0, 0, 0}};
    wf_open_result listener;
    wf_connect_result first_client, second_client;
    wf_accept_result first_server, second_server;
    wf_connection crossed_a, crossed_b;
    wf_close_result closed;
    wf_write_result sent;
    wf_read_result received;
    unsigned char byte = 'x', target = 0;
    wf_view source = {&byte, 1}, destination = {&target, 1};
    uint64_t before = WF_PROBE_INPUT_BUDGET;
    wf__body_socket_address_v4(&address, 127, 0, 0, 1, 0);
    wf__body_tcp_listen(&listener, &inputs->handles, &address);
    if (listener.tag != 0) fprintf(stderr, "listen failed: class=%u code=%u origin=%u\n",
        listener.err.error.tag, listener.err.error.code,
        listener.err.error.origin);
    assert(listener.tag == 0 && WF_PROBE_INPUT_BUDGET == before - 1);
    wf__body_socket_address_v4(&address, 127, 0, 0, 1, listener_port(&listener.ok.value));
    wf__body_tcp_connect(&first_client, &inputs->handles, &address, NULL, &wf_probe_never);
    assert(first_client.tag == 0 && WF_PROBE_INPUT_BUDGET == before - 2);
    wf__body_tcp_accept(&first_server, &inputs->handles, &listener.ok.value, NULL, &wf_probe_never);
    assert(first_server.tag == 0 && WF_PROBE_INPUT_BUDGET == before - 3);
    wf__body_tcp_connect(&second_client, &inputs->handles, &address, NULL, &wf_probe_never);
    assert(second_client.tag == 0 && WF_PROBE_INPUT_BUDGET == before - 4);
    wf__body_tcp_accept(&second_server, &inputs->handles, &listener.ok.value, NULL, &wf_probe_never);
    assert(second_server.tag == 0);
    assert(WF_PROBE_INPUT_BUDGET == before - 5);
    crossed_a.receive = first_server.ok.value.connection.receive;
    crossed_a.send = second_server.ok.value.connection.send;
    crossed_b.receive = second_server.ok.value.connection.receive;
    crossed_b.send = first_server.ok.value.connection.send;
    wf__body_close_receive(&closed, &inputs->handles, &crossed_a.receive); check_close(&closed);
    assert(WF_PROBE_INPUT_BUDGET == before - 5 && other_factory.words[0] == 0);
    wf__body_close_send(&closed, &inputs->handles, &crossed_a.send); check_close(&closed);
    assert(WF_PROBE_INPUT_BUDGET == before - 5 && other_factory.words[0] == 0);
    wf__body_send_once(&sent, &crossed_b.send, &source, 0, 1, NULL, &wf_probe_never);
    assert(sent.tag == 0 && sent.ok.value == 1);
    wf__body_receive_next(&received, &first_client.ok.value.receive, &destination, 0, 1, NULL, &wf_probe_never);
    assert(received.tag == 0 && received.ok.value == 1 && target == byte);
    target = 0;
    wf__body_send_once(&sent, &second_client.ok.value.send, &source, 0, 1, NULL, &wf_probe_never);
    assert(sent.tag == 0 && sent.ok.value == 1);
    wf__body_receive_next(&received, &crossed_b.receive, &destination, 0, 1, NULL, &wf_probe_never);
    assert(received.tag == 0 && received.ok.value == 1 && target == byte);
    wf__body_close_send(&closed, &other_factory, &crossed_b.send); check_close(&closed);
    assert(other_factory.words[0] == 1 && WF_PROBE_INPUT_BUDGET == before - 5);
    wf__body_close_receive(&closed, &inputs->handles, &crossed_b.receive); check_close(&closed);
    assert(WF_PROBE_INPUT_BUDGET == before - 4 && other_factory.words[0] == 1);
    wf__body_close_receive(&closed, &inputs->handles, &first_client.ok.value.receive); check_close(&closed);
    assert(WF_PROBE_INPUT_BUDGET == before - 4 && other_factory.words[0] == 1);
    wf__body_close_send(&closed, &inputs->handles, &first_client.ok.value.send); check_close(&closed);
    assert(WF_PROBE_INPUT_BUDGET == before - 3 && other_factory.words[0] == 1);
    wf__body_close_send(&closed, &inputs->handles, &second_client.ok.value.send); check_close(&closed);
    assert(WF_PROBE_INPUT_BUDGET == before - 3 && other_factory.words[0] == 1);
    wf__body_close_receive(&closed, &inputs->handles, &second_client.ok.value.receive); check_close(&closed);
    assert(WF_PROBE_INPUT_BUDGET == before - 2 && other_factory.words[0] == 1);
    wf__body_close_listener(&closed, &inputs->handles, &listener.ok.value); check_close(&closed);
    assert(WF_PROBE_INPUT_BUDGET == before - 1 && other_factory.words[0] == 1);
    assert(WF_PROBE_INPUT_BUDGET + other_factory.words[0] == before);
}

/* [PRE-2] An address reads back as the constructor call that built it, every
 * component and both bytes of every group and port differing so that a
 * misplaced or byte-swapped read differs. A connection then reports both its
 * ends: the accepted peer is 127.0.0.1 at the port the host's own
 * `getsockname` gives the connecting socket, the connecting side's
 * `local_address` is that same peer, and the accepted connection's
 * `local_address` is the listened address after its sending half has closed.
 * The listener, bound to port 0, reports through `listener_address` that same
 * address at the port the host chose, which is not 0. No query spends or
 * returns a credit. */
static void address_probe(wf_inputs *inputs) {
    static const uint16_t groups[8] = {
        0x2001u, 0x0db8u, 0x1234u, 0x5678u, 0x9abcu, 0xdef0u, 0x0102u, 0xfffeu
    };
    wf_value address;
    wf_ip_address ip;
    wf_open_result listener, local;
    wf_connect_result client;
    wf_accept_result server;
    wf_close_result closed;
    uint64_t before = WF_PROBE_INPUT_BUDGET;
    unsigned index;

    wf__body_socket_address_v4(&address, 192, 168, 1, 200, 0x8001u);
    wf__body_socket_address_ip(&ip, &address);
    assert(ip.tag == WF_IP_ADDRESS_V4);
    assert(ip.v4.octets[0] == 192 && ip.v4.octets[1] == 168);
    assert(ip.v4.octets[2] == 1 && ip.v4.octets[3] == 200);
    assert((unsigned)wf__body_socket_address_port(&address) == 0x8001u);
    wf__body_socket_address_v6(&address, groups[0], groups[1], groups[2], groups[3],
                               groups[4], groups[5], groups[6], groups[7], 0xbeefu);
    wf__body_socket_address_ip(&ip, &address);
    assert(ip.tag == WF_IP_ADDRESS_V6);
    for (index = 0; index < 8u; index++) assert(ip.v6.groups[index] == groups[index]);
    assert((unsigned)wf__body_socket_address_port(&address) == 0xbeefu);

    wf__body_socket_address_v4(&address, 127, 0, 0, 1, 0);
    wf__body_tcp_listen(&listener, &inputs->handles, &address);
    assert(listener.tag == 0);
    wf__body_socket_address_v4(&address, 127, 0, 0, 1, listener_port(&listener.ok.value));
    assert((unsigned)wf__body_socket_address_port(&address) != 0u);
    wf__body_listener_address(&local, &listener.ok.value);
    assert(local.tag == 0 && WF_PROBE_INPUT_BUDGET == before - 1);
    assert(memcmp(local.ok.value.words, address.words, 3 * sizeof(uint64_t)) == 0);
    wf__body_tcp_connect(&client, &inputs->handles, &address, NULL, &wf_probe_never);
    assert(client.tag == 0);
    wf__body_tcp_accept(&server, &inputs->handles, &listener.ok.value, NULL, &wf_probe_never);
    assert(server.tag == 0 && WF_PROBE_INPUT_BUDGET == before - 3);

    wf__body_socket_address_ip(&ip, &server.ok.value.peer);
    assert(ip.tag == WF_IP_ADDRESS_V4);
    assert(ip.v4.octets[0] == 127 && ip.v4.octets[1] == 0);
    assert(ip.v4.octets[2] == 0 && ip.v4.octets[3] == 1);
    assert((unsigned)wf__body_socket_address_port(&server.ok.value.peer) != 0u);
    assert((unsigned)wf__body_socket_address_port(&server.ok.value.peer)
           == wf_test_socket_port((int)client.ok.value.receive.words[0]));
    wf__body_local_address(&local, &client.ok.value.receive);
    assert(local.tag == 0 && WF_PROBE_INPUT_BUDGET == before - 3);
    assert(memcmp(local.ok.value.words, server.ok.value.peer.words, 3 * sizeof(uint64_t)) == 0);

    wf__body_close_send(&closed, &inputs->handles, &server.ok.value.connection.send); check_close(&closed);
    wf__body_local_address(&local, &server.ok.value.connection.receive);
    assert(local.tag == 0 && WF_PROBE_INPUT_BUDGET == before - 3);
    assert(memcmp(local.ok.value.words, address.words, 3 * sizeof(uint64_t)) == 0);

    wf__body_close_receive(&closed, &inputs->handles, &server.ok.value.connection.receive); check_close(&closed);
    wf__body_close_send(&closed, &inputs->handles, &client.ok.value.send); check_close(&closed);
    wf__body_close_receive(&closed, &inputs->handles, &client.ok.value.receive); check_close(&closed);
    wf__body_close_listener(&closed, &inputs->handles, &listener.ok.value); check_close(&closed);
    assert(WF_PROBE_INPUT_BUDGET == before);
}

static void concurrent_half_close_probe(wf_inputs *inputs, int send_first) {
    wf_value address;
    wf_open_result listener;
    wf_connect_result client, replacement;
    wf_accept_result server, replacement_server;
    wf_close_result closed;
    wf_write_result sent;
    wf_read_result received;
    wf_prim_thread thread;
    half_close_call call;
    uint64_t before = WF_PROBE_INPUT_BUDGET;
    uint64_t after_second, descriptor;
    unsigned char byte = 'q', target = 0;
    wf_view source = {&byte, 1}, destination = {&target, 1};

    wf__body_socket_address_v4(&address, 127, 0, 0, 1, 0);
    wf__body_tcp_listen(&listener, &inputs->handles, &address);
    assert(listener.tag == 0);
    wf__body_socket_address_v4(&address, 127, 0, 0, 1, listener_port(&listener.ok.value));
    wf__body_tcp_connect(&client, &inputs->handles, &address, NULL, &wf_probe_never);
    assert(client.tag == 0);
    wf__body_tcp_accept(&server, &inputs->handles, &listener.ok.value, NULL, &wf_probe_never);
    assert(server.tag == 0 && WF_PROBE_INPUT_BUDGET == before - 3);
    descriptor = server.ok.value.connection.send.words[0];
    memset(&call, 0, sizeof(call));
    call.send = send_first;
    call.owner = send_first ? server.ok.value.connection.send : server.ok.value.connection.receive;
    wf_prim_wait_lock(&half_close.wait);
    half_close.socket = native_socket(&call.owner);
    half_close.direction = send_first ? WF_PROBE_SEND : WF_PROBE_RECEIVE;
    half_close.armed = 1;
    half_close.paused = 0;
    half_close.resume = 0;
    half_close.finished = 0;
    wf_prim_wait_unlock(&half_close.wait);
    assert(wf_prim_thread_start(&thread, paused_half_close, &call, 1024u * 1024u) == 0);
    wf_prim_wait_lock(&half_close.wait);
    while (!half_close.paused) wf_prim_wait_sleep(&half_close.wait);
    wf_prim_wait_unlock(&half_close.wait);

    if (send_first) wf__body_close_receive(&closed, &inputs->handles, &server.ok.value.connection.receive);
    else wf__body_close_send(&closed, &inputs->handles, &server.ok.value.connection.send);
    check_close(&closed);
    after_second = WF_PROBE_INPUT_BUDGET;
    assert(wf_test_socket_open((int)descriptor));
    assert(call.factory.words[0] == 0);
    wf_prim_wait_lock(&half_close.wait);
    half_close.resume = 1;
    wf_prim_wait_signal(&half_close.wait);
    while (!half_close.finished) wf_prim_wait_sleep(&half_close.wait);
    wf_prim_wait_unlock(&half_close.wait);
    check_close(&call.result);
    assert(after_second == before - 3);
    assert(call.factory.words[0] == 1);

    /* The listener and old client stay open. Pool startup already happened
     * at their acquisition; after the paused caller publishes finished, no
     * fixture operation opens/closes a descriptor before this replacement.
     * The just-released lowest slot must therefore be reused, on both the
     * POSIX table and Windows CRT registry, without an open-until-reused loop.
     * Fresh bidirectional IO checks that its half-close state was reset. */
    wf__body_tcp_connect(&replacement, &call.factory, &address, NULL, &wf_probe_never);
    assert(replacement.tag == 0 && call.factory.words[0] == 0);
    assert(replacement.ok.value.receive.words[0] == descriptor);
    wf__body_tcp_accept(&replacement_server, &inputs->handles, &listener.ok.value, NULL, &wf_probe_never);
    assert(replacement_server.tag == 0);
    wf__body_send_once(&sent, &replacement.ok.value.send, &source, 0, 1, NULL, &wf_probe_never);
    assert(sent.tag == 0 && sent.ok.value == 1);
    wf__body_receive_next(&received, &replacement_server.ok.value.connection.receive, &destination, 0, 1, NULL, &wf_probe_never);
    assert(received.tag == 0 && received.ok.value == 1 && target == byte);
    target = 0;
    wf__body_send_once(&sent, &replacement_server.ok.value.connection.send, &source, 0, 1, NULL, &wf_probe_never);
    assert(sent.tag == 0 && sent.ok.value == 1);
    wf__body_receive_next(&received, &replacement.ok.value.receive, &destination, 0, 1, NULL, &wf_probe_never);
    assert(received.tag == 0 && received.ok.value == 1 && target == byte);
    wf__body_close_send(&closed, &inputs->handles, &replacement.ok.value.send); check_close(&closed);
    wf__body_close_receive(&closed, &inputs->handles, &replacement.ok.value.receive); check_close(&closed);
    wf__body_close_receive(&closed, &inputs->handles, &replacement_server.ok.value.connection.receive); check_close(&closed);
    wf__body_close_send(&closed, &inputs->handles, &replacement_server.ok.value.connection.send); check_close(&closed);
    wf__body_close_receive(&closed, &inputs->handles, &client.ok.value.receive); check_close(&closed);
    wf__body_close_send(&closed, &inputs->handles, &client.ok.value.send); check_close(&closed);
    wf__body_close_listener(&closed, &inputs->handles, &listener.ok.value); check_close(&closed);
    assert(WF_PROBE_INPUT_BUDGET == before && call.factory.words[0] == 0);
}

/* [PRE-2] a file opened for appending below the directory's write half takes
 * each append at its end, is handed to durability, and reads back through the
 * read half; opening it again appends rather than truncating. */
static void append_probe(wf_inputs *inputs) {
    /* A name is name bytes on every host, as the file probe's is. */
    static const unsigned char component[] = "appended";
    wf_view name = { (void *)component, sizeof(component) - 1 };
    wf_view source = { (void *)"abcde", 5 };
    unsigned char bytes[8];
    wf_view destination = { bytes, sizeof bytes };
    wf_open_result opened;
    wf_write_result written;
    wf_close_result closed;
    wf_read_result read;
    wf__body_open_append(&opened, &inputs->handles, &inputs->cwd_write, &name, 0, name.length);
    assert(opened.tag == 0);
    wf__body_append_once(&written, &inputs->handles, &opened.ok.value, &source, 0, 3);
    assert(written.tag == 0 && written.ok.value == 3);
    wf__body_sync_file(&closed, &inputs->handles, &opened.ok.value);
    check_close(&closed);
    wf__body_close_write(&closed, &inputs->handles, &opened.ok.value);
    check_close(&closed);
    wf__body_open_append(&opened, &inputs->handles, &inputs->cwd_write, &name, 0, name.length);
    assert(opened.tag == 0);
    wf__body_append_once(&written, &inputs->handles, &opened.ok.value, &source, 3, 5);
    assert(written.tag == 0 && written.ok.value == 5);
    wf__body_close_write(&closed, &inputs->handles, &opened.ok.value);
    check_close(&closed);
    wf__body_open_file(&opened, &inputs->handles, &inputs->cwd_read, &name, 0, name.length);
    assert(opened.tag == 0);
    memset(bytes, 0, sizeof bytes);
    wf__body_read_at(&read, &inputs->handles, &opened.ok.value, &destination, 0, 0, sizeof bytes);
    assert(read.tag == 0 && read.ok.value == 5 && memcmp(bytes, "abcde", 5) == 0);
    wf__body_close_read(&closed, &inputs->handles, &opened.ok.value);
    check_close(&closed);
    /* Shrinking keeps the prefix and the next append uses the new EOF. */
    wf__body_open_append(&opened, &inputs->handles, &inputs->cwd_write, &name, 0, name.length);
    assert(opened.tag == 0);
    wf__body_truncate_file(&closed, &inputs->handles, &opened.ok.value, 2);
    check_close(&closed);
    source.data = (void *)"x";
    source.length = 1;
    wf__body_append_once(&written, &inputs->handles, &opened.ok.value, &source, 0, 1);
    assert(written.tag == 0 && written.ok.value == 1);
    wf__body_close_write(&closed, &inputs->handles, &opened.ok.value);
    check_close(&closed);
    wf__body_open_file(&opened, &inputs->handles, &inputs->cwd_read, &name, 0, name.length);
    assert(opened.tag == 0);
    memset(bytes, 0xff, sizeof bytes);
    wf__body_read_at(&read, &inputs->handles, &opened.ok.value, &destination, 0, 0, sizeof bytes);
    assert(read.tag == 0 && read.ok.value == 3 && memcmp(bytes, "abx", 3) == 0);
    wf__body_close_read(&closed, &inputs->handles, &opened.ok.value);
    check_close(&closed);
    /* An unrepresentable length fails without wrapping or changing the file.
     * Extension then supplies zeros and moves the next append beyond them. */
    wf__body_open_append(&opened, &inputs->handles, &inputs->cwd_write, &name, 0, name.length);
    assert(opened.tag == 0);
    wf__body_truncate_file(&closed, &inputs->handles, &opened.ok.value, UINT64_MAX);
    assert(closed.tag == 1 && closed.err.error.tag == WF_IO_FILE_TOO_LARGE);
    wf__body_truncate_file(&closed, &inputs->handles, &opened.ok.value, 6);
    check_close(&closed);
    wf__body_append_once(&written, &inputs->handles, &opened.ok.value, &source, 0, 1);
    assert(written.tag == 0 && written.ok.value == 1);
    wf__body_close_write(&closed, &inputs->handles, &opened.ok.value);
    check_close(&closed);
    wf__body_open_file(&opened, &inputs->handles, &inputs->cwd_read, &name, 0, name.length);
    assert(opened.tag == 0);
    memset(bytes, 0xff, sizeof bytes);
    wf__body_read_at(&read, &inputs->handles, &opened.ok.value, &destination, 0, 0, sizeof bytes);
    assert(read.tag == 0 && read.ok.value == 7 && memcmp(bytes, "abx\0\0\0x", 7) == 0);
    wf__body_close_read(&closed, &inputs->handles, &opened.ok.value);
    check_close(&closed);
    /* Zero is a real truncation, not an empty-transfer shortcut. */
    wf__body_open_append(&opened, &inputs->handles, &inputs->cwd_write, &name, 0, name.length);
    assert(opened.tag == 0);
    wf__body_truncate_file(&closed, &inputs->handles, &opened.ok.value, 0);
    check_close(&closed);
    wf__body_close_write(&closed, &inputs->handles, &opened.ok.value);
    check_close(&closed);
    wf__body_open_file(&opened, &inputs->handles, &inputs->cwd_read, &name, 0, name.length);
    assert(opened.tag == 0);
    wf__body_read_at(&read, &inputs->handles, &opened.ok.value, &destination, 0, 0, sizeof bytes);
    assert(read.tag == 1 && read.err.error.tag == 0);
    wf__body_close_read(&closed, &inputs->handles, &opened.ok.value);
    check_close(&closed);
    if (wf_unlink("appended") != 0) {
#if defined(_WIN32)
        fprintf(stderr, "removing the appended file failed: errno %d, Windows error %lu\n",
                errno, (unsigned long)GetLastError());
#else
        fprintf(stderr, "removing the appended file failed: errno %d\n", errno);
#endif
        assert(0);
    }
}

/* A namespace operation's result, its error kind printed before the check
 * fails so that a host's refusal names itself. */
static void check_namespace(wf_close_result *result, const char *what) {
    if (result->tag != 0) fprintf(stderr, "%s: error kind %d\n", what, (int)result->err.error.tag);
    assert(result->tag == 0);
}

/* Names change independently of the lifetime of already-open files. */
static void replacement_probe(wf_inputs *inputs) {
    static const unsigned char old_name[] = { 'o', 'l', 'd' };
    static const unsigned char new_name[] = { 'n', 'e', 'w' };
    wf_view old = { (void *)old_name, sizeof old_name };
    wf_view fresh = { (void *)new_name, sizeof new_name };
    wf_view source = { (void *)"a", 1 };
    unsigned char bytes[4];
    wf_view destination = { bytes, sizeof bytes };
    wf_open_result writer, reader, replacement, current;
    wf_write_result written;
    wf_read_result read;
    wf_close_result result;
    wf__body_open_append(&writer, &inputs->handles, &inputs->cwd_write, &old, 0, old.length);
    assert(writer.tag == 0);
    wf__body_append_once(&written, &inputs->handles, &writer.ok.value, &source, 0, 1);
    assert(written.tag == 0 && written.ok.value == 1);
    wf__body_open_file(&reader, &inputs->handles, &inputs->cwd_read, &old, 0, old.length);
    assert(reader.tag == 0);
    wf__body_open_append(&replacement, &inputs->handles, &inputs->cwd_write, &fresh, 0, fresh.length);
    assert(replacement.tag == 0);
    source.data = (void *)"b";
    wf__body_append_once(&written, &inputs->handles, &replacement.ok.value, &source, 0, 1);
    assert(written.tag == 0 && written.ok.value == 1);
    /* Invalid windows refuse before any namespace change. */
    wf__body_rename_file(&result, &inputs->handles, &inputs->cwd_write,
                         &fresh, 0, 0, &old, 0, old.length);
    assert(result.tag == 1 && result.err.error.tag == WF_IO_INVALID_PATH);
    wf__body_rename_file(&result, &inputs->handles, &inputs->cwd_write,
                         &fresh, 0, fresh.length, &old, 0, 0);
    assert(result.tag == 1 && result.err.error.tag == WF_IO_INVALID_PATH);
#if defined(_WIN32)
    /* Both destination stream-renaming syntax and source stream-opening
     * syntax must refuse before changing either file's name or contents. */
    static const unsigned char stream_target[] = { ':', 's', 'a', 'v', 'e', 'd' };
    /* A colon after more than one letter reaches the stream check rather
     * than the earlier drive-qualified-path refusal. */
    static const unsigned char stream_source[] = {
        'n', 'e', 'w', ':', 's', 't', 'r', 'e', 'a', 'm'
    };
    wf_view target_stream = { (void *)stream_target, sizeof stream_target };
    wf_view source_stream = { (void *)stream_source, sizeof stream_source };
    for (unsigned attempt = 0; attempt < 2; ++attempt) {
        const wf_view *from = attempt == 0 ? &fresh : &source_stream;
        const wf_view *to = attempt == 0 ? &target_stream : &old;
        wf__body_rename_file(&result, &inputs->handles, &inputs->cwd_write,
                             from, 0, from->length, to, 0, to->length);
        assert(result.tag == 1 && result.err.error.tag == WF_IO_INVALID_PATH);
        const wf_view *names[] = { &old, &fresh };
        for (unsigned index = 0; index < 2; ++index) {
            wf__body_open_file(&current, &inputs->handles, &inputs->cwd_read,
                               names[index], 0, names[index]->length);
            assert(current.tag == 0);
            wf__body_read_at(&read, &inputs->handles, &current.ok.value,
                             &destination, 0, 0, sizeof bytes);
            assert(read.tag == 0 && read.ok.value == 1 && bytes[0] == "ab"[index]);
            wf__body_close_read(&result, &inputs->handles, &current.ok.value);
            check_close(&result);
        }
    }
#endif
    wf__body_rename_file(&result, &inputs->handles, &inputs->cwd_write,
                         &fresh, 0, fresh.length, &old, 0, old.length);
    check_namespace(&result, "rename_file");
    wf__body_rename_file(&result, &inputs->handles, &inputs->cwd_write,
                         &fresh, 0, fresh.length, &old, 0, old.length);
    assert(result.tag == 1 && result.err.error.tag == WF_IO_NOT_FOUND);
    source.data = (void *)"x";
    wf__body_append_once(&written, &inputs->handles, &writer.ok.value, &source, 0, 1);
    assert(written.tag == 0 && written.ok.value == 1);
    wf__body_read_at(&read, &inputs->handles, &reader.ok.value, &destination, 0, 0, sizeof bytes);
    assert(read.tag == 0 && read.ok.value == 2 && memcmp(bytes, "ax", 2) == 0);
    wf__body_open_file(&current, &inputs->handles, &inputs->cwd_read, &old, 0, old.length);
    assert(current.tag == 0);
    wf__body_read_at(&read, &inputs->handles, &current.ok.value, &destination, 0, 0, sizeof bytes);
    assert(read.tag == 0 && read.ok.value == 1 && bytes[0] == 'b');
    wf__body_remove_file(&result, &inputs->handles, &inputs->cwd_write, &old, 0, 0);
    assert(result.tag == 1 && result.err.error.tag == WF_IO_INVALID_PATH);
    wf__body_remove_file(&result, &inputs->handles, &inputs->cwd_write, &old, 0, old.length);
    check_namespace(&result, "remove_file");
    wf__body_remove_file(&result, &inputs->handles, &inputs->cwd_write, &old, 0, old.length);
    assert(result.tag == 1 && result.err.error.tag == WF_IO_NOT_FOUND);
    source.data = (void *)"y";
    wf__body_append_once(&written, &inputs->handles, &replacement.ok.value, &source, 0, 1);
    assert(written.tag == 0 && written.ok.value == 1);
    wf__body_read_at(&read, &inputs->handles, &current.ok.value, &destination, 0, 0, sizeof bytes);
    assert(read.tag == 0 && read.ok.value == 2 && memcmp(bytes, "by", 2) == 0);
    wf__body_sync_directory(&result, &inputs->handles, &inputs->cwd_write);
    check_namespace(&result, "sync_directory");
    wf__body_close_read(&result, &inputs->handles, &current.ok.value); check_close(&result);
    wf__body_close_read(&result, &inputs->handles, &reader.ok.value); check_close(&result);
    wf__body_close_write(&result, &inputs->handles, &writer.ok.value); check_close(&result);
    wf__body_close_write(&result, &inputs->handles, &replacement.ok.value); check_close(&result);
}

/* The file's bytes through the read half, at most four of them. */
static uint64_t probe_file_bytes(wf_inputs *inputs, const wf_view *name, unsigned char bytes[4]) {
    wf_view destination = { bytes, 4 };
    wf_open_result opened;
    wf_read_result read;
    wf_close_result closed;
    uint64_t count;
    memset(bytes, 0, 4);
    wf__body_open_file(&opened, &inputs->handles, &inputs->cwd_read, name, 0, name->length);
    assert(opened.tag == 0);
    wf__body_read_at(&read, &inputs->handles, &opened.ok.value, &destination, 0, 0, 4);
    if (read.tag == 1) {
        assert(read.err.error.tag == 0);
        count = 0;
    } else {
        count = read.ok.value;
    }
    wf__body_close_read(&closed, &inputs->handles, &opened.ok.value);
    check_close(&closed);
    return count;
}

/* [PRE-2] An exclusive create makes an empty file open for appending when no
 * entry has the name, and with any entry there, a directory, a link to a file
 * or a dangling link, returns AlreadyExists, returns the credit, keeps no
 * handle, leaves the existing bytes and creates no link target.  The links are
 * real host links, made through the host's own API, so that a create that
 * followed a link would make the dangling link's target. */
static void create_new_probe(wf_inputs *inputs, wf_probe_create_new_file create_new_file) {
    static const char fresh_text[] = "xcreated-newx";
    static const char data_text[] = "created-data";
    static const char directory_text[] = "created-directory";
    static const char link_text[] = "created-link";
    static const char dangling_text[] = "created-dangling";
#if defined(_WIN32)
    static const wchar_t wide_link[] = L"created-link";
    static const wchar_t wide_dangling[] = L"created-dangling";
#endif
    /* The padding byte on each side of `fresh_text` checks that only the
     * selected window is the name. */
    wf_view fresh = { (void *)fresh_text, sizeof(fresh_text) - 1 };
    wf_view fresh_name = { (void *)(fresh_text + 1), sizeof(fresh_text) - 3 };
    wf_view data_name = { (void *)data_text, sizeof(data_text) - 1 };
    wf_view directory_name = { (void *)directory_text, sizeof(directory_text) - 1 };
    wf_view link_name = { (void *)link_text, sizeof(link_text) - 1 };
    wf_view dangling_name = { (void *)dangling_text, sizeof(dangling_text) - 1 };
    wf_view source = { (void *)"n", 1 };
    unsigned char bytes[4];
    wf_value factory = {{1, 0, 0, 0}};
    wf_open_result opened;
    wf_write_result written;
    wf_close_result closed;
    wf_value exhausted = {{0, 0, 0, 0}};
    FILE *fixture = NULL;

    /* A create refused for want of a handle credit is refused before the host
     * is asked to open anything, so it creates no file; the name stays free
     * for the next create, which therefore gives Ok below. */
    create_new_file(&opened, &exhausted, &inputs->cwd_write, &fresh, 1, fresh.length - 1);
    assert(opened.tag == 1 && opened.err.error.tag == WF_IO_RESOURCE_EXHAUSTED);
    assert(exhausted.words[0] == 0);
#if defined(_WIN32)
    assert(GetFileAttributesW(L"created-new") == INVALID_FILE_ATTRIBUTES
           && GetLastError() == ERROR_FILE_NOT_FOUND);
#else
    {
        struct stat absent;
        assert(lstat("created-new", &absent) != 0 && errno == ENOENT);
    }
#endif

    create_new_file(&opened, &factory, &inputs->cwd_write, &fresh, 0, 0);
    assert(opened.tag == 1 && opened.err.error.tag == WF_IO_INVALID_PATH && factory.words[0] == 1);
    create_new_file(&opened, &factory, &inputs->cwd_write, &fresh, 1, fresh.length - 1);
    assert(opened.tag == 0 && factory.words[0] == 0);
    assert(probe_file_bytes(inputs, &fresh_name, bytes) == 0);
    wf__body_append_once(&written, &inputs->handles, &opened.ok.value, &source, 0, 1);
    assert(written.tag == 0 && written.ok.value == 1);
    wf__body_close_write(&closed, &factory, &opened.ok.value);
    check_close(&closed);
    assert(factory.words[0] == 1);
    create_new_file(&opened, &factory, &inputs->cwd_write, &fresh, 1, fresh.length - 1);
    assert(opened.tag == 1 && opened.err.error.tag == WF_IO_ALREADY_EXISTS);
    assert(opened.err.error.origin == 1 && factory.words[0] == 1);
    assert(probe_file_bytes(inputs, &fresh_name, bytes) == 1 && bytes[0] == 'n');

    assert(wf_mkdir("created-directory") == 0);
    create_new_file(&opened, &factory, &inputs->cwd_write, &directory_name, 0, directory_name.length);
    assert(opened.tag == 1 && opened.err.error.tag == WF_IO_ALREADY_EXISTS && factory.words[0] == 1);

#if defined(_WIN32)
    assert(fopen_s(&fixture, "created-data", "wb") == 0);
#else
    fixture = fopen("created-data", "wb");
#endif
    assert(fixture != NULL && fputc('d', fixture) == 'd' && fclose(fixture) == 0);
#if defined(_WIN32)
    BOOLEAN linked = CreateSymbolicLinkW(wide_link, L"created-data", 2u);
    if (!linked && GetLastError() == ERROR_INVALID_PARAMETER)
        linked = CreateSymbolicLinkW(wide_link, L"created-data", 0);
    assert(linked);
    linked = CreateSymbolicLinkW(wide_dangling, L"created-missing", 2u);
    if (!linked && GetLastError() == ERROR_INVALID_PARAMETER)
        linked = CreateSymbolicLinkW(wide_dangling, L"created-missing", 0);
    assert(linked);
    DWORD handles_before = 0;
    assert(GetProcessHandleCount(GetCurrentProcess(), &handles_before));
#else
    assert(symlink("created-data", link_text) == 0);
    assert(symlink("created-missing", dangling_text) == 0);
#endif
    create_new_file(&opened, &factory, &inputs->cwd_write, &link_name, 0, link_name.length);
    assert(opened.tag == 1 && opened.err.error.tag == WF_IO_ALREADY_EXISTS && factory.words[0] == 1);
    create_new_file(&opened, &factory, &inputs->cwd_write, &dangling_name, 0, dangling_name.length);
    assert(opened.tag == 1 && opened.err.error.tag == WF_IO_ALREADY_EXISTS && factory.words[0] == 1);
#if defined(_WIN32)
    for (unsigned i = 1; i < REFUSALS; i++) {
        create_new_file(&opened, &factory, &inputs->cwd_write, &link_name, 0, link_name.length);
        assert(opened.tag == 1 && factory.words[0] == 1);
        create_new_file(&opened, &factory, &inputs->cwd_write, &dangling_name, 0, dangling_name.length);
        assert(opened.tag == 1 && factory.words[0] == 1);
    }
    refusals_kept_no_handle(handles_before);
    assert(GetFileAttributesW(L"created-missing") == INVALID_FILE_ATTRIBUTES
           && GetLastError() == ERROR_FILE_NOT_FOUND);
#else
    struct stat status;
    assert(lstat("created-missing", &status) != 0 && errno == ENOENT);
#endif
    assert(probe_file_bytes(inputs, &data_name, bytes) == 1 && bytes[0] == 'd');

#if defined(_WIN32)
    assert(DeleteFileW(wide_link) && DeleteFileW(wide_dangling));
#else
    assert(wf_unlink(link_text) == 0 && wf_unlink(dangling_text) == 0);
#endif
    assert(wf_unlink("created-data") == 0 && wf_unlink("created-new") == 0);
    assert(wf_rmdir("created-directory") == 0);
}

/* The new acquisition uses the ordinary descriptor budget and its public
 * start/finish ABI. Refusals must restore a reserved credit and close any
 * provisional handle; an exhausted budget must not create the directory. */
static void subdirectory_probe(wf_inputs *inputs, wf_probe_open_directory_write open_directory_write) {
    /* Names are name bytes on every host; the padding byte on each side of
     * `padded` checks that only the selected window is read. */
    static const char padded[] = "xordinary-subdirx";
    static const char link[] = "ordinary-subdir-link";
    static const char collision[] = "ordinary-subdir-file";
#if defined(_WIN32)
    /* A colon would name a stream on Windows, so the name is refused. */
    static const char bad[] = "ordinary:stream";
    /* The fixture link is made and removed through the wide Win32 API. */
    static const wchar_t wide_link[] = L"ordinary-subdir-link";
#else
    static const char bad[] = "ordinary/subdir";
#endif
    wf_view name = { (void *)padded, sizeof(padded) - 1 };
    wf_view invalid = { (void *)bad, sizeof(bad) - 1 };
    wf_view link_name = { (void *)link, sizeof(link) - 1 };
    wf_view file_name = { (void *)collision, sizeof(collision) - 1 };
    wf_value factory = {{0, 0, 0, 0}};
    wf_open_result opened;
    wf_close_result closed;
    FILE *fixture = NULL;
    open_directory_write(&opened, &factory, &inputs->cwd_write, &name, 1, name.length - 1);
    assert(opened.tag == 1 && opened.err.error.tag == WF_IO_RESOURCE_EXHAUSTED);
    assert(factory.words[0] == 0);
    assert(wf_mkdir("ordinary-subdir") == 0);
    assert(wf_rmdir("ordinary-subdir") == 0);
    factory.words[0] = 1;
    open_directory_write(&opened, &factory, &inputs->cwd_write, &name, 0, 0);
    assert(opened.tag == 1 && opened.err.error.tag == WF_IO_INVALID_PATH);
    open_directory_write(&opened, &factory, &inputs->cwd_write, &invalid, 0, invalid.length);
    assert(opened.tag == 1 && opened.err.error.tag == WF_IO_INVALID_PATH);
    assert(factory.words[0] == 1);
    open_directory_write(&opened, &factory, &inputs->cwd_write, &name, 1, name.length - 1);
    assert(opened.tag == 0 && factory.words[0] == 0);
    wf__body_close_directory_write(&closed, &factory, &opened.ok.value);
    check_close(&closed);
    assert(factory.words[0] == 1);
    open_directory_write(&opened, &factory, &inputs->cwd_write, &name, 1, name.length - 1);
    assert(opened.tag == 0 && factory.words[0] == 0);
    wf__body_close_directory_write(&closed, &factory, &opened.ok.value);
    check_close(&closed);
    assert(factory.words[0] == 1);
#if defined(_WIN32)
    assert(fopen_s(&fixture, "ordinary-subdir-file", "wb") == 0);
#else
    fixture = fopen("ordinary-subdir-file", "wb");
#endif
    assert(fixture != NULL && fclose(fixture) == 0);
    open_directory_write(&opened, &factory, &inputs->cwd_write, &file_name, 0, file_name.length);
    assert(opened.tag == 1 && factory.words[0] == 1);
    assert(wf_unlink("ordinary-subdir-file") == 0);
#if defined(_WIN32)
    BOOLEAN linked = CreateSymbolicLinkW(wide_link, L"ordinary-subdir", 3u);
    if (!linked && GetLastError() == ERROR_INVALID_PARAMETER)
        linked = CreateSymbolicLinkW(wide_link, L"ordinary-subdir", 1u);
    assert(linked);
    DWORD handles_before = 0;
    assert(GetProcessHandleCount(GetCurrentProcess(), &handles_before));
#else
    assert(symlink("ordinary-subdir", link) == 0);
#endif
    open_directory_write(&opened, &factory, &inputs->cwd_write, &link_name, 0, link_name.length);
    assert(opened.tag == 1 && factory.words[0] == 1);
#if defined(_WIN32)
    for (unsigned i = 1; i < REFUSALS; i++) {
        open_directory_write(&opened, &factory, &inputs->cwd_write, &link_name, 0, link_name.length);
        assert(opened.tag == 1 && factory.words[0] == 1);
    }
    refusals_kept_no_handle(handles_before);
    assert(RemoveDirectoryW(wide_link));
#else
    assert(wf_unlink(link) == 0);
#endif
    assert(wf_rmdir("ordinary-subdir") == 0);
}

/* [PRE-2] each local offset equals the host C library's own answer for the
 * same second: `tm_gmtoff` from `localtime_r` on POSIX, and on Windows the
 * `_localtime64_s` date and time read back as UTC by `_mkgmtime64`. The
 * seconds are 2026-01-15T12:00Z, 2026-07-01T12:00Z and the second before
 * 1969-10-26T06:00Z, when New York left daylight saving time; the last is
 * reached from one nanosecond before that boundary, so truncating instead
 * of flooring converts the boundary second and disagrees in New York. */
static void local_offset_probe(wf_inputs *inputs) {
#if defined(_WIN32)
    static const char *const zones[] = {"UTC0", "CST-8", "EST5EDT"};
#else
    /* The last is a POSIX rule a full day and 3599 seconds east of UTC,
     * which glibc and macOS accept; its offset is out of the reported
     * range, so the reading must be None. */
    static const char *const zones[] = {"UTC", "Asia/Shanghai", "America/New_York", "XXX-24:59:59"};
#endif
    static const int64_t seconds[] = {INT64_C(1768478400), INT64_C(1782907200), INT64_C(-5767201)};
    static const int64_t instants[] = {
        INT64_C(1768478400000000000), INT64_C(1782907200000000000), INT64_C(-5767200000000001)};
    char previous[256];
    int had_previous = 0;
#if defined(_WIN32)
    char *saved = NULL;
    size_t saved_size = 0;
    assert(_dupenv_s(&saved, &saved_size, "TZ") == 0);
#else
    const char *saved = getenv("TZ");
#endif
    if (saved != NULL) {
        size_t length = strlen(saved);
        assert(length < sizeof(previous));
        memcpy(previous, saved, length + 1);
        had_previous = 1;
    }
#if defined(_WIN32)
    free(saved);
#endif
    for (size_t zone = 0; zone < sizeof(zones) / sizeof(zones[0]); zone++) {
#if defined(_WIN32)
        assert(_putenv_s("TZ", zones[zone]) == 0);
        _tzset();
#else
        assert(setenv("TZ", zones[zone], 1) == 0);
        tzset();
#endif
        for (size_t index = 0; index < sizeof(seconds) / sizeof(seconds[0]); index++) {
            struct tm local;
            wf_optional_i64 offset;
            int converted;
            int64_t expected = 0;
#if defined(_WIN32)
            __time64_t moment = (__time64_t)seconds[index];
            converted = _localtime64_s(&local, &moment) == 0;
            if (converted) expected = (int64_t)_mkgmtime64(&local) - seconds[index];
#else
            time_t moment = (time_t)seconds[index];
            converted = localtime_r(&moment, &local) != NULL;
            if (converted) expected = (int64_t)local.tm_gmtoff;
#endif
            wf__body_local_offset_seconds(&offset, &inputs->wall_clock, instants[index]);
#if !defined(_WIN32)
            if (zone == 3) assert(converted && expected == INT64_C(89999));
#endif
            if (converted && expected > -INT64_C(86400) && expected < INT64_C(86400)) {
                assert(offset.tag == WF_OPTION_SOME);
                assert(offset.value == expected);
            } else {
                assert(offset.tag != WF_OPTION_SOME);
            }
        }
    }
#if defined(_WIN32)
    assert(_putenv_s("TZ", had_previous ? previous : "") == 0);
    _tzset();
#else
    if (had_previous) assert(setenv("TZ", previous, 1) == 0);
    else assert(unsetenv("TZ") == 0);
    tzset();
#endif
}

#if !defined(_WIN32)
/* c(n) of [PRE-2], restated for the probe. */
static uint64_t probe_limit_credits(uint64_t soft) {
    uint64_t bounded = soft > (UINT64_C(1) << 20) ? (UINT64_C(1) << 20) : soft;
    return bounded > 64 ? bounded - 64 : 0;
}

/* The limits getrlimit reports now, unlimited read as 2^64 - 1. */
static void probe_limits_now(uint64_t *soft, uint64_t *hard) {
    struct rlimit now;
    assert(getrlimit(RLIMIT_NOFILE, &now) == 0);
    *soft = now.rlim_cur == RLIM_INFINITY ? UINT64_MAX : (uint64_t)now.rlim_cur;
    *hard = now.rlim_max == RLIM_INFINITY ? UINT64_MAX : (uint64_t)now.rlim_max;
}
#endif

/* [PRE-2] the open-files limit. On POSIX a reading equals getrlimit's; a
 * raise above the hard limit is the host's refusal, which Linux and macOS
 * give as InvalidInput carrying EINVAL, with origin 11, leaving the limits
 * and the budget alone; a raise to at most the soft limit changes nothing;
 * and a successful raise reports the limits getrlimit reads after it and
 * adds the credits of the soft limit the host then holds, so a raise from
 * 128 to 256 adds c(256) - c(128) = 128 credits to the invocation's budget.
 * Under an unlimited hard limit a finite request of 2^63, which a host
 * whose RLIM_INFINITY is 2^63 - 1 sets as unlimited, is either refused with
 * nothing changed or reports what the host then holds. Every other host
 * answers Unsupported. */
static void open_files_probe(wf_inputs *inputs) {
    wf_limit_result outcome;
#if defined(_WIN32)
    wf__body_open_files_limit(&outcome, &inputs->handles);
    assert(outcome.tag == 1 && outcome.err.error.tag == WF_IO_UNSUPPORTED);
    assert(outcome.err.error.code == 0 && outcome.err.error.origin == 0);
    wf__body_raise_open_files_limit(&outcome, &inputs->handles, 100u);
    assert(outcome.tag == 1 && outcome.err.error.tag == WF_IO_UNSUPPORTED);
    assert(outcome.err.error.code == 0 && outcome.err.error.origin == 0);
#else
    struct rlimit saved;
    uint64_t before, soft, hard;
    assert(getrlimit(RLIMIT_NOFILE, &saved) == 0);
    wf__body_open_files_limit(&outcome, &inputs->handles);
    assert(outcome.tag == 0);
    assert(outcome.ok.value.soft == (saved.rlim_cur == RLIM_INFINITY ? UINT64_MAX : (uint64_t)saved.rlim_cur));
    assert(outcome.ok.value.hard == (saved.rlim_max == RLIM_INFINITY ? UINT64_MAX : (uint64_t)saved.rlim_max));
    if (saved.rlim_max != RLIM_INFINITY) {
        before = WF_PROBE_INPUT_BUDGET;
        wf__body_raise_open_files_limit(&outcome, &inputs->handles, (uint64_t)saved.rlim_max + 1u);
        assert(outcome.tag == 1 && outcome.err.error.tag == WF_IO_INVALID_INPUT);
        assert(outcome.err.error.code == (uint32_t)EINVAL && outcome.err.error.origin == 11);
        assert(WF_PROBE_INPUT_BUDGET == before);
        probe_limits_now(&soft, &hard);
        assert(soft == (saved.rlim_cur == RLIM_INFINITY ? UINT64_MAX : (uint64_t)saved.rlim_cur));
        assert(hard == (uint64_t)saved.rlim_max);
    } else if (saved.rlim_cur != RLIM_INFINITY && (uint64_t)saved.rlim_cur < (UINT64_C(1) << 63)) {
        uint64_t old_soft = (uint64_t)saved.rlim_cur;
        before = WF_PROBE_INPUT_BUDGET;
        wf__body_raise_open_files_limit(&outcome, &inputs->handles, UINT64_C(1) << 63);
        probe_limits_now(&soft, &hard);
        if (outcome.tag == 0) {
            assert(outcome.ok.value.soft == soft && outcome.ok.value.hard == hard);
            assert(WF_PROBE_INPUT_BUDGET - before ==
                   probe_limit_credits(soft) - probe_limit_credits(old_soft));
            WF_PROBE_INPUT_BUDGET = before;
            assert(setrlimit(RLIMIT_NOFILE, &saved) == 0);
        } else {
            assert(outcome.err.error.origin == 11 && outcome.err.error.code != 0);
            assert(soft == old_soft && hard == UINT64_MAX);
            assert(WF_PROBE_INPUT_BUDGET == before);
        }
    }
    if (saved.rlim_cur != RLIM_INFINITY && saved.rlim_cur >= 256) {
        struct rlimit lowered = saved;
        lowered.rlim_cur = 128;
        assert(setrlimit(RLIMIT_NOFILE, &lowered) == 0);
        before = WF_PROBE_INPUT_BUDGET;
        wf__body_raise_open_files_limit(&outcome, &inputs->handles, 100u);
        assert(outcome.tag == 0 && outcome.ok.value.soft == 128u);
        assert(WF_PROBE_INPUT_BUDGET == before);
        wf__body_raise_open_files_limit(&outcome, &inputs->handles, 256u);
        probe_limits_now(&soft, &hard);
        assert(outcome.tag == 0 && outcome.ok.value.soft == 256u && soft == 256u);
        assert(outcome.ok.value.hard == hard);
        assert(WF_PROBE_INPUT_BUDGET == before + 128u);
        WF_PROBE_INPUT_BUDGET -= 128u;
        assert(setrlimit(RLIMIT_NOFILE, &saved) == 0);
    }
#endif
}

/* [PRE-2] two reads through one clock do not go back, a sleep outside every
 * context lasts until its deadline, and every instant operation is total. */
static void time_probe(wf_inputs *inputs) {
    wf_instant first, second, deadline, later, latest;
    wf_sleep_result slept;
    wf__body_now(&first, &inputs->clock);
    wf__body_now(&second, &inputs->clock);
    assert(wf__body_nanoseconds_from(&second, &first) == 0);
    wf__body_instant_after(&deadline, &second, 2000000u);
    assert(!wf__body_instant_reached(&deadline, &second));
    wf__body_sleep_until(&slept, &deadline, &wf_probe_never);
    assert(slept.tag == 0);
    wf__body_now(&later, &inputs->clock);
    assert(wf__body_instant_reached(&deadline, &later));
    assert(wf__body_nanoseconds_from(&second, &later) >= 2000000u);
    wf__body_instant_after(&latest, &later, UINT64_MAX);
    assert(latest.ticks == UINT64_MAX);
    wf__body_instant_after(&latest, &latest, 1u);
    assert(latest.ticks == UINT64_MAX);
    assert(!wf__body_instant_reached(&latest, &later));
    /* PRE-2 gives the two comparisons bodies: `instant.ticks >= deadline.ticks`
     * and `later.ticks -sat earlier.ticks`. */
    {
        static const uint64_t ends[] = {0, 1, UINT64_MAX - 1u, UINT64_MAX};
        for (size_t i = 0; i < sizeof ends / sizeof *ends; i++) {
            for (size_t j = 0; j < sizeof ends / sizeof *ends; j++) {
                first.ticks = ends[i];
                second.ticks = ends[j];
                assert(wf__body_instant_reached(&first, &second) == (ends[j] >= ends[i]));
                assert(wf__body_nanoseconds_from(&first, &second) ==
                       (ends[j] > ends[i] ? ends[j] - ends[i] : 0));
            }
        }
    }
    /* 2020-01-01T00:00:00Z. */
    assert(wf__body_unix_nanoseconds(&inputs->wall_clock) > INT64_C(1577836800000000000));
    /* [PRE-2] the invocation's process identifier is the host's. */
    assert(inputs->process_id.tag == WF_OPTION_SOME);
    assert(inputs->process_id.value == (uint64_t)wf_pid());
    local_offset_probe(inputs);
    open_files_probe(inputs);
}

typedef void (*wf_probe_stop_open)(wf_open_result *, wf_value *, const wf_value *);
typedef void (*wf_probe_stop_next)(wf_stop_result *, wf_value *, wf_value *, const wf_deadline *, const wf_cancel_handle *);
typedef void (*wf_probe_stop_close)(wf_close_result *, wf_value *, const wf_value *);
extern void wf_test_public_stop_listen(wf_open_result *, wf_value *, const wf_value *);
extern void wf_test_public_stop_next(wf_stop_result *, wf_value *, wf_value *, const wf_deadline *, const wf_cancel_handle *);
extern void wf_test_public_close_stop_listener(wf_close_result *, wf_value *, const wf_value *);

#if defined(__linux__)
#include <signal.h>
static void stop_mask_thread(void *opaque) {
    _Atomic unsigned *done = opaque;
    sigset_t mask;
    assert(pthread_sigmask(SIG_BLOCK, NULL, &mask) == 0);
    assert(sigismember(&mask, SIGINT) == 1 && sigismember(&mask, SIGTERM) == 1);
    atomic_store_explicit(done, 1u, memory_order_release);
}
static void stop_mask_probe(void) {
    wf_prim_thread thread;
    _Atomic unsigned done = 0;
    assert(wf_prim_thread_start(&thread, stop_mask_thread, &done, 0) == 0);
    while (!atomic_load_explicit(&done, memory_order_acquire)) wf_prim_yield();
}
#endif

#if defined(_WIN32)
typedef struct {
    DWORD event;
    _Atomic unsigned returned;
} stop_handler_call;
static void stop_handler_thread(void *opaque) {
    stop_handler_call *call = opaque;
    assert(wf__stop_console_handler(call->event));
    atomic_store_explicit(&call->returned, 1u, memory_order_release);
}
#endif

/* The real-host program test checks the observer. These native publications
 * separate the queue's guarantees from host coalescing: a FIFO must retain
 * more than a small fixed capacity, and deadline cancellation must not eat
 * the next input. Both the public WF ABI and the C body get the same oracle. */
static void stop_probe(wf_inputs *inputs, wf_probe_stop_open open_listener,
                       wf_probe_stop_next next, wf_probe_stop_close close_listener) {
#if defined(_WIN32)
    if (GetConsoleCP() == 0) assert(AllocConsole());
#endif
    wf_value factory = {{0, 0, 0, 0}};
    wf_open_result opened, duplicate;
    wf_stop_result received;
    wf_close_result closed;
    wf_deadline expired;
    memset(&expired, 0, sizeof(expired));
    expired.tag = WF_OPTION_SOME;
    expired.value.ticks = 1;
    open_listener(&opened, &factory, &inputs->stops);
    assert(opened.tag == 1 && opened.err.error.tag == WF_IO_RESOURCE_EXHAUSTED);
    factory.words[0] = 1;
#if defined(__linux__)
    stop_mask_probe();
#endif
    open_listener(&opened, &factory, &inputs->stops);
    assert(opened.tag == 0 && factory.words[0] == 0);
    open_listener(&duplicate, &factory, &inputs->stops);
    assert(duplicate.tag == 1 && duplicate.err.error.tag == WF_IO_RESOURCE_BUSY);
    assert(factory.words[0] == 0);
#if defined(__linux__)
    stop_mask_probe();
#endif
    for (unsigned index = 0; index < 1025; ++index) wf__stop_observe(index % 2);
    for (unsigned index = 0; index < 1025; ++index) {
        /* An already-produced request wins even against an expired deadline. */
        next(&received, &factory, &opened.ok.value, &expired, &wf_probe_never);
        assert(received.tag == 0 && received.ok.value == index % 2);
    }
    next(&received, &factory, &opened.ok.value, &expired, &wf_probe_never);
    assert(received.tag == 1 && received.err.error.tag == WF_IO_DEADLINE_PASSED);
    wf_completion_record pending;
    wf__completion_stop_next_submit(&pending);
    assert(wf__completion_pending(&pending));
    wf__stop_observe(1);
    int64_t kind;
    int error;
    wf__completion_file_join(&pending, &kind, &error);
    assert(kind == 1 && error == 0);
    wf__completion_stop_next_submit(&pending);
    assert(wf__completion_pending(&pending));
    atomic_store_explicit(&pending.deadline, WF_COMPLETION_DEADLINE_FIRED, memory_order_release);
    wf__stop_cancel(&pending);
    wf__stop_observe(0);
    wf__completion_file_join(&pending, &kind, &error);
    assert(kind == -1 && wf__completion_deadline_passed(&pending));
    next(&received, &factory, &opened.ok.value, NULL, &wf_probe_never);
    assert(received.tag == 0 && received.ok.value == 0);
    wf__stop_observe(1);
    close_listener(&closed, &factory, &opened.ok.value);
    assert(closed.tag == 0 && factory.words[0] == 1);
    open_listener(&opened, &factory, &inputs->stops);
    assert(opened.tag == 0);
    next(&received, &factory, &opened.ok.value, &expired, &wf_probe_never);
    assert(received.tag == 1 && received.err.error.tag == WF_IO_DEADLINE_PASSED);
#if defined(_WIN32)
    /* Exercise the actual callback's lifetime, independently of Windows'
     * machine shutdown. Each held kind must publish before returning and a
     * close/reopen must release the old generation. The host grace timeout
     * itself remains Microsoft's guarantee, not something a test imposes. */
    for (unsigned index = 0; index < 3; ++index) {
        static const DWORD events[] = {CTRL_CLOSE_EVENT, CTRL_LOGOFF_EVENT, CTRL_SHUTDOWN_EVENT};
        stop_handler_call call;
        wf_prim_thread thread;
        call.event = events[index];
        atomic_init(&call.returned, 0);
        assert(wf_prim_thread_start(&thread, stop_handler_thread, &call, 0) == 0);
        next(&received, &factory, &opened.ok.value, NULL, &wf_probe_never);
        assert(received.tag == 0 && received.ok.value == 1);
        assert(atomic_load_explicit(&call.returned, memory_order_acquire) == 0);
        close_listener(&closed, &factory, &opened.ok.value);
        assert(closed.tag == 0);
        open_listener(&opened, &factory, &inputs->stops);
        assert(opened.tag == 0);
        while (!atomic_load_explicit(&call.returned, memory_order_acquire)) wf_prim_yield();
    }
    assert(wf__stop_console_handler(CTRL_C_EVENT));
    next(&received, &factory, &opened.ok.value, NULL, &wf_probe_never);
    assert(received.tag == 0 && received.ok.value == 0);
    assert(wf__stop_console_handler(CTRL_BREAK_EVENT));
    next(&received, &factory, &opened.ok.value, NULL, &wf_probe_never);
    assert(received.tag == 0 && received.ok.value == 1);
#endif
    close_listener(&closed, &factory, &opened.ok.value);
    assert(closed.tag == 0 && factory.words[0] == 1);
}

/* One logical selection can share the main runtime harness without making
 * memory-only text checks initialize I/O, threads or scratch fixtures. */
int wf_ordinary_values_tests(const char *scratch, const char *group) {
    int all = strcmp(group, "all") == 0;
    int text = all || strcmp(group, "text") == 0;
    int files = all || strcmp(group, "file") == 0;
    int directory = all || strcmp(group, "directory") == 0;
    int tcp = all || strcmp(group, "tcp") == 0;
    assert(text || files || directory || tcp);
    if (text) {
        text_probe();
        description_probe(wf__body_error_copy_description);
        description_probe(wf_test_public_error_copy_description);
        class_description_probe(wf__body_error_copy_class_description);
        class_description_probe(wf_test_public_error_copy_class_description);
        puts("ordinary text: PASS");
    }
    if (!files && !directory && !tcp) return 0;
    char previous[4096], fixture[64];
    assert(wf_getcwd(previous, sizeof(previous)) != NULL);
    assert(wf_chdir(scratch) == 0);
    assert(snprintf(fixture, sizeof(fixture), "ordinary-fixture-%lu", (unsigned long)wf_pid()) > 0);
    assert(wf_mkdir(fixture) == 0 && wf_chdir(fixture) == 0);
    wf_inputs inputs;
    wf_close_result closed;
    assert(wf__ordinary_inputs(&inputs, 0, NULL));
    wf__body_cancel_never(&wf_probe_never);
    assert(inputs.handles.words[2] != 0 && *(uint64_t *)(uintptr_t)inputs.handles.words[2] >= 8);
    {
        /* [PRE-2] a shared factory names the same budget: an acquisition
         * through it spends a credit of the invocation factory's budget, and
         * a close through the invocation factory returns it. */
        uint64_t *budget = (uint64_t *)(uintptr_t)inputs.handles.words[2];
        uint64_t before = *budget;
        wf_value shared;
        wf_open_result listing;
        wf__body_factory_share(&shared, &inputs.handles);
        assert(shared.words[2] == inputs.handles.words[2]);
        wf__body_open_directory_source(&listing, &shared, &inputs.cwd_read);
        assert(listing.tag == 0 && *budget == before - 1);
        wf__body_close_directory_source(&closed, &inputs.handles, &listing.ok.value);
        assert(closed.tag == 0 && *budget == before);
    }
    if (files) { wf_test_guard_phase("ordinary file/credits"); file_probe(&inputs, wf__body_open_file, wf__body_read_at); file_probe(&inputs, wf_test_public_open, wf_test_public_read); puts("ordinary file/credits public+body: PASS"); }
    if (files) {
        wf_test_guard_phase("ordinary stop requests public+body");
        stop_probe(&inputs, wf__body_stop_listen, wf__body_stop_next, wf__body_close_stop_listener);
        stop_probe(&inputs, wf_test_public_stop_listen, wf_test_public_stop_next, wf_test_public_close_stop_listener);
        puts("ordinary stop requests public+body: PASS");
    }
    if (files) { wf_test_guard_phase("ordinary append/sync/truncate/clock"); append_probe(&inputs); replacement_probe(&inputs); time_probe(&inputs); puts("ordinary append/sync/truncate/clock: PASS"); }
    if (files) {
        wf_test_guard_phase("ordinary exclusive create/links/credits public+body");
        create_new_probe(&inputs, wf__body_create_new_file);
        create_new_probe(&inputs, wf_test_public_create_new_file);
        puts("ordinary exclusive create/links/credits public+body: PASS");
    }
    if (directory) {
        wf_test_guard_phase("ordinary subdirectory/credits public+body");
        subdirectory_probe(&inputs, wf__body_open_directory_write);
        subdirectory_probe(&inputs, wf_test_public_open_directory_write);
        puts("ordinary subdirectory/credits public+body: PASS");
    }
    if (directory) { wf_test_guard_phase("ordinary directory/cursors"); directory_probe(&inputs); puts("ordinary directory/cursors: PASS"); }
#if defined(_WIN32)
    if (directory) {
        wf_test_guard_phase("ordinary saved directory/native names/reparse");
        windows_namespace_probe(&inputs);
        puts("ordinary saved directory/native names/reparse: PASS");
    }
    if (directory) {
        wf_test_guard_phase("ordinary unpaired surrogate names");
        windows_surrogate_name_probe(&inputs);
        puts("ordinary unpaired surrogate names: PASS");
    }
#endif
    if (tcp) {
        wf_test_guard_phase("ordinary TCP crossed halves/addresses/concurrent close/credits");
        assert(wf_prim_wait_init(&half_close.wait) == 0);
        atomic_store(&half_close_initialized, 1);
        tcp_probe(&inputs);
        address_probe(&inputs);
        concurrent_half_close_probe(&inputs, 1);
        concurrent_half_close_probe(&inputs, 0);
        atomic_store(&half_close_initialized, 0);
        wf_prim_wait_destroy(&half_close.wait);
        puts("ordinary TCP crossed halves/addresses/concurrent close/credits: PASS");
    }
    wf__body_close_directory_write(&closed, &inputs.handles, &inputs.cwd_write);
    check_close(&closed);
    wf__body_close_directory(&closed, &inputs.handles, &inputs.cwd_read);
    check_close(&closed);
    assert(wf_chdir("..") == 0 && wf_rmdir(fixture) == 0);
    assert(wf_chdir(previous) == 0);
    wf__body_close_cancel_watch(&wf_probe_never);
    return 0;
}

#ifndef WF_ORDINARY_TEST_IN_HARNESS
int main(int argc, char **argv) {
    assert(argc == 2 || argc == 3);
    const char *group = argc == 3 ? argv[2] : "all";
    if (strcmp(group, "text") != 0) wf_test_guard_start(180);
    int result = wf_ordinary_values_tests(argv[1], group);
    wf_test_guard_finish();
    return result;
}
#endif
