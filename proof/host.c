/* POSIX process for the Lean run comparison. Keep the control pipes apart
 * from all three invocation streams. Native values stay in this process. */
#define _POSIX_C_SOURCE 200809L
#include "ordinary_values.h"
#include "completion/bridge.h"
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

static FILE *requests, *answers;
static wf_inputs inputs;
static char *line, *cursor;
static size_t capacity;

static void fail(const char *why) {
    fprintf(answers, "error %s\n", why);
    exit(1);
}

static char *word(void) {
    char *s = strtok_r(NULL, " \n", &cursor);
    if (!s) fail("missing operand");
    return s;
}

static uint64_t number(void) {
    char *s = word(), *end;
    errno = 0;
    uint64_t n = strtoull(s, &end, 10);
    if (errno || *end || *s == '-') fail("bad number");
    return n;
}

/* x prefixes even an empty byte string, so splitting never loses it. */
static unsigned digit(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    fail("bad hex");
    return 0;
}

static char *bytes(size_t *len) {
    const char *s = word();
    if (*s++ != 'x' || strlen(s) % 2) fail("bad bytes");
    size_t n = strlen(s) / 2;
    char *result = calloc(n + 1, 1);
    if (!result) fail("no byte storage");
    for (size_t i = 0; i < n; ++i)
        result[i] = (char)(digit(s[i*2]) * 16 + digit(s[i*2+1]));
    if (len) *len = n;
    else if (strlen(result) != n) fail("embedded nul");
    return result;
}

static void send_bytes(const unsigned char *p, size_t n) {
    fputc('x', answers);
    for (size_t i = 0; i < n; ++i) fprintf(answers, "%02x", p[i]);
}

static void redirect(int fd, int stream) {
    if (fd < 0 || dup2(fd, stream) < 0) fail("redirect");
    if (fd != stream) close(fd);
}

static int sink(const char *label) {
    if (!*label) return open("/dev/null", O_WRONLY);
    if (strchr(label, '/') || !strcmp(label, ".") || !strcmp(label, "..")) fail("bad sink");
    return open(label, O_WRONLY | O_CREAT | O_TRUNC | O_NOFOLLOW, 0600);
}

/* Populate the fresh invocation directory in manifest order. No parent
 * component may leave the directory, including through a fixture link. */
static void fixture(const char *kind) {
    char *path = bytes(NULL);
    if (!*path || *path == '/') fail("fixture path");
    int dir = open(".", O_RDONLY | O_DIRECTORY);
    char *part = path;
    for (;;) {
        char *slash = strchr(part, '/');
        if (slash) *slash = 0;
        if (!*part || !strcmp(part, ".") || !strcmp(part, "..")) fail("fixture component");
        if (!slash) break;
        if (mkdirat(dir, part, 0700) && errno != EEXIST) fail("fixture parent");
        int child = openat(dir, part, O_RDONLY | O_DIRECTORY | O_NOFOLLOW);
        if (child < 0) fail("fixture directory");
        close(dir);
        dir = child;
        part = slash + 1;
    }
    if (!strcmp(kind, "file")) {
        size_t n;
        char *data = bytes(&n);
        int fd = openat(dir, part, O_WRONLY | O_CREAT | O_TRUNC | O_NOFOLLOW, 0600);
        if (fd < 0 || write(fd, data, n) != (ssize_t)n || close(fd)) fail("fixture file");
        free(data);
    } else if (!strcmp(kind, "directory")) {
        if (mkdirat(dir, part, 0700) && errno != EEXIST) fail("fixture directory");
        int fd = openat(dir, part, O_RDONLY | O_DIRECTORY | O_NOFOLLOW);
        if (fd < 0) fail("not a directory");
        close(fd);
    } else if (!strcmp(kind, "link")) {
        char *target = bytes(NULL);
        if (symlinkat(target, dir, part)) fail("fixture link");
        free(target);
    } else fail("expected arrangement");
    close(dir);
    free(path);
    fputs("ready", answers);
}

static void begin(void) {
    char *out = bytes(NULL), *err = bytes(NULL);
    redirect(sink(out), STDOUT_FILENO);
    redirect(*out && !strcmp(out, err) ? dup(STDOUT_FILENO) : sink(err), STDERR_FILENO);
    free(out);
    free(err);
    size_t n;
    char *data = bytes(&n);
    FILE *in = tmpfile();
    if (!in || fwrite(data, 1, n, in) != n || fseek(in, 0, SEEK_SET)) fail("stdin");
    redirect(dup(fileno(in)), STDIN_FILENO);
    fclose(in);
    free(data);
    uint64_t count = number();
    if (!count || count > INT_MAX) fail("argument count");
    char **argv = calloc(count + 1, sizeof(*argv));
    if (!argv) fail("argv");
    for (size_t i = 0; i < count; ++i) argv[i] = bytes(NULL);
    if (!wf__ordinary_inputs(&inputs, (int)count, argv)) fail("ordinary inputs");
    fprintf(answers, "inputs %" PRIu64 " %" PRIu64, inputs.drivers, inputs.process_id.value);
}

static void io_error(wf_io_error e) {
    fprintf(answers, "io %u %u %u", e.tag, e.code, e.origin);
}

/* Native objects are addressed by invocation-local numbers. A close
 * consumes its entry even when the operation reports an error. */
enum kind { CLOSED, ADDRESS, LISTENER, RECEIVE, SEND, STRING, PATH, FILE_READ };
struct resource {
    uint64_t id;
    enum kind kind;
    wf_value value;
    struct resource *next;
};
static struct resource *objects;

static void retain(uint64_t id, enum kind kind, wf_value value) {
    struct resource *p = malloc(sizeof(*p));
    if (!p) fail("resource allocation");
    *p = (struct resource){id, kind, value, objects};
    objects = p;
}

static struct resource *lookup(enum kind kind) {
    uint64_t id = number();
    for (struct resource *p = objects; p; p = p->next)
        if (p->id == id && p->kind == kind) return p;
    fail("missing resource");
    return NULL;
}

static wf_deadline bound(void) {
    uint64_t present = number();
    if (present > 1) fail("deadline tag");
    return (wf_deadline){(uint8_t)present, {number()}};
}

static void opened(uint64_t id, enum kind kind, wf_open_result r) {
    if (r.tag) io_error(r.err.error);
    else {
        retain(id, kind, r.ok.value);
        fputs("opened", answers);
    }
}

/* A watched submission must use the running context's operation. A
 * previously fired watch completes in start, before any timer can park. */
struct wf_host_operation;
int wf__body_sleep_until_start(wf_sleep_result *, const wf_instant *,
                               const wf_cancel_handle *, struct wf_host_operation *);
void wf__body_sleep_until_finish(wf_sleep_result *, const wf_instant *,
                                 const wf_cancel_handle *, struct wf_host_operation *);

static void sleep_until(void) {
    wf_instant deadline = {number()};
    uint64_t fired = number();
    wf_cancel_handle watch;
    wf_sleep_result result;
    if (fired == 0) {
        wf__body_cancel_never(&watch);
        wf__body_sleep_until(&result, &deadline, &watch);
    } else if (fired == 1) {
        if (!wf__running_context()) wf__context_root_begin();
        watch.state = wf__cancel_new();
        if (!wf__shared_try_take(watch.state, 1)) fail("cancel state busy");
        wf__cancel_fire_held(watch.state);
        struct wf_host_operation *op = wf__context_operation();
        if (wf__body_sleep_until_start(&result, &deadline, &watch, op) != 1)
            fail("fired sleep did not complete");
        wf__body_sleep_until_finish(&result, &deadline, &watch, op);
    } else fail("bad cancellation flag");
    wf__body_close_cancel_watch(&watch);
    fputs(result.tag ? "cancelled" : "unit", answers);
}

/* Match the leaf order of TcpConnection and AcceptedConnection. */
static void connection(uint64_t id, wf_connection pair) {
    retain(id, RECEIVE, pair.receive);
    retain(id + 1, SEND, pair.send);
    fputs("connection", answers);
}

static void dispatch_native(const char *fn) {
    if (!strcmp(fn, "net.socket_address_v4")) {
        uint64_t id = number();
        uint8_t octets[4];
        for (int i = 0; i < 4; ++i) octets[i] = (uint8_t)number();
        wf_value address;
        wf__body_socket_address_v4(&address, octets[0], octets[1], octets[2], octets[3], (uint16_t)number());
        retain(id, ADDRESS, address);
        fputs("address", answers);
    } else if (!strcmp(fn, "net.socket_address_v6")) {
        uint64_t id = number();
        uint16_t g[8];
        for (int i = 0; i < 8; ++i) g[i] = (uint16_t)number();
        wf_value address;
        wf__body_socket_address_v6(&address, g[0], g[1], g[2], g[3], g[4], g[5], g[6], g[7],
                                   (uint16_t)number());
        retain(id, ADDRESS, address);
        fputs("address", answers);
    } else if (!strcmp(fn, "net.tcp_listen")) {
        uint64_t id = number();
        wf_open_result r;
        wf__body_tcp_listen(&r, &inputs.handles, &lookup(ADDRESS)->value);
        opened(id, LISTENER, r);
    } else if (!strcmp(fn, "net.socket_address_port")) {
        fprintf(answers, "port %u", (unsigned)wf__body_socket_address_port(&lookup(ADDRESS)->value));
    } else if (!strcmp(fn, "net.socket_address_ip")) {
        wf_ip_address ip;
        wf__body_socket_address_ip(&ip, &lookup(ADDRESS)->value);
        if (ip.tag == WF_IP_ADDRESS_V4) {
            fputs("ipv4", answers);
            for (int i = 0; i < 4; ++i) fprintf(answers, " %u", (unsigned)ip.v4.octets[i]);
        } else {
            fputs("ipv6", answers);
            for (int i = 0; i < 8; ++i) fprintf(answers, " %u", (unsigned)ip.v6.groups[i]);
        }
    } else if (!strcmp(fn, "net.listener_address") || !strcmp(fn, "net.local_address")) {
        uint64_t id = number();
        wf_open_result r;
        if (!strcmp(fn, "net.listener_address"))
            wf__body_listener_address(&r, &lookup(LISTENER)->value);
        else
            wf__body_local_address(&r, &lookup(RECEIVE)->value);
        if (r.tag) io_error(r.err.error);
        else {
            retain(id, ADDRESS, r.ok.value);
            fputs("endpoint", answers);
        }
    } else if (!strcmp(fn, "net.tcp_connect")) {
        uint64_t id = number();
        wf_value *address = &lookup(ADDRESS)->value;
        wf_deadline deadline = bound();
        wf_cancel_handle watch;
        wf__body_cancel_never(&watch);
        wf_connect_result r;
        wf__body_tcp_connect(&r, &inputs.handles, address, &deadline, &watch);
        wf__body_close_cancel_watch(&watch);
        if (r.tag) io_error(r.err.error);
        else connection(id, r.ok.value);
    } else if (!strcmp(fn, "net.tcp_accept")) {
        uint64_t id = number();
        wf_value *listener = &lookup(LISTENER)->value;
        wf_deadline deadline = bound();
        wf_cancel_handle watch;
        wf__body_cancel_never(&watch);
        wf_accept_result r;
        wf__body_tcp_accept(&r, &inputs.handles, listener, &deadline, &watch);
        wf__body_close_cancel_watch(&watch);
        if (r.tag) io_error(r.err.error);
        else {
            connection(id, r.ok.value.connection);
            retain(id + 2, ADDRESS, r.ok.value.peer);
            fputs(" peer", answers);
        }
    } else if (!strcmp(fn, "net.close_listener") || !strcmp(fn, "net.close_send") ||
               !strcmp(fn, "net.close_receive")) {
        enum kind kind = !strcmp(fn, "net.close_listener") ? LISTENER :
                         !strcmp(fn, "net.close_send") ? SEND : RECEIVE;
        struct resource *socket = lookup(kind);
        wf_close_result r;
        if (kind == LISTENER) wf__body_close_listener(&r, &inputs.handles, &socket->value);
        else if (kind == SEND) wf__body_close_send(&r, &inputs.handles, &socket->value);
        else wf__body_close_receive(&r, &inputs.handles, &socket->value);
        socket->kind = CLOSED;
        if (r.tag) io_error(r.err.error);
        else fputs("unit", answers);
    } else if (!strcmp(fn, "text.host_bytes_len")) {
        fprintf(answers, "number %" PRIu64, wf__body_host_bytes_len(&lookup(STRING)->value));
    } else if (!strcmp(fn, "text.host_utf8_len")) {
        wf_utf8_result r;
        wf__body_host_utf8_len(&r, &lookup(STRING)->value);
        if (r.tag) fputs("invalid", answers);
        else fprintf(answers, "progress %" PRIu64, r.value);
    } else if (!strcmp(fn, "text.host_copy_bytes") ||
               !strcmp(fn, "text.host_copy_name_bytes") ||
               !strcmp(fn, "text.host_copy_utf8")) {
        wf_value *value = &lookup(STRING)->value;
        uint64_t start = number();
        uint64_t end = number();
        if (start > end || end == SIZE_MAX) fail("copy window");
        unsigned char *data = calloc(end + 1, 1);
        if (!data) fail("copy allocation");
        wf_view destination = {data, end};
        wf_copy_result r;
        if (!strcmp(fn, "text.host_copy_bytes"))
            wf__body_host_copy_bytes(&r, value, &destination, start, end);
        else if (!strcmp(fn, "text.host_copy_name_bytes"))
            wf__body_host_copy_name_bytes(&r, value, &destination, start, end);
        else
            wf__body_host_copy_utf8(&r, value, &destination, start, end);
        if (!r.tag) {
            if (r.ok.value < start || r.ok.value > end) fail("copy endpoint");
            fprintf(answers, "read %" PRIu64 " ", r.ok.value);
            send_bytes(data + start, r.ok.value - start);
        } else if (r.err.error.tag) fputs("invalid-copy", answers);
        else fprintf(answers, "required %" PRIu64, r.err.error.required);
        free(data);
    } else if (!strcmp(fn, "fs.relative_path")) {
        uint64_t id = number();
        wf_value_result r;
        wf__body_relative_path(&r, &lookup(STRING)->value);
        if (r.tag) fputs("invalid", answers);
        else {
            retain(id, PATH, r.ok.value);
            fputs("path", answers);
        }
    } else if (!strcmp(fn, "fs.open_read")) {
        uint64_t id = number();
        wf_open_result r;
        wf__body_open_read(&r, &inputs.handles, &inputs.cwd_read, &lookup(PATH)->value);
        opened(id, FILE_READ, r);
    } else if (!strcmp(fn, "fs.close_read")) {
        struct resource *file = lookup(FILE_READ);
        wf_close_result r;
        wf__body_close_read(&r, &inputs.handles, &file->value);
        file->kind = CLOSED;
        if (r.tag) io_error(r.err.error);
        else fputs("unit", answers);
    } else if (!strcmp(fn, "fs.read_at") || !strcmp(fn, "io.read_next")) {
        const int stream = !strcmp(fn, "io.read_next");
        wf_value *file = stream ? &inputs.in : &lookup(FILE_READ)->value;
        uint64_t offset = stream ? 0 : number();
        uint64_t start = number();
        uint64_t end = number();
        if (start > end || end == SIZE_MAX) fail("read window");
        unsigned char *data = calloc(end + 1, 1);
        if (!data) fail("read allocation");
        wf_view destination = {data, end};
        wf_read_result r;
        if (stream) {
            wf_deadline deadline = bound();
            wf_cancel_handle watch = {wf__cancel_never()};
            wf__body_read_next(&r, &inputs.handles, file, &destination, start, end, &deadline, &watch);
            if (wf__shared_release(watch.state)) wf__shared_free(watch.state);
        } else {
            wf__body_read_at(&r, &inputs.handles, file, &destination, offset, start, end);
        }
        if (!r.tag) {
            if (r.ok.value < start || r.ok.value > end) fail("read endpoint");
            fprintf(answers, "read %" PRIu64 " ", r.ok.value);
            send_bytes(data + start, r.ok.value - start);
        } else if (r.err.error.tag) io_error(r.err.error.error);
        else fputs("eof", answers);
        free(data);
    } else if (!strcmp(fn, "io.write_once")) {
        uint64_t stream = number();
        if (stream > 1) fail("output stream");
        size_t n;
        char *data = bytes(&n);
        wf_view source = {data, n};
        uint64_t start = number();
        uint64_t end = number();
        if (start > end || end > n) fail("write window");
        wf_deadline deadline = bound();
        wf_cancel_handle watch = {wf__cancel_never()};
        wf_write_result r;
        wf__body_write_once(&r, &inputs.handles, stream ? &inputs.err : &inputs.out,
                            &source, start, end, &deadline, &watch);
        if (wf__shared_release(watch.state)) wf__shared_free(watch.state);
        free(data);
        if (r.tag) io_error(r.err.error);
        else fprintf(answers, "progress %" PRIu64, r.ok.value);
    } else fail("unsupported host request");
}

static void dispatch(const char *fn) {
    if (!strcmp(fn, "text.args_count")) {
        fprintf(answers, "number %" PRIu64, wf__body_args_count(&inputs.args));
    } else if (!strcmp(fn, "text.arg_get")) {
        wf_value_result r;
        uint64_t id = number();
        wf__body_arg_get(&r, &inputs.args, number());
        if (r.tag) {
            fputs("invalid", answers);
            return;
        }
        retain(id, STRING, r.ok.value);
        uint64_t n = wf__body_host_bytes_len(&r.ok.value);
        unsigned char *buf = calloc(n + 1, 1);
        if (!buf) fail("argument bytes");
        wf_view dest = {buf, n};
        wf_copy_result copy;
        wf__body_host_copy_bytes(&copy, &r.ok.value, &dest, 0, n);
        if (copy.tag || copy.ok.value != n) fail("argument copy");
        fputs("string ", answers);
        send_bytes(buf, n);
        free(buf);
    } else if (!strcmp(fn, "process.exit_share")) {
        /* Every copy refers to this invocation's one exit latch. */
        wf_value shared;
        wf__body_exit_share(&shared, &inputs.exit);
        fputs("exit-capability", answers);
    } else if (!strcmp(fn, "process.exit_status")) {
        wf_value status;
        uint64_t code = number();
        if (code > UINT8_MAX) fail("exit status");
        wf__body_exit_status(&status, (uint8_t)code);
        fprintf(answers, "status %u", wf__ordinary_exit_code(&status));
    } else if (!strcmp(fn, "fs.close_directory") || !strcmp(fn, "fs.close_directory_write")) {
        wf_close_result r;
        if (!strcmp(fn, "fs.close_directory"))
            wf__body_close_directory(&r, &inputs.handles, &inputs.cwd_read);
        else
            wf__body_close_directory_write(&r, &inputs.handles, &inputs.cwd_write);
        if (r.tag) io_error(r.err.error);
        else fputs("unit", answers);
    } else if (!strcmp(fn, "time.sleep_until")) {
        sleep_until();
    } else if (!strcmp(fn, "time.now")) {
        wf_instant value;
        wf__body_now(&value, &inputs.clock);
        fprintf(answers, "instant %" PRIu64, value.ticks);
    } else if (!strcmp(fn, "time.instant_after")) {
        wf_instant value, start = {number()};
        wf__body_instant_after(&value, &start, number());
        fprintf(answers, "instant %" PRIu64, value.ticks);
    } else dispatch_native(fn);
}

int wf__main_body(int argc, char **argv) {
    (void)argc;
    (void)argv;
    requests = fdopen(dup(STDIN_FILENO), "r");
    answers = fdopen(dup(STDOUT_FILENO), "w");
    if (!requests || !answers) return 1;
    int active = 0;
    while (getline(&line, &capacity, requests) >= 0) {
        char *fn = strtok_r(line, " \n", &cursor);
        if (!fn) fail("empty request");
        if (!strcmp(fn, "end")) return active ? 0 : 1;
        if (!active) {
            if (!strcmp(fn, "begin")) {
                begin();
                active = 1;
            } else fixture(fn);
        } else dispatch(fn);
        if (strtok_r(NULL, " \n", &cursor)) fail("extra operand");
        fputc('\n', answers);
        if (fflush(answers)) return 1;
    }
    return 1;
}

int wf__floor_run(int argc, char **argv);

int main(int argc, char **argv) {
    alarm(60);
    return wf__floor_run(argc, argv);
}
