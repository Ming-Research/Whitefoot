/* POSIX process for the Lean run comparison. Keep the control pipes apart
 * from all three invocation streams. Native values stay in this process. */
#define _POSIX_C_SOURCE 200809L
/* As in completion/cancel_test.c, drive the private ready queue with
 * the schedule chosen by the test. No test hooks in the runtime. */
#include "completion/bridge.c"
#include "ordinary_values.h"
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
static wf_value *active_factory;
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
enum kind { CLOSED, ADDRESS, LISTENER, RECEIVE, SEND, STRING, PATH, FILE_READ, FILE_WRITE, DIR_READ, DIR_WRITE, LISTING, FACTORY, STOP_LISTENER, WALL_CLOCK };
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

int wf__body_stop_next_start(wf_stop_result *, wf_value *, wf_value *, const wf_deadline *,
                             const wf_cancel_handle *, struct wf_host_operation *);
void wf__body_stop_next_finish(wf_stop_result *, wf_value *, wf_value *, const wf_deadline *,
                               const wf_cancel_handle *, struct wf_host_operation *);

int wf__body_tcp_accept_start(wf_accept_result *, wf_value *, wf_value *, const wf_deadline *,
                              const wf_cancel_handle *, struct wf_host_operation *);
void wf__body_tcp_accept_finish(wf_accept_result *, wf_value *, wf_value *, const wf_deadline *,
                                const wf_cancel_handle *, struct wf_host_operation *);
int wf__body_tcp_connect_start(wf_connect_result *, wf_value *, const wf_value *, const wf_deadline *,
                               const wf_cancel_handle *, struct wf_host_operation *);
void wf__body_tcp_connect_finish(wf_connect_result *, wf_value *, const wf_value *, const wf_deadline *,
                                 const wf_cancel_handle *, struct wf_host_operation *);
int wf__body_receive_next_start(wf_read_result *, wf_value *, wf_view *, uint64_t, uint64_t,
                                const wf_deadline *, const wf_cancel_handle *, struct wf_host_operation *);
void wf__body_receive_next_finish(wf_read_result *, wf_value *, wf_view *, uint64_t, uint64_t,
                                  const wf_deadline *, const wf_cancel_handle *, struct wf_host_operation *);
int wf__body_send_once_start(wf_write_result *, wf_value *, const wf_view *, uint64_t, uint64_t,
                             const wf_deadline *, const wf_cancel_handle *, struct wf_host_operation *);
void wf__body_send_once_finish(wf_write_result *, wf_value *, const wf_view *, uint64_t, uint64_t,
                               const wf_deadline *, const wf_cancel_handle *, struct wf_host_operation *);

/* Match the leaf order of TcpConnection and AcceptedConnection. */
static void connection(uint64_t id, wf_connection pair) {
    retain(id, RECEIVE, pair.receive);
    retain(id + 1, SEND, pair.send);
    fputs("connection", answers);
}

/* Zero selects the initial directory. Other directory arguments encode
 * an invocation-local identity plus one, independently of its kind. */
static wf_value *directory(enum kind kind, int consume) {
    uint64_t key = number();
    if (!key) return kind == DIR_READ ? &inputs.cwd_read : &inputs.cwd_write;
    for (struct resource *p = objects; p; p = p->next) {
        if (p->id == key - 1 && p->kind == kind) {
            if (consume) p->kind = CLOSED;
            return &p->value;
        }
    }
    fail("missing directory");
    return NULL;
}

struct slice { wf_view view; uint64_t start, end; };

static struct slice slice(void) {
    size_t n;
    char *buf = bytes(&n);
    uint64_t start = number();
    uint64_t end = number();
    if (start > end || end > n) fail("bad byte range");
    return (struct slice){{buf, n}, start, end};
}

/* The bytes read into a window, from its start to the endpoint reported. */
static void read_answer(const wf_read_result *r, const wf_view *to, uint64_t start, uint64_t end) {
    if (!r->tag) {
        if (r->ok.value < start || r->ok.value > end) fail("read endpoint");
        fprintf(answers, "read %" PRIu64 " ", r->ok.value);
        send_bytes((const unsigned char *)to->data + start, r->ok.value - start);
    } else if (r->err.error.tag) io_error(r->err.error.error);
    else fputs("eof", answers);
}

enum wait_kind { SLEEP, STOP, ACCEPT, CONNECT, RECEIVE_BYTES, SEND_BYTES };
struct watched_wait {
    wf_context context;
    uint64_t id;
    enum wait_kind kind;
    int started; /* what the start returned: zero when it gave the result */
    wf_instant deadline;
    wf_cancel_handle watch;
    wf_value *object, *factory;
    wf_deadline bound;
    struct slice bytes;
    union {
        wf_sleep_result sleep;
        wf_stop_result stop;
        wf_accept_result accept;
        wf_connect_result connect;
        wf_read_result read;
        wf_write_result write;
    } result;
    struct watched_wait *next;
};
static struct watched_wait *watched_waits;

static void fire_wait(struct watched_wait *s) {
    if (!wf__shared_try_take(s->watch.state, 1)) fail("cancel state busy");
    wf__cancel_fire_held(s->watch.state);
}

static int start_wait(struct watched_wait *s, struct wf_host_operation *op) {
    struct slice *b = &s->bytes;
    switch (s->kind) {
    case SLEEP: return wf__body_sleep_until_start(&s->result.sleep, &s->deadline, &s->watch, op);
    case STOP: return wf__body_stop_next_start(&s->result.stop, s->factory, s->object, &s->bound, &s->watch, op);
    case ACCEPT: return wf__body_tcp_accept_start(&s->result.accept, s->factory, s->object, &s->bound, &s->watch, op);
    case CONNECT: return wf__body_tcp_connect_start(&s->result.connect, s->factory, s->object, &s->bound, &s->watch, op);
    case RECEIVE_BYTES: return wf__body_receive_next_start(&s->result.read, s->object, &b->view, b->start, b->end, &s->bound, &s->watch, op);
    case SEND_BYTES: return wf__body_send_once_start(&s->result.write, s->object, &b->view, b->start, b->end, &s->bound, &s->watch, op);
    }
    fail("unknown wait");
    return 0;
}

static void finish_wait(struct watched_wait *s, struct wf_host_operation *op) {
    struct slice *b = &s->bytes;
    switch (s->kind) {
    case SLEEP: wf__body_sleep_until_finish(&s->result.sleep, &s->deadline, &s->watch, op); break;
    case STOP: wf__body_stop_next_finish(&s->result.stop, s->factory, s->object, &s->bound, &s->watch, op); break;
    case ACCEPT: wf__body_tcp_accept_finish(&s->result.accept, s->factory, s->object, &s->bound, &s->watch, op); break;
    case CONNECT: wf__body_tcp_connect_finish(&s->result.connect, s->factory, s->object, &s->bound, &s->watch, op); break;
    case RECEIVE_BYTES: wf__body_receive_next_finish(&s->result.read, s->object, &b->view, b->start, b->end, &s->bound, &s->watch, op); break;
    case SEND_BYTES: wf__body_send_once_finish(&s->result.write, s->object, &b->view, b->start, b->end, &s->bound, &s->watch, op); break;
    }
}

static void wait_answer(struct watched_wait *s) {
    switch (s->kind) {
    case SLEEP:
        fputs(s->result.sleep.tag ? "cancelled" : "unit", answers);
        break;
    case STOP:
        if (s->result.stop.tag) io_error(s->result.stop.err.error);
        else fprintf(answers, "stop %u", s->result.stop.ok.value);
        break;
    case ACCEPT:
        if (s->result.accept.tag) io_error(s->result.accept.err.error);
        else {
            connection(s->id, s->result.accept.ok.value.connection);
            retain(s->id + 2, ADDRESS, s->result.accept.ok.value.peer);
            fputs(" peer", answers);
        }
        break;
    case CONNECT:
        if (s->result.connect.tag) io_error(s->result.connect.err.error);
        else connection(s->id, s->result.connect.ok.value);
        break;
    case RECEIVE_BYTES:
        read_answer(&s->result.read, &s->bytes.view, s->bytes.start, s->bytes.end);
        break;
    case SEND_BYTES:
        if (s->result.write.tag) io_error(s->result.write.err.error);
        else fprintf(answers, "progress %" PRIu64, s->result.write.ok.value);
        break;
    }
}

static void submit_wait(enum wait_kind kind) {
    if (!wf__running_context()) wf__context_root_begin();
    struct watched_wait *s = calloc(1, sizeof(*s));
    if (!s) fail("wait storage");
    s->id = number();
    s->kind = kind;
    s->factory = active_factory;
    if (kind == SLEEP) s->deadline.ticks = number();
    else {
        static const enum kind owner[] = {CLOSED, STOP_LISTENER, LISTENER, ADDRESS, RECEIVE, SEND};
        s->object = &lookup(owner[kind])->value;
        if (kind == SEND_BYTES) s->bytes = slice();
        if (kind == RECEIVE_BYTES) {
            uint64_t start = number();
            uint64_t end = number();
            if (start > end || end == SIZE_MAX) fail("read window");
            void *data = calloc(end + 1, 1);
            if (!data) fail("read allocation");
            s->bytes = (struct slice){{data, end}, start, end};
        }
        s->bound = bound();
    }
    s->watch.state = wf__cancel_new();
    if (number()) fire_wait(s);
    s->next = watched_waits;
    watched_waits = s;
    s->context.driver = &wf_driver_root;
    wf_context_current = &s->context;
    struct wf_host_operation *op = wf__context_operation();
    s->started = start_wait(s, op);
    if (s->started == 2) wf__context_wait(op, s);
    wf_context_current = &wf_context_root;
    if (s->context.record) wf_context_adopt_wait(&wf_driver_root, &s->context);
    else wf_context_ready(&s->context);
    fputs("waiting", answers);
}

static void take_wait(void) {
    if (!watched_waits) fail("no pending wait");
    wf_context_current = NULL;
    wf_context *ready;
    for (;;) {
        uint64_t epoch = wf_completion_wake_epoch(wf_driver_root.runtime);
        wf_driver_reap(&wf_driver_root, WF_REAP_WITH_FILE_WORK);
        ready = wf_run_take(&wf_driver_root);
        if (ready) break;
        wf_bridge_park(epoch, wf_timer_wait_ms(&wf_driver_root));
    }
    struct watched_wait **link = &watched_waits;
    while (*link && &(*link)->context != ready) link = &(*link)->next;
    if (!*link) fail("unknown wait");
    struct watched_wait *s = *link;
    *link = s->next;
    wf_context_current = ready;
    fprintf(answers, "%" PRIu64 " ", s->id);
    if (s->started) finish_wait(s, wf__context_operation());
    wait_answer(s);
    wf_context_current = &wf_context_root;
    wf__body_close_cancel_watch(&s->watch);
    free(s->bytes.view.data);
    free(s);
}

static void host_path(const char *fn) {
    if (inputs.host_paths.tag != WF_OPTION_SOME) fail("no host paths");
    wf_value *factory = active_factory, *paths = &inputs.host_paths.value;
    uint64_t id = number();
    wf_value *base = directory(DIR_READ, 0);
    wf_open_result single;
    wf_directory_result pair;
    enum { OPEN_FILE, OPEN_READ_DIR, OPEN_PAIR } result = OPEN_FILE;
    if (strstr(fn, "_bytes")) {
        struct slice a = slice();
        uint64_t encoding = number();
        if (encoding > 1) fail("path encoding");
        if (!strcmp(fn, "fs.open_host_read_bytes")) {
            wf__body_open_host_read_bytes(&single, factory, paths, base, &a.view, a.start, a.end, encoding);
        } else if (!strcmp(fn, "fs.open_host_directory_read_bytes")) {
            result = OPEN_READ_DIR;
            wf__body_open_host_directory_read_bytes(&single, factory, paths, base, &a.view, a.start, a.end, encoding);
        } else if (!strcmp(fn, "fs.open_host_directory_bytes")) {
            result = OPEN_PAIR;
            wf__body_open_host_directory_bytes(&pair, factory, paths, base, &a.view, a.start, a.end, encoding);
        } else fail("unsupported host request");
        free(a.view.data);
    } else {
        wf_value *path = &lookup(STRING)->value;
        if (!strcmp(fn, "fs.open_host_read")) {
            wf__body_open_host_read(&single, factory, paths, base, path);
        } else if (!strcmp(fn, "fs.open_host_directory_read")) {
            result = OPEN_READ_DIR;
            wf__body_open_host_directory_read(&single, factory, paths, base, path);
        } else if (!strcmp(fn, "fs.open_host_directory")) {
            result = OPEN_PAIR;
            wf__body_open_host_directory(&pair, factory, paths, base, path);
        } else fail("unsupported host request");
    }
    if (result == OPEN_PAIR) {
        if (pair.tag) io_error(pair.err.error);
        else {
            retain(id, DIR_READ, pair.ok.value.read);
            retain(id + 1, DIR_WRITE, pair.ok.value.write);
            fputs("directory-pair", answers);
        }
    } else if (single.tag) io_error(single.err.error);
    else {
        retain(id, result == OPEN_READ_DIR ? DIR_READ : FILE_READ, single.ok.value);
        fputs(result == OPEN_READ_DIR ? "directory-read" : "opened", answers);
    }
}

static void directory_batch(void) {
    wf_value *source = &lookup(LISTING)->value;
    uint64_t start = number();
    uint64_t end = number();
    if (start > end || end == SIZE_MAX) fail("listing window");
    unsigned char *data = calloc(end + 1, 1);
    if (!data) fail("listing allocation");
    wf_view destination = {data, end};
    wf_list_result batch;
    wf__body_directory_next(&batch, source, &destination, start, end);
    if (batch.next < start || batch.next > end) fail("listing endpoint");
    fprintf(answers, "batch %" PRIu64 " %" PRIu64 " ", batch.next, batch.entries);
    send_bytes(data + start, batch.next - start);
    free(data);
    if (!batch.result.tag) fputs(" ok", answers);
    else if (!batch.result.err.error.tag) fputs(" end", answers);
    else {
        fputc(' ', answers);
        io_error(batch.result.err.error.error);
    }
}

static void file_call(const char *fn) {
    wf_value *factory = active_factory;
    wf_close_result r;
    if (!strcmp(fn, "fs.open_directory_source")) {
        uint64_t id = number();
        wf_open_result out;
        wf__body_open_directory_source(&out, factory, directory(DIR_READ, 0));
        if (out.tag) io_error(out.err.error);
        else {
            retain(id, LISTING, out.ok.value);
            fputs("listing", answers);
        }
        return;
    } else if (!strcmp(fn, "fs.directory_next")) {
        directory_batch();
        return;
    } else if (!strcmp(fn, "fs.close_directory_source")) {
        struct resource *source = lookup(LISTING);
        wf__body_close_directory_source(&r, factory, &source->value);
        source->kind = CLOSED;
    } else if (!strcmp(fn, "fs.open_file") || !strcmp(fn, "fs.open_directory") ||
        !strcmp(fn, "fs.open_append") || !strcmp(fn, "fs.create_new_file") ||
        !strcmp(fn, "fs.open_directory_write")) {
        uint64_t id = number();
        enum kind kind = !strcmp(fn, "fs.open_file") ? FILE_READ :
                         !strcmp(fn, "fs.open_directory") ? DIR_READ :
                         !strcmp(fn, "fs.open_directory_write") ? DIR_WRITE : FILE_WRITE;
        wf_value *root = directory(kind == FILE_READ || kind == DIR_READ ? DIR_READ : DIR_WRITE, 0);
        struct slice a = slice();
        wf_open_result out;
        if (kind == FILE_READ)
            wf__body_open_file(&out, factory, root, &a.view, a.start, a.end);
        else if (kind == DIR_READ)
            wf__body_open_directory(&out, factory, root, &a.view, a.start, a.end);
        else if (kind == DIR_WRITE)
            wf__body_open_directory_write(&out, factory, root, &a.view, a.start, a.end);
        else if (!strcmp(fn, "fs.open_append"))
            wf__body_open_append(&out, factory, root, &a.view, a.start, a.end);
        else
            wf__body_create_new_file(&out, factory, root, &a.view, a.start, a.end);
        free(a.view.data);
        if (out.tag) io_error(out.err.error);
        else {
            retain(id, kind, out.ok.value);
            fputs(kind == DIR_READ ? "directory-read" : kind == DIR_WRITE ? "directory-write" :
                  kind == FILE_WRITE ? "writable" : "opened", answers);
        }
        return;
    } else if (!strcmp(fn, "fs.append_once")) {
        wf_value *file = &lookup(FILE_WRITE)->value;
        struct slice a = slice();
        wf_write_result out;
        wf__body_append_once(&out, factory, file, &a.view, a.start, a.end);
        free(a.view.data);
        if (out.tag) io_error(out.err.error);
        else fprintf(answers, "progress %" PRIu64, out.ok.value);
        return;
    } else if (!strcmp(fn, "fs.sync_file")) {
        wf__body_sync_file(&r, factory, &lookup(FILE_WRITE)->value);
    } else if (!strcmp(fn, "fs.truncate_file")) {
        wf_value *file = &lookup(FILE_WRITE)->value;
        wf__body_truncate_file(&r, factory, file, number());
    } else if (!strcmp(fn, "fs.close_write")) {
        struct resource *file = lookup(FILE_WRITE);
        wf__body_close_write(&r, factory, &file->value);
        file->kind = CLOSED;
    } else if (!strcmp(fn, "fs.sync_directory")) {
        wf__body_sync_directory(&r, factory, directory(DIR_WRITE, 0));
    } else if (!strcmp(fn, "fs.remove_file")) {
        wf_value *root = directory(DIR_WRITE, 0);
        struct slice a = slice();
        wf__body_remove_file(&r, factory, root, &a.view, a.start, a.end);
        free(a.view.data);
    } else if (!strcmp(fn, "fs.rename_file") || !strcmp(fn, "fs.move_file")) {
        wf_value *root = directory(DIR_WRITE, 0);
        struct slice a = slice();
        wf_value *target = !strcmp(fn, "fs.move_file") ? directory(DIR_WRITE, 0) : NULL;
        struct slice b = slice();
        if (target)
            wf__body_move_file(&r, factory, root, &a.view, a.start, a.end, target, &b.view, b.start, b.end);
        else
            wf__body_rename_file(&r, factory, root, &a.view, a.start, a.end, &b.view, b.start, b.end);
        free(a.view.data);
        free(b.view.data);
    } else fail("unsupported file operation");
    if (r.tag) io_error(r.err.error);
    else fputs("unit", answers);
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
        wf__body_tcp_listen(&r, active_factory, &lookup(ADDRESS)->value);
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
    } else if (!strcmp(fn, "net.tcp_connect")) submit_wait(CONNECT);
    else if (!strcmp(fn, "net.tcp_accept")) submit_wait(ACCEPT);
    else if (!strcmp(fn, "net.receive_next")) submit_wait(RECEIVE_BYTES);
    else if (!strcmp(fn, "net.send_once")) submit_wait(SEND_BYTES);
    else if (!strcmp(fn, "net.close_listener") || !strcmp(fn, "net.close_send") ||
               !strcmp(fn, "net.close_receive")) {
        enum kind kind = !strcmp(fn, "net.close_listener") ? LISTENER :
                         !strcmp(fn, "net.close_send") ? SEND : RECEIVE;
        struct resource *socket = lookup(kind);
        wf_close_result r;
        if (kind == LISTENER) wf__body_close_listener(&r, active_factory, &socket->value);
        else if (kind == SEND) wf__body_close_send(&r, active_factory, &socket->value);
        else wf__body_close_receive(&r, active_factory, &socket->value);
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
               !strcmp(fn, "text.host_copy_utf8") ||
               !strcmp(fn, "io.error_copy_description") ||
               !strcmp(fn, "io.error_copy_class_description")) {
        wf_value *value = NULL;
        wf_io_error error = {0};
        if (!strncmp(fn, "io.", 3)) {
            uint64_t tag = number();
            uint64_t code = number();
            uint64_t origin = number();
            if (tag > WF_IO_OTHER || code > UINT32_MAX || origin > UINT8_MAX)
                fail("invalid error fields");
            error = (wf_io_error){(uint8_t)tag, (uint32_t)code, (uint8_t)origin};
        } else value = &lookup(STRING)->value;
        uint64_t start = number();
        uint64_t end = number();
        if (start > end || end == SIZE_MAX) fail("copy window");
        unsigned char *data = calloc(end + 1, 1);
        if (!data) fail("copy allocation");
        wf_view destination = {data, end};
        wf_copy_result r;
        if (!strcmp(fn, "io.error_copy_description"))
            wf__body_error_copy_description(&r, &error, &destination, start, end);
        else if (!strcmp(fn, "io.error_copy_class_description"))
            wf__body_error_copy_class_description(&r, &error, &destination, start, end);
        else if (!strcmp(fn, "text.host_copy_bytes"))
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
        wf_value *root = directory(DIR_READ, 0);
        wf__body_open_read(&r, active_factory, root, &lookup(PATH)->value);
        opened(id, FILE_READ, r);
    } else if (!strcmp(fn, "fs.close_read")) {
        struct resource *file = lookup(FILE_READ);
        wf_close_result r;
        wf__body_close_read(&r, active_factory, &file->value);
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
            wf__body_read_next(&r, active_factory, file, &destination, start, end, &deadline, &watch);
            if (wf__shared_release(watch.state)) wf__shared_free(watch.state);
        } else {
            wf__body_read_at(&r, active_factory, file, &destination, offset, start, end);
        }
        read_answer(&r, &destination, start, end);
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
        wf__body_write_once(&r, active_factory, stream ? &inputs.err : &inputs.out,
                            &source, start, end, &deadline, &watch);
        if (wf__shared_release(watch.state)) wf__shared_free(watch.state);
        free(data);
        if (r.tag) io_error(r.err.error);
        else fprintf(answers, "progress %" PRIu64, r.ok.value);
    } else if (!strncmp(fn, "fs.open_host_", 13)) host_path(fn);
    else if (!strncmp(fn, "fs.", 3)) file_call(fn);
    else fail("unsupported host request");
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
    } else if (!strcmp(fn, "process.open_files_limit") || !strcmp(fn, "process.raise_open_files_limit")) {
        wf_limit_result r;
        if (!strcmp(fn, "process.open_files_limit"))
            wf__body_open_files_limit(&r, active_factory);
        else
            wf__body_raise_open_files_limit(&r, active_factory, number());
        if (r.tag) io_error(r.err.error);
        else fprintf(answers, "limits %" PRIu64 " %" PRIu64, r.ok.value.soft, r.ok.value.hard);
    } else if (!strcmp(fn, "time.wall_clock_share") || !strcmp(fn, "time.unix_nanoseconds") ||
               !strcmp(fn, "time.local_offset_seconds")) {
        /* Select the entry clock or an earlier share in this invocation. */
        const wf_value *clock = number() ? &lookup(WALL_CLOCK)->value : &inputs.wall_clock;
        if (!strcmp(fn, "time.wall_clock_share")) {
            wf_value shared;
            wf__body_wall_clock_share(&shared, clock);
            retain(number(), WALL_CLOCK, shared);
            fputs("wall-clock", answers);
        } else if (!strcmp(fn, "time.unix_nanoseconds")) {
            fprintf(answers, "calendar %" PRId64, wf__body_unix_nanoseconds(clock));
        } else {
            char *s = word(), *end;
            errno = 0;
            intmax_t at = strtoimax(s, &end, 10);
            if (errno || *end || at < INT64_MIN || at > INT64_MAX) fail("bad calendar time");
            wf_optional_i64 r;
            wf__body_local_offset_seconds(&r, clock, at);
            if (r.tag == WF_OPTION_SOME) fprintf(answers, "offset %" PRId64, r.value);
            else fputs("no-offset", answers);
        }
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
            wf__body_close_directory(&r, active_factory, directory(DIR_READ, 1));
        else
            wf__body_close_directory_write(&r, active_factory, directory(DIR_WRITE, 1));
        if (r.tag) io_error(r.err.error);
        else fputs("unit", answers);
    } else if (!strcmp(fn, "time.sleep_until")) {
        submit_wait(SLEEP);
    } else if (!strcmp(fn, "process.stop_next")) {
        submit_wait(STOP);
    } else if (!strcmp(fn, "process.stop_listen")) {
        uint64_t id = number();
        wf_open_result r;
        wf__body_stop_listen(&r, active_factory, &inputs.stops);
        if (r.tag) io_error(r.err.error);
        else {
            retain(id, STOP_LISTENER, r.ok.value);
            fputs("listener", answers);
        }
    } else if (!strcmp(fn, "process.close_stop_listener")) {
        struct resource *listener = lookup(STOP_LISTENER);
        wf_close_result r;
        wf__body_close_stop_listener(&r, active_factory, &listener->value);
        listener->kind = CLOSED;
        if (r.tag) io_error(r.err.error);
        else fputs("unit", answers);
    } else if (!strcmp(fn, "io.factory_share")) {
        wf_value shared;
        wf__body_factory_share(&shared, active_factory);
        retain(number(), FACTORY, shared);
        fputs("factory", answers);
    } else if (!strcmp(fn, "wait.take")) {
        take_wait();
    } else if (!strcmp(fn, "wait.fire")) {
        uint64_t id = number();
        struct watched_wait *s = watched_waits;
        while (s && s->id != id) s = s->next;
        if (!s) fail("no such wait");
        fire_wait(s);
        fputs("fired", answers);
    } else if (!strcmp(fn, "time.clock_share") || !strcmp(fn, "process.meter_share")) {
        /* Each copy reads the same process clock or memory. */
        wf_value shared;
        if (!strcmp(fn, "time.clock_share")) wf__body_clock_share(&shared, &inputs.clock);
        else wf__body_meter_share(&shared, &inputs.memory_meter);
        fputs(fn[0] == 't' ? "clock" : "meter", answers);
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
        } else {
            active_factory = &inputs.handles;
            if (!strcmp(fn, "using")) {
                active_factory = &lookup(FACTORY)->value;
                fn = word();
            }
            dispatch(fn);
        }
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
