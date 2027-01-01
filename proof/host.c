/* POSIX process for the Lean run comparison. Keep the control pipes apart
 * from all three invocation streams. Native values stay in this process. */
#define _POSIX_C_SOURCE 200809L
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

static void dispatch(const char *fn) {
    if (!strcmp(fn, "text.args_count")) {
        fprintf(answers, "number %" PRIu64, wf__body_args_count(&inputs.args));
    } else if (!strcmp(fn, "text.arg_get")) {
        wf_value_result r;
        wf__body_arg_get(&r, &inputs.args, number());
        if (r.tag) {
            fputs("invalid", answers);
            return;
        }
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
    } else if (!strcmp(fn, "time.now")) {
        wf_instant value;
        wf__body_now(&value, &inputs.clock);
        fprintf(answers, "instant %" PRIu64, value.ticks);
    } else if (!strcmp(fn, "time.instant_after")) {
        wf_instant value, start = {number()};
        wf__body_instant_after(&value, &start, number());
        fprintf(answers, "instant %" PRIu64, value.ticks);
    } else fail("unsupported host request");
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
