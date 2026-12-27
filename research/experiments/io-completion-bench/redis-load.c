/* A Redis client that costs less CPU a request than redis-benchmark, for the
 * pieces of measure/compare-firn whose server redis-benchmark cannot keep busy
 * (research/experiments/compare-firn-nuc).
 *
 *   redis-load PORT TEST CONNECTIONS REQUESTS
 *
 * One thread keeps one request outstanding on each connection (pipeline depth
 * 1). TEST is get, set, mset or fill; fill sets every key once, so that each
 * get after it finds its key (ask it for 100,000 requests). The requests are redis-benchmark's, `-r 100000
 * -d 3`: keys `key:` and 12 digits drawn from 100,000, values of 3 bytes, ten
 * pairs to an MSET. A request is one send, its reply one recv, and one
 * epoll_wait serves every connection that is ready. Every reply is compared
 * with the one the test must get, and a wrong one ends the run with status 1.
 */
#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/socket.h>
#include <unistd.h>

#define KEYS 100000u
#define MOST_CONNECTIONS 256
#define MOST_PAIRS 10

struct connection {
    int descriptor;
    size_t received;
    char reply[16];
};

static char request[1024];
static size_t request_bytes;
static size_t key_digits[MOST_PAIRS];
static int keys;
static uint64_t state;
static int in_order;

static void fail(const char *what) {
    fprintf(stderr, "redis-load: %s: %s\n", what, strerror(errno));
    exit(1);
}

static void append(const char *text) {
    size_t length = strlen(text);
    memcpy(request + request_bytes, text, length);
    request_bytes += length;
}

static void append_key(void) {
    append("$16\r\nkey:");
    key_digits[keys++] = request_bytes;
    append("000000000000\r\n");
}

static void draw_keys(void) {
    static uint64_t next;
    for (int key = 0; key < keys; key++) {
        unsigned value;
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        value = in_order ? (unsigned)(next++ % KEYS) : (unsigned)((state >> 32) % KEYS);
        for (int digit = 11; digit > 6; digit--) {
            request[key_digits[key] + (size_t)digit] = (char)('0' + value % 10);
            value /= 10;
        }
    }
}

static void ask(struct connection *connection) {
    ssize_t sent;
    draw_keys();
    sent = send(connection->descriptor, request, request_bytes, MSG_NOSIGNAL);
    if (sent != (ssize_t)request_bytes) {
        fail("a request was not sent whole");
    }
    connection->received = 0;
}

int main(int argc, char **argv) {
    static struct connection connections[MOST_CONNECTIONS];
    struct epoll_event events[MOST_CONNECTIONS];
    struct sockaddr_in address = {.sin_family = AF_INET};
    const char *expected = "+OK\r\n";
    size_t expected_bytes;
    long count, requests, asked = 0, answered = 0;
    int poll;
    if (argc != 5) {
        fprintf(stderr, "usage: redis-load PORT get|set|mset|fill CONNECTIONS REQUESTS\n");
        return 2;
    }
    count = atol(argv[3]);
    requests = atol(argv[4]);
    if (count < 1 || count > MOST_CONNECTIONS || requests < count) {
        fprintf(stderr, "redis-load: 1 to %d connections, and a request for each\n", MOST_CONNECTIONS);
        return 2;
    }
    if (strcmp(argv[2], "get") == 0) {
        append("*2\r\n$3\r\nGET\r\n");
        append_key();
        expected = "$3\r\nxxx\r\n";
    } else if (strcmp(argv[2], "set") == 0 || strcmp(argv[2], "fill") == 0) {
        in_order = argv[2][0] == 'f';
        append("*3\r\n$3\r\nSET\r\n");
        append_key();
        append("$3\r\nxxx\r\n");
    } else if (strcmp(argv[2], "mset") == 0) {
        append("*21\r\n$4\r\nMSET\r\n");
        for (int pair = 0; pair < MOST_PAIRS; pair++) {
            append_key();
            append("$3\r\nxxx\r\n");
        }
    } else {
        fprintf(stderr, "redis-load: no test %s\n", argv[2]);
        return 2;
    }
    expected_bytes = strlen(expected);
    state = 0x9e3779b97f4a7c15u ^ ((uint64_t)getpid() << 20);
    address.sin_port = htons((uint16_t)atoi(argv[1]));
    address.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    poll = epoll_create1(0);
    if (poll < 0) {
        fail("epoll_create1");
    }
    for (long index = 0; index < count; index++) {
        struct connection *connection = &connections[index];
        struct epoll_event event = {.events = EPOLLIN, .data.ptr = connection};
        int one = 1;
        connection->descriptor = socket(AF_INET, SOCK_STREAM, 0);
        if (connection->descriptor < 0
            || connect(connection->descriptor, (struct sockaddr *)&address, sizeof(address)) != 0) {
            fail("connect");
        }
        (void)setsockopt(connection->descriptor, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
        if (epoll_ctl(poll, EPOLL_CTL_ADD, connection->descriptor, &event) != 0) {
            fail("epoll_ctl");
        }
    }
    for (long index = 0; index < count; index++, asked++) {
        ask(&connections[index]);
    }
    while (answered < requests) {
        int ready = epoll_wait(poll, events, MOST_CONNECTIONS, -1);
        if (ready < 0 && errno != EINTR) {
            fail("epoll_wait");
        }
        for (int index = 0; index < ready; index++) {
            struct connection *connection = events[index].data.ptr;
            ssize_t got = recv(connection->descriptor, connection->reply + connection->received,
                               sizeof(connection->reply) - connection->received, MSG_DONTWAIT);
            if (got < 0 && (errno == EAGAIN || errno == EINTR)) {
                continue;
            }
            if (got <= 0) {
                fail("the server ended a connection");
            }
            connection->received += (size_t)got;
            /* Compared as it arrives: a wrong reply shorter than the right one
             * would otherwise be waited on for ever. */
            if (connection->received > expected_bytes
                || memcmp(connection->reply, expected, connection->received) != 0) {
                fprintf(stderr, "redis-load: a wrong reply to %s: %.*s\n", argv[2],
                        (int)connection->received, connection->reply);
                return 1;
            }
            if (connection->received < expected_bytes) {
                continue;
            }
            answered++;
            if (asked < requests) {
                ask(connection);
                asked++;
            }
        }
    }
    printf("%ld\n", answered);
    return 0;
}
