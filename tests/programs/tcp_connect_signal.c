/* Interrupt the Linux network regression child's connect poll and first
 * accept with thread-directed signals. Each retry still names the original
 * socket. */
#define _GNU_SOURCE
#include <assert.h>
#include <dlfcn.h>
#include <errno.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <sys/socket.h>

static _Thread_local int pending = -1;
static _Thread_local int first_timeout;
static _Thread_local int interrupted;
static _Thread_local int accept_interrupted;
static _Thread_local volatile sig_atomic_t caught;

static void catch_signal(int signal_number) {
    (void)signal_number;
    caught = 1;
}

int connect(int fd, const struct sockaddr *address, socklen_t length) {
    int (*native)(int, const struct sockaddr *, socklen_t) = dlsym(RTLD_NEXT, "connect");
    assert(native != NULL);
    int status = native(fd, address, length);
    int error = errno;
    fputs("connect signal control: connect\n", stderr);
    if (status == 0 || error == EINPROGRESS) {
        pending = fd;
        /* The loopback handshake may already be complete. Exercise the
         * caller's pending-wait path while retaining exactly that socket. */
        errno = EINPROGRESS;
        return -1;
    }
    errno = error;
    return status;
}

static void interrupt_wait(void) {
    caught = 0;
    struct sigaction action = {0}, previous;
    action.sa_handler = catch_signal;
    assert(sigemptyset(&action.sa_mask) == 0);
    assert(sigaction(SIGUSR1, &action, &previous) == 0);

    sigset_t blocked, old_mask, waiting_mask;
    assert(sigemptyset(&blocked) == 0);
    assert(sigaddset(&blocked, SIGUSR1) == 0);
    assert(pthread_sigmask(SIG_BLOCK, &blocked, &old_mask) == 0);
    waiting_mask = old_mask;
    assert(sigdelset(&waiting_mask, SIGUSR1) == 0);
    assert(pthread_kill(pthread_self(), SIGUSR1) == 0);
    /* Wait with the signal unblocked atomically. An empty poll set makes
     * this interruption deterministic even if the loopback socket is ready. */
    const struct timespec limit = {1, 0};
    int status = ppoll(NULL, 0, &limit, &waiting_mask);
    assert(status == -1 && errno == EINTR && caught);
    assert(pthread_sigmask(SIG_SETMASK, &old_mask, NULL) == 0);
    assert(sigaction(SIGUSR1, &previous, NULL) == 0);
}

int poll(struct pollfd *fds, nfds_t count, int timeout) {
    int (*native)(struct pollfd *, nfds_t, int) = dlsym(RTLD_NEXT, "poll");
    assert(native != NULL);
    if (pending < 0 || count != 1 || fds[0].fd != pending || !(fds[0].events & POLLOUT))
        return native(fds, count, timeout);
    if (interrupted) {
        assert(timeout > 0 && timeout <= first_timeout);
        pending = -1;
        fputs("connect signal control: resumed original socket\n", stderr);
        return native(fds, count, timeout);
    }
    first_timeout = timeout;
    interrupt_wait();
    interrupted = 1;
    fputs("connect signal control: poll interrupted by signal\n", stderr);
    errno = EINTR;
    return -1;
}

int accept4(int fd, struct sockaddr *address, socklen_t *length, int flags) {
    int (*native)(int, struct sockaddr *, socklen_t *, int) = dlsym(RTLD_NEXT, "accept4");
    assert(native != NULL);
    if (!accept_interrupted) {
        interrupt_wait();
        accept_interrupted = 1;
        fputs("connect signal control: accept interrupted before dequeue\n", stderr);
        errno = EINTR;
        return -1;
    }
    return native(fd, address, length, flags);
}
