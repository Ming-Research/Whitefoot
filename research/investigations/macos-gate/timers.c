/* How late a 1 ms wait returns on macOS, by the way of waiting. */
#include <mach/mach_time.h>
#include <pthread.h>
#include <pthread/qos.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/event.h>
#include <time.h>
#include <unistd.h>

#define RUNS 400
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t cond = PTHREAD_COND_INITIALIZER;
static int queue;
static volatile int stop;

static uint64_t now_ns(void) { return clock_gettime_nsec_np(CLOCK_MONOTONIC); }

static void by_cond(uint64_t ns) {
    struct timespec t = {0, (long)ns};
    pthread_mutex_lock(&lock);
    pthread_cond_timedwait_relative_np(&cond, &lock, &t);
    pthread_mutex_unlock(&lock);
}
static void by_nanosleep(uint64_t ns) {
    struct timespec t = {0, (long)ns};
    nanosleep(&t, NULL);
}
static void by_mach(uint64_t ns) {
    mach_timebase_info_data_t base;
    mach_timebase_info(&base);
    mach_wait_until(mach_absolute_time() + ns * base.denom / base.numer);
}
static void kevent_with(uint64_t ns, unsigned flags) {
    struct kevent64_s change, event;
    EV_SET64(&change, 1, EVFILT_TIMER, EV_ADD | EV_ONESHOT, NOTE_NSECONDS | flags, (int64_t)ns, 0, 0, 0);
    kevent64(queue, &change, 1, &event, 1, 0, NULL);
}
static void by_kevent(uint64_t ns) { kevent_with(ns, 0); }
static void by_kevent_critical(uint64_t ns) { kevent_with(ns, NOTE_CRITICAL); }
static void by_cond_poll(uint64_t ns) { by_cond(ns); }

static int compare(const void *a, const void *b) {
    double d = *(const double *)a - *(const double *)b;
    return (d > 0) - (d < 0);
}
static void measure(const char *name, void (*wait)(uint64_t), uint64_t ns) {
    double late[RUNS];
    for (int i = 0; i < RUNS; ++i) {
        uint64_t before = now_ns();
        wait(ns);
        late[i] = ((double)(now_ns() - before) - (double)ns) / 1e6;
    }
    qsort(late, RUNS, sizeof late[0], compare);
    printf("%-24s wait %2llu ms: late ms median %.2f p90 %.2f p99 %.2f max %.2f\n", name,
           (unsigned long long)(ns / 1000000u), late[RUNS / 2], late[RUNS * 9 / 10],
           late[RUNS * 99 / 100], late[RUNS - 1]);
}
static void all(void) {
    measure("cond_timedwait_relative", by_cond, 1000000);
    measure("nanosleep", by_nanosleep, 1000000);
    measure("mach_wait_until", by_mach, 1000000);
    measure("kevent", by_kevent, 1000000);
    measure("kevent NOTE_CRITICAL", by_kevent_critical, 1000000);
    measure("cond_timedwait_relative", by_cond_poll, 20000000);
    measure("nanosleep", by_nanosleep, 20000000);
    measure("kevent NOTE_CRITICAL", by_kevent_critical, 20000000);
}
static void *spin(void *unused) {
    (void)unused;
    while (!stop) {}
    return NULL;
}
int main(void) {
    queue = kqueue();
    printf("== idle, default QoS\n");
    all();
    pthread_t thread;
    pthread_create(&thread, NULL, spin, NULL);
    printf("== one spinning thread, default QoS\n");
    all();
    pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
    printf("== one spinning thread, QOS_CLASS_USER_INTERACTIVE\n");
    all();
    stop = 1;
    pthread_join(thread, NULL);
    return 0;
}
