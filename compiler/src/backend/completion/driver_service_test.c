/* Deterministic borrow and whole-role handoff schedules. The private bridge exposes the same
 * scope boundaries its driver loop uses; no production test branch exists.
 * driver_service_frames.c supplies handwritten coroutine entries, as the
 * shared-object probe does. The watchdog only diagnoses a hang: no elapsed
 * time selects a verdict, and every timer instant is explicit test data. */
#define _GNU_SOURCE
#include "bridge.c"
#include "../runtime_test_guard.h"
#include <pthread.h>

#define CHECK(test) do { if (!(test)) { \
    fprintf(stderr, "driver-service-test:%d: %s\n", __LINE__, #test); exit(1); \
} } while (0)

static wf_driver assistant;
static _Atomic unsigned computing, release_compute, ran_timer;
enum { FRAME_COMPUTE, FRAME_TIMER, FRAME_EARLY_WAKE, FRAME_HANDOFF_COMPUTE,
    FRAME_HANDOFF_TIMER, FRAME_LAUNCHER, FRAME_LAUNCHER_CHILD, FRAME_FAIR,
    FRAME_WAIT_FINISH };
static _Atomic unsigned destroyed_child, destroyed_root;
static pthread_t launcher_thread;
static wf_cmap *handoff_map;
typedef struct service_frame {
    unsigned kind;
    int done;
    unsigned stage, handback;
    uint64_t group[2];
} service_frame;

static void *start_frame(void *arguments) { return arguments; }

void wf_driver_service_test_destroy(void *opaque) {
    service_frame *frame = opaque;
    CHECK(wf_context_current == NULL || wf_context_current->roster == NULL);
    if (frame->kind == FRAME_LAUNCHER) {
        CHECK(pthread_equal(pthread_self(), launcher_thread));
        CHECK(atomic_load(&wf_monitor_exited));
        CHECK(atomic_load(&wf_executors[1].exited));
        CHECK(!wf_invocations_active());
        atomic_fetch_add(&destroyed_root, 1u);
    } else if (frame->kind == FRAME_LAUNCHER_CHILD || frame->kind == FRAME_HANDOFF_COMPUTE) {
        atomic_fetch_add(&destroyed_child, 1u);
    }
}

void wf_driver_service_test_resume(void *opaque) {
    service_frame *frame = opaque;
    CHECK(wf_driver_service == NULL);
    CHECK((wf__run_departed & WF_DRIVER_PHASE_MASK) == WF_DRIVER_OUTSIDE);
    /* Reassignment may win even between OUTSIDE and this function's entry. */
    if (frame->kind == FRAME_FAIR) {
        /* With no request, a pass goes on however often it is reached. */
        for (unsigned pass = 0u; pass < 3u; ++pass) CHECK(wf__context_pass(frame) == 0);
        /* The monitor's request, made as wf_monitor_watch makes it. */
        uint64_t expected = wf__run_departed;
        CHECK(atomic_compare_exchange_strong(&wf_driver_self->service_token, &expected,
            (wf__run_departed & ~WF_DRIVER_PHASE_MASK) | WF_DRIVER_YIELD));
        CHECK(wf__context_pass(frame) == 1);
        CHECK(wf_context_parked_away == WF_SUSPEND_FAIR);
        CHECK(!atomic_load(&wf_context_current->wake_gate));
        frame->stage += 1u;
    } else if (frame->kind == FRAME_WAIT_FINISH) {
        if (frame->stage++ == 0u) {
            CHECK(wf_context_current->roster == NULL);
            CHECK(wf__context_join_wait(frame->group, frame, "waits in the reclaim test") == 1);
        } else frame->done = 1;
    } else if (frame->kind == FRAME_HANDOFF_COMPUTE) {
        CHECK(wf__driver_index() == 0u);
        wf_cmap_user *user = wf_cmap_user_at(handoff_map, wf__driver_index());
        wf_cmap_entry entry;
        entry.stage = 0;
        uint64_t *slot = wf_cmap_lock_entry(user, (const unsigned char *)"old", 3u, 0, &entry, frame);
        CHECK(slot != NULL);
        *slot = 19u;
        atomic_store(&computing, 1u);
        while (!atomic_load(&release_compute)) wf_prim_yield();
        CHECK(wf__driver_index() == 0u && *slot == 19u);
        wf_cmap_unlock_entry(user, &entry, 1);
        CHECK(wf_driver_service == NULL);
        if (frame->handback == WF_HAND_BACK_COMPLETE) frame->done = 1;
        else if (frame->handback == WF_HAND_BACK_WAIT) {
            wf_completion_record *record = wf_bridge_begin(wf_context_current->operation.bytes);
            record->route = WF_COMPLETION_ROUTE_FILE_ADAPTER;
            CHECK(wf__context_wait(record, frame));
        } else CHECK(wf__context_pass(frame));
    } else if (frame->kind == FRAME_HANDOFF_TIMER) {
        CHECK(wf__driver_index() == 1u);
        CHECK(wf_driver_self == &wf_driver_root);
        wf_cmap_user *user = wf_cmap_user_at(handoff_map, wf__driver_index());
        CHECK(user != wf_cmap_user_at(handoff_map, 0u));
        wf_cmap_entry entry;
        entry.stage = 0;
        uint64_t *slot = wf_cmap_lock_entry(user, (const unsigned char *)"new", 3u, 0, &entry, frame);
        CHECK(slot != NULL);
        *slot = 23u;
        wf_cmap_unlock_entry(user, &entry, 1);
        CHECK(!atomic_load(&release_compute));
        atomic_fetch_add(&ran_timer, 1u);
        frame->done = 1;
    } else if (frame->kind == FRAME_LAUNCHER) {
        if (frame->stage == 0u) {
            CHECK(wf__driver_index() == 0u);
            /* Spawning consumes no identity; the first guard/join park assigns it. */
            uint64_t next_identity = wf_contexts.next_identity;
            service_frame *child = wf__context_prepare(sizeof(*child));
            *child = (service_frame){.kind = FRAME_LAUNCHER_CHILD};
            wf__context_launch(frame->group, child, start_frame);
            CHECK(wf_contexts.head == &wf_context_root);
            CHECK(wf_contexts.next_identity == next_identity);
            CHECK(wf_executor_count == 2u && atomic_load(&wf_executors[1].ready));
            /* Controlled instant: the loop takes the queued child before
             * its next idle reap, so the timer remains pending in compute. */
            wf_completion_record *record = wf_bridge_begin(wf_context_current->operation.bytes);
            record->request.kind = WF_FILE_SLEEP;
            record->route = WF_COMPLETION_ROUTE_TIMER;
            atomic_store(&record->deadline, 1u);
            frame->stage = 1u;
            CHECK(wf__context_wait(record, frame));
        } else if (frame->stage == 1u) {
            CHECK(wf__driver_index() == 1u);
            atomic_fetch_add(&ran_timer, 1u);
            frame->stage = 2u;
            CHECK(wf__context_join_wait(frame->group, frame, "waits to join a native test context"));
        } else {
            CHECK(wf__driver_index() == 1u);
            CHECK(frame->group[0] == 0u);
            frame->done = 1;
        }
    } else if (frame->kind == FRAME_LAUNCHER_CHILD) {
        CHECK(wf__driver_index() == 0u);
        CHECK(wf_context_current->roster == NULL);
        atomic_store(&computing, 1u);
        while (!atomic_load(&release_compute)) wf_prim_yield();
        frame->done = 1;
    } else if (frame->kind == FRAME_COMPUTE) {
        CHECK(wf__driver_index() == 0u);
        atomic_store(&computing, 1u);
        while (!atomic_load(&release_compute)) wf_prim_yield();
        CHECK(wf__driver_index() == 0u);
        CHECK(wf__context_join_wait(frame->group, frame, "waits to join a native test context") == 1);
    } else if (frame->kind == FRAME_TIMER) {
        CHECK(wf__driver_index() == 1u);
        CHECK(wf_context_current == &wf_context_root);
        CHECK(wf_context_current->driver == &assistant);
        CHECK(wf_bridge_record_state((wf_completion_record *)wf_context_current->operation.bytes)
              == WF_COMPLETION_DONE);
        /* Service authority has been returned before a detached context runs. */
        CHECK((atomic_load(&wf_driver_root.service_token) & WF_DRIVER_PHASE_MASK)
              == WF_DRIVER_OUTSIDE);
        atomic_fetch_add(&ran_timer, 1u);
        frame->done = 1;
        atomic_store(&release_compute, 1u);
        atomic_store(&wf_drivers_stopping, 1u);
    } else {
        CHECK(wf__context_join_wait(frame->group, frame, "waits to join a native test context") == 1);
        wf_group_finish(frame->group);
        CHECK(atomic_load(&wf_context_current->wake_gate) == WF_WAKE_EARLY);
        CHECK(atomic_load(&wf_driver_self->run_count) == 0u);
        CHECK(!wf_driver_steal(&assistant));
    }
}

int wf_driver_service_test_done(void *opaque) {
    return ((service_frame *)opaque)->done;
}

static void fixture_begin(void) {
    CHECK(wf_contexts.head == NULL);
    /* The token the last resumed invocation left is global to the thread; the
     * drivers below start with a zero token, so start from zero here too. */
    wf__run_departed = 0u;
    wf_contexts.next_identity = 0u;
    memset(&wf_driver_root, 0, sizeof(wf_driver_root));
    memset(&wf_context_root, 0, sizeof(wf_context_root));
    memset(&assistant, 0, sizeof(assistant));
    memset(wf_driver_stats, 0, sizeof(wf_driver_stats));
    memset(wf_monitor_sightings, 0, sizeof(wf_monitor_sightings));
    memset(wf_executors, 0, sizeof(wf_executors));
    wf_executor_count = 0u;
    wf_monitor_started = 0u;
    wf_executor_index = 0u;
    atomic_flag_clear(&wf_executor_lock);
    for (unsigned i = 0; i < WF_EXECUTOR_LIMIT; ++i)
        atomic_store(&wf_invocations[i].sequence, 0u);
    atomic_store(&destroyed_child, 0u);
    atomic_store(&destroyed_root, 0u);
    atomic_store(&wf_driver_stats_count, 2u);
    atomic_flag_clear(&wf_driver_root.run_lock);
    atomic_flag_clear(&wf_driver_root.ingress_lock);
    atomic_flag_clear(&assistant.run_lock);
    atomic_flag_clear(&assistant.ingress_lock);
    wf_driver_root.runtime = &wf_bridge_runtime;
    assistant.runtime = &assistant.own_runtime;
    assistant.index = 1u;
    CHECK(wf_completion_runtime_init(assistant.runtime) == 0);
    atomic_store(&wf_drivers[0], &wf_driver_root);
    atomic_store(&wf_drivers[1], &assistant);
    atomic_store(&wf_driver_count, 2u);
    atomic_store(&wf_drivers_stopping, 0u);
    atomic_store(&wf_context_root_done, 0u);
    atomic_store(&wf_drivers_idle, 0u);
    atomic_store(&wf_drivers_searching, 0u);
    wf_driver_self = &wf_driver_root;
    wf_driver_service = &wf_driver_root;
    wf_context_current = NULL;
    wf_context_root.driver = &wf_driver_root;
    wf_context_roster_add(&wf_context_root);
}

static void fixture_end(void) {
    if (wf_context_root.roster != NULL) wf_context_roster_remove(&wf_context_root);
    CHECK(wf_contexts.head == NULL);
    CHECK(atomic_load(&wf_drivers_moving) == 0u);
    atomic_store(&wf_driver_count, 1u);
    while (atomic_load(&wf_drivers_notifying)) wf_prim_yield();
    atomic_store(&wf_drivers[1], NULL);
    CHECK(wf_completion_runtime_destroy(assistant.runtime) == 0);
    wf_pool_give(wf_driver_root.timers, wf_driver_root.timer_bytes);
    wf_pool_give(assistant.timers, assistant.timer_bytes);
    wf_driver_self = NULL;
    wf_driver_service = NULL;
    wf_context_current = NULL;
    atomic_store(&wf_driver_count, 0u);
    atomic_store(&wf_drivers[0], NULL);
}

/* Drivers do not preempt, so a context offers its driver at a waiting
 * boundary only when asked to. With no request a pass goes on whatever else
 * the driver holds: the monitor, not the pass, judges whether the run delays
 * anyone. A yield request or a displaced invocation unwinds; a borrow or
 * probe of the same run does not. The suspension has no external waiter: it
 * publishes straight to the run queue when its owner adopts it, never
 * through the wake gate. */
static void fair_yield_boundaries(void) {
    fixture_begin();
    service_frame frame = {0};
    wf_context peer = {.driver = &wf_driver_root};
    uint64_t run = WF_DRIVER_EPOCH_STEP;
    wf__run_departed = run | WF_DRIVER_OUTSIDE;
    atomic_store(&wf_driver_root.service_token, wf__run_departed);
    wf_context_current = &wf_context_root;
    wf_context_parked_away = WF_SUSPEND_NONE;

    /* No request: a ready peer, a host wait and an ingress commit change
     * nothing at the boundary, however many passes. */
    wf_run_push(&wf_driver_root, &peer);
    atomic_store(&wf_driver_root.host_waits, 1u);
    atomic_store(&wf_driver_root.ingress_count, 1u);
    for (unsigned pass = 0u; pass < 200u; ++pass) CHECK(wf__context_pass(&frame) == 0);
    CHECK(wf_context_parked_away == WF_SUSPEND_NONE);
    atomic_store(&wf_driver_root.host_waits, 0u);
    atomic_store(&wf_driver_root.ingress_count, 0u);

    /* A borrow or probe of this run is temporary, also of a requested one. */
    for (unsigned phase = WF_DRIVER_BORROWED_SERVICE; phase <= WF_DRIVER_PROBE; ++phase) {
        atomic_store(&wf_driver_root.service_token, run | phase);
        CHECK(wf__context_pass(&frame) == 0);
        CHECK(wf_context_parked_away == WF_SUSPEND_NONE);
    }

    /* The request unwinds and enqueues behind the peer only when adopted. */
    atomic_store(&wf_driver_root.service_token, run | WF_DRIVER_YIELD);
    CHECK(wf__context_pass(&frame) == 1);
    CHECK(wf_context_root.resume == &frame);
    CHECK(wf_context_parked_away == WF_SUSPEND_FAIR);
    CHECK(atomic_load(&wf_context_root.wake_gate) == WF_WAKE_NONE);
    CHECK(atomic_load(&wf_driver_root.run_count) == 1u);
    wf_context_root.disposition = WF_HAND_BACK_FAIR;
    wf_context_adopt(&wf_driver_root, &wf_context_root);
    CHECK(wf_run_take(&wf_driver_root) == &peer);
    CHECK(wf_run_take(&wf_driver_root) == &wf_context_root);
    CHECK(wf_run_take(&wf_driver_root) == NULL);

    /* A displaced invocation unwinds at once, whatever the new word's phase. */
    for (unsigned phase = WF_DRIVER_SERVICE; phase <= WF_DRIVER_YIELD; ++phase) {
        wf_context_parked_away = WF_SUSPEND_NONE;
        atomic_store(&wf_driver_root.service_token, (2u * WF_DRIVER_EPOCH_STEP) | phase);
        CHECK(wf__context_pass(&frame) == 1);
        CHECK(wf_context_parked_away == WF_SUSPEND_FAIR);
        wf_context_root.disposition = WF_HAND_BACK_FAIR;
        wf_context_adopt(&wf_driver_root, &wf_context_root);
        CHECK(wf_run_take(&wf_driver_root) == &wf_context_root);
    }
    atomic_store(&wf_driver_root.service_token, wf__run_departed);
    wf_context_parked_away = WF_SUSPEND_NONE;
    fixture_end();
}

/* Scope boundaries are the production collector's helpers, with an invocation
 * explicitly placed between the two collections. A Boolean or single collect
 * misses the complete 0 -> 1 -> 2 transition. */
static void invocation_collections(void) {
    fixture_begin();
    uint64_t sequence[WF_EXECUTOR_LIMIT];
    wf_quiescence_lock();
    wf_driver_idle_locked(&wf_driver_root);
    wf_driver_idle_locked(&assistant);
    CHECK(wf_contexts_stuck_locked());
    CHECK(wf_invocations_collect(sequence));
    uint64_t changes = atomic_load(&wf_drivers_changes);
    wf_executor_index = WF_EXECUTOR_LIMIT - 1u;
    wf_invocation_begin();
    CHECK(!wf_invocations_unchanged(sequence));
    CHECK(!wf_contexts_stuck_locked());
    wf_executor_index = 0u;
    wf_invocation_begin();
    wf_invocation_end();
    CHECK(!wf_contexts_stuck_locked());
    CHECK(atomic_load(&wf_invocations[WF_EXECUTOR_LIMIT - 1u].sequence) & 1u);
    wf_executor_index = WF_EXECUTOR_LIMIT - 1u;
    wf_invocation_end();
    CHECK(!wf_invocations_unchanged(sequence));
    CHECK(!wf_contexts_stuck_since(sequence, changes));
    CHECK(wf_invocations_collect(sequence));
    CHECK(wf_invocations_unchanged(sequence));
    CHECK(wf_contexts_stuck_locked());
    wf_quiescence_unlock();
    /* Shutdown also enumerates beyond the published executor count. */
    wf_invocation_begin();
    CHECK(!wf_drivers_quiescent());
    CHECK(wf_driver_poll_wait_ms(&wf_driver_root) == 1);
    wf_invocation_end();
    CHECK(wf_drivers_quiescent());
    wf_executor_index = 0u;
    fixture_end();
}

/* Empty maintenance retains logical idleness. Failed borrow/steal probes
 * finish under the cold mutex, so successive scans cannot chase their churn. */
static void idle_quiescence(void) {
    fixture_begin();
    wf_quiescence_lock();
    wf_driver_idle_locked(&wf_driver_root);
    wf_driver_idle_locked(&assistant);
    uint64_t changes = atomic_load(&wf_drivers_changes);
    wf_quiescence_unlock();
    for (unsigned poll = 0; poll < 8u; ++poll) {
        CHECK(!wf_driver_steal(&wf_driver_root));
        CHECK(!wf_driver_assist(&wf_driver_root));
        wf_quiescence_lock();
        wf_driver_idle_locked(&wf_driver_root);
        CHECK(wf_contexts_stuck_locked());
        CHECK(atomic_load(&wf_drivers_changes) == changes);
        CHECK(atomic_load(&wf_drivers_idle) == 2u);
        wf_quiescence_unlock();
    }
    wf_context ready = {.driver = &wf_driver_root};
    wf_run_push(&wf_driver_root, &ready);
    CHECK(atomic_load(&wf_driver_root.idle));
    CHECK(wf_run_take(&wf_driver_root) == &ready);
    CHECK(!wf_all_contexts_inactive(&wf_driver_root));
    CHECK(!atomic_load(&wf_driver_root.idle));
    CHECK(atomic_load(&wf_drivers_idle) == 1u);
    /* A zero local searcher must not retire another driver's wake claim. */
    atomic_store(&wf_drivers_searching, 1u);
    atomic_store(&assistant.searcher, 1u);
    wf_driver_end_search(&wf_driver_root, 0);
    CHECK(atomic_load(&wf_drivers_searching));
    wf_driver_end_search(&assistant, 0);
    CHECK(!atomic_load(&wf_drivers_searching));
    /* A claim after the fast zero observation survives until the target's
     * next empty-loop end-search, even when no context was found. */
    wf_driver_end_search(&assistant, 0);
    wf_drivers_wake_one();
    CHECK(atomic_load(&assistant.searcher));
    CHECK(atomic_load(&wf_drivers_searching));
    CHECK(!atomic_load(&assistant.idle));
    wf_driver_end_search(&assistant, 0);
    CHECK(!atomic_load(&assistant.searcher));
    CHECK(!atomic_load(&wf_drivers_searching));
    fixture_end();
}

static void wait_sites_and_roster(void) {
    static const char join_site[] = "waits at test.wf:8:3 to join the context spawned at test.wf:5:5 (implicit join at the end of this block/loop iteration)";
    static const char guard_site[] = "waits for the guard of the atomic statement at test.wf:3:5";
    fixture_begin();
    CHECK(wf_context_root.identity == 0u);

    service_frame frame = {0};
    uint64_t group[2] = {1u, 0u};
    wf_context_current = &wf_context_root;
    CHECK(wf__context_join_wait(group, &frame, join_site) == 1);
    CHECK(atomic_load(&wf_context_root.wait_site) == join_site);
    wf_context_commit_wake(&wf_context_root);
    wf_group_finish(group);
    CHECK(wf_run_take(&wf_driver_root) == &wf_context_root);
    CHECK(atomic_load(&wf_context_root.wait_site) == join_site);
    wf_context_parked_away = 0;
    CHECK(wf__context_join_wait(group, &frame, guard_site) == 0);
    CHECK(atomic_load(&wf_context_root.wait_site) == join_site);

    wf_watch watch;
    wf_watch_list unit = {0};
    wf__watch_begin(&watch);
    wf__watch_unit(&watch, &unit);
    CHECK(wf__watch_park(&watch, &frame, guard_site) == 1);
    CHECK(atomic_load(&wf_context_root.wait_site) == guard_site);
    wf_context_commit_wake(&wf_context_root);
    wf__watch_written(&unit);
    CHECK(wf_run_take(&wf_driver_root) == &wf_context_root);
    CHECK(atomic_load(&wf_context_root.wait_site) == guard_site);
    wf_context_parked_away = 0;
    wf__watch_begin(&watch);
    wf__watch_unit(&watch, &unit);
    /* A different writer publishes the early wake. The registering
     * context's own releases are quiet while its false guard unwinds. */
    wf_context_current = NULL;
    wf__watch_written(&unit);
    wf_context_current = &wf_context_root;
    CHECK(watch.state == WF_GUARD_WOKEN);
    CHECK(wf__watch_park(&watch, &frame, join_site) == 0);
    CHECK(atomic_load(&wf_context_root.wait_site) == guard_site);
    CHECK(wf_run_take(&wf_driver_root) == NULL);
    fixture_end();
}

static void lazy_wait_registration(void) {
    static const char join_site[] = "waits in the first join";
    static const char guard_site[] = "waits in the first guard";
    static const char zero_site[] = "waits on no watched unit";
    fixture_begin();
    /* Match prepare's initialization frontier: cold links, identity and the
     * atomic slot remain uninitialized until an actual wait registers them. */
    wf_context child;
    memset(&child, 0, offsetof(wf_context, roster_next));
    child.driver = &wf_driver_root;
    wf_context_current = &child;
    service_frame frame = {0};
    uint64_t group[2] = {0u, 0u};
    CHECK(wf__context_join_wait(group, &frame, join_site) == 0);
    CHECK(child.roster == NULL && wf_contexts.head == &wf_context_root);
    CHECK(wf_contexts.next_identity == 1u);
    wf_watch watch;
    wf_watch_list unit = {0};
    wf__watch_begin(&watch);
    wf__watch_unit(&watch, &unit);
    wf_context_current = NULL;
    wf__watch_written(&unit);
    wf_context_current = &child;
    CHECK(wf__watch_park(&watch, &frame, guard_site) == 0);
    CHECK(child.roster == NULL && wf_contexts.next_identity == 1u);

    group[0] = 1u;
    CHECK(wf__context_join_wait(group, &frame, join_site) == 1);
    CHECK(child.roster == &wf_contexts && child.identity == 1u);
    CHECK(child.roster_next == &wf_context_root && wf_contexts.head == &child);
    CHECK(atomic_load(&child.wait_site) == join_site);
    wf_context_commit_wake(&child);
    wf_group_finish(group);
    CHECK(wf_run_take(&wf_driver_root) == &child);
    CHECK(atomic_load(&child.wait_site) == join_site);
    wf_context_parked_away = 0;

    wf__watch_begin(&watch);
    wf__watch_unit(&watch, &unit);
    CHECK(wf__watch_park(&watch, &frame, guard_site) == 1);
    CHECK(child.identity == 1u && wf_contexts.next_identity == 2u);
    CHECK(atomic_load(&child.wait_site) == guard_site);
    wf_context_commit_wake(&child);
    wf__watch_written(&unit);
    CHECK(wf_run_take(&wf_driver_root) == &child);
    CHECK(atomic_load(&child.wait_site) == guard_site);
    wf_context_roster_remove(&child);

    /* A different fresh context first registers through a guard, not a join. */
    memset(&child, 0, offsetof(wf_context, roster_next));
    child.driver = &wf_driver_root;
    wf__watch_begin(&watch);
    wf__watch_unit(&watch, &unit);
    CHECK(wf__watch_park(&watch, &frame, guard_site) == 1);
    CHECK(child.identity == 2u && atomic_load(&child.wait_site) == guard_site);
    wf_context_commit_wake(&child);
    wf__watch_written(&unit);
    CHECK(wf_run_take(&wf_driver_root) == &child);
    wf_context_roster_remove(&child);

    /* Zero units still means a real false-guard wait and must be reported. */
    memset(&child, 0, offsetof(wf_context, roster_next));
    child.driver = &wf_driver_root;
    wf__watch_begin(&watch);
    CHECK(wf__watch_park(&watch, &frame, zero_site) == 1);
    CHECK(child.identity == 3u && atomic_load(&child.wait_site) == zero_site);
    CHECK(wf_contexts.next_identity == 4u && wf_contexts.head == &child);
    wf_context_commit_wake(&child);
    wf_context_roster_remove(&child);
    CHECK(wf_contexts.head == &wf_context_root);
    fixture_end();
}

static void wait_finish_and_reuse(void) {
    fixture_begin();
    uint64_t outer_group[2] = {1u, 0u};
    service_frame *frame = wf__context_prepare(sizeof(*frame));
    wf_context *child = wf_context_prepared;
    wf_context_prepared = NULL;
    *frame = (service_frame){.kind = FRAME_WAIT_FINISH, .group = {1u, 0u}};
    child->root = child->resume = frame;
    child->group = outer_group;
    child->driver = &wf_driver_root;
    atomic_store(&wf_context_live, 1u);
    CHECK(child->roster == NULL && wf_contexts.next_identity == 1u);
    CHECK(wf_context_run(&wf_driver_root, child));
    CHECK(child->roster == &wf_contexts && child->identity == 1u);
    wf_group_finish(frame->group);
    CHECK(wf_run_take(&wf_driver_root) == child);
    CHECK(wf_context_run(&wf_driver_root, child));
    /* The destroy callback checks removal before any arena or context reclaim. */
    CHECK(wf_contexts.head == &wf_context_root && outer_group[0] == 0u);
    CHECK(atomic_load(&wf_context_live) == 0u);

    frame = wf__context_prepare(sizeof(*frame));
    wf_context *reused = wf_context_prepared;
    wf_context_prepared = NULL;
    CHECK(reused == child && reused->roster == NULL);
    CHECK(wf_contexts.next_identity == 2u);
    *frame = (service_frame){.kind = FRAME_WAIT_FINISH, .group = {1u, 0u}};
    outer_group[0] = 1u;
    reused->root = reused->resume = frame;
    reused->group = outer_group;
    reused->driver = &wf_driver_root;
    atomic_store(&wf_context_live, 1u);
    CHECK(wf_context_run(&wf_driver_root, reused));
    CHECK(reused->identity == 2u && wf_contexts.next_identity == 3u);
    CHECK(strcmp(atomic_load(&reused->wait_site), "waits in the reclaim test") == 0);
    wf_group_finish(frame->group);
    CHECK(wf_run_take(&wf_driver_root) == reused);
    CHECK(wf_context_run(&wf_driver_root, reused));
    CHECK(wf_contexts.head == &wf_context_root && outer_group[0] == 0u);
    fixture_end();
}

typedef struct startup_park {
    uint64_t epoch;
    enum wf_completion_park_result result;
} startup_park;

static void *startup_park_thread(void *opaque) {
    startup_park *park = opaque;
    park->result = wf_completion_park_if_unchanged(
        assistant.runtime, park->epoch, UINT32_MAX);
    return NULL;
}

static void startup_publication(void) {
    fixture_begin();
    for (unsigned parked_first = 0; parked_first < 2; ++parked_first) {
        atomic_store(&wf_driver_count, 1u);
        startup_park park = {.epoch = wf_completion_wake_epoch(assistant.runtime)};
        CHECK(wf_driver_wait_ms(&assistant) == UINT32_MAX);
        pthread_t thread;
        if (parked_first) {
            CHECK(pthread_create(&thread, NULL, startup_park_thread, &park) == 0);
            while (!wf_completion_parked_scheduler_count(assistant.runtime)) wf_prim_yield();
        }
        /* The production startup boundary must close both schedules, even
         * when the new executor chose an infinite wait before publication. */
        wf_driver_publish_started(&assistant);
        CHECK(wf_completion_wake_epoch(assistant.runtime) != park.epoch);
        CHECK(wf_driver_wait_ms(&assistant) == WF_DRIVER_ASSIST_WAIT_MS);
        if (parked_first) {
            CHECK(pthread_join(thread, NULL) == 0);
            CHECK(park.result == WF_COMPLETION_PARK_WOKEN
                  || park.result == WF_COMPLETION_PARK_EPOCH_CHANGED);
        } else {
            CHECK(wf_completion_park_if_unchanged(assistant.runtime, park.epoch, UINT32_MAX)
                  == WF_COMPLETION_PARK_EPOCH_CHANGED);
        }
    }
    fixture_end();
}

static void steal_attribution(void) {
    fixture_begin();
    wf_context contexts[3] = {0};
    for (unsigned i = 0; i < 3; ++i) wf_run_push(&wf_driver_root, &contexts[i]);
    CHECK(wf_driver_steal(&assistant));
    CHECK(atomic_load(&wf_driver_stats[1].stolen_contexts) == 2u);
    CHECK(atomic_load(&wf_driver_stats[1].borrows) == 0u);
    CHECK(wf_run_take(&assistant) == &contexts[0]);
    CHECK(wf_run_take(&assistant) == &contexts[1]);
    CHECK(wf_run_take(&wf_driver_root) == &contexts[2]);
    CHECK(!wf_driver_steal(&assistant));
    CHECK(atomic_load(&wf_driver_stats[1].stolen_contexts) == 2u);
    /* Reporting must retain every started driver's counters after teardown
     * reduces the active count, and count contexts rather than steal passes. */
    atomic_store(&wf_driver_count, 1u);
    char report[512];
    CHECK(wf_driver_report(1u, report, sizeof(report)));
    CHECK(strcmp(report, "driver: index=1 borrow_attempts=0 borrows=0 borrowed_sleeps=0 "
          "borrowed_terminals=0 stolen_contexts=2 reassignments=0 ingress_commits=0 reserve_misses=0 "
          "yield_requests=0") == 0);
    CHECK(!wf_driver_report(2u, report, sizeof(report)));
    CHECK(!wf_driver_report(1u, report, 1u));
    fixture_end();
}

typedef struct borrow_race {
    _Atomic unsigned start, claimed, release;
    unsigned won;
} borrow_race;

static void *borrow_thread(void *opaque) {
    borrow_race *race = opaque;
    uint64_t outside;
    while (!atomic_load(&race->start)) wf_prim_yield();
    race->won = (unsigned)wf_driver_try_borrow(&wf_driver_root, &outside);
    if (race->won) wf_driver_root.runs_since_reap = 17u;
    atomic_store(&race->claimed, 1u);
    while (!atomic_load(&race->release)) wf_prim_yield();
    if (race->won) wf_driver_release_borrow(&wf_driver_root, outside);
    return NULL;
}

static void ownership_races(void) {
    fixture_begin();
    for (unsigned borrower_first = 0; borrower_first < 2; ++borrower_first) {
        borrow_race race = {0};
        pthread_t thread;
        uint64_t outside = wf_driver_leave_service(&wf_driver_root);
        CHECK(pthread_create(&thread, NULL, borrow_thread, &race) == 0);
        if (!borrower_first) CHECK(wf_driver_try_return(&wf_driver_root, outside));
        atomic_store(&race.start, 1u);
        while (!atomic_load(&race.claimed)) wf_prim_yield();
        CHECK(race.won == borrower_first);
        if (borrower_first) {
            CHECK(!wf_driver_try_return(&wf_driver_root, outside));
            uint64_t unused;
            CHECK(!wf_driver_try_borrow(&wf_driver_root, &unused));
        }
        atomic_store(&race.release, 1u);
        if (borrower_first) {
            wf_driver_return_service(&wf_driver_root, outside);
            CHECK(wf_driver_root.runs_since_reap == 17u);
        } else wf_driver_service = &wf_driver_root;
        CHECK(pthread_join(thread, NULL) == 0);
        uint64_t later = wf_driver_leave_service(&wf_driver_root);
        CHECK(later != outside);
        CHECK(!wf_driver_try_return(&wf_driver_root, outside));
        wf_driver_return_service(&wf_driver_root, later);
    }
    for (unsigned phase = WF_DRIVER_SERVICE; phase <= WF_DRIVER_STOPPED; ++phase) {
        if (phase == WF_DRIVER_OUTSIDE) continue;
        uint64_t token = wf_driver_root.departure | phase;
        atomic_store(&wf_driver_root.service_token, token);
        uint64_t unused;
        CHECK(!wf_driver_try_borrow(&wf_driver_root, &unused));
        CHECK(atomic_load(&wf_driver_root.service_token) == token);
    }
    /* A requested word is OUTSIDE to a borrower, which restores it exactly. */
    uint64_t requested = wf_driver_root.departure | WF_DRIVER_YIELD, borrowed;
    atomic_store(&wf_driver_root.service_token, requested);
    CHECK(wf_driver_try_borrow(&wf_driver_root, &borrowed));
    CHECK(borrowed == requested);
    CHECK((atomic_load(&wf_driver_root.service_token) & WF_DRIVER_PHASE_MASK)
          == WF_DRIVER_BORROWED_SERVICE);
    wf_driver_release_borrow(&wf_driver_root, borrowed);
    CHECK(atomic_load(&wf_driver_root.service_token) == requested);
    fixture_end();
}

static wf_completion_record *park_record(wf_context *context, unsigned route, uint64_t at) {
    wf_completion_record *record = (wf_completion_record *)context->operation.bytes;
    memset(record, 0, sizeof(*record));
    wf_completion_record_init(record);
    record->route = route;
    record->request.kind = route == WF_COMPLETION_ROUTE_TIMER ? WF_FILE_SLEEP : WF_FILE_READ;
    atomic_store(&record->deadline, at);
    context->driver = &wf_driver_root;
    context->record = record;
    wf_context_adopt_wait(&wf_driver_root, context);
    return record;
}

/* No monitor or second executor participates. Force the parked sleep's
 * timer instant to zero, which is due for every monotonic clock result. A
 * run that yields at the monitor's request makes its driver service the
 * sleep before it resumes anyone, so the sleeper runs ahead of the context
 * that yielded, on the first yield and not after WF_DRIVER_REAP_RUNS. */
static void yield_services_before_resuming(void) {
    fixture_begin();
    service_frame busy = {.kind = FRAME_FAIR};
    wf_context child = {.driver = &wf_driver_root, .root = &busy, .resume = &busy};
    wf_completion_record *record = park_record(&wf_context_root, WF_COMPLETION_ROUTE_TIMER, 1u);
    CHECK(wf_driver_root.timer_count == 1u);
    wf_driver_root.timers[0]->timer_at = 0u;
    uint64_t changes = atomic_load(&wf_drivers_changes);
    CHECK(!atomic_load(&wf_driver_root.run_count));
    CHECK(wf_driver_root.runs_since_reap == 0u);
    CHECK(wf_context_run(&wf_driver_root, &child));
    CHECK(busy.stage == 1u);
    CHECK(atomic_load(&wf_invocations[0].sequence) == 2u);
    CHECK(atomic_load(&wf_drivers_changes) == changes);
    CHECK(wf_bridge_record_state(record) == WF_COMPLETION_DONE);
    CHECK(!atomic_load(&wf_driver_root.host_waits));
    CHECK(wf_run_take(&wf_driver_root) == &wf_context_root);
    CHECK(wf_run_take(&wf_driver_root) == &child);
    CHECK(wf_run_take(&wf_driver_root) == NULL);
    /* The returned word answers the request: service holds no YIELD. */
    CHECK((atomic_load(&wf_driver_root.service_token) & WF_DRIVER_PHASE_MASK)
          == WF_DRIVER_SERVICE);
    CHECK(!wf_invocations_active());
    fixture_end();
}

static void announce_idle(wf_driver *driver) {
    wf_quiescence_lock();
    wf_driver_idle_locked(driver);
    wf_quiescence_unlock();
}

static void inactivity_boundaries(void) {
    fixture_begin();
    announce_idle(&wf_driver_root);
    announce_idle(&assistant);
    CHECK(wf_all_contexts_inactive(&wf_driver_root));

    /* A published ready context prevents a report even when every logical
     * driver still has its idle announcement. Taking it reactivates its
     * driver, which announces idleness again when it next finds nothing. */
    wf_context ready = {.driver = &assistant};
    wf_run_push(&assistant, &ready);
    CHECK(!wf_all_contexts_inactive(&wf_driver_root));
    CHECK(wf_run_take(&assistant) == &ready);
    CHECK(!wf_all_contexts_inactive(&wf_driver_root));
    announce_idle(&assistant);
    CHECK(wf_all_contexts_inactive(&wf_driver_root));

    wf_context pending = {0};
    (void)park_record(&pending, WF_COMPLETION_ROUTE_FILE_ADAPTER, 0u);
    CHECK(!wf_all_contexts_inactive(&wf_driver_root));
    wf_context_unpark(&wf_driver_root, &pending);
    wf_context_host_wait_ended(&wf_driver_root);
    CHECK(wf_all_contexts_inactive(&wf_driver_root));

    /* Pause a transfer after its moving announcement and before RESERVED
     * adoption. No other outstanding work may mask this exclusion. */
    atomic_store(&wf_drivers_moving, 1u);
    CHECK(!wf_all_contexts_inactive(&wf_driver_root));
    atomic_store(&wf_drivers_moving, 0u);
    CHECK(wf_all_contexts_inactive(&wf_driver_root));

    /* Startup publishes a table slot before the driver's count: that peer
     * still prevents a report while it has not announced idleness. */
    atomic_store(&wf_driver_count, 1u);
    wf_quiescence_lock();
    wf_driver_activate_locked(&assistant);
    wf_quiescence_unlock();
    CHECK(!wf_all_contexts_inactive(&wf_driver_root));
    announce_idle(&assistant);
    CHECK(wf_all_contexts_inactive(&wf_driver_root));
    /* The displaced-disposition schedules below separately exclude active
     * invocations and published ingress before their ordinary retirement. */
    fixture_end();
}

static void *compute_thread(void *opaque) {
    wf_driver_self = &wf_driver_root;
    wf_driver_service = &wf_driver_root;
    wf_context_run(&wf_driver_root, opaque);
    wf_driver_self = NULL;
    wf_driver_service = NULL;
    return NULL;
}

static void timer_migration(void) {
    fixture_begin();
    service_frame timer = {.kind = FRAME_TIMER};
    service_frame compute = {.kind = FRAME_COMPUTE, .group = {1, 0}};
    wf_context child = {.root = &compute, .resume = &compute, .driver = &wf_driver_root};
    wf_context_root.root = &timer;
    wf_context_root.resume = &timer;
    wf_completion_record *record = park_record(&wf_context_root, WF_COMPLETION_ROUTE_TIMER, 1u);
    /* A peer that finds no OUTSIDE role must still have a finite park: the
     * owner may depart just after its scan. No elapsed-time assertion. */
    CHECK(!wf_driver_assist(&assistant));
    CHECK(wf_driver_wait_ms(&assistant) == WF_DRIVER_ASSIST_WAIT_MS);
    CHECK(atomic_load(&wf_driver_stats[1].borrow_attempts) == 1u);
    CHECK(atomic_load(&wf_driver_stats[1].borrows) == 0u);
    atomic_store(&computing, 0u);
    atomic_store(&release_compute, 0u);
    atomic_store(&ran_timer, 0u);
    pthread_t thread;
    CHECK(pthread_create(&thread, NULL, compute_thread, &child) == 0);
    while (!atomic_load(&computing)) wf_prim_yield();
    wf_driver_self = &assistant;
    wf_driver_service = &assistant;
    wf_executor_index = 1u;
    /* The production idle loop must discover, detach and run the root.
     * The computing invocation does not return until that continuation runs. */
    wf_context_drive(&assistant);
    CHECK(pthread_join(thread, NULL) == 0);
    CHECK(atomic_load(&ran_timer) == 1u);
    CHECK(atomic_load(&wf_context_root_done) == 1u);
    CHECK(record->result.value == 0 && record->result.error_code == 0);
    CHECK(wf_driver_root.parked == NULL && wf_driver_root.timer_count == 0u);
    CHECK(atomic_load(&wf_driver_root.host_waits) == 0u);
    CHECK(wf_run_take(&wf_driver_root) == NULL && wf_run_take(&assistant) == NULL);
    CHECK(wf_context_root.driver == &assistant);
    CHECK(atomic_load(&wf_driver_stats[1].borrows) == 1u);
    CHECK(atomic_load(&wf_driver_stats[1].borrowed_sleeps) == 1u);
    CHECK(atomic_load(&wf_driver_stats[1].borrowed_terminals) == 0u);
    CHECK(atomic_load(&wf_driver_stats[1].stolen_contexts) == 0u);
    compute.group[1] = 0;
    CHECK(child.roster == &wf_contexts);
    wf_context_roster_remove(&child);
    fixture_end();
}

static void *publish_thread(void *opaque) {
    wf_completion_record *record = opaque;
    record->result.kind = WF_FILE_READ;
    record->result.value = 7;
    wf_completion_record_complete(record);
    return NULL;
}

static void publication_during_borrow(void) {
    fixture_begin();
    wf_context context = {0};
    wf_completion_record *record = park_record(&context, WF_COMPLETION_ROUTE_FILE_ADAPTER, 0);
    uint64_t outside = wf_driver_leave_service(&wf_driver_root), borrowed;
    CHECK(wf_driver_try_borrow(&wf_driver_root, &borrowed));
    CHECK(borrowed == outside);
    CHECK(wf_driver_service_only(&assistant, &wf_driver_root, 0) == NULL);
    pthread_t publisher;
    CHECK(pthread_create(&publisher, NULL, publish_thread, record) == 0);
    CHECK(pthread_join(publisher, NULL) == 0);
    /* Completion arrived after a borrowed scan, while the token was still
     * borrowed. A later bounded scan must find it without losing the cursor. */
    wf_context *ready = wf_driver_service_only(&assistant, &wf_driver_root, 0);
    CHECK(ready == &context && ready->next == NULL);
    CHECK(wf_driver_service_only(&assistant, &wf_driver_root, 0) == NULL);
    CHECK(atomic_load(&wf_driver_root.run_count) == 0u);
    CHECK(atomic_load(&assistant.run_count) == 0u);
    CHECK(context.record == NULL && record->result.value == 7);
    CHECK(atomic_load(&wf_driver_stats[1].borrowed_terminals) == 1u);
    CHECK(atomic_load(&wf_driver_stats[1].borrowed_sleeps) == 0u);
    wf_driver_release_borrow(&wf_driver_root, borrowed);
    ready->driver = &assistant;
    wf_run_push(&assistant, ready);
    wf_driver_return_service(&wf_driver_root, outside);
    CHECK(!wf_context_harvest(&wf_driver_root));
    CHECK(wf_run_take(&assistant) == &context);
    CHECK(wf_run_take(&assistant) == NULL);
    fixture_end();
}

static void bounded_scan(void) {
    fixture_begin();
    wf_context contexts[WF_BRIDGE_REAP_BUDGET + 1u] = {0};
    /* The due timer is beyond the first batch of nonterminal engine work. */
    wf_completion_record *timer = park_record(&contexts[0], WF_COMPLETION_ROUTE_TIMER, 1u);
    for (unsigned i = 1; i <= WF_BRIDGE_REAP_BUDGET; ++i)
        (void)park_record(&contexts[i], WF_COMPLETION_ROUTE_FILE_ADAPTER, 1u);
    uint64_t outside = wf_driver_leave_service(&wf_driver_root), borrowed;
    CHECK(wf_driver_try_borrow(&wf_driver_root, &borrowed));
    CHECK(wf_driver_service_only(&assistant, &wf_driver_root, 1u) == NULL);
    CHECK(wf_driver_service_only(&assistant, &wf_driver_root, 1u) == &contexts[0]);
    CHECK(wf_bridge_record_state(timer) == WF_COMPLETION_DONE);
    /* A borrower neither executes queued host work nor cancels through TLS. */
    for (unsigned i = 1; i <= WF_BRIDGE_REAP_BUDGET; ++i) {
        wf_completion_record *record = contexts[i].record;
        CHECK(wf_bridge_record_state(record) == WF_COMPLETION_PENDING);
        CHECK(atomic_load(&record->deadline) == 1u);
        wf_context_unpark(&wf_driver_root, &contexts[i]);
        wf_context_host_wait_ended(&wf_driver_root);
    }
    CHECK(wf_driver_root.borrow_cursor == NULL);
    wf_driver_release_borrow(&wf_driver_root, borrowed);
    wf_driver_return_service(&wf_driver_root, outside);
    fixture_end();
}

static void adoption_and_early_wake(void) {
    fixture_begin();
    wf_context context = {0};
    wf_cancel *source = wf__cancel_new();
    wf_completion_record *record = (wf_completion_record *)context.operation.bytes;
    wf_context_current = &context;
    context.driver = &wf_driver_root;
    uint64_t outside = wf_driver_leave_service(&wf_driver_root), borrowed;
    CHECK(wf__completion_sleep_watched_submit(UINT64_MAX - 1u, source, record) == 2);
    CHECK(wf__context_wait(record, &context) == 1);
    CHECK(wf_driver_try_borrow(&wf_driver_root, &borrowed));
    CHECK(wf_driver_root.cancel_waits == NULL && wf_driver_root.parked == NULL);
    CHECK(wf_driver_root.timer_count == 0u);
    CHECK(wf_driver_service_only(&assistant, &wf_driver_root, UINT64_MAX - 1u) == NULL);
    wf_driver_release_borrow(&wf_driver_root, borrowed);
    /* Model a firing already consumed before the wait is adopted. */
    atomic_store(&source->fired, 1u);
    atomic_store(&wf_driver_root.cancel_pending, 0u);
    wf_context_current = NULL;
    wf_driver_return_service(&wf_driver_root, outside);
    wf_context_adopt_wait(&wf_driver_root, &context);
    CHECK(atomic_load(&wf_driver_root.cancel_pending) == 1u);
    outside = wf_driver_leave_service(&wf_driver_root);
    CHECK(wf_driver_try_borrow(&wf_driver_root, &borrowed));
    CHECK(wf_driver_service_only(&assistant, &wf_driver_root, 0u) == &context);
    CHECK(wf__completion_cancelled(record));
    CHECK(atomic_load(&wf_driver_stats[1].borrowed_sleeps) == 0u);
    CHECK(atomic_load(&wf_driver_stats[1].borrowed_terminals) == 0u);
    CHECK(wf_driver_root.cancel_waits == NULL && context.timer_slot == 0u);
    wf_driver_release_borrow(&wf_driver_root, borrowed);
    wf_driver_return_service(&wf_driver_root, outside);
    CHECK(wf__shared_release(source));
    wf__shared_free(source);

    service_frame early = {.kind = FRAME_EARLY_WAKE, .group = {1, 0}};
    context.root = &early;
    context.resume = &early;
    wf_context_run(&wf_driver_root, &context);
    CHECK(atomic_load(&context.wake_gate) == WF_WAKE_NONE);
    CHECK(wf_run_take(&wf_driver_root) == &context);
    CHECK(wf_run_take(&wf_driver_root) == NULL);
    CHECK(context.roster == &wf_contexts && context.identity == 1u);
    wf_context_roster_remove(&context);
    fixture_end();
}

/* This fixture grants a spare without starting a worker, letting the test
 * choose exactly when RESERVED is acquired. Its clock is explicit data. */
static void handoff_fixture(void) {
    fixture_begin();
    atomic_store(&wf_driver_count, 1u);
    atomic_store(&wf_drivers[1], NULL);
    wf_executor_init(0u, NULL);
    wf_executor_init(1u, NULL);
    wf_executor_count = 2u;
    wf_executors[1].available = 1u;
}

static void handoff_fixture_end(void) {
    CHECK(!atomic_load(&wf_driver_root.ingress_count));
    CHECK(!wf_invocations_active());
    CHECK(wf_completion_runtime_destroy(&wf_executors[0].wake) == 0);
    CHECK(wf_completion_runtime_destroy(&wf_executors[1].wake) == 0);
    fixture_end();
}

static void take_reservation(unsigned index) {
    wf_spin_lock(&wf_executor_lock);
    CHECK(wf_executors[index].assignment == &wf_driver_root);
    wf_executors[index].assignment = NULL;
    wf_spin_unlock(&wf_executor_lock);
    wf_executor_index = index;
    wf_driver_acquire_reserved(&wf_driver_root);
}

#if !defined(_WIN32)
static void takeover_preserves_periodic_file_work(void) {
    handoff_fixture();
    CHECK(wf_file_adapter_helper_count(&wf_bridge_adapter) == 0u);
    int descriptors[2];
    CHECK(pipe(descriptors) == 0);
    wf_context writer = {.driver = &wf_driver_root};
    service_frame ready = {.kind = FRAME_WAIT_FINISH, .stage = 1u};
    wf_context_root.root = wf_context_root.resume = &ready;
    const char byte = 'x';
    wf__completion_file_write_submit(descriptors[1], &byte, sizeof(byte), writer.operation.bytes);
    wf_completion_record *record = (wf_completion_record *)writer.operation.bytes;
    writer.record = record;
    CHECK(record->route == WF_COMPLETION_ROUTE_FILE_ADAPTER);
    CHECK(wf_file_adapter_queued(&wf_bridge_adapter) == 1u);
    wf_context_adopt_wait(&wf_driver_root, &writer);
    wf_run_push(&wf_driver_root, &wf_context_root);
    wf_driver_root.runs_since_reap = WF_DRIVER_REAP_RUNS - 1u;

    uint64_t outside = wf_driver_leave_service(&wf_driver_root);
    CHECK(wf_driver_reassign(&wf_driver_root, outside));
    take_reservation(1u);
    /* The pipe can accept the byte, so an incorrect execution finishes
     * and fails this assertion instead of hanging the test. */
    CHECK(wf_bridge_record_state(record) == WF_COMPLETION_PENDING);
    CHECK(wf_file_adapter_queued(&wf_bridge_adapter) == 1u);
    CHECK(wf_run_take(&wf_driver_root) == &wf_context_root);

    /* The next resumption owes a full reap, even across a takeover. */
    CHECK(wf_context_run(&wf_driver_root, &wf_context_root));
    CHECK(wf_bridge_record_state(record) == WF_COMPLETION_DONE);
    char received;
    CHECK(record->result.value == sizeof(byte));
    CHECK(read(descriptors[0], &received, sizeof(received)) == sizeof(received));
    CHECK(received == byte);
    CHECK(wf_run_take(&wf_driver_root) == &writer);
    CHECK(wf_run_take(&wf_driver_root) == NULL);
    CHECK(close(descriptors[0]) == 0 && close(descriptors[1]) == 0);
    handoff_fixture_end();
}
#endif

typedef struct monitor_race {
    _Atomic unsigned start, finished;
    uint64_t token;
    int won;
} monitor_race;

static void *monitor_racer(void *opaque) {
    monitor_race *race = opaque;
    while (!atomic_load(&race->start)) wf_prim_yield();
    race->won = wf_driver_reassign(&wf_driver_root, race->token);
    atomic_store(&race->finished, 1u);
    return NULL;
}

/* The handoff claims only the exact word of one run, OUTSIDE or YIELD, and
 * loses to that run's return; a borrow, a newer run and an alone role each
 * refuse it, leaving the word as it was. */
static void reassignment_races(void) {
    handoff_fixture();
    wf_context timer = {0};
    wf_completion_record *record = park_record(&timer, WF_COMPLETION_ROUTE_TIMER, UINT64_MAX - 1u);
    uint64_t prior = 0u;
    for (unsigned monitor_first = 0; monitor_first < 2u; ++monitor_first) {
        for (unsigned repeat = 0; repeat < 4u; ++repeat) {
            unsigned spare = 1u - wf_executor_index;
            wf_executors[wf_executor_index].available = 0u;
            wf_executors[spare].available = 1u;
            uint64_t outside = wf_driver_leave_service(&wf_driver_root);
            uint64_t word = repeat % 2u
                ? (outside & ~WF_DRIVER_PHASE_MASK) | WF_DRIVER_YIELD : outside;
            atomic_store(&wf_driver_root.service_token, word);
            uint64_t borrowed;
            CHECK(wf_driver_try_borrow(&wf_driver_root, &borrowed));
            CHECK(borrowed == word);
            CHECK(!wf_driver_reassign(&wf_driver_root, word));
            wf_driver_release_borrow(&wf_driver_root, borrowed);
            CHECK(atomic_load(&wf_driver_root.service_token) == word);
            if (prior) {
                uint64_t stale = (prior & ~WF_DRIVER_PHASE_MASK) | WF_DRIVER_YIELD;
                CHECK(!wf_driver_reassign(&wf_driver_root, stale));
                CHECK(atomic_load(&wf_driver_root.service_token) == word);
            }
            monitor_race race = {.token = word};
            pthread_t thread;
            CHECK(pthread_create(&thread, NULL, monitor_racer, &race) == 0);
            if (!monitor_first) CHECK(wf_driver_return_service(&wf_driver_root, outside));
            atomic_store(&race.start, 1u);
            while (!atomic_load(&race.finished)) wf_prim_yield();
            CHECK(race.won == (int)monitor_first);
            if (monitor_first) {
                CHECK(!wf_driver_return_service(&wf_driver_root, outside));
                CHECK(atomic_load(&wf_drivers_moving) == 1u);
                CHECK(!wf_driver_try_borrow(&wf_driver_root, &borrowed));
                take_reservation(spare);
                CHECK(wf_bridge_record_state(record) == WF_COMPLETION_PENDING);
                CHECK(wf_driver_root.parked == &timer && wf_driver_root.timer_count == 1u);
                CHECK(!wf_driver_try_return(&wf_driver_root, outside));
            }
            if (prior) CHECK(!wf_driver_try_return(&wf_driver_root, prior));
            prior = outside;
            CHECK(pthread_join(thread, NULL) == 0);
        }
    }
    /* A role left alone by a completed borrow is not handed over: the
     * recheck under PROBE restores the exact word. */
    uint64_t outside = wf_driver_leave_service(&wf_driver_root), borrowed;
    CHECK(wf_driver_try_borrow(&wf_driver_root, &borrowed));
    wf_context_unpark(&wf_driver_root, &timer);
    wf_context_host_wait_ended(&wf_driver_root);
    wf_driver_release_borrow(&wf_driver_root, borrowed);
    wf_executors[wf_executor_index].available = 0u;
    wf_executors[1u - wf_executor_index].available = 1u;
    CHECK(!wf_driver_reassign(&wf_driver_root, outside));
    CHECK(atomic_load(&wf_driver_root.service_token) == outside);
    CHECK(wf_driver_return_service(&wf_driver_root, outside));
    handoff_fixture_end();
}

/* The monitor's two stages, on explicit instants: a run is first seen; once
 * it has lasted WF_HANDOFF_TAU_NS while the role has another context it is
 * asked to yield; one WF_MONITOR_PERIOD_NS after the request, still the same
 * run, it loses the role. An alone role, a borrowed word and a new run each
 * stop or restart the count. */
static void monitor_watch_stages(void) {
    handoff_fixture();
    wf_monitor_sighting *sighting = &wf_monitor_sightings[0];
    const uint64_t t0 = 1000u;
    uint64_t outside = wf_driver_leave_service(&wf_driver_root);
    uint64_t run = outside & ~WF_DRIVER_PHASE_MASK;

    /* Alone: however long the run, nothing is asked. */
    CHECK(wf_monitor_watch(&wf_driver_root, t0) == WF_WATCH_NONE);
    CHECK(sighting->run == run && sighting->since == t0);
    CHECK(wf_monitor_watch(&wf_driver_root, t0 + 50u * WF_HANDOFF_TAU_NS) == WF_WATCH_NONE);
    CHECK(atomic_load(&wf_driver_root.service_token) == outside);

    /* Each kind of other context makes the role not alone. */
    for (unsigned kind = 0u; kind < 3u; ++kind) {
        atomic_store(&wf_driver_root.host_waits, kind == 0u);
        atomic_store(&wf_driver_root.run_count, kind == 1u);
        atomic_store(&wf_driver_root.ingress_count, kind == 2u);
        CHECK(!wf_driver_alone(&wf_driver_root));
    }
    atomic_store(&wf_driver_root.run_count, 0u);
    atomic_store(&wf_driver_root.ingress_count, 0u);
    CHECK(wf_driver_alone(&wf_driver_root));

    /* A new run restarts the count: the first sighting of it asks nothing.
     * The driver parks a sleep in service before the run departs. */
    CHECK(wf_driver_return_service(&wf_driver_root, outside));
    wf_context timer = {0};
    wf_completion_record *record = park_record(&timer, WF_COMPLETION_ROUTE_TIMER, UINT64_MAX - 1u);
    CHECK(atomic_load(&wf_driver_root.host_waits) == 1u);
    outside = wf_driver_leave_service(&wf_driver_root);
    run = outside & ~WF_DRIVER_PHASE_MASK;
    CHECK(wf_monitor_watch(&wf_driver_root, t0) == WF_WATCH_NONE);
    CHECK(wf_monitor_watch(&wf_driver_root, t0 + WF_HANDOFF_TAU_NS - 1u) == WF_WATCH_NONE);
    CHECK(atomic_load(&wf_driver_root.service_token) == outside);
    CHECK(wf_monitor_watch(&wf_driver_root, t0 + WF_HANDOFF_TAU_NS) == WF_WATCH_REQUESTED);
    CHECK(atomic_load(&wf_driver_root.service_token) == (run | WF_DRIVER_YIELD));
    CHECK(atomic_load(&wf_driver_stats[0].yield_requests) == 1u);
    const uint64_t asked = t0 + WF_HANDOFF_TAU_NS;
    CHECK(wf_monitor_watch(&wf_driver_root, asked + WF_MONITOR_PERIOD_NS - 1u) == WF_WATCH_NONE);

    /* A borrow of the requested word keeps the sighting and is restored. */
    uint64_t borrowed;
    CHECK(wf_driver_try_borrow(&wf_driver_root, &borrowed));
    CHECK(wf_monitor_watch(&wf_driver_root, asked + 5u * WF_MONITOR_PERIOD_NS) == WF_WATCH_NONE);
    CHECK(sighting->run == run && sighting->requested == asked);
    wf_driver_release_borrow(&wf_driver_root, borrowed);
    CHECK(atomic_load(&wf_driver_root.service_token) == (run | WF_DRIVER_YIELD));

    /* No spare: the miss is counted and the word stays. */
    wf_executors[1].available = 0u;
    CHECK(wf_monitor_watch(&wf_driver_root, asked + WF_MONITOR_PERIOD_NS) == WF_WATCH_NONE);
    CHECK(atomic_load(&wf_driver_stats[0].reserve_misses) == 1u);
    CHECK(atomic_load(&wf_driver_root.service_token) == (run | WF_DRIVER_YIELD));

    /* Became alone after the request: no handoff, the request stands. */
    wf_executors[1].available = 1u;
    atomic_store(&wf_driver_root.host_waits, 0u);
    CHECK(wf_monitor_watch(&wf_driver_root, asked + WF_MONITOR_PERIOD_NS) == WF_WATCH_NONE);
    CHECK(atomic_load(&wf_driver_root.service_token) == (run | WF_DRIVER_YIELD));
    atomic_store(&wf_driver_root.host_waits, 1u);

    /* The run never reached a boundary: the role goes to the spare. */
    CHECK(wf_monitor_watch(&wf_driver_root, asked + WF_MONITOR_PERIOD_NS) == WF_WATCH_REASSIGNED);
    CHECK(atomic_load(&wf_driver_stats[0].reassignments) == 1u);
    CHECK(!wf_driver_try_return(&wf_driver_root, outside));
    take_reservation(1u);
    CHECK(wf_bridge_record_state(record) == WF_COMPLETION_PENDING);
    CHECK(wf_driver_root.parked == &timer && wf_driver_root.timer_count == 1u);
    CHECK(wf_monitor_watch(&wf_driver_root, asked + 9u * WF_MONITOR_PERIOD_NS) == WF_WATCH_NONE);
    CHECK(sighting->run == 0u);

    /* A run that answers the request returns from YIELD to SERVICE. */
    outside = wf_driver_leave_service(&wf_driver_root);
    CHECK(wf_monitor_watch(&wf_driver_root, t0) == WF_WATCH_NONE);
    CHECK(wf_monitor_watch(&wf_driver_root, t0 + WF_HANDOFF_TAU_NS) == WF_WATCH_REQUESTED);
    CHECK(wf_driver_return_service(&wf_driver_root, outside));
    CHECK((atomic_load(&wf_driver_root.service_token) & WF_DRIVER_PHASE_MASK)
          == WF_DRIVER_SERVICE);
    wf_context_unpark(&wf_driver_root, &timer);
    wf_context_host_wait_ended(&wf_driver_root);
    handoff_fixture_end();
}

static void displaced_dispositions(void) {
    for (unsigned schedule = 0u; schedule < 6u; ++schedule) {
        unsigned registered = schedule / 3u;
        unsigned disposition = WF_HAND_BACK_WAIT + schedule % 3u;
        handoff_fixture();
        handoff_map = wf_cmap_create_entries(8u, 8u, 64u);
        service_frame timer = {.kind = FRAME_HANDOFF_TIMER};
        service_frame compute = {.kind = FRAME_HANDOFF_COMPUTE, .handback = disposition};
        uint64_t group[2] = {1u, 0u};
        size_t granted;
        wf_context *child = wf_pool_take(sizeof(*child), &granted);
        memset(child, 0, offsetof(wf_context, roster_next));
        child->pool_bytes = granted;
        child->root = child->resume = &compute;
        child->driver = &wf_driver_root;
        child->group = group;
        if (registered) {
            /* Give the displaced invocation a genuine earlier join wait;
             * membership must survive its wake and the later handoff. */
            compute.group[0] = 1u;
            wf_context_current = child;
            CHECK(wf__context_join_wait(compute.group, &compute,
                "waits before a displaced return") == 1);
            wf_context_commit_wake(child);
            wf_group_finish(compute.group);
            CHECK(wf_run_take(&wf_driver_root) == child);
            CHECK(child->identity == 1u);
            wf_context_current = NULL;
        }
        atomic_store(&wf_context_live, 1u);
        wf_context_root.root = wf_context_root.resume = &timer;
        wf_completion_record *record = park_record(&wf_context_root, WF_COMPLETION_ROUTE_TIMER, 1u);
        wf_context_root.timer_at = 0u;
        wf_context ready = {.driver = &wf_driver_root};
        wf_run_push(&wf_driver_root, &ready);
        atomic_store(&computing, 0u);
        atomic_store(&release_compute, 0u);
        atomic_store(&ran_timer, 0u);
        pthread_t thread;
        CHECK(pthread_create(&thread, NULL, compute_thread, child) == 0);
        while (!atomic_load(&computing)) wf_prim_yield();
        CHECK(wf_monitor_scan(1u) == WF_MONITOR_PERIOD_MS);
        CHECK(wf_monitor_scan(1u + WF_HANDOFF_TAU_NS) == WF_MONITOR_PERIOD_MS);
        CHECK(atomic_load(&wf_driver_stats[0].yield_requests) == 1u);
        wf_executors[1].available = 0u;
        const uint64_t due = 1u + WF_HANDOFF_TAU_NS + WF_MONITOR_PERIOD_NS;
        CHECK(wf_monitor_scan(due) == WF_MONITOR_PERIOD_MS);
        CHECK(atomic_load(&wf_driver_stats[0].reserve_misses) == 1u);
        wf_executors[1].available = 1u;
        CHECK(wf_monitor_scan(due) == WF_MONITOR_PERIOD_MS);
        CHECK(atomic_load(&wf_driver_stats[0].reassignments) == 1u);
        take_reservation(1u);
        CHECK(wf_bridge_record_state(record) == WF_COMPLETION_DONE);
        CHECK(!wf_driver_root.timer_count && !atomic_load(&wf_driver_root.host_waits));
        CHECK(wf_run_take(&wf_driver_root) == &ready);
        CHECK(wf_run_take(&wf_driver_root) == &wf_context_root);
        CHECK(wf_run_take(&wf_driver_root) == NULL);
        CHECK(wf_context_run(&wf_driver_root, &wf_context_root));
        CHECK(atomic_load(&ran_timer) == 1u);
        CHECK(atomic_load(&wf_invocations[0].sequence) & 1u);
        CHECK(!(atomic_load(&wf_invocations[1].sequence) & 1u));
        /* Every logical role looks idle, but the old executor holds a map
         * entry and can still make progress. It must not be declared stuck. */
        wf_quiescence_lock();
        wf_driver_idle_locked(&wf_driver_root);
        wf_quiescence_unlock();
        CHECK(!wf_all_contexts_inactive(&wf_driver_root));
        atomic_store(&release_compute, 1u);
        CHECK(pthread_join(thread, NULL) == 0);
        CHECK(atomic_load(&wf_driver_root.ingress_count) == 1u);
        CHECK(atomic_load(&wf_driver_stats[0].ingress_commits) == 1u);
        CHECK((child->roster != NULL) == (int)registered);
        CHECK(wf_context_root.roster == NULL);
        CHECK(wf_contexts.head == (registered ? child : NULL));
        CHECK(!wf_all_contexts_inactive(&wf_driver_root));
        CHECK(wf_driver_adopt_ingress(&wf_driver_root));
        CHECK(!wf_driver_adopt_ingress(&wf_driver_root));
        if (disposition == WF_HAND_BACK_COMPLETE) {
            CHECK(group[0] == 0u && atomic_load(&wf_context_live) == 0u);
            CHECK(atomic_load(&destroyed_child) == 1u);
            CHECK(wf_contexts.head == NULL);
        } else {
            if (disposition == WF_HAND_BACK_WAIT) {
                CHECK(wf_driver_root.parked == child);
                CHECK(atomic_load(&wf_driver_root.host_waits) == 1u);
                wf_completion_record_complete(child->record);
            }
            CHECK(wf_run_take(&wf_driver_root) == child);
            CHECK((child->roster != NULL) == (int)registered);
            if (registered) {
                CHECK(child->identity == 1u && wf_contexts.next_identity == 2u);
                CHECK(strcmp(atomic_load(&child->wait_site),
                    "waits before a displaced return") == 0);
                wf_context_roster_remove(child);
            }
            wf_pool_give(child, granted);
            atomic_store(&wf_context_live, 0u);
        }
        CHECK(wf_run_take(&wf_driver_root) == NULL);
        wf_quiescence_lock();
        wf_driver_idle_locked(&wf_driver_root);
        wf_quiescence_unlock();
        CHECK(wf_all_contexts_inactive(&wf_driver_root));
        wf_cmap_destroy(handoff_map);
        handoff_map = NULL;
        handoff_fixture_end();
    }
}

static void root_ingress_quiescence(void) {
    handoff_fixture();
    wf_context_root.disposition = WF_HAND_BACK_COMPLETE;
    wf_invocation_begin();
    wf_context_ingress(&wf_driver_root, &wf_context_root);
    CHECK(!wf_drivers_quiescent());
    /* Pause an owner between the two production adoption steps: publishing
     * root_done is not permission to tear down the ingress it came through. */
    wf_spin_lock(&wf_driver_root.ingress_lock);
    CHECK(wf_driver_root.ingress_head == &wf_context_root);
    wf_driver_root.ingress_head = wf_driver_root.ingress_tail = NULL;
    wf_spin_unlock(&wf_driver_root.ingress_lock);
    wf_context_adopt(&wf_driver_root, &wf_context_root);
    CHECK(atomic_load(&wf_context_root_done));
    CHECK(wf_context_root.roster == NULL && wf_contexts.head == NULL);
    CHECK(!wf_drivers_quiescent());
    atomic_fetch_add(&wf_drivers_changes, 1u);
    atomic_fetch_sub(&wf_driver_root.ingress_count, 1u);
    CHECK(!wf_drivers_quiescent());
    uint64_t epoch = wf_completion_wake_epoch(wf_driver_root.runtime);
    wf_context_retire(&wf_driver_root, 0);
    CHECK(wf_completion_wake_epoch(wf_driver_root.runtime) != epoch);
    CHECK(wf_drivers_quiescent());
    handoff_fixture_end();
}

static void readiness_ingress_bound(void) {
    handoff_fixture();
    CHECK(wf_driver_poll_wait_ms(&wf_driver_root) == -1);
    wf_invocation_begin();
    CHECK(wf_driver_poll_wait_ms(&wf_driver_root) == 1);
#if !defined(_WIN32)
    int descriptors[2];
    CHECK(pipe(descriptors) == 0);
    wf_context polling = {.poll_descriptor = descriptors[0], .poll_events = WF_FILE_READABLE};
    wf_driver_root.polling = &polling;
    wf_driver_root.polling_count = 1u;
    /* No descriptor ever becomes ready. The production-selected finite
     * wait must return so that a later ingress can be adopted. */
    CHECK(!wf_context_poll(&wf_driver_root, wf_driver_poll_wait_ms(&wf_driver_root)));
    wf_driver_root.polling = NULL;
    wf_driver_root.polling_count = 0u;
    CHECK(close(descriptors[0]) == 0 && close(descriptors[1]) == 0);
#endif
    wf_context ready = {.driver = &wf_driver_root, .disposition = WF_HAND_BACK_READY};
    wf_context_ingress(&wf_driver_root, &ready);
    wf_invocation_end();
    CHECK(wf_driver_poll_wait_ms(&wf_driver_root) == 0);
    CHECK(wf_driver_adopt_ingress(&wf_driver_root));
    CHECK(wf_run_take(&wf_driver_root) == &ready);
    CHECK(wf_run_take(&wf_driver_root) == NULL);
    handoff_fixture_end();
}

static void *launcher_main(void *opaque) {
    launcher_thread = pthread_self();
    wf__context_root_begin();
    wf__context_root_run(opaque);
    return NULL;
}

static void root_takeover_cleanup(void) {
    /* Actual warm-spare, monitor and launcher lifecycle, with barriers in
     * the handwritten frames. No elapsed time selects success. */
    fixture_begin();
    fixture_end();
    atomic_store(&wf_monitor_stopping, 0u);
    atomic_store(&wf_monitor_exited, 0u);
    atomic_store(&computing, 0u);
    atomic_store(&release_compute, 0u);
    atomic_store(&ran_timer, 0u);
    service_frame root = {.kind = FRAME_LAUNCHER};
    pthread_t thread;
    CHECK(pthread_create(&thread, NULL, launcher_main, &root) == 0);
    while (!atomic_load(&computing) || !atomic_load(&ran_timer)
        || !atomic_load(&wf_driver_root.idle)) wf_prim_yield();
    CHECK(!wf_all_contexts_inactive(&wf_driver_root));
    CHECK(!atomic_load(&destroyed_child) && !atomic_load(&destroyed_root));
    atomic_store(&release_compute, 1u);
    CHECK(pthread_join(thread, NULL) == 0);
    CHECK(atomic_load(&destroyed_child) == 1u && atomic_load(&destroyed_root) == 1u);
    CHECK(atomic_load(&wf_driver_stats[0].reassignments) == 1u);
    CHECK(atomic_load(&wf_driver_stats[0].ingress_commits) == 1u);
    CHECK(!atomic_load(&wf_drivers_moving) && !wf_invocations_active());
    CHECK(!wf_driver_root.ingress_head && !wf_driver_root.parked);
    wf_pool_give(wf_driver_root.timers, wf_driver_root.timer_bytes);
}

int main(void) {
    wf_test_guard_start(30);
    wf_bridge_require();
    CHECK(!wf_bridge_ring_ready()); /* deterministic service-only fixture */
    wf_test_guard_phase("a pass unwinds only for a yield request or a displacement");
    fair_yield_boundaries();
    wf_test_guard_phase("a yielded run's driver services an expired sleep before resuming anyone");
    yield_services_before_resuming();
    wf_test_guard_phase("executor generations reject complete intervening invocations");
    invocation_collections();
    wf_test_guard_phase("persistent idle scans and searcher claim ownership");
    idle_quiescence();
    wf_test_guard_phase("wait-site stores, wake retention and live-context roster removal");
    wait_sites_and_roster();
    wf_test_guard_phase("first real join or guard registration, early wake and zero-unit guard");
    lazy_wait_registration();
    wf_test_guard_phase("registered completion unlinks before destroy and pool reuse reinitializes");
    wait_finish_and_reuse();
    wf_test_guard_phase("startup publication wakes an obsolete unbounded park");
    startup_publication();
    wf_test_guard_phase("ready-queue steals have separate attribution");
    steal_attribution();
    wf_test_guard_phase("return versus borrow, excluded phases and stale epochs");
    ownership_races();
    wf_test_guard_phase("inactive report excludes ready work, host waits, transfer and a nonidle peer");
    inactivity_boundaries();
    wf_test_guard_phase("due timer runs on assisting driver while owner computes");
    timer_migration();
    wf_test_guard_phase("completion publication during borrowing");
    publication_during_borrow();
    wf_test_guard_phase("bounded scan and engine work left untouched");
    bounded_scan();
    wf_test_guard_phase("post-unwind registration and early external wake");
    adoption_and_early_wake();
    wf_test_guard_phase("return versus monitor, borrow exclusion and repeated stale epochs");
    reassignment_races();
#if !defined(_WIN32)
    wf_test_guard_phase("takeover leaves a queued pipe write for the next periodic reap");
    takeover_preserves_periodic_file_work();
#endif
    wf_test_guard_phase("the monitor asks a long run beside others to yield, then hands its role over");
    monitor_watch_stages();
    wf_test_guard_phase("timer takeover, physical map users and exactly-once ingress dispositions");
    displaced_dispositions();
    wf_test_guard_phase("root COMPLETE ingress stays live until adoption retires");
    root_ingress_quiescence();
    wf_test_guard_phase("descriptor polling observes displaced ingress without a ready descriptor");
    readiness_ingress_bound();
    wf_test_guard_phase("root takeover, displaced false-stuck prevention and launcher cleanup once");
    root_takeover_cleanup();
    wf_test_guard_finish();
    return 0;
}
