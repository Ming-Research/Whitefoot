#!/bin/sh
# Exercise the gate wrapper's ownership and exit-status boundaries cheaply.
#
# The cases run in groups, and the groups run side by side. Each group has a
# directory of its own with its own lock in it, so no group takes another's
# lock, reads its record or counts its processes. The cases of one group run in
# order, as some read what an earlier one wrote. The test takes about as long as
# its slowest group, and that time is mostly the wrapper's own waiting: the 1 s
# limit, the 0.5 s it waits before it fails a command that left a process
# behind, and its poll every 0.1 s. A case waits for the event it stands for,
# never for a fixed time. Each such wait gives up after about a minute, so a hang
# fails its case and a slow machine does not.
set -eu
runner=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)/run-check.pl
work=$(mktemp -d "${TMPDIR:-/tmp}/whitefoot-check-test.XXXXXX")
trap 'rm -rf "$work"' EXIT
unset WHITEFOOT_CHECK_OWNER WHITEFOOT_CHECK_STAGE_GROUP WHITEFOOT_TIME_BUDGET_RECORD WHITEFOOT_TIME_BUDGET_FILE WHITEFOOT_CPUINFO
# The final verdict does not read the CI event, the workflow's name or the ref:
# an overrun never fails a job wherever it runs. The test itself runs in CI, in
# a push to main among others, so a case that names an event names it itself
# and no case may inherit the one it runs in.
unset GITHUB_EVENT_NAME GITHUB_REF GITHUB_WORKFLOW

# The final verdict of a record, as the event and ref name it.
verdict_as() {
    env GITHUB_EVENT_NAME="$1" GITHUB_REF="$2" perl "$runner" --budget-verdict "$3"
}
# As a push to main runs it, and as the check before a merge does (the
# engine's manual run of a workflow on a work's branch).
verdict_main() { verdict_as push refs/heads/main "$1"; }
verdict_premerge() { verdict_as workflow_dispatch refs/heads/work-1 "$1"; }

# Wait until a command in the background has written the file that marks a
# point in it. The bound only stops a hang.
appears() {
    attempt=0
    while [ ! -s "$1" ]; do
        attempt=$((attempt + 1))
        if [ "$attempt" -ge 6000 ]; then
            echo "$1 was not written" >&2
            return 1
        fi
        sleep 0.01
    done
}

# Wait until the process whose id the file holds has gone. A process the
# wrapper killed is gone at once; one it left behind lives for its 120 seconds.
gone() {
    pid=$(cat "$1")
    if [ -z "$pid" ]; then
        echo "$1 holds no process id" >&2
        return 1
    fi
    attempt=0
    while kill -0 "$pid" 2>/dev/null; do
        attempt=$((attempt + 1))
        if [ "$attempt" -ge 6000 ]; then
            echo "process $pid of $1 is still running" >&2
            return 1
        fi
        sleep 0.01
    done
}

# A command's own status passes through, and a nested wrapper runs inside its
# owner's lock.
group_status() {
    status=0
    perl "$runner" failure sh -c 'exit 17' > "$dir/failure.log" 2>&1 || status=$?
    test "$status" -eq 17
    test ! -e "$dir/lock"

    perl "$runner" parent perl "$runner" nested true > "$dir/nested.log" 2>&1
    test ! -e "$dir/lock"
}

# The holder keeps the lock until the competing command has been refused.
group_exclusion() {
    perl "$runner" holder sh -c \
        'echo held > "$1"; n=0; while [ ! -e "$2" ] && [ "$n" -lt 6000 ]; do n=$((n + 1)); sleep 0.01; done' \
        sh "$dir/ready" "$dir/release" > "$dir/holder.log" 2>&1 &
    holder=$!
    trap 'touch "$dir/release"; wait "$holder" 2>/dev/null || :' EXIT
    appears "$dir/ready"
    status=0
    perl "$runner" competing true > "$dir/competing.log" 2>&1 || status=$?
    test "$status" -eq 75
    grep -q 'already owned' "$dir/competing.log"
    touch "$dir/release"
    wait "$holder"
    trap - EXIT
    test ! -e "$dir/lock"
}

# The call that gives a command its own group may be refused after the group is
# set, as macOS does when the wrapper's two processes make it at once: the
# command then runs. Refused with no group set, it does not.
group_refused_group() {
    cat > "$dir/Refused.pm" <<'PERL'
package Refused;
use POSIX ();
my $real = \&POSIX::setpgid;
no warnings 'redefine';
*POSIX::setpgid = sub {
    $real->(@_) if $ENV{REFUSED_AFTER_SETTING};
    $! = POSIX::EPERM();
    return undef;
};
1;
PERL
    REFUSED_AFTER_SETTING=1 perl -I"$dir" -MRefused "$runner" set sh -c 'echo ran > "$1"' sh "$dir/set" \
        > "$dir/set.log" 2>&1 || { cat "$dir/set.log"; return 1; }
    test -s "$dir/set"
    status=0
    REFUSED_AFTER_SETTING= perl -I"$dir" -MRefused "$runner" unset sh -c 'echo ran > "$1"' sh "$dir/unset" \
        > "$dir/unset.log" 2>&1 || status=$?
    test "$status" -ne 0
    test ! -e "$dir/unset"
    grep -q '^create check process group: ' "$dir/unset.log"
}

# Parallelism stays Cargo's and the test harness's own default unless named.
group_parallelism() {
    (
        unset CARGO_BUILD_JOBS RUST_TEST_THREADS
        perl "$runner" defaults sh -c 'test -z "${CARGO_BUILD_JOBS+set}${RUST_TEST_THREADS+set}"'
    ) > "$dir/defaults.log" 2>&1
    (
        CARGO_BUILD_JOBS=1 RUST_TEST_THREADS=1
        export CARGO_BUILD_JOBS RUST_TEST_THREADS
        perl "$runner" chosen sh -c 'test "$CARGO_BUILD_JOBS:$RUST_TEST_THREADS" = 1:1'
    ) > "$dir/chosen.log" 2>&1
    test ! -e "$dir/lock"
}

# A command past its limit is stopped with its whole group. The limit is the
# shortest the wrapper takes, 1 s, and there is no grace before KILL: a group
# that honours TERM is gone either way, and the grace has the next case.
group_timeout() {
    test_table
    status=0
    WHITEFOOT_TIME_BUDGET_RECORD=$dir/record WHITEFOOT_CHECK_TIMEOUT=1 WHITEFOOT_CHECK_KILL_AFTER=0 \
        perl "$work/run-host.pl" linux "$runner" timeout sh -c \
        'sleep 120 & echo $! > "$1"; wait' sh "$dir/child" \
        > "$dir/timeout.log" 2>&1 || status=$?
    test "$status" -eq 124
    test ! -e "$dir/lock"
    gone "$dir/child"
    awk -F '\t' 'NR == 1 && $1 == "timeout" && $2 >= 1 && $3 == "0" { found = 1 }
        END { exit !(found && NR == 1) }' "$dir/record.stages"
}

# A group that ignores TERM is killed once its grace has passed: at once with
# none, where the default grace would take 2 seconds more.
group_grace() {
    status=0
    started=$(perl -MTime::HiRes=time -e 'printf "%.3f", time')
    WHITEFOOT_CHECK_TIMEOUT=1 WHITEFOOT_CHECK_KILL_AFTER=0 perl "$runner" grace sh -c \
        'trap "" TERM; sleep 120 & echo $! > "$1"; wait' sh "$dir/grace-child" \
        > "$dir/grace.log" 2>&1 || status=$?
    test "$status" -eq 124
    perl -MTime::HiRes=time -e 'exit(time - $ARGV[0] < 2.9 ? 0 : 1)' "$started"
    test ! -e "$dir/lock"
    gone "$dir/grace-child"
}

# A TERM to the owner stops its group, the nested wrapper in it as well.
group_signal() {
    WHITEFOOT_CHECK_KILL_AFTER=0 perl "$runner" signal perl "$runner" nested sh -c \
        'sleep 120 & echo $! > "$1"; wait' sh "$dir/signal-child" \
        > "$dir/signal.log" 2>&1 &
    owner=$!
    trap 'kill -TERM "$owner" 2>/dev/null || :; wait "$owner" 2>/dev/null || :' EXIT
    appears "$dir/signal-child"
    kill -TERM "$owner"
    status=0
    wait "$owner" || status=$?
    trap - EXIT
    test "$status" -eq 143
    test ! -e "$dir/lock"
    gone "$dir/signal-child"
}

# A command that leaves a process behind fails, and the process is stopped.
group_orphan() {
    status=0
    WHITEFOOT_CHECK_KILL_AFTER=0 perl "$runner" orphan sh -c 'sleep 120 & echo $! > "$1"' sh "$dir/orphan" \
        > "$dir/orphan.log" 2>&1 || status=$?
    test "$status" -eq 1
    test ! -e "$dir/lock"
    gone "$dir/orphan"
}

# A stage that reaches its deadline while nothing reads its output: the stage's
# own stop line stays in the pipe, so the owner's log must still hold the line,
# once, and the stop leaves no record behind.
group_stop_report() {
    # The reader writes its pid and then opens the ready fifo; the stage starts
    # only after that, so the stage's 1 s limit never counts the reader's start.
    # The owner's own limit fails the case if the handshake never completes.
    cat > "$dir/stop-report.sh" <<'SCRIPT'
{ cat "$2" > /dev/null; WHITEFOOT_CHECK_STAGE_GROUP=1 WHITEFOOT_CHECK_TIMEOUT=1 WHITEFOOT_CHECK_KILL_AFTER=0 \
    perl "$1" stage sleep 30; } 2>&1 | sh -c 'echo $$ > "$1"; echo > "$2"; exec sleep 120' sh "$3" "$2"
SCRIPT
    mkfifo "$dir/ready"
    status=0
    WHITEFOOT_CHECK_KILL_AFTER=0 WHITEFOOT_CHECK_TIMEOUT=60 perl "$runner" owner sh "$dir/stop-report.sh" \
        "$runner" "$dir/ready" "$dir/reader" > "$dir/stop-report.log" 2>&1 || status=$?
    test "$status" -eq 143
    test "$(grep -c '^== STOP stage: deadline exceeded ==$' "$dir/stop-report.log")" -eq 1
    gone "$dir/reader"
    test ! -e "$dir/lock"
}

# An owner stopped from outside, where no stage recorded a deadline, prints its
# own interrupt line and names no stage: the stage's name is printed only from
# the record a stage's deadline leaves.
group_owner_stop() {
    status=0
    WHITEFOOT_CHECK_KILL_AFTER=0 perl "$runner" owner sh -c 'echo owner > "$1"; exec sleep 120' sh "$dir/owner-started" \
        > "$dir/owner-stop.log" 2>&1 &
    owner=$!
    trap 'kill -TERM "$owner" 2>/dev/null || :; wait "$owner" 2>/dev/null || :' EXIT
    appears "$dir/owner-started"
    kill -TERM "$owner"
    wait "$owner" || status=$?
    trap - EXIT
    test "$status" -eq 143
    test "$(grep -c 'deadline exceeded' "$dir/owner-stop.log")" -eq 0
    test "$(grep -c '^== STOP owner: interrupted ==$' "$dir/owner-stop.log")" -eq 1
    test ! -e "$dir/lock"
}

# A record already in the lock stays: a stage that reaches its deadline finds it
# and leaves it, so the owner prints the label that is there, once, and the
# stage keeps its own line. The owner writes the record before the stage starts,
# so the case runs one stage and does not race two. The owner's own limit only
# stops a hang.
group_first_record() {
    status=0
    WHITEFOOT_CHECK_KILL_AFTER=0 WHITEFOOT_CHECK_TIMEOUT=60 perl "$runner" owner sh -c \
        'printf "first\n" > "$WHITEFOOT_CHECK_LOCK_DIR/stop"; WHITEFOOT_CHECK_STAGE_GROUP=1 WHITEFOOT_CHECK_TIMEOUT=1 WHITEFOOT_CHECK_KILL_AFTER=0 perl "$1" stage sleep 30' sh "$runner" \
        > "$dir/first-record.log" 2>&1 || status=$?
    test "$status" -eq 143
    test "$(grep -c '^== STOP first: deadline exceeded ==$' "$dir/first-record.log")" -eq 1
    test "$(grep -c '^== STOP stage: deadline exceeded ==$' "$dir/first-record.log")" -eq 1
    test ! -e "$dir/lock"
}

# A stage stopped by its deadline, the sibling the owner then interrupts and
# the owner each leave a line in the record's stop file, written before any
# signal or output that could lose it. A command that ends by itself, failed or
# not, or leaves a process behind, leaves none.
group_stop_record() {
    cat > "$dir/stop-record.sh" <<'SCRIPT'
WHITEFOOT_CHECK_STAGE_GROUP=1 WHITEFOOT_CHECK_KILL_AFTER=0 perl "$1" sibling sh -c 'echo up > "$1"; exec sleep 120' sh "$2" &
n=0
while [ ! -s "$2" ] && [ "$n" -lt 6000 ]; do n=$((n + 1)); sleep 0.01; done
WHITEFOOT_CHECK_STAGE_GROUP=1 WHITEFOOT_CHECK_TIMEOUT=1 WHITEFOOT_CHECK_KILL_AFTER=0 perl "$1" due sleep 30
wait
SCRIPT
    status=0
    # The owner's default grace before KILL lets the sibling write its line.
    WHITEFOOT_TIME_BUDGET_RECORD=$dir/record WHITEFOOT_CHECK_TIMEOUT=60 perl "$runner" owner sh "$dir/stop-record.sh" \
        "$runner" "$dir/sibling-up" > "$dir/stop-record.log" 2>&1 || status=$?
    test "$status" -eq 143
    tab=$(printf '\t')
    grep -qx "due${tab}deadline exceeded" "$dir/record.stopped"
    grep -qx "sibling${tab}interrupted" "$dir/record.stopped"
    grep -qx "owner${tab}interrupted" "$dir/record.stopped"
    test "$(grep -c . "$dir/record.stopped")" -eq 3

    WHITEFOOT_TIME_BUDGET_RECORD=$dir/clean perl "$runner" passing true > "$dir/passing.log" 2>&1
    status=0
    WHITEFOOT_TIME_BUDGET_RECORD=$dir/clean perl "$runner" failing sh -c 'exit 124' > "$dir/failing.log" 2>&1 || status=$?
    test "$status" -eq 124
    status=0
    WHITEFOOT_TIME_BUDGET_RECORD=$dir/clean WHITEFOOT_CHECK_KILL_AFTER=0 \
        perl "$runner" leaving sh -c 'sleep 120 &' > "$dir/leaving.log" 2>&1 || status=$?
    test "$status" -eq 1
    test ! -e "$dir/clean.stopped"
}

# Each wait gives up at its bound, with its message, and an event that comes
# late still passes. A stand-in for sleep counts the polls, so each case takes
# no time and its count is the bound itself.
group_waits() {
    # Each wait runs in a subshell of its own, which may end at its bound: the
    # stand-in writes its count out at each call, so the count outlives it.
    count=$dir/waits.count
    counting_sleep() {
        sleeps=0
        sleep() {
            sleeps=$((sleeps + 1))
            echo "$sleeps" > "$count"
            if [ "$sleeps" -eq "${release_at:-0}" ]; then echo late > "$dir/late"; fi
        }
    }

    echo 0 > "$count"
    status=0
    ( counting_sleep; appears "$dir/never" ) 2> "$dir/never.log" || status=$?
    test "$status" -eq 1
    grep -Fqx "$dir/never was not written" "$dir/never.log"
    test "$(cat "$count")" -eq 5999

    echo 0 > "$count"
    ( release_at=600; counting_sleep; appears "$dir/late" )
    test "$(cat "$count")" -eq 600

    echo "$$" > "$dir/live"
    echo 0 > "$count"
    status=0
    ( counting_sleep; gone "$dir/live" ) 2> "$dir/live.log" || status=$?
    test "$status" -eq 1
    grep -Fqx "process $$ of $dir/live is still running" "$dir/live.log"
    test "$(cat "$count")" -eq 5999

    sh -c 'exit 0' & dead=$!
    wait "$dead"
    echo "$dead" > "$dir/dead"
    echo 0 > "$count"
    ( counting_sleep; gone "$dir/dead" )
    test "$(cat "$count")" -eq 0
}

# Emulate the platform seen by the wrapper, so every CI host checks Linux,
# macOS and Windows budget policy without changing the real command's host.
# An external command, not a shell function: a POSIX shell may keep the
# variable assignments written before a function call (bash does), which
# would leak one case's environment into the next.
cat > "$work/run-host.pl" <<'HOST'
$^O = shift @ARGV;
my $runner = shift @ARGV;
do $runner;
die $@ || $!;
HOST
cat > "$work/budgets" <<'BUDGETS'
# Different class/host values expose selection of the wrong column.
cpu fast  Test Fast CPU
cpu slow  Test Slow CPU
scale scaled 30 100
scale scaled-over 30 100
label fast slow macos windows
within 600 0 0 0
over 0 600 0 0
parent 600 0 0 0
nowhere - 600 - -
timeout 0 600 0 0
malformed 1.5 600 1.5 1.5
unknown-max 0 600 0 0
fallback-before-last 600 0 0 0
host-within 0 0 600 600
host-over 600 600 0 0
scaled 200 600 0 0
scaled-over 0 600 0 0
BUDGETS
printf 'model name\t: Test Fast CPU\n' > "$work/cpuinfo"

# The budget groups read the test's table and CPU model.
test_table() {
    WHITEFOOT_TIME_BUDGET_FILE=$work/budgets
    WHITEFOOT_CPUINFO=$work/cpuinfo
    export WHITEFOOT_TIME_BUDGET_FILE WHITEFOOT_CPUINFO
}

group_record() {
    test_table
    record=$dir/over-budget
    perl "$work/run-host.pl" linux "$runner" over true > "$dir/report.log" 2>&1
    grep -q 'OVER BUDGET: report-only: over took' "$dir/report.log"
    perl "$work/run-host.pl" linux "$runner" within true > "$dir/within.log" 2>&1
    grep -q '== BUDGET within: [0-9.]* s of 600 s (linux) ==' "$dir/within.log"
    perl "$work/run-host.pl" linux "$runner" unlisted true > "$dir/unlisted.log" 2>&1
    if grep -q 'BUDGET' "$dir/unlisted.log"; then exit 1; fi
    test ! -e "$record"

    # A record collects every overrun; nested commands keep their own statuses.
    WHITEFOOT_TIME_BUDGET_RECORD=$record perl "$work/run-host.pl" linux "$runner" parent sh -c \
        'perl -e "$3" "$1" over true; perl -e "$3" "$1" within true; touch "$2"' \
        sh "$runner" "$dir/continued" '$^O = "linux"; do shift @ARGV; die $@ || $!' \
        > "$dir/recorded.log" 2>&1
    test -f "$dir/continued"
    grep -q '^  REPORT-ONLY: over took [0-9.]* s, over its 0 s' "$record"
    if grep -q 'within\|parent' "$record"; then exit 1; fi
    test ! -e "$dir/lock"
    status=0
    WHITEFOOT_TIME_BUDGET_RECORD=$record perl "$work/run-host.pl" linux "$runner" over sh -c 'exit 17' > "$dir/over-failed.log" 2>&1 || status=$?
    test "$status" -eq 17
    for label in unlisted nowhere; do
        WHITEFOOT_TIME_BUDGET_RECORD=$record perl "$work/run-host.pl" linux "$runner" "$label" true > "$dir/$label-recorded.log" 2>&1
        grep -q "^  TABLE: $label has no linux budget" "$record"
    done
    test "$(grep -c '^  REPORT-ONLY: over took' "$record")" -eq 2
    WHITEFOOT_TIME_BUDGET_RECORD=$record perl "$work/run-host.pl" linux "$runner" over true > "$dir/over-passed.log" 2>&1
    test "$(grep -c '^  REPORT-ONLY: over took' "$record")" -eq 3
    WHITEFOOT_TIME_BUDGET_RECORD=$record perl "$work/run-host.pl" linux "$runner" malformed true > "$dir/malformed.log" 2>&1
    grep -q "malformed needs seconds or - for fast" "$record"

    # The record holds table faults beside the overruns: it fails, and says so.
    status=0
    verdict_main "$record" > "$dir/verdict.log" 2>&1 || status=$?
    test "$status" -eq 1
    grep -q 'TIME BUDGET TABLE FAULT' "$dir/verdict.log"
    : > "$dir/empty-record"
    printf 'within\t1.000\t600\n' > "$dir/empty-record.stages"
    verdict_main "$dir/empty-record" > "$dir/verdict-empty.log" 2>&1
    mkdir "$dir/directory-record"
    for bad in "$dir/absent-record" "$dir/directory-record"; do
        status=0
        verdict_main "$bad" > "$dir/verdict-bad.log" 2>&1 || status=$?
        test "$status" -eq 1
        grep -q '^== STAGE TIMING COLLECTION FAILED ==$' "$dir/verdict-bad.log"
        grep -F "$bad" "$dir/verdict-bad.log"
    done
    for arguments in "''" "'$record' ''"; do
        status=0
        eval "perl \"\$runner\" --budget-verdict $arguments > \"\$dir/verdict-usage.log\" 2>&1" || status=$?
        test "$status" -ne 0
        test "$status" -ne 1
        grep -q usage "$dir/verdict-usage.log"
    done
}

group_classes() {
    test_table
    # The second mapped model selects its own column without a fallback note.
    printf 'model name\t: Test Slow CPU\n' > "$dir/slow-cpuinfo"
    WHITEFOOT_CPUINFO=$dir/slow-cpuinfo WHITEFOOT_TIME_BUDGET_RECORD=$dir/slow-record \
        perl "$work/run-host.pl" linux "$runner" unknown-max true > "$dir/slow.log" 2>&1
    grep -q '== BUDGET unknown-max: [0-9.]* s of 600 s (linux) ==' "$dir/slow.log"
    test ! -s "$dir/slow-record"

    # Unknown models use the largest Linux class value and record a note even
    # when the selected budget is met. Notes alone never fail the verdict.
    printf 'model name\t: Test Unmapped CPU\n' > "$dir/unknown-cpuinfo"
    WHITEFOOT_CPUINFO=$dir/unknown-cpuinfo WHITEFOOT_TIME_BUDGET_RECORD=$dir/unknown-record \
        perl "$work/run-host.pl" linux "$runner" unknown-max true > "$dir/unknown.log" 2>&1
    grep -q '== BUDGET unknown-max: [0-9.]* s of 600 s (linux) ==' "$dir/unknown.log"
    grep -q '== BUDGET NOTE: Linux CPU model "Test Unmapped CPU"' "$dir/unknown.log"
    grep -q '^  NOTE: Linux CPU model "Test Unmapped CPU".*slowest Linux class budget (600 s)' "$dir/unknown-record"
    verdict_main "$dir/unknown-record" > "$dir/unknown-verdict.log" 2>&1

    # The largest class need not be the last column, and a model extending a
    # mapped name must still use the fallback rather than a prefix match.
    WHITEFOOT_CPUINFO=$dir/unknown-cpuinfo WHITEFOOT_TIME_BUDGET_RECORD=$dir/before-last-record \
        perl "$work/run-host.pl" linux "$runner" fallback-before-last true > "$dir/before-last.log" 2>&1
    grep -q '== BUDGET fallback-before-last: [0-9.]* s of 600 s (linux) ==' "$dir/before-last.log"
    grep -q '== BUDGET NOTE: Linux CPU model "Test Unmapped CPU".*(600 s)' "$dir/before-last.log"
    grep -q '^  NOTE: Linux CPU model "Test Unmapped CPU".*(600 s)' "$dir/before-last-record"
    if grep -q '^  REPORT-ONLY:\|^  TABLE:' "$dir/before-last-record"; then exit 1; fi
    verdict_main "$dir/before-last-record" > "$dir/before-last-verdict.log" 2>&1
    printf 'model name\t: Test Fast CPU Extra\n' > "$dir/near-cpuinfo"
    WHITEFOOT_CPUINFO=$dir/near-cpuinfo WHITEFOOT_TIME_BUDGET_RECORD=$dir/near-record \
        perl "$work/run-host.pl" linux "$runner" unknown-max true > "$dir/near.log" 2>&1
    grep -q '== BUDGET unknown-max: [0-9.]* s of 600 s (linux) ==' "$dir/near.log"
    grep -q '== BUDGET NOTE: Linux CPU model "Test Fast CPU Extra".*(600 s)' "$dir/near.log"
    grep -q '^  NOTE: Linux CPU model "Test Fast CPU Extra".*(600 s)' "$dir/near-record"
    if grep -q '^  REPORT-ONLY:\|^  TABLE:' "$dir/near-record"; then exit 1; fi
    verdict_main "$dir/near-record" > "$dir/near-verdict.log" 2>&1

    # A known mapping without a column and unreadable cpuinfo use the same
    # fallback. A mapped '-' was checked above and must never fall back.
    { printf 'cpu omitted  Test Omitted CPU\n'; cat "$work/budgets"; } > "$dir/omitted-budgets"
    printf 'model name\t: Test Omitted CPU\n' > "$dir/omitted-cpuinfo"
    WHITEFOOT_TIME_BUDGET_FILE=$dir/omitted-budgets WHITEFOOT_CPUINFO=$dir/omitted-cpuinfo \
        WHITEFOOT_TIME_BUDGET_RECORD=$dir/omitted-record perl "$work/run-host.pl" linux "$runner" unknown-max true > "$dir/omitted.log" 2>&1
    grep -q '^  NOTE: Linux CPU model "Test Omitted CPU".*(600 s)' "$dir/omitted-record"
    WHITEFOOT_CPUINFO=$dir/no-cpuinfo WHITEFOOT_TIME_BUDGET_RECORD=$dir/no-cpuinfo-record \
        perl "$work/run-host.pl" linux "$runner" unknown-max true > "$dir/no-cpuinfo.log" 2>&1
    grep -q '^  NOTE: Linux CPU model "<unavailable>".*(600 s)' "$dir/no-cpuinfo-record"
}

# macOS overruns remain visible but do not enforce; missing rows/values and
# malformed tables still fail there.
group_macos() {
    test_table
    WHITEFOOT_TIME_BUDGET_RECORD=$dir/macos-record perl "$work/run-host.pl" darwin "$runner" over true > "$dir/macos.log" 2>&1
    grep -q '== OVER BUDGET: report-only: over took' "$dir/macos.log"
    grep -q '^  REPORT-ONLY: over took' "$dir/macos-record"
    verdict_main "$dir/macos-record" > "$dir/macos-verdict.log" 2>&1
    grep -q 'REPORT-ONLY: over took' "$dir/macos-verdict.log"
    for label in unlisted nowhere malformed; do
        WHITEFOOT_TIME_BUDGET_RECORD=$dir/macos-missing perl "$work/run-host.pl" darwin "$runner" "$label" true > "$dir/macos-$label.log" 2>&1
    done
    grep -q '^  TABLE: unlisted has no macos budget' "$dir/macos-missing"
    grep -q '^  TABLE: nowhere has no macos budget' "$dir/macos-missing"
    grep -q '^  TABLE: .*malformed needs seconds or - for macos' "$dir/macos-missing"
    status=0
    verdict_premerge "$dir/macos-missing" > "$dir/macos-missing-verdict.log" 2>&1 || status=$?
    test "$status" -eq 1
}

# Linux and Windows overruns are listed and fail no job, on main too.
group_hosts() {
    test_table
    WHITEFOOT_TIME_BUDGET_RECORD=$dir/linux-record perl "$work/run-host.pl" linux "$runner" over true > "$dir/linux.log" 2>&1
    WHITEFOOT_TIME_BUDGET_RECORD=$dir/windows-record perl "$work/run-host.pl" MSWin32 "$runner" over true > "$dir/windows.log" 2>&1
    for platform in linux windows; do
        grep -q '^  REPORT-ONLY: over took' "$dir/$platform-record"
        verdict_main "$dir/$platform-record" > "$dir/$platform-verdict.log" 2>&1
        grep -q '^  REPORT-ONLY: over took' "$dir/$platform-verdict.log"
    done

    # Both Linux columns oppose the host's value, so selecting either Linux
    # column would record an overrun here that the host's own column does not.
    for budget_host in macos windows; do
        case "$budget_host" in
            macos) platform=darwin; kind=REPORT-ONLY; mode=report-only ;;
            windows) platform=MSWin32; kind=REPORT-ONLY; mode=report-only ;;
        esac
        WHITEFOOT_TIME_BUDGET_RECORD=$dir/$budget_host-within-record \
            perl "$work/run-host.pl" "$platform" "$runner" host-within true > "$dir/$budget_host-within.log" 2>&1
        grep -q "== BUDGET host-within: [0-9.]* s of 600 s ($budget_host) ==" "$dir/$budget_host-within.log"
        test ! -s "$dir/$budget_host-within-record"
        verdict_main "$dir/$budget_host-within-record" > "$dir/$budget_host-within-verdict.log" 2>&1
        WHITEFOOT_TIME_BUDGET_RECORD=$dir/$budget_host-over-record \
            perl "$work/run-host.pl" "$platform" "$runner" host-over true > "$dir/$budget_host-over.log" 2>&1
        grep -q "== OVER BUDGET: $mode: host-over took [0-9.]* s, over its 0 s $budget_host budget ==" "$dir/$budget_host-over.log"
        grep -q "^  $kind: host-over took [0-9.]* s, over its 0 s $budget_host budget$" "$dir/$budget_host-over-record"
        if grep -q '^  NOTE:' "$dir/$budget_host-over-record"; then exit 1; fi
        verdict_main "$dir/$budget_host-over-record" > "$dir/$budget_host-over-verdict.log" 2>&1
        grep -q "^  $kind: host-over took" "$dir/$budget_host-over-verdict.log"
    done
}

# A label with no budget is a table fault, not an overrun.
group_unlisted() {
    test_table
    WHITEFOOT_TIME_BUDGET_RECORD=$dir/nowhere-record \
        perl "$work/run-host.pl" linux "$runner" unlisted true > "$dir/nowhere.log" 2>&1
    grep -q '^  TABLE: unlisted has no linux budget' "$dir/nowhere-record"
}

# A cancelled stage has no budget verdict.
group_cancelled() {
    test_table
    status=0
    WHITEFOOT_CHECK_TIMEOUT=1 WHITEFOOT_CHECK_KILL_AFTER=0 WHITEFOOT_TIME_BUDGET_RECORD=$dir/timeout-record \
        perl "$work/run-host.pl" linux "$runner" timeout sleep 5 > "$dir/timeout-budget.log" 2>&1 || status=$?
    test "$status" -eq 124
    test ! -s "$dir/timeout-record"
}

# With WHITEFOOT_CHECK_TIMEOUT_OVER_BUDGET a command is stopped no earlier
# than that many seconds past its budget; the START line names the limit.
group_over_budget() {
    test_table
    # limit_of LABEL LIMIT OVER [NAME=VALUE ...]: the limit LABEL starts with.
    limit_of() {
        label=$1 floor=$2 over=$3
        shift 3
        env "$@" WHITEFOOT_CHECK_TIMEOUT="$floor" WHITEFOOT_CHECK_TIMEOUT_OVER_BUDGET="$over" \
            perl "$work/run-host.pl" linux "$runner" "$label" true > "$dir/limit.log" 2>&1
        sed -n "s/^== START $label (limit \([0-9]*\)s).*/\1/p" "$dir/limit.log"
    }
    test "$(limit_of within 100 5)" -eq 605
    test "$(limit_of within 900 5)" -eq 900
    # A scaled row's budget follows the estimate: 200 s at 100 s with an
    # offset of 30 s, so 400 s at an estimate of 170 s.
    test "$(limit_of scaled 100 5 WHITEFOOT_BUDGET_ESTIMATE=170)" -eq 405
    # No budget to follow: no row, a `-`, and a scaled row with no estimate.
    test "$(limit_of unlisted 100 5)" -eq 100
    test "$(limit_of scaled 100 5)" -eq 100
    # A command past the limit and within its budget and margin runs to its end;
    # without the margin it is stopped.
    WHITEFOOT_CHECK_TIMEOUT=1 WHITEFOOT_CHECK_TIMEOUT_OVER_BUDGET=4 \
        perl "$work/run-host.pl" linux "$runner" over sleep 2 > "$dir/past.log" 2>&1
    status=0
    WHITEFOOT_CHECK_TIMEOUT=1 WHITEFOOT_CHECK_KILL_AFTER=0 \
        perl "$work/run-host.pl" linux "$runner" over sleep 5 > "$dir/stopped.log" 2>&1 || status=$?
    test "$status" -eq 124
}

group_record_file() {
    test_table
    # A record that cannot be written stops the command before it runs; the
    # relative case runs in the group's directory, where a regression would
    # leave its file.
    for bad in relative-record "$dir/no-such-directory/record"; do
        status=0
        (cd "$dir" && WHITEFOOT_TIME_BUDGET_RECORD=$bad perl "$runner" within touch "$dir/ran") \
            > "$dir/bad-record.log" 2>&1 || status=$?
        test "$status" -ne 0
        test ! -e "$dir/ran"
    done
    test ! -e "$dir/relative-record"

    # An unreadable table never changes a status; with a record it is recorded.
    status=0
    WHITEFOOT_TIME_BUDGET_FILE=$dir/missing perl "$runner" within sh -c 'exit 17' > "$dir/missing.log" 2>&1 || status=$?
    test "$status" -eq 17
    grep -q 'cannot read' "$dir/missing.log"
    WHITEFOOT_TIME_BUDGET_FILE=$dir/missing WHITEFOOT_TIME_BUDGET_RECORD=$dir/missing-record \
        perl "$runner" within true > "$dir/missing-recorded.log" 2>&1
    grep -q 'cannot read' "$dir/missing-record"
    test ! -e "$dir/lock"
}

# The wrapper must report the child's CPU time. Run until the child has
# spent that time, since other test groups can share the processor. The
# wrapper itself mostly sleeps and cannot supply the required user time.
group_cpu() {
    perl "$runner" cpu perl -e 'while ((times)[0] < 0.4) { 1 for 1..10000 }' > "$dir/cpu.log" 2>&1
    awk '/^real [0-9.]+$/ { real = 1 }
         /^user [0-9.]+$/ { if ($2 >= 0.3) user = 1 }
         /^sys [0-9.]+$/ { sys = 1 }
         /^== END cpu: / { if (real && user && sys) ok = 1 }
         END { exit !ok }' "$dir/cpu.log" || { cat "$dir/cpu.log" >&2; return 1; }
    test ! -e "$dir/lock"
}

# Git for Windows' perl, which runs the wrapper in the Windows I/O host job,
# reports its host as cygwin; it reads the windows column. That perl counts no
# native descendant's CPU time, so a Windows host prints no real, user or sys
# line, and the END line gives the wall time.
group_cygwin() {
    test_table
    WHITEFOOT_TIME_BUDGET_RECORD=$dir/cygwin-record \
        perl "$work/run-host.pl" cygwin "$runner" host-over true > "$dir/cygwin.log" 2>&1
    grep -q "== OVER BUDGET: report-only: host-over took [0-9.]* s, over its 0 s windows budget ==" "$dir/cygwin.log"
    grep -q '^  REPORT-ONLY: host-over took [0-9.]* s, over its 0 s windows budget$' "$dir/cygwin-record"
    WHITEFOOT_TIME_BUDGET_RECORD=$dir/cygwin-within-record \
        perl "$work/run-host.pl" cygwin "$runner" host-within true > "$dir/cygwin-within.log" 2>&1
    grep -q '== BUDGET host-within: [0-9.]* s of 600 s (windows) ==' "$dir/cygwin-within.log"
    # The Windows I/O job's last step fails when the record does not exist, and
    # the verdict reads a missing record as "nothing over budget": a stage
    # within its budget must still leave the record created, and empty.
    test -e "$dir/cygwin-within-record"
    test ! -s "$dir/cygwin-within-record"
    grep -q '^== END host-within: ' "$dir/cygwin-within.log"
    if grep -qE '^(real|user|sys) ' "$dir/cygwin.log" "$dir/cygwin-within.log"; then exit 1; fi
}

# A command that cannot be executed fails the stage with a nonzero status,
# says why, and leaves no lock behind: the wrapper executes the command itself
# since it no longer runs it through /usr/bin/time.
group_missing_command() {
    status=0
    perl "$runner" missing-command definitely-not-a-command-for-whitefoot > "$dir/missing-command.log" 2>&1 || status=$?
    test "$status" -ne 0
    grep -q 'execute check' "$dir/missing-command.log"
    grep -q '^== END missing-command: ' "$dir/missing-command.log"
    test ! -e "$dir/lock"
}

# The Windows I/O host job (.github/workflows/io-hosts.yml, completion-windows)
# is held to the budget table by its form: the job's default shell runs every
# step under the wrapper with the step's own id as its label, each step that is
# timed has an id, and the id is a row of the table. These groups read the
# workflow and the table as they are, so a step added without an id or without a
# row, or a row without a step, fails here and not in a Windows run.
repo=$(CDPATH= cd -- "$(dirname -- "$runner")/.." && pwd)
workflow=$repo/.github/workflows/io-hosts.yml
table=$repo/.github/time-budgets.txt

# Read each job's tool check.
comparison_preparation() {
    case "$1" in
        interpreter)
            job=compare
            file=interpreter-compare.yml
            ;;
        compare-firn)
            job=$1
            file=io-bench.yml
            ;;
    esac
    awk -v job="  $job:" '
        /^  [a-z][a-z-]*:$/ { if (in_job) exit; in_job = ($0 == job) }
        !in_job { next }
        /^      - / {
            if (tools) exit
            tools = ($0 == "      - name: Check the host\047s tools")
            collect = 0
        }
        tools && /^        run: [|]$/ { collect = 1; found = 1; next }
        tools && /^        run: / { print substr($0, 14); found = 1; next }
        collect && /^          / { print substr($0, 11); next }
        collect && /^$/ { print; next }
        { collect = 0 }
        END { if (!found) exit 1 }
    ' "$repo/.github/workflows/$file"
}

run_comparison_preparation() (
    cd "$dir"
    RUNNER_TEMP=$dir \
        HOME=$dir/tool-home GITHUB_ENV=$dir/github-env GITHUB_PATH=$dir/github-path \
        BASH_ENV=$dir/scope CHECK_TEST_PID=$1 bash -eo pipefail isolated-preparation
) > "$dir/preparation.log" 2>&1

comparison_lock_identity() {
    stat -c '%d:%i' "$WHITEFOOT_CHECK_LOCK_DIR"
}

comparison_lock_excludes() {
    status=0
    perl "$runner" competing true > "$dir/competing.log" 2>&1 || status=$?
    if [ "$status" -ne 75 ]; then
        echo "$1 preparation allowed another check to take the lock (exit $status)" >&2
        return 1
    fi
}

start_comparison_holder() {
    WHITEFOOT_CHECK_KILL_AFTER=0 perl "$runner" "$1" perl "$dir/hold.pl" \
        "$dir/$1-child" > "$dir/$1.log" 2>&1 &
    holder=$!
    appears "$dir/$1-child"
    test "$(cat "$WHITEFOOT_CHECK_LOCK_DIR/pid")" = "$holder"
}

stop_comparison_fixtures() {
    if [ -n "$holder" ]; then
        kill -TERM "$holder" 2>/dev/null || :
        wait "$holder" 2>/dev/null || :
    fi
    if [ -n "$child" ]; then
        kill -TERM "$child" 2>/dev/null || :
    fi
    kill -TERM "$target" 2>/dev/null || :
    wait "$target" 2>/dev/null || :
}

group_comparison_preparation() {
    # These fixtures need Linux's stat and process listings.
    [ "$(uname -s)" = Linux ] || return 0
    comparison_preparation "$1" > "$dir/preparation"
    test -s "$dir/preparation"
    mkdir -p "$dir/tool-home/.cargo/bin"
    for tool in clang ld.lld cargo rustc redis-benchmark redis-cli taskset; do
        ln -s /bin/true "$dir/tool-home/.cargo/bin/$tool"
    done
    cat > "$dir/hold.pl" <<'HOLD'
open my $out, '>', shift or die $!;
print {$out} "$$\n";
close $out;
sleep 30;
HOLD
    # Run the workflow shell against the private lock and let the real process
    # listings expose only the process started by this test.
    cat > "$dir/scope" <<'SCOPE'
bash() {
    case "$1" in
        */interpreter-compare/run.sh)
            # The tool probe belongs to the diagnostic. Supply its result in
            # the scratch shell so the preparation test reads no research input.
            [ "$#" = 2 ] && [ "$2" = tools ] && [ "$OUT" = "$RUNNER_TEMP/out" ] || return 1
            touch "$RUNNER_TEMP/tools-checked"
            ;;
        *) command bash "$@" ;;
    esac
}
pgrep() { command pgrep "$@" | awk -v pid="$CHECK_TEST_PID" '$1 == pid'; }
ps() { command ps "$@" | awk -v pid="$CHECK_TEST_PID" '$1 == pid'; }
nproc() { printf '1\n'; }
ls() {
    case "$1" in
        /usr/lib/linux-tools/*/perf|/usr/lib/linux-tools-*/perf) printf '/fixture/perf\n' ;;
        *) command ls "$@" ;;
    esac
}
rm() {
    [ "$#" = 2 ] && [ "$1" = -rf ] && [ "$2" = "$WHITEFOOT_CHECK_LOCK_DIR" ] || return 1
    command rm "$@"
}
SCOPE
    sed 's@^ *lock=/tmp/whitefoot-check-\$(id -u)\.lock$@lock=$WHITEFOOT_CHECK_LOCK_DIR@' \
        "$dir/preparation" > "$dir/isolated-preparation"

    # Leave a real check command running after its wrapper dies. A separate
    # unrelated process has arguments that resemble both comparisons.
    holder=
    child=
    matching_args='interpreter-compare/run redis-bench.sh compare'
    perl "$dir/hold.pl" "$dir/target-ready" "$matching_args" &
    target=$!
    trap stop_comparison_fixtures EXIT
    start_comparison_holder independent
    child=$(cat "$dir/independent-child")
    kill -KILL "$holder"
    wait "$holder" 2>/dev/null || :
    holder=
    kill -0 "$child"
    appears "$dir/target-ready"
    test "$(cat "$dir/target-ready")" = "$target"
    ps -p "$target" -o args= | grep -Fq "$matching_args"

    run_comparison_preparation "$target" || { cat "$dir/preparation.log" >&2; return 1; }
    case "$1" in
        interpreter) test -e "$dir/tools-checked" ;;
        *) grep -Fxq "$dir/tool-home/.cargo/bin" "$dir/github-path" ;;
    esac

    failed=0
    comparison_lock_excludes "$1 (live check, dead wrapper)" || failed=1
    if ! kill -0 "$target" 2>/dev/null; then
        echo "$1 preparation stopped an unrelated matching process" >&2
        failed=1
    fi
    kill -0 "$child"
    for state in missing-pid empty-pid; do
        rm -rf "$WHITEFOOT_CHECK_LOCK_DIR"
        mkdir "$WHITEFOOT_CHECK_LOCK_DIR"
        identity=$(comparison_lock_identity)
        pid_file=$WHITEFOOT_CHECK_LOCK_DIR/pid
        if [ "$state" = empty-pid ]; then
            : > "$pid_file"
        fi
        if ! run_comparison_preparation 0; then
            echo "$1 ($state) preparation aborted" >&2
            failed=1
        fi
        if [ "$(comparison_lock_identity 2>/dev/null)" != "$identity" ]; then
            echo "$1 ($state) preparation changed the lock directory" >&2
            failed=1
        fi
        if [ "$state" = missing-pid ]; then
            if [ -e "$pid_file" ] || [ -L "$pid_file" ]; then
                echo "$1 preparation published a PID for another check" >&2
                failed=1
            fi
        elif [ ! -f "$pid_file" ] || [ -s "$pid_file" ]; then
            echo "$1 preparation changed the empty PID record" >&2
            failed=1
        fi
        comparison_lock_excludes "$1 ($state)" || failed=1
    done

    # Another check acquired the lock before preparation began.
    rm -rf "$WHITEFOOT_CHECK_LOCK_DIR"
    start_comparison_holder new-owner
    identity=$(comparison_lock_identity)
    cp "$pid_file" "$dir/owner-pid"
    run_comparison_preparation 0
    if [ "$(comparison_lock_identity 2>/dev/null)" != "$identity" ] ||
        ! cmp -s "$pid_file" "$dir/owner-pid" || ! kill -0 "$holder" 2>/dev/null; then
        echo "$1 preparation disturbed the new lock holder" >&2
        failed=1
    fi
    comparison_lock_excludes "$1 (new owner)" || failed=1
    test "$failed" -eq 0
}

group_comparison_interpreter() { group_comparison_preparation interpreter; }
group_comparison_firn() { group_comparison_preparation compare-firn; }

# Read an actual run block from the Windows job. The step key is either an id
# or the name of its untimed budget step.
windows_step() {
    awk -v key="$1" '
    /^  [a-z][a-z-]*:$/ { if (injob) exit; injob = ($1 == "completion-windows:"); next }
    !injob { next }
    /^      - / { if (collect) exit; selected = (substr($0, 9) == key) }
    /^        id: / { selected = (substr($0, 9) == key) }
    selected && /^        run: [|]$/ { collect = 1; next }
    collect && /^          / { print substr($0, 11) }
    ' "$workflow"
}

windows_parallel_scripts() {
    windows_step 'id: windows-checks' > "$dir/windows-checks.sh"
    test -s "$dir/windows-checks.sh"
    mkdir "$dir/.github" "$dir/bin" "$dir/runner temp"
    cat > "$dir/bin/cygpath" <<'CYGPATH'
#!/bin/sh
test "$1" = -u || exit 1
printf '%s\n' "$2"
CYGPATH
    chmod +x "$dir/bin/cygpath"
    export PATH="$dir/bin:$PATH" RUNNER_TEMP="$dir/runner temp"
}

# The steps against the rows.
group_windows_form() {
    # One line per run step of the job: "timed <id>", "noid" for a step the
    # default shell would time under a generated name, or "untimed <flags>" for
    # a step that states `shell: bash`, with v (calls the verdict), a (if:
    # always()), o (receives the parallel step's outcome) and r (writes the
    # record's name to GITHUB_ENV).
    awk '
    function flush() {
        if (step && run) {
            if (bash) printf "untimed %s%s%s%s\n", (verdict ? "v" : ""), (always ? "a" : ""), (outcome ? "o" : ""), (names ? "r" : "")
            else if (id == "") print "noid"
            else print "timed " id
        }
        step = 0
    }
    /^  [a-z][a-z-]*:$/ { flush(); injob = ($1 == "completion-windows:"); next }
    !injob { next }
    /^      - / { flush(); step = 1; id = ""; run = 0; bash = 0; verdict = 0; always = 0; outcome = 0; names = 0 }
    /^      - id: / { id = $3 }
    /^        id: / { id = $2 }
    /^        run:/ { run = 1 }
    /^        shell: bash$/ { bash = 1 }
    /^        if: always\(\)$/ { always = 1 }
    $0 == "          WINDOWS_CHECKS_OUTCOME: ${{ steps.windows-checks.outcome }}" { outcome = 1 }
    /--budget-verdict/ { verdict = 1 }
    /WHITEFOOT_TIME_BUDGET_RECORD=.*GITHUB_ENV/ { names = 1 }
    END { flush() }
    ' "$workflow" > "$dir/windows-steps"
    test -s "$dir/windows-steps"
    if grep -qx noid "$dir/windows-steps"; then exit 1; fi
    test "$(grep -c '^untimed ' "$dir/windows-steps")" -eq 5
    grep -qx 'untimed r' "$dir/windows-steps"
    grep -qx 'untimed vao' "$dir/windows-steps"
    # The step that says whether a compiler rejected the code, the step that
    # names the stopped stages and the step that writes the stage seconds for
    # the engine state no flag: they read logs and records and are not timed.
    test "$(grep -cx 'untimed ' "$dir/windows-steps")" -eq 3
    sed -n 's/^timed //p' "$dir/windows-steps" | sort > "$dir/windows-step-ids"
    test -s "$dir/windows-step-ids"

    # Record the stages actually called, including their chain and order. An
    # unused script definition alone cannot satisfy the inventory.
    windows_parallel_scripts
    cat > "$dir/.github/run-check.pl" <<'PERL'
use strict;
use warnings;
my $label = shift;
my $record = $ENV{WHITEFOOT_TIME_BUDGET_RECORD};
open my $budget, '>>', $record or die "$record: $!";
close $budget or die "$record: $!";
open my $labels, '>>', "$record.labels" or die "$record.labels: $!";
print {$labels} "$label\n";
close $labels or die "$record.labels: $!";
PERL
    (
        cd "$dir"
        WHITEFOOT_TIME_BUDGET_RECORD=$dir/budgets bash --noprofile --norc -eo pipefail "$dir/windows-checks.sh"
    )
    cat > "$dir/native-expected" <<'NATIVE'
windows-image-imports
windows-sched-deque
windows-sched-cpu-policy
windows-sched-startup
windows-default-route
windows-adapter-probe
windows-bounded-send
windows-bounded-connect
windows-ordinary-values
windows-bridge-init
NATIVE
    cat > "$dir/programs-expected" <<'PROGRAMS'
windows-corpus-build
windows-corpus
windows-driver-links
PROGRAMS
    cmp "$dir/native-expected" "$dir/budgets.native.labels"
    cmp "$dir/programs-expected" "$dir/budgets.programs.labels"
    cat "$dir/windows-step-ids" "$dir/budgets.native.labels" "$dir/budgets.programs.labels" > "$dir/windows-labels"
    test -z "$(sort "$dir/windows-labels" | uniq -d)"
    sort "$dir/windows-labels" > "$dir/windows-stage-ids"
    # The table side: the rows that name windows stages, with seconds of at
    # least the 10 s floor in the windows column and '-' in every other column.
    awk '
    /^[ \t]*#/ || /^[ \t]*$/ { next }
    $1 == "label" { nf = NF; for (i = 2; i <= NF; i++) if ($i == "windows") w = i; next }
    $1 ~ /^windows-/ {
        if (!w || NF != nf) bad = 1
        for (i = 2; i <= NF; i++) {
            if (i == w) { if ($i !~ /^[0-9]+$/ || $i + 0 < 10) bad = 1 }
            else if ($i != "-") bad = 1
        }
        print $1
    }
    END { exit bad }
    ' "$table" > "$dir/windows-rows-unsorted"
    sort "$dir/windows-rows-unsorted" > "$dir/windows-rows"
    test -s "$dir/windows-rows"
    cmp "$dir/windows-stage-ids" "$dir/windows-rows"
    # compiler/build, which compiler/Makefile labels, has a row with seconds in
    # every Linux column and '-' for the hosts that do not run it.
    grep -q 'CHECK_RUN) compiler/build ' "$repo/compiler/Makefile"
    awk '
    /^[ \t]*#/ || /^[ \t]*$/ { next }
    $1 == "label" { for (i = 2; i <= NF; i++) col[i] = $i; n = NF; next }
    $1 == "compiler/build" {
        found = 1
        if (NF != n) bad = 1
        for (i = 2; i <= NF; i++) {
            if (col[i] == "macos" || col[i] == "windows") { if ($i != "-") bad = 1 }
            else if ($i !~ /^[0-9]+$/ || $i + 0 < 10) bad = 1
        }
    }
    END { exit (!found || bad) }
    ' "$table"
}

# The job's default shell, as the workflow writes it, run the way the runner
# runs it: the script file replaces {0}, the step's id is GITHUB_ACTION. The
# step runs under the wrapper with its own label, a status passes through, and
# `set -e` and `pipefail` hold in it, with a script path that has a space.
group_windows_shell() {
    test_table
    awk '/^  [a-z][a-z-]*:$/ { injob = ($1 == "completion-windows:") }
         injob && /^    steps:/ { exit }
         injob && /^        shell: / { print substr($0, index($0, "shell: ") + 7) }' "$workflow" > "$dir/default-shell"
    test "$(wc -l < "$dir/default-shell")" -eq 1
    grep -q 'run-check.pl "\$GITHUB_ACTION"' "$dir/default-shell"
    default_shell=$(sed 's|[{]0[}]|"$1"|' "$dir/default-shell")
    mkdir "$dir/step dir"
    run_step() {
        # $1: the step's script, $2: the id the runner puts in GITHUB_ACTION
        printf '%s\n' "$1" > "$dir/step dir/script.sh"
        (cd "$repo" && GITHUB_ACTION=$2 sh -c "$default_shell" sh "$dir/step dir/script.sh")
    }
    run_step 'echo ran-$((1 + 1))' within > "$dir/shell-ok.log" 2>&1
    grep -q '^== START within (limit' "$dir/shell-ok.log"
    grep -q '^ran-2$' "$dir/shell-ok.log"
    grep -q '^== END within: [0-9.]* s, exit 0 ==' "$dir/shell-ok.log"
    status=0
    run_step 'exit 17' windows-sched-deque > "$dir/shell-status.log" 2>&1 || status=$?
    test "$status" -eq 17
    grep -q '^== START windows-sched-deque ' "$dir/shell-status.log"
    status=0
    run_step 'false; echo after-$((1 + 1))-errexit' within > "$dir/shell-errexit.log" 2>&1 || status=$?
    test "$status" -ne 0
    if grep -q after-2-errexit "$dir/shell-errexit.log"; then exit 1; fi
    status=0
    run_step 'false | cat; echo after-$((1 + 1))-pipefail' within > "$dir/shell-pipefail.log" 2>&1 || status=$?
    test "$status" -ne 0
    if grep -q after-2-pipefail "$dir/shell-pipefail.log"; then exit 1; fi
    test ! -e "$dir/lock"
}

run_windows_verdict() {
    env "$@" bash --noprofile --norc -eo pipefail "$dir/verdict-step.sh"
}

# The final step checks required records and judges every surviving entry.
group_windows_verdict() {
    windows_step 'name: Hold every stage to its time budget' > "$dir/verdict-step.sh"
    test -s "$dir/verdict-step.sh"
    cd "$repo"
    export WINDOWS_CHECKS_OUTCOME=skipped
    status=0
    run_windows_verdict GITHUB_EVENT_NAME=push GITHUB_REF=refs/heads/main > "$dir/verdict-unset.log" 2>&1 || status=$?
    test "$status" -eq 1
    grep -q 'no stage ran under run-check.pl' "$dir/verdict-unset.log"
    status=0
    run_windows_verdict GITHUB_EVENT_NAME=push GITHUB_REF=refs/heads/main WHITEFOOT_TIME_BUDGET_RECORD="$dir/no-such-record" > "$dir/verdict-gone.log" 2>&1 || status=$?
    test "$status" -eq 1
    grep -F "cannot read budget record $dir/no-such-record" "$dir/verdict-gone.log"
    record=$dir/verdict-record
    export WHITEFOOT_TIME_BUDGET_RECORD="$record"
    : > "$record"
    printf 'windows-checks\t1.000\t10\n' > "$record.stages"
    run_windows_verdict GITHUB_EVENT_NAME=push GITHUB_REF=refs/heads/main > "$dir/verdict-clean.log" 2>&1
    printf '  REPORT-ONLY: windows-checks took 99.0 s, over its 10 s windows budget\n' > "$record"
    printf '  REPORT-ONLY: windows-image-imports took 99.0 s, over its 10 s windows budget\n' > "$record.native"
    printf '  REPORT-ONLY: windows-corpus took 99.0 s, over its 10 s windows budget\n' > "$record.programs"
    # The overruns of the three records are listed whatever the event, and
    # fail nothing.
    run_windows_verdict WINDOWS_CHECKS_OUTCOME=success GITHUB_EVENT_NAME=push GITHUB_REF=refs/heads/main > "$dir/verdict-over.log" 2>&1
    run_windows_verdict WINDOWS_CHECKS_OUTCOME=success GITHUB_EVENT_NAME=workflow_dispatch GITHUB_REF=refs/heads/work-1 > "$dir/verdict-premerge.log" 2>&1
    grep -q '^time budgets: overruns are listed and do not fail the job$' "$dir/verdict-premerge.log"
    for log in "$dir/verdict-over.log" "$dir/verdict-premerge.log"; do
        for label in windows-checks windows-image-imports windows-corpus; do
            test "$(grep -c "^  REPORT-ONLY: $label took" "$log")" -eq 1
        done
    done

    # The native chain's failed write remains visible even though the primary
    # and both chain records can be read.
    mkdir "$record.native.pending"
    : > "$record.native.pending/stage-interrupted"
    status=0
    run_windows_verdict WINDOWS_CHECKS_OUTCOME=success > "$dir/verdict-incomplete.log" 2>&1 || status=$?
    test "$status" -eq 1
    grep -F "$record.native: incomplete timing records" "$dir/verdict-incomplete.log"
    unlink "$record.native.pending/stage-interrupted"

    # A missing child and an unreadable input both fail before a merge, and
    # the remaining records still reach the budget verdict.
    mv "$record.native" "$record.native-saved"
    status=0
    run_windows_verdict WINDOWS_CHECKS_OUTCOME=failure > "$dir/verdict-missing-child.log" 2>&1 || status=$?
    test "$status" -eq 1
    grep -F "$record.native" "$dir/verdict-missing-child.log"
    grep -q '^  REPORT-ONLY: windows-checks took' "$dir/verdict-missing-child.log"
    grep -q '^  REPORT-ONLY: windows-corpus took' "$dir/verdict-missing-child.log"
    mv "$record.native-saved" "$record.native"

    mv "$record" "$record.saved"
    mkdir "$record"
    status=0
    run_windows_verdict WINDOWS_CHECKS_OUTCOME=failure > "$dir/verdict-unreadable.log" 2>&1 || status=$?
    test "$status" -eq 1
    grep -F "cannot read budget record $record:" "$dir/verdict-unreadable.log"
    grep -q '^  REPORT-ONLY: windows-image-imports took' "$dir/verdict-unreadable.log"
    grep -q '^  REPORT-ONLY: windows-corpus took' "$dir/verdict-unreadable.log"
}

# Use the production launcher with small payloads in place of Windows
# commands. The real nested wrappers manage status, deadlines and budgets.
group_windows_join() {
    windows_parallel_scripts
    windows_step 'name: Hold every stage to its time budget' > "$dir/verdict-step.sh"
    test -s "$dir/verdict-step.sh"
    ln -s "$runner" "$dir/.github/run-check.pl"
    export WINDOWS_TEST_PAYLOAD="$dir/payload.sh"
    # Each stage runs in a new bash and exec keeps that PID. The system
    # bash on macOS provides $$ even when it has no BASHPID.
    cat > "$WINDOWS_TEST_PAYLOAD" <<'PAYLOAD'
case "$stage_label" in
    windows-image-imports)
        if [ "$fail_native" = yes ]; then false | true; fi
        if [ -n "${WINDOWS_TEST_NATIVE_PID:-}" ]; then
            trap '' TERM
            echo "$$" > "$WINDOWS_TEST_NATIVE_PID"
            exec sleep 120
        fi
        if [ "$orphan_native" = yes ]; then
            sleep 120 &
            echo "$!" > "$WINDOWS_TEST_ORPHAN_PID"
        fi
        ;;
    windows-corpus-build)
        if [ "$timeout_program" = yes ]; then
            trap '' TERM
            echo "$$" > "$WINDOWS_TEST_PROGRAM_PID"
            exec sleep 120
        fi
        if [ "$fail_programs" = yes ]; then exit 17; fi
        if [ "$orphan_native" = yes ]; then
            for ((attempt = 0; attempt < 6000; attempt++)); do
                if [ -s "$WINDOWS_TEST_ORPHAN_PID" ]; then break; fi
                sleep 0.01
            done
            pid=$(cat "$WINDOWS_TEST_ORPHAN_PID")
            for ((attempt = 0; attempt < 6000; attempt++)); do
                if ! kill -0 "$pid" 2>/dev/null; then break; fi
                sleep 0.01
            done
            test "$attempt" -lt 6000
        fi
        ;;
    windows-corpus)
        test "$RUST_TEST_THREADS:$RUST_MIN_STACK:$WHITEFOOT_CHECK_TIMEOUT" = 2:8388608:480
        ;;
esac
PAYLOAD
    # Keep the original launches. In the deadline case, let the native chain
    # finish first and give the stopped program stage time to record its
    # seconds before the owner sends KILL to the launcher group.
    for mode in ordinary timeout interrupt; do
        awk -v mode="$mode" '
        $1 == "stage_script" {
            print
            print "stage_label=" $2
            print "source \"$WINDOWS_TEST_PAYLOAD\""
            body = 1
            next
        }
        body { if ($0 == "STAGE") { print; body = 0 }; next }
        mode == "timeout" && $1 == "stage" && $2 == "windows-bridge-init" {
            print
            print "echo done > \"$WINDOWS_TEST_NATIVE_DONE\""
            next
        }
        mode == "timeout" && $2 == "stage" && $3 == "windows-corpus-build" {
            print "for ((attempt = 0; attempt < 3000; attempt++)); do"
            print "  if [ -s \"$WINDOWS_TEST_NATIVE_DONE\" ]; then break; fi"
            print "  sleep 0.02"
            print "done"
            print "test \"$attempt\" -lt 3000"
            # A second of grace holds back the END line of the stage until the owner,
            # already signalled, has stopped the group, as in a real run: with none
            # the line mostly reaches the log first, and a `tee` the signal ends
            # passes in most runs.
            sub(/WHITEFOOT_CHECK_TIMEOUT=480/, "WHITEFOOT_CHECK_KILL_AFTER=1 WHITEFOOT_CHECK_TIMEOUT=1")
        }
        mode == "interrupt" && $2 == "stage" && $3 == "windows-corpus-build" {
            sub(/WHITEFOOT_CHECK_TIMEOUT=480/, "WHITEFOOT_CHECK_KILL_AFTER=60 WHITEFOOT_CHECK_TIMEOUT=480")
        }
        mode == "interrupt" && $1 == "stage" && $2 == "windows-image-imports" {
            sub(/stage /, "WHITEFOOT_CHECK_KILL_AFTER=60 stage ")
        }
        { print }
        ' "$dir/windows-checks.sh" > "$dir/$mode.sh"
    done
    cd "$dir"
    export WHITEFOOT_TIME_BUDGET_FILE="$dir/join-table" WHITEFOOT_CPUINFO="$dir/cpuinfo"
    printf 'model name : test processor\n' > "$WHITEFOOT_CPUINFO"
    write_join_table() {
        printf 'cpu test test processor\nlabel test macos windows\n'
        awk -v image_budget="$1" '
        /^windows-/ {
            budget = ($1 == "windows-image-imports" ? image_budget : 60)
            print $1, budget, budget, budget
        }
        ' "$table"
    }
    write_join_table 60 > "$WHITEFOOT_TIME_BUDGET_FILE"
    run_windows_join() {
        status=0
        log="$WHITEFOOT_TIME_BUDGET_RECORD.log"
        perl "$runner" windows-checks bash --noprofile --norc -eo pipefail "$dir/$1.sh" > "$log" 2>&1 || status=$?
        test ! -e "$dir/lock"
    }
    export timeout_program=no orphan_native=no WINDOWS_TEST_ORPHAN_PID="$dir/stage-orphan.pid"
    export WINDOWS_TEST_PROGRAM_PID="$dir/program.pid"
    for example in 'no no 0 0 0' 'yes no 1 1 0' 'no yes 17 0 17' 'yes yes 1 1 17'; do
        set -- $example
        export fail_native=$1 fail_programs=$2 WHITEFOOT_TIME_BUDGET_RECORD="$dir/join-$1-$2"
        run_windows_join ordinary
        test "$status" -eq "$3"
        grep -Fx "native exit $4, programs exit $5" "$log"
        if [ "$1" = no ]; then
            grep -q '^== END windows-bridge-init: .* exit 0 ==$' "$log"
        elif grep -q '^== START windows-sched-deque ' "$log"; then
            return 1
        fi
        if [ "$2" = no ]; then
            grep -q '^== END windows-driver-links: .* exit 0 ==$' "$log"
        elif grep -q '^== START windows-corpus ' "$log"; then
            return 1
        fi
    done

    # The native command exits zero and its child outlives the stage. The
    # program chain waits for that child to leave, so the outer process group
    # alone cannot detect the leak when its own command ends.
    export fail_native=no fail_programs=no orphan_native=yes WHITEFOOT_TIME_BUDGET_RECORD="$dir/join-orphan"
    run_windows_join ordinary
    cat "$log"
    grep -Fx "native exit 1, programs exit 0" "$log"
    test "$status" -eq 1
    grep -q '^== windows-image-imports left child processes after command exit ==$' "$log"
    gone "$WINDOWS_TEST_ORPHAN_PID"

    write_join_table 0 > "$WHITEFOOT_TIME_BUDGET_FILE"
    export orphan_native=no timeout_program=yes WHITEFOOT_TIME_BUDGET_RECORD="$dir/join-timeout"
    export WINDOWS_TEST_NATIVE_DONE="$dir/native-done"
    run_windows_join timeout
    test "$status" -ne 0
    grep -q '^== STOP windows-corpus-build: deadline exceeded ==$' "$log"
    gone "$WINDOWS_TEST_PROGRAM_PID"
    stage_log="$RUNNER_TEMP/build-logs/windows-corpus-build.log"
    grep -q '^== STOP windows-corpus-build: deadline exceeded ==$' "$stage_log"
    grep -q '^== END windows-corpus-build: .* exit 124 ==$' "$stage_log"
    grep -q "^windows-corpus-build$(printf '\t')deadline exceeded$" "$WHITEFOOT_TIME_BUDGET_RECORD.programs.stopped"
    if grep -q 'windows-corpus-build' "$WHITEFOOT_TIME_BUDGET_RECORD.programs"; then exit 1; fi
    awk -F '\t' '$1 == "windows-corpus-build" && $2 >= 1 && $3 == 60 { found = 1 }
        END { exit !found }' "$WHITEFOOT_TIME_BUDGET_RECORD.programs.stages"
    run_windows_verdict WINDOWS_CHECKS_OUTCOME=failure > "$dir/verdict-timeout.log" 2>&1
    test "$(grep -Ec '^  REPORT-ONLY: windows-image-imports took' "$dir/verdict-timeout.log")" -eq 1
    if grep -q 'windows-corpus-build' "$dir/verdict-timeout.log"; then exit 1; fi

    # Require both first stages to be live before interrupting the owner.
    # Both commands ignore TERM and their wrappers leave KILL to the owner.
    export WINDOWS_TEST_NATIVE_PID="$dir/interrupt-native.pid"
    export WINDOWS_TEST_PROGRAM_PID="$dir/interrupt.pid" WHITEFOOT_TIME_BUDGET_RECORD="$dir/join-interrupt"
    WHITEFOOT_CHECK_KILL_AFTER=0 \
        perl "$runner" windows-checks bash --noprofile --norc -eo pipefail "$dir/interrupt.sh" > "$dir/interrupt.log" 2>&1 &
    owner=$!
    trap 'kill -TERM "$owner" 2>/dev/null || :; wait "$owner" 2>/dev/null || :' EXIT
    appears "$WINDOWS_TEST_NATIVE_PID"
    appears "$WINDOWS_TEST_PROGRAM_PID"
    status=0
    perl "$runner" competing true > "$dir/competing.log" 2>&1 || status=$?
    test "$status" -eq 75
    kill -TERM "$owner"
    status=0
    wait "$owner" || status=$?
    trap - EXIT
    remaining=0
    for pid_file in "$WINDOWS_TEST_NATIVE_PID" "$WINDOWS_TEST_PROGRAM_PID"; do
        if ! gone "$pid_file"; then
            kill -KILL "$(cat "$pid_file")" 2>/dev/null || :
            remaining=1
        fi
    done
    test "$remaining" -eq 0
    test "$status" -eq 143
    test ! -e "$dir/lock"
    status=0
    run_windows_verdict WINDOWS_CHECKS_OUTCOME=failure > "$dir/verdict-interrupt.log" 2>&1 || status=$?
    test "$status" -eq 1
    for chain in native programs; do
        grep -F "$WHITEFOOT_TIME_BUDGET_RECORD.$chain: incomplete timing records" "$dir/verdict-interrupt.log"
    done
}

# The final verdict fails on no overrun, on whatever event and ref the job
# runs, main included: the engine judges the budgets before a merge. A missing
# budget or an unreadable table fails everywhere, and the first line says where
# overruns are judged whether or not a stage overran.
group_verdict_mode() {
    test_table
    for host in linux MSWin32; do
        record=$dir/$host-record
        WHITEFOOT_TIME_BUDGET_RECORD=$record perl "$work/run-host.pl" "$host" "$runner" over true > "$dir/$host.log" 2>&1
        grep -q '^  REPORT-ONLY: over took' "$record"
        # The same overrun passes on every event, among them the events that
        # failed it before the engine judged the budgets: a push to main, and
        # a scheduled or by-hand run on main.
        for event in 'workflow_dispatch refs/heads/work-1' 'pull_request refs/pull/7/merge' 'push refs/heads/work-1' \
            'push refs/heads/main' 'workflow_dispatch refs/heads/main' 'schedule refs/heads/main' 'push refs/tags/main'; do
            # shellcheck disable=SC2086
            verdict_as $event "$record" > "$dir/$host-event.log" 2>&1
            grep -q '^time budgets: overruns are listed and do not fail the job$' "$dir/$host-event.log"
            grep -q '^  REPORT-ONLY: over took' "$dir/$host-event.log"
            if grep -q 'TABLE FAULT' "$dir/$host-event.log"; then exit 1; fi
        done
        # The workflow's name changes nothing either.
        env GITHUB_EVENT_NAME=schedule GITHUB_WORKFLOW=weekly GITHUB_REF=refs/heads/main \
            perl "$runner" --budget-verdict "$record" > "$dir/$host-weekly.log" 2>&1
        grep -q '^  REPORT-ONLY: over took' "$dir/$host-weekly.log"
        # The variables of the event this test runs in change nothing.
        env GITHUB_EVENT_NAME=push GITHUB_REF=refs/heads/main \
            perl "$runner" --budget-verdict "$record" > "$dir/$host-inherited.log" 2>&1
        env -u GITHUB_EVENT_NAME -u GITHUB_REF -u GITHUB_WORKFLOW perl "$runner" --budget-verdict "$record" > "$dir/$host-unset.log" 2>&1
        grep -q '^time budgets: overruns are listed and do not fail the job$' "$dir/$host-unset.log"
    done

    # A missing budget and an unreadable table are faults, not noise.
    WHITEFOOT_TIME_BUDGET_RECORD=$dir/table-record perl "$work/run-host.pl" linux "$runner" unlisted true > "$dir/unlisted.log" 2>&1
    WHITEFOOT_TIME_BUDGET_RECORD=$dir/table-record perl "$work/run-host.pl" linux "$runner" malformed true > "$dir/malformed.log" 2>&1
    grep -q '^  TABLE: unlisted has no linux budget' "$dir/table-record"
    grep -q '^  TABLE: .*malformed needs seconds or - for fast' "$dir/table-record"
    for event in 'workflow_dispatch refs/heads/work-1' 'pull_request refs/pull/7/merge' 'push refs/heads/work-1' 'push refs/heads/main'; do
        status=0
        # shellcheck disable=SC2086
        verdict_as $event "$dir/table-record" > "$dir/table-verdict.log" 2>&1 || status=$?
        test "$status" -eq 1
        grep -q '^  TABLE: unlisted has no linux budget' "$dir/table-verdict.log"
    done
    # An entry of a kind the wrapper does not write fails closed, with an
    # overrun beside it or not.
    printf '  OLD: something\n' > "$dir/legacy-record"
    status=0
    verdict_premerge "$dir/legacy-record" > "$dir/legacy-verdict.log" 2>&1 || status=$?
    test "$status" -eq 1

    # An empty readable record beside no recorded stage held nothing to a
    # budget, and the verdict fails saying so.
    : > "$dir/empty-record"
    status=0
    verdict_premerge "$dir/empty-record" > "$dir/no-stage-verdict.log" 2>&1 || status=$?
    test "$status" -eq 1
    grep -q 'empty-record: no stage was recorded$' "$dir/no-stage-verdict.log"
    # An empty readable record beside a recorded stage has no overrun. The
    # group runs under set -x, so read the first line after the trace lines
    # (which begin with "+").
    printf 'within\t1.000\t600\n' > "$dir/empty-record.stages"
    for event in 'workflow_dispatch refs/heads/work-1' 'push refs/heads/main'; do
        # shellcheck disable=SC2086
        verdict_as $event "$dir/empty-record" > "$dir/mode-clean.log" 2>&1
        test "$(grep -v '^+' "$dir/mode-clean.log" | sed -n 1p)" = 'time budgets: overruns are listed here and judged by the engine before a merge'
        grep -q 'every recorded stage finished within its budget' "$dir/mode-clean.log"
    done
}

# Every stage that ends appends its label, seconds and budget to the file
# beside the overrun record: a stage within its budget, one over it, one with a
# "-" or no row for the host, one whose scaled row gives the budget. The overrun record itself
# holds no line of it, and without a record nothing is written.
group_stages() {
    test_table
    record=$dir/stage-record
    WHITEFOOT_TIME_BUDGET_RECORD=$record perl "$work/run-host.pl" linux "$runner" within true > "$dir/within.log" 2>&1
    WHITEFOOT_TIME_BUDGET_RECORD=$record perl "$work/run-host.pl" linux "$runner" over true > "$dir/over.log" 2>&1
    WHITEFOOT_TIME_BUDGET_RECORD=$record perl "$work/run-host.pl" linux "$runner" unlisted true > "$dir/unlisted.log" 2>&1
    WHITEFOOT_TIME_BUDGET_RECORD=$record perl "$work/run-host.pl" linux "$runner" nowhere true > "$dir/nowhere.log" 2>&1
    WHITEFOOT_BUDGET_ESTIMATE=70 WHITEFOOT_TIME_BUDGET_RECORD=$record perl "$work/run-host.pl" linux "$runner" scaled true > "$dir/scaled.log" 2>&1
    test "$(wc -l < "$record.stages")" -eq 5
    awk -F '\t' '
        NF != 3 { bad = 1 }
        $1 == "within" && $2 ~ /^[0-9]+\.[0-9][0-9][0-9]$/ && $3 == "600" { within = 1 }
        $1 == "over" && $3 == "0" { over = 1 }
        $1 == "unlisted" && $3 == "" { unlisted = 1 }
        $1 == "nowhere" && $3 == "" { nowhere = 1 }
        $1 == "scaled" && $3 == "200" { scaled = 1 }
        END { exit (bad || !(within && over && unlisted && nowhere && scaled)) }
    ' "$record.stages"
    if grep -q 'within\|scaled' "$record"; then exit 1; fi
    # The host's own column gives the budget: Windows holds `within` to 0 s.
    WHITEFOOT_TIME_BUDGET_RECORD=$dir/windows-record perl "$work/run-host.pl" MSWin32 "$runner" within true > "$dir/windows.log" 2>&1
    awk -F '\t' '$1 == "within" && $3 == "0" { found = 1 } END { exit !found }' "$dir/windows-record.stages"
    # Start in an empty directory so a stray .stages file is visible.
    mkdir "$dir/unrecorded"
    (
        cd "$dir/unrecorded"
        perl "$work/run-host.pl" linux "$runner" within true
    ) > "$dir/unrecorded.log" 2>&1
    new_files=$(ls -A "$dir/unrecorded")
    if [ -n "$new_files" ]; then
        printf 'a stage without a record wrote these files:\n%s\n' "$new_files" >&2
        return 1
    fi
}

group_stage_record_failure() {
    test_table
    mkdir "$dir/blocked.stages"
    if [ -c /dev/full ]; then
        ln -s /dev/full "$dir/full.stages"
    fi
    for stages in "$dir"/*.stages; do
        record=${stages%.stages}
        for expected in 0 17; do
            status=0
            WHITEFOOT_TIME_BUDGET_RECORD=$record perl "$work/run-host.pl" linux "$runner" within \
                sh -c 'exit "$1"' sh "$expected" > "$dir/command.log" 2>&1 || status=$?
            test "$status" -eq "$expected"
            grep -q '^== STAGE TIMING COLLECTION FAILED: .*\.stages:' "$dir/command.log"
        done
        status=0
        verdict_premerge "$record" > "$dir/verdict.log" 2>&1 || status=$?
        test "$status" -eq 1
        grep -q '^== STAGE TIMING COLLECTION FAILED ==$' "$dir/verdict.log"
        if grep -q 'TIME BUDGET TABLE FAULT' "$dir/verdict.log"; then exit 1; fi
    done
}

# The primary record can become unwritable after the command has started.
# Restore its original empty contents before the verdict, which must still
# detect the lost entry even when writing to either record failed.
group_budget_record_failure() {
    test_table
    for expected in 0 17; do
        record=$dir/record-$expected
        if [ "$expected" -eq 17 ]; then mkdir "$record.stages"; fi
        status=0
        WHITEFOOT_TIME_BUDGET_RECORD=$record perl "$work/run-host.pl" linux "$runner" unlisted \
            sh -c 'mv "$1" "$1.saved" && mkdir "$1" && exit "$2"' sh "$record" "$expected" \
            > "$dir/command.log" 2>&1 || status=$?
        test "$status" -eq "$expected"
        grep -q '^== COULD NOT RECORD TABLE:' "$dir/command.log"
        rmdir "$record"
        mv "$record.saved" "$record"
        test ! -s "$record"
        status=0
        verdict_main "$record" > "$dir/verdict.log" 2>&1 || status=$?
        test "$status" -eq 1
        grep -q '^== STAGE TIMING COLLECTION FAILED ==$' "$dir/verdict.log"
        grep -F "$record" "$dir/verdict.log"
    done
}

# A row the table declares `scale ROW OFFSET REFERENCE` holds the seconds a
# stage may take when its estimate plus OFFSET is REFERENCE seconds: the budget
# is the cell times (OFFSET + the stage's estimate) over REFERENCE, rounded up
# to a whole second, the estimate coming from WHITEFOOT_BUDGET_ESTIMATE in
# seconds with up to three decimals. A row that is not scaled ignores the
# variable, and a scaled row without a usable estimate is a table fault.
group_scale() {
    test_table
    record=$dir/scale-record
    # The cell is 200 s for an estimate of 70 s; the budget follows the estimate.
    for case in 70:200 0:60 1.5:63 2.001:65 100:260 0.000:60; do
        estimate=${case%%:*}
        expected=${case##*:}
        WHITEFOOT_BUDGET_ESTIMATE=$estimate WHITEFOOT_TIME_BUDGET_RECORD=$record \
            perl "$work/run-host.pl" linux "$runner" scaled true > "$dir/scaled.log" 2>&1
        grep -q "^== BUDGET scaled: [0-9.]* s of $expected s (linux) ==\$" "$dir/scaled.log"
    done
    test ! -s "$record"
    awk -F '\t' '$1 == "scaled" && $3 == "65" { found = 1 } END { exit !found }' "$record.stages"
    # A stage over its scaled budget is an overrun that names the scaled seconds.
    WHITEFOOT_BUDGET_ESTIMATE=500 WHITEFOOT_TIME_BUDGET_RECORD=$dir/over-record \
        perl "$work/run-host.pl" linux "$runner" scaled-over true > "$dir/over.log" 2>&1
    grep -q '^== OVER BUDGET: report-only: scaled-over took [0-9.]* s, over its 0 s linux budget ==$' "$dir/over.log"
    grep -q '^  REPORT-ONLY: scaled-over took [0-9.]* s, over its 0 s linux budget$' "$dir/over-record"
    # On a model with no column the note names the scaled seconds judged.
    printf 'model name\t: Unmapped CPU\n' > "$dir/unmapped-cpuinfo"
    WHITEFOOT_CPUINFO=$dir/unmapped-cpuinfo WHITEFOOT_BUDGET_ESTIMATE=500 \
        perl "$work/run-host.pl" linux "$runner" scaled true > "$dir/unmapped.log" 2>&1
    judged=$(sed -n 's/^== BUDGET scaled: [0-9.]* s of \([0-9]*\) s (linux) ==$/\1/p' "$dir/unmapped.log")
    test -n "$judged"
    grep -q "scaled uses the slowest Linux class budget ($judged s) ==\$" "$dir/unmapped.log"
    # The command's own status is kept, and the budget is still compared.
    status=0
    WHITEFOOT_BUDGET_ESTIMATE=500 WHITEFOOT_TIME_BUDGET_RECORD=$dir/status-record \
        perl "$work/run-host.pl" linux "$runner" scaled-over sh -c 'exit 17' > "$dir/status.log" 2>&1 || status=$?
    test "$status" -eq 17
    grep -q '^  REPORT-ONLY: scaled-over took ' "$dir/status-record"
    # The host's column decides, as for any row: macOS reports the overrun.
    WHITEFOOT_BUDGET_ESTIMATE=500 WHITEFOOT_TIME_BUDGET_RECORD=$dir/macos-record \
        perl "$work/run-host.pl" darwin "$runner" scaled-over true > "$dir/macos.log" 2>&1
    grep -q '^  REPORT-ONLY: scaled-over took [0-9.]* s, over its 0 s macos budget$' "$dir/macos-record"
    # No estimate, or one that is no number of seconds, is a table fault that
    # names the row; the stage's seconds are still recorded, with no budget.
    for estimate in '' abc -1 1e3 2.0001 ' 5' '5 '; do
        rm -f "$dir/fault-record" "$dir/fault-record.stages"
        WHITEFOOT_BUDGET_ESTIMATE=$estimate WHITEFOOT_TIME_BUDGET_RECORD=$dir/fault-record \
            perl "$work/run-host.pl" linux "$runner" scaled true > "$dir/fault.log" 2>&1
        grep -q '^  TABLE: scaled is a scaled row of .* and needs WHITEFOOT_BUDGET_ESTIMATE' "$dir/fault-record"
        awk -F '\t' '$1 == "scaled" && $3 == "" { found = 1 } END { exit !found }' "$dir/fault-record.stages"
        status=0
        verdict_main "$dir/fault-record" > "$dir/fault-verdict.log" 2>&1 || status=$?
        test "$status" -eq 1
    done
    # A row that is not scaled ignores the estimate.
    WHITEFOOT_BUDGET_ESTIMATE=9 WHITEFOOT_TIME_BUDGET_RECORD=$dir/plain-record \
        perl "$work/run-host.pl" linux "$runner" within true > "$dir/plain.log" 2>&1
    grep -q '^== BUDGET within: [0-9.]* s of 600 s (linux) ==$' "$dir/plain.log"
    # A scale line with a zero or missing number is a table fault on every stage.
    printf 'cpu fast Test Fast CPU\nscale scaled 0 100\nlabel fast macos windows\nscaled 200 200 200\nwithin 600 600 600\n' > "$dir/bad-table"
    for label in scaled within; do
        rm -f "$dir/bad-record"
        WHITEFOOT_TIME_BUDGET_FILE=$dir/bad-table WHITEFOOT_BUDGET_ESTIMATE=70 WHITEFOOT_TIME_BUDGET_RECORD=$dir/bad-record \
            perl "$work/run-host.pl" linux "$runner" "$label" true > "$dir/bad.log" 2>&1
        grep -q 'a scale line is `scale ROW OFFSET REFERENCE`' "$dir/bad-record"
    done
    # The shipped table holds the restored build and the build from nothing to
    # scaled rows: the budget of each is the cell of the host's CPU times the
    # estimate plus 30 s over 100 s, rounded up, and the row of seconds for a
    # build with no estimate stays its cell whatever the estimate is.
    printf 'model name\t: AMD EPYC 7763 64-Core Processor\n' > "$dir/shipped-cpuinfo"
    for label in proof-build proof-build-cached proof-build-unestimated; do
        cell=$(awk -v label="$label" '$1 == label { print $2 }' "$table")
        case "$label" in
            proof-build-unestimated) expected=$cell ;;
            *) expected=$(awk -v cell="$cell" 'BEGIN { seconds = cell * (30 + 270) / 100; print (seconds == int(seconds)) ? seconds : int(seconds) + 1 }') ;;
        esac
        test -n "$cell"
        WHITEFOOT_TIME_BUDGET_FILE=$table WHITEFOOT_CPUINFO=$dir/shipped-cpuinfo \
            WHITEFOOT_BUDGET_ESTIMATE=270 WHITEFOOT_TIME_BUDGET_RECORD=$dir/shipped-record \
            perl "$work/run-host.pl" linux "$runner" "$label" true > "$dir/shipped.log" 2>&1
        grep -q "^== BUDGET $label: [0-9.]* s of $expected s (linux) ==\$" "$dir/shipped.log"
    done
    # Without a command the usage is printed and nothing runs; the old --row
    # option is gone, so it is no usage of its own.
    for arguments in "" "over" "--budget-verdict"; do
        status=0
        eval "perl \"\$runner\" $arguments > \"\$dir/usage.log\" 2>&1" || status=$?
        test "$status" -ne 0
        test "$status" -ne 1
        grep -q '^usage: run-check.pl LABEL COMMAND \[ARG ...\] | --budget-verdict RECORD' "$dir/usage.log"
    done
}

# Each group runs in a subshell of its own in the background, with its trace
# kept, so that a failure names the group and the commands it ran last.
running=
for group in timeout grace cancelled signal orphan stop_report owner_stop first_record stop_record waits status exclusion refused_group parallelism \
    comparison_interpreter comparison_firn \
    record classes macos hosts unlisted record_file cpu cygwin missing_command \
    windows_form windows_shell windows_verdict windows_join verdict_mode stages stage_record_failure budget_record_failure scale \
    over_budget; do
    mkdir "$work/$group"
    (
        dir=$work/$group
        WHITEFOOT_CHECK_LOCK_DIR=$dir/lock
        export WHITEFOOT_CHECK_LOCK_DIR
        set -x
        "group_$group"
    ) > "$work/$group/trace" 2>&1 &
    running="$running $group:$!"
done
failed=
for entry in $running; do
    if ! wait "${entry#*:}"; then
        failed="$failed ${entry%%:*}"
    fi
done
if [ -n "$failed" ]; then
    for group in $failed; do
        echo "check runner: the cases of group $group failed; its last commands:" >&2
        case "$group" in
            comparison_*) sed '/^+ /d' "$work/$group/trace" >&2 ;;
            *) tail -n 12 "$work/$group/trace" >&2 ;;
        esac
    done
    exit 1
fi
echo 'check runner: status, nesting, exclusion, limits, timeout, cancellation, orphan cleanup, comparison preparation and time budgets pass'
