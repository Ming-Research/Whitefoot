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
# never for a fixed time.
set -eu
runner=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)/run-check.pl
work=$(mktemp -d "${TMPDIR:-/tmp}/whitefoot-check-test.XXXXXX")
trap 'rm -rf "$work"' EXIT
unset WHITEFOOT_CHECK_OWNER WHITEFOOT_CHECK_STAGE_GROUP WHITEFOOT_TIME_BUDGET_RECORD WHITEFOOT_TIME_BUDGET_FILE WHITEFOOT_CPUINFO
# The final verdict reads the CI event, the workflow's name and the ref, and
# this test itself runs in CI, in a push to main and in nightly.yml's run among
# them: no case may inherit the event it runs in. Every case that runs the
# verdict names the event and ref it stands for, and the workflow where it
# stands for the nightly run.
unset GITHUB_EVENT_NAME GITHUB_REF GITHUB_WORKFLOW

# The final verdict of a record, as the event and ref name it.
verdict_as() {
    env GITHUB_EVENT_NAME="$1" GITHUB_REF="$2" perl "$runner" --budget-verdict "$3"
}
# As a push to main judges it, and as the check before a merge does (the
# engine's manual run of a workflow on a work's branch).
verdict_main() { verdict_as push refs/heads/main "$1"; }
verdict_premerge() { verdict_as workflow_dispatch refs/heads/work-1 "$1"; }

# Wait until a command in the background has written the file that marks a
# point in it. The bound only stops a hang.
appears() {
    attempt=0
    while [ ! -s "$1" ]; do
        attempt=$((attempt + 1))
        if [ "$attempt" -ge 200 ]; then
            echo "$1 was not written" >&2
            return 1
        fi
        sleep 0.01
    done
}

# Wait until the process whose id the file holds has gone. A process the
# wrapper killed is gone at once; one it left behind lives for its 30 seconds.
gone() {
    pid=$(cat "$1")
    if [ -z "$pid" ]; then
        echo "$1 holds no process id" >&2
        return 1
    fi
    attempt=0
    while kill -0 "$pid" 2>/dev/null; do
        attempt=$((attempt + 1))
        if [ "$attempt" -ge 100 ]; then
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
        'echo held > "$1"; n=0; while [ ! -e "$2" ] && [ "$n" -lt 3000 ]; do n=$((n + 1)); sleep 0.01; done' \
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
    status=0
    WHITEFOOT_CHECK_TIMEOUT=1 WHITEFOOT_CHECK_KILL_AFTER=0 perl "$runner" timeout sh -c \
        'sleep 30 & echo $! > "$1"; wait' sh "$dir/child" \
        > "$dir/timeout.log" 2>&1 || status=$?
    test "$status" -eq 124
    test ! -e "$dir/lock"
    gone "$dir/child"
}

# A group that ignores TERM is killed once its grace has passed: at once with
# none, where the default grace would take 2 seconds more.
group_grace() {
    status=0
    started=$(perl -MTime::HiRes=time -e 'printf "%.3f", time')
    WHITEFOOT_CHECK_TIMEOUT=1 WHITEFOOT_CHECK_KILL_AFTER=0 perl "$runner" grace sh -c \
        'trap "" TERM; sleep 30 & echo $! > "$1"; wait' sh "$dir/grace-child" \
        > "$dir/grace.log" 2>&1 || status=$?
    test "$status" -eq 124
    perl -MTime::HiRes=time -e 'exit(time - $ARGV[0] < 2.5 ? 0 : 1)' "$started"
    test ! -e "$dir/lock"
    gone "$dir/grace-child"
}

# A TERM to the owner stops its group, the nested wrapper in it as well.
group_signal() {
    WHITEFOOT_CHECK_KILL_AFTER=0 perl "$runner" signal perl "$runner" nested sh -c \
        'sleep 30 & echo $! > "$1"; wait' sh "$dir/signal-child" \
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
    WHITEFOOT_CHECK_KILL_AFTER=0 perl "$runner" orphan sh -c 'sleep 30 & echo $! > "$1"' sh "$dir/orphan" \
        > "$dir/orphan.log" 2>&1 || status=$?
    test "$status" -eq 1
    test ! -e "$dir/lock"
    gone "$dir/orphan"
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
    grep -q 'OVER BUDGET: enforced: over took' "$dir/report.log"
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
    grep -q '^  ENFORCED: over took [0-9.]* s, over its 0 s' "$record"
    if grep -q 'within\|parent' "$record"; then exit 1; fi
    test ! -e "$dir/lock"
    status=0
    WHITEFOOT_TIME_BUDGET_RECORD=$record perl "$work/run-host.pl" linux "$runner" over sh -c 'exit 17' > "$dir/over-failed.log" 2>&1 || status=$?
    test "$status" -eq 17
    for label in unlisted nowhere; do
        WHITEFOOT_TIME_BUDGET_RECORD=$record perl "$work/run-host.pl" linux "$runner" "$label" true > "$dir/$label-recorded.log" 2>&1
        grep -q "^  TABLE: $label has no linux budget" "$record"
    done
    test "$(grep -c '^  ENFORCED: over took' "$record")" -eq 2
    WHITEFOOT_TIME_BUDGET_RECORD=$record perl "$work/run-host.pl" linux "$runner" over true > "$dir/over-passed.log" 2>&1
    test "$(grep -c '^  ENFORCED: over took' "$record")" -eq 3
    WHITEFOOT_TIME_BUDGET_RECORD=$record perl "$work/run-host.pl" linux "$runner" malformed true > "$dir/malformed.log" 2>&1
    grep -q "malformed needs seconds or - for fast" "$record"

    status=0
    verdict_main "$record" > "$dir/verdict.log" 2>&1 || status=$?
    test "$status" -eq 1
    grep -q 'TIME BUDGETS EXCEEDED' "$dir/verdict.log"
    : > "$dir/empty-record"
    verdict_main "$dir/empty-record" > "$dir/verdict-empty.log" 2>&1
    verdict_main "$dir/absent-record" > "$dir/verdict-absent.log" 2>&1
    for arguments in "''" "'$record' extra"; do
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
    if grep -q '^  ENFORCED:\|^  REPORT-ONLY:\|^  TABLE:' "$dir/before-last-record"; then exit 1; fi
    verdict_main "$dir/before-last-record" > "$dir/before-last-verdict.log" 2>&1
    printf 'model name\t: Test Fast CPU Extra\n' > "$dir/near-cpuinfo"
    WHITEFOOT_CPUINFO=$dir/near-cpuinfo WHITEFOOT_TIME_BUDGET_RECORD=$dir/near-record \
        perl "$work/run-host.pl" linux "$runner" unknown-max true > "$dir/near.log" 2>&1
    grep -q '== BUDGET unknown-max: [0-9.]* s of 600 s (linux) ==' "$dir/near.log"
    grep -q '== BUDGET NOTE: Linux CPU model "Test Fast CPU Extra".*(600 s)' "$dir/near.log"
    grep -q '^  NOTE: Linux CPU model "Test Fast CPU Extra".*(600 s)' "$dir/near-record"
    if grep -q '^  ENFORCED:\|^  REPORT-ONLY:\|^  TABLE:' "$dir/near-record"; then exit 1; fi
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

# Linux and Windows overruns fail the verdict of a push to main.
group_hosts() {
    test_table
    WHITEFOOT_TIME_BUDGET_RECORD=$dir/linux-record perl "$work/run-host.pl" linux "$runner" over true > "$dir/linux.log" 2>&1
    WHITEFOOT_TIME_BUDGET_RECORD=$dir/windows-record perl "$work/run-host.pl" MSWin32 "$runner" over true > "$dir/windows.log" 2>&1
    for platform in linux windows; do
        grep -q '^  ENFORCED: over took' "$dir/$platform-record"
        status=0
        verdict_main "$dir/$platform-record" > "$dir/$platform-verdict.log" 2>&1 || status=$?
        test "$status" -eq 1
    done

    # Both Linux columns oppose the host's value, so selecting either Linux
    # column fails even when the macOS final verdict would still report success.
    for budget_host in macos windows; do
        case "$budget_host" in
            macos) platform=darwin; kind=REPORT-ONLY; mode=report-only; expected=0 ;;
            windows) platform=MSWin32; kind=ENFORCED; mode=enforced; expected=1 ;;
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
        status=0
        verdict_main "$dir/$budget_host-over-record" > "$dir/$budget_host-over-verdict.log" 2>&1 || status=$?
        test "$status" -eq "$expected"
        grep -q "^  $kind: host-over took" "$dir/$budget_host-over-verdict.log"
    done
}

# WHITEFOOT_BUDGET_REPORT_ONLY reports only the labels it names, on Linux too;
# an unnamed label's overrun stays enforced, and so does a named label with no
# budget (a table fault).
group_report_only() {
    test_table
    WHITEFOOT_BUDGET_REPORT_ONLY=over WHITEFOOT_TIME_BUDGET_RECORD=$dir/named-record \
        perl "$work/run-host.pl" linux "$runner" over true > "$dir/named.log" 2>&1
    grep -q '== OVER BUDGET: report-only: over took' "$dir/named.log"
    grep -q '^  REPORT-ONLY: over took' "$dir/named-record"
    verdict_main "$dir/named-record" > "$dir/named-verdict.log" 2>&1
    status=0
    WHITEFOOT_BUDGET_REPORT_ONLY=other WHITEFOOT_TIME_BUDGET_RECORD=$dir/unnamed-record \
        perl "$work/run-host.pl" linux "$runner" over true > "$dir/unnamed.log" 2>&1
    grep -q '^  ENFORCED: over took' "$dir/unnamed-record"
    verdict_main "$dir/unnamed-record" > "$dir/unnamed-verdict.log" 2>&1 || status=$?
    test "$status" -eq 1
    WHITEFOOT_BUDGET_REPORT_ONLY=unlisted WHITEFOOT_TIME_BUDGET_RECORD=$dir/nowhere-record \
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
    grep -q "== OVER BUDGET: enforced: host-over took [0-9.]* s, over its 0 s windows budget ==" "$dir/cygwin.log"
    grep -q '^  ENFORCED: host-over took [0-9.]* s, over its 0 s windows budget$' "$dir/cygwin-record"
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

# Run the comparison regression on scratch copies with startup cleanup
# restored inside the tool check after the normal setup.
comparison_control=$work/comparison-control
mkdir -p "$comparison_control/.github/workflows"
cp "$repo/.github/workflows/interpreter-compare.yml" "$repo/.github/workflows/io-bench.yml" "$comparison_control/.github/workflows/"
(
    cd "$comparison_control"
    patch -p1 <<'CONTROL'
--- a/.github/workflows/interpreter-compare.yml
+++ b/.github/workflows/interpreter-compare.yml
@@ -110,6 +110,20 @@
         run: |
           echo "OUT=$RUNNER_TEMP/out" >> "$GITHUB_ENV"
           OUT="$RUNNER_TEMP/out" bash research/experiments/interpreter-compare/run.sh tools
+          set -uo pipefail
+          pids=$(pgrep -f 'interpreter-compare/(handler_samples|run)' || true)
+          echo "leftover processes: ${pids:-none}"
+          # shellcheck disable=SC2086
+          if [ -n "$pids" ]; then kill $pids 2>/dev/null || true; fi
+          sleep 2
+          lock=/tmp/whitefoot-check-$(id -u).lock
+          if [ -e "$lock" ]; then
+            owner=$(head -1 "$lock/pid" 2>/dev/null)
+            if [ -z "$owner" ] || ! kill -0 "$owner" 2>/dev/null; then
+              echo "removing stale lock of $owner"
+              rm -rf "$lock"
+            fi
+          fi

       - name: Self-test
         run: OUT="$RUNNER_TEMP/out" bash research/experiments/interpreter-compare/run.sh selftest
--- a/.github/workflows/io-bench.yml
+++ b/.github/workflows/io-bench.yml
@@ -154,6 +154,25 @@
           if [ -d "$HOME/.cargo/bin" ]; then
             echo "$HOME/.cargo/bin" >> "$GITHUB_PATH"
             export PATH="$HOME/.cargo/bin:$PATH"
+          fi
+          # A cancelled run on a self-hosted machine can leave its comparison,
+          # its servers and the host-wide lock behind; they would load the
+          # host this run measures, so stop them first and say what was
+          # stopped. Its clients end with their servers; other
+          # redis-benchmark processes on the host are left alone.
+          if [ "$RUNNER_ENVIRONMENT" != github-hosted ]; then
+            ps -eo pid,args | grep -E 'redis-bench\.sh compare|_temp/compare/|run-check\.pl firn/compare' |
+              grep -v grep | tee "$RUNNER_TEMP/leftover.txt" || true
+            awk '{print $1}' "$RUNNER_TEMP/leftover.txt" | xargs -r kill 2>/dev/null || true
+            sleep 2
+            lock=/tmp/whitefoot-check-$(id -u).lock
+            if [ -e "$lock" ]; then
+              owner=$(head -1 "$lock/pid" 2>/dev/null)
+              if [ -z "$owner" ] || ! kill -0 "$owner" 2>/dev/null; then
+                echo "removing stale lock of $owner"
+                rm -rf "$lock"
+              fi
+            fi
           fi
           missing=
           for tool in clang ld.lld cargo rustc redis-benchmark redis-cli taskset perl python3 git make; do
@@ -320,6 +339,16 @@
             echo "$HOME/.cargo/bin" >> "$GITHUB_PATH"
             export PATH="$HOME/.cargo/bin:$PATH"
           fi
+          # A cancelled run on a self-hosted machine can leave its servers and
+          # load generator behind; they would load the host this run measures,
+          # so stop the ones this sweep starts first. Other processes are left
+          # alone.
+          if [ "$RUNNER_ENVIRONMENT" != github-hosted ]; then
+            ps -eo pid,args | grep -E 'linux-net-bench\.sh scale|echo-scale/(netload|uring_echo|epoll_echo|wf_echo)' |
+              grep -v grep | tee "$RUNNER_TEMP/leftover.txt" || true
+            awk '{print $1}' "$RUNNER_TEMP/leftover.txt" | xargs -r kill 2>/dev/null || true
+            sleep 2
+          fi
           missing=
           for tool in clang ld.lld cargo rustc taskset perl python3 awk make; do
             command -v "$tool" >/dev/null || missing="$missing $tool"
CONTROL
)

# Read each job's entire tool check, including any self-hosted preparation
# between the interpreter's hosted installation and its tool check.
comparison_preparation() {
    case "$1" in
        interpreter)
            job=compare
            file=interpreter-compare.yml
            ;;
        compare-firn|scale-echo)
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
            selected = (tools || after_install)
            collect = 0
            if (job == "  compare:" && $0 == "      - name: Install perf (GitHub, sample)") {
                after_install = 1
            }
        }
        selected && /^        run: [|]$/ { collect = 1; found = tools; next }
        selected && /^        run: / { print substr($0, 14); found = tools; next }
        collect && /^          / { print substr($0, 11); next }
        collect && /^$/ { print; next }
        { collect = 0 }
        END { if (!found) exit 1 }
    ' "$comparison_control/.github/workflows/$file"
}

run_comparison_preparation() (
    cd "$dir"
    RUNNER_KIND=14900k RUNNER_ENVIRONMENT=self-hosted RUNNER_TEMP=$dir \
        HOME=$dir/home GITHUB_ENV=$dir/github-env GITHUB_PATH=$dir/github-path \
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
    # The workflows with a process scan run on the self-hosted Linux runner.
    [ "$(uname -s)" = Linux ] || return 0
    comparison_preparation "$1" > "$dir/preparation"
    test -s "$dir/preparation"
    mkdir -p "$dir/home/.cargo/bin" "$dir/research/experiments/interpreter-compare"
    for tool in clang ld.lld cargo rustc redis-benchmark redis-cli taskset; do
        ln -s /bin/true "$dir/home/.cargo/bin/$tool"
    done
    cat > "$dir/research/experiments/interpreter-compare/run.sh" <<'TOOLS'
set -eu
test "$1" = tools
test "$OUT" = "$RUNNER_TEMP/out"
touch "$RUNNER_TEMP/tools-checked"
TOOLS
    cat > "$dir/hold.pl" <<'HOLD'
open my $out, '>', shift or die $!;
print {$out} "$$\n";
close $out;
sleep 30;
HOLD
    # Run the workflow shell against the private lock and let the real process
    # listings expose only the process started by this test.
    cat > "$dir/scope" <<'SCOPE'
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
    # unrelated process has arguments that resemble all three comparisons.
    holder=
    child=
    matching_args='interpreter-compare/run redis-bench.sh compare echo-scale/netload'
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
        *) grep -Fxq "$dir/home/.cargo/bin" "$dir/github-path" ;;
    esac

    failed=0
    comparison_lock_excludes "$1 (live check, dead wrapper)" || failed=1
    if ! kill -0 "$target" 2>/dev/null; then
        echo "$1 preparation stopped an unrelated matching process" >&2
        failed=1
    fi
    kill -0 "$child"
    if [ "$1" != scale-echo ]; then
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
    fi
    test "$failed" -eq 0
}

group_comparison_interpreter() { group_comparison_preparation interpreter; }
group_comparison_firn() { group_comparison_preparation compare-firn; }
group_comparison_echo() { group_comparison_preparation scale-echo; }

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
    test "$(grep -c '^untimed ' "$dir/windows-steps")" -eq 2
    grep -qx 'untimed r' "$dir/windows-steps"
    grep -qx 'untimed vao' "$dir/windows-steps"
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

# The nightly run on main judges a stage over its budget. The push to main of
# an engine merge starts no gate (.github/gate-scope.sh), so the time budgets of
# main are judged in nightly.yml's run, whose called workflows read the
# caller's event (`schedule`, or `workflow_dispatch` of nightly.yml) and its
# name in GITHUB_WORKFLOW, however the verdict does not fail the check before a
# merge. A run of nightly.yml on another ref is a person's check of that
# revision and is not judged; a missing budget fails it as it fails every run.
group_nightly_verdict() {
    printf '  ENFORCED: over took 99.0 s, over its 10 s linux budget\n' > "$dir/over-record"
    printf '  TABLE: unlisted has no linux budget in the table\n' > "$dir/table-record"
    : > "$dir/clean-record"
    for event in schedule workflow_dispatch; do
        status=0
        env GITHUB_EVENT_NAME=$event GITHUB_WORKFLOW=nightly GITHUB_REF=refs/heads/main \
            perl "$runner" --budget-verdict "$dir/over-record" > "$dir/$event-over.log" 2>&1 || status=$?
        test "$status" -eq 1
        grep -q 'TIME BUDGETS EXCEEDED' "$dir/$event-over.log"
        grep -q "^time budgets judged as: nightly run on main (event $event, workflow nightly, ref refs/heads/main)\$" "$dir/$event-over.log"
        env GITHUB_EVENT_NAME=$event GITHUB_WORKFLOW=nightly GITHUB_REF=refs/heads/main \
            perl "$runner" --budget-verdict "$dir/clean-record" > "$dir/$event-clean.log" 2>&1
        grep -q '^time budgets judged as: nightly run on main ' "$dir/$event-clean.log"
        # By hand on a branch it is reported, not judged; a missing budget
        # fails there too.
        env GITHUB_EVENT_NAME=$event GITHUB_WORKFLOW=nightly GITHUB_REF=refs/heads/work-1 \
            perl "$runner" --budget-verdict "$dir/over-record" > "$dir/$event-branch.log" 2>&1
        grep -q "^time budgets judged as: report only (event $event, workflow nightly, ref refs/heads/work-1)\$" "$dir/$event-branch.log"
        grep -q '^  ENFORCED: over took' "$dir/$event-branch.log"
        status=0
        env GITHUB_EVENT_NAME=$event GITHUB_WORKFLOW=nightly GITHUB_REF=refs/heads/work-1 \
            perl "$runner" --budget-verdict "$dir/table-record" > "$dir/$event-table.log" 2>&1 || status=$?
        test "$status" -eq 1
    done
    # The mode is the workflow's, not the event's: the same event and ref in
    # another workflow's run, as a person's manual run of the gate on main
    # is, is reported only.
    env GITHUB_EVENT_NAME=workflow_dispatch GITHUB_WORKFLOW=gate GITHUB_REF=refs/heads/main \
        perl "$runner" --budget-verdict "$dir/over-record" > "$dir/gate-over.log" 2>&1
    grep -q '^time budgets judged as: report only (event workflow_dispatch, workflow gate, ref refs/heads/main)$' "$dir/gate-over.log"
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
    grep -q 'no stage ran under run-check.pl' "$dir/verdict-gone.log"
    record=$dir/verdict-record
    export WHITEFOOT_TIME_BUDGET_RECORD="$record"
    : > "$record"
    run_windows_verdict GITHUB_EVENT_NAME=push GITHUB_REF=refs/heads/main > "$dir/verdict-clean.log" 2>&1
    printf '  ENFORCED: windows-checks took 99.0 s, over its 10 s windows budget\n' > "$record"
    printf '  ENFORCED: windows-image-imports took 99.0 s, over its 10 s windows budget\n' > "$record.native"
    printf '  ENFORCED: windows-corpus took 99.0 s, over its 10 s windows budget\n' > "$record.programs"
    status=0
    run_windows_verdict WINDOWS_CHECKS_OUTCOME=success GITHUB_EVENT_NAME=push GITHUB_REF=refs/heads/main > "$dir/verdict-over.log" 2>&1 || status=$?
    test "$status" -eq 1
    grep -q 'TIME BUDGETS EXCEEDED' "$dir/verdict-over.log"
    # The same record in the check before a merge is reported, not judged.
    run_windows_verdict WINDOWS_CHECKS_OUTCOME=success GITHUB_EVENT_NAME=workflow_dispatch GITHUB_REF=refs/heads/work-1 > "$dir/verdict-premerge.log" 2>&1
    grep -q '^time budgets judged as: report only (event workflow_dispatch, workflow unset, ref refs/heads/work-1)$' "$dir/verdict-premerge.log"
    for log in "$dir/verdict-over.log" "$dir/verdict-premerge.log"; do
        for label in windows-checks windows-image-imports windows-corpus; do
            test "$(grep -c "^  ENFORCED: $label took" "$log")" -eq 1
        done
    done

    # A missing child and an unreadable input both fail before a merge, and
    # the remaining records still reach the budget verdict.
    mv "$record.native" "$record.native-saved"
    status=0
    run_windows_verdict WINDOWS_CHECKS_OUTCOME=failure > "$dir/verdict-missing-child.log" 2>&1 || status=$?
    test "$status" -eq 1
    grep -F "$record.native" "$dir/verdict-missing-child.log"
    grep -q '^  ENFORCED: windows-checks took' "$dir/verdict-missing-child.log"
    grep -q '^  ENFORCED: windows-corpus took' "$dir/verdict-missing-child.log"
    mv "$record.native-saved" "$record.native"

    mv "$record" "$record.saved"
    mkdir "$record"
    status=0
    run_windows_verdict WINDOWS_CHECKS_OUTCOME=failure > "$dir/verdict-unreadable.log" 2>&1 || status=$?
    test "$status" -eq 1
    grep -q 'no stage ran under run-check.pl' "$dir/verdict-unreadable.log"
    grep -q '^  ENFORCED: windows-image-imports took' "$dir/verdict-unreadable.log"
    grep -q '^  ENFORCED: windows-corpus took' "$dir/verdict-unreadable.log"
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
            exec sleep 30
        fi
        if [ "$orphan_native" = yes ]; then
            sleep 2 &
            echo "$!" > "$WINDOWS_TEST_ORPHAN_PID"
        fi
        ;;
    windows-corpus-build)
        if [ "$timeout_program" = yes ]; then
            trap '' TERM
            echo "$$" > "$WINDOWS_TEST_PROGRAM_PID"
            exec sleep 30
        fi
        if [ "$fail_programs" = yes ]; then exit 17; fi
        if [ "$orphan_native" = yes ]; then
            for ((attempt = 0; attempt < 500; attempt++)); do
                if [ -s "$WINDOWS_TEST_ORPHAN_PID" ]; then break; fi
                sleep 0.01
            done
            pid=$(cat "$WINDOWS_TEST_ORPHAN_PID")
            for ((attempt = 0; attempt < 500; attempt++)); do
                if ! kill -0 "$pid" 2>/dev/null; then break; fi
                sleep 0.01
            done
            test "$attempt" -lt 500
        fi
        ;;
    windows-corpus)
        test "$RUST_TEST_THREADS:$RUST_MIN_STACK:$WHITEFOOT_CHECK_TIMEOUT" = 2:8388608:480
        ;;
esac
PAYLOAD
    # Keep the original launches. For the timeout control, wait for the
    # completed native stage's budget entry before starting the short timer.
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
        mode == "timeout" && $2 == "stage" && $3 == "windows-corpus-build" {
            print "for ((attempt = 0; attempt < 200; attempt++)); do"
            print "  if grep -Eq \"^  (ENFORCED|REPORT-ONLY): windows-image-imports took\" \"${WHITEFOOT_TIME_BUDGET_RECORD%.programs}.native\" 2>/dev/null; then break; fi"
            print "  sleep 0.02"
            print "done"
            print "test \"$attempt\" -lt 200"
            sub(/WHITEFOOT_CHECK_TIMEOUT=480/, "WHITEFOOT_CHECK_TIMEOUT=1")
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
    run_windows_join timeout
    test "$status" -ne 0
    grep -q '^== STOP windows-corpus-build: deadline exceeded ==$' "$log"
    gone "$WINDOWS_TEST_PROGRAM_PID"
    if grep -q 'windows-corpus-build' "$WHITEFOOT_TIME_BUDGET_RECORD.programs"; then exit 1; fi
    run_windows_verdict WINDOWS_CHECKS_OUTCOME=failure > "$dir/verdict-timeout.log" 2>&1
    test "$(grep -Ec '^  (ENFORCED|REPORT-ONLY): windows-image-imports took' "$dir/verdict-timeout.log")" -eq 1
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
}

# The final verdict fails on an overrun only on main: in a push to main, and in
# the nightly run on main (group nightly_verdict). In the check before a merge
# it lists the overrun and passes, a missing budget or an unreadable table fails
# everywhere, and the first line names the mode in every case, with or without
# an overrun.
group_verdict_mode() {
    test_table
    for host in linux MSWin32; do
        record=$dir/$host-record
        WHITEFOOT_TIME_BUDGET_RECORD=$record perl "$work/run-host.pl" "$host" "$runner" over true > "$dir/$host.log" 2>&1
        grep -q '^  ENFORCED: over took' "$record"
        verdict_premerge "$record" > "$dir/$host-premerge.log" 2>&1
        grep -q '^time budgets judged as: report only (event workflow_dispatch, workflow unset, ref refs/heads/work-1)$' "$dir/$host-premerge.log"
        grep -q 'overruns are reported and not judged here' "$dir/$host-premerge.log"
        grep -q '^  ENFORCED: over took' "$dir/$host-premerge.log"
        if grep -q 'TIME BUDGETS EXCEEDED' "$dir/$host-premerge.log"; then exit 1; fi
        # An event on main without the nightly run's workflow name is reported
        # only, as a person's manual run of a workflow on main is.
        for event in 'pull_request refs/pull/7/merge' 'push refs/heads/work-1' 'push refs/heads/mainline' \
            'push refs/tags/main' 'workflow_dispatch refs/heads/main' 'schedule refs/heads/main'; do
            # shellcheck disable=SC2086
            verdict_as $event "$record" > "$dir/$host-other.log" 2>&1
            grep -q '^time budgets judged as: report only (event ' "$dir/$host-other.log"
        done
        status=0
        verdict_main "$record" > "$dir/$host-main.log" 2>&1 || status=$?
        test "$status" -eq 1
        grep -q '^time budgets judged as: push to main (event push, workflow unset, ref refs/heads/main)$' "$dir/$host-main.log"
        grep -q 'TIME BUDGETS EXCEEDED' "$dir/$host-main.log"
        status=0
        env GITHUB_EVENT_NAME=schedule GITHUB_WORKFLOW=nightly GITHUB_REF=refs/heads/main \
            perl "$runner" --budget-verdict "$record" > "$dir/$host-nightly.log" 2>&1 || status=$?
        test "$status" -eq 1
        grep -q '^time budgets judged as: nightly run on main (event schedule, workflow nightly, ref refs/heads/main)$' "$dir/$host-nightly.log"
        grep -q 'TIME BUDGETS EXCEEDED' "$dir/$host-nightly.log"
        # The variables of the event this test runs in change nothing: the
        # case names its own event.
        status=0
        env GITHUB_EVENT_NAME=push GITHUB_REF=refs/heads/main \
            env GITHUB_EVENT_NAME=workflow_dispatch GITHUB_REF=refs/heads/work-1 \
            perl "$runner" --budget-verdict "$record" > "$dir/$host-inherited.log" 2>&1 || status=$?
        test "$status" -eq 0
        grep -q '^time budgets judged as: report only' "$dir/$host-inherited.log"
        # No variables at all, as on a contributor's machine: reported only.
        env -u GITHUB_EVENT_NAME -u GITHUB_REF -u GITHUB_WORKFLOW perl "$runner" --budget-verdict "$record" > "$dir/$host-unset.log" 2>&1
        grep -q '^time budgets judged as: report only (event unset, workflow unset, ref unset)$' "$dir/$host-unset.log"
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

    # The mode line is the verdict's first line whether or not a stage overran
    # or ran at all. The group runs under set -x, whose trace lines (they begin
    # with "+") share the captured stream, so the first line is read past them.
    : > "$dir/empty-record"
    for record in "$dir/empty-record" "$dir/absent-record"; do
        verdict_premerge "$record" > "$dir/mode-clean.log" 2>&1
        test "$(grep -v '^+' "$dir/mode-clean.log" | sed -n 1p)" = 'time budgets judged as: report only (event workflow_dispatch, workflow unset, ref refs/heads/work-1)'
        grep -q 'every recorded stage finished within its budget' "$dir/mode-clean.log"
        verdict_main "$record" > "$dir/mode-clean.log" 2>&1
        test "$(grep -v '^+' "$dir/mode-clean.log" | sed -n 1p)" = 'time budgets judged as: push to main (event push, workflow unset, ref refs/heads/main)'
    done
}

# --row ROW holds a stage to the budget row ROW instead of the row of its
# label: the stage still starts, ends and is recorded under its label, and an
# overrun or a missing row names the row it was held to. A stage with no --row
# is held to its own label's row, as the other groups show.
group_row() {
    test_table
    record=$dir/row-record
    # The label has no row of its own: the stage is held to the named one.
    WHITEFOOT_TIME_BUDGET_RECORD=$record perl "$work/run-host.pl" linux "$runner" --row within other true > "$dir/within.log" 2>&1
    grep -q '^== START other ' "$dir/within.log"
    grep -q '^== END other: [0-9.]* s, exit 0 ==$' "$dir/within.log"
    grep -q '^== BUDGET other: [0-9.]* s of 600 s (linux, held to row within) ==$' "$dir/within.log"
    test ! -s "$record"
    # The label's own row is not the one read: `within` has 600 s and is held
    # to `over`, which has 0 s.
    WHITEFOOT_TIME_BUDGET_RECORD=$record perl "$work/run-host.pl" linux "$runner" --row over within true > "$dir/over.log" 2>&1
    grep -q '^== OVER BUDGET: enforced: within took [0-9.]* s, over its 0 s linux budget, held to row over ==$' "$dir/over.log"
    grep -q '^  ENFORCED: within took [0-9.]* s, over its 0 s linux budget, held to row over$' "$record"
    # The command's own status is kept, and the budget is still compared.
    status=0
    WHITEFOOT_TIME_BUDGET_RECORD=$dir/status-record perl "$work/run-host.pl" linux "$runner" --row over other sh -c 'exit 17' > "$dir/status.log" 2>&1 || status=$?
    test "$status" -eq 17
    grep -q '^== END other: [0-9.]* s, exit 17 ==$' "$dir/status.log"
    grep -q '^  ENFORCED: other took [0-9.]* s, over its 0 s linux budget, held to row over$' "$dir/status-record"
    # A row the table lacks is a table fault, named with the label that is held to it.
    WHITEFOOT_TIME_BUDGET_RECORD=$dir/missing-record perl "$work/run-host.pl" linux "$runner" --row unlisted within true > "$dir/missing.log" 2>&1
    grep -q '^  TABLE: within is held to row unlisted, which has no linux budget in ' "$dir/missing-record"
    # The host's column of the named row decides, as for a label's own row.
    WHITEFOOT_TIME_BUDGET_RECORD=$dir/macos-record perl "$work/run-host.pl" darwin "$runner" --row over other true > "$dir/macos.log" 2>&1
    grep -q '^  REPORT-ONLY: other took [0-9.]* s, over its 0 s macos budget, held to row over$' "$dir/macos-record"
    # Without a command, or with a row that is no name, the usage is printed
    # and nothing runs.
    for arguments in "--row" "--row over" "--row over other" "--row '' other true" "--row 'a b' other true"; do
        status=0
        eval "perl \"\$runner\" $arguments > \"\$dir/usage.log\" 2>&1" || status=$?
        test "$status" -ne 0
        test "$status" -ne 1
        grep -q '^usage: run-check.pl \[--row ROW\] LABEL COMMAND' "$dir/usage.log"
    done
}

# Each group runs in a subshell of its own in the background, with its trace
# kept, so that a failure names the group and the commands it ran last.
running=
for group in timeout grace cancelled signal orphan status exclusion parallelism nightly_verdict \
    comparison_interpreter comparison_firn comparison_echo \
    record classes macos hosts report_only record_file cpu cygwin missing_command \
    windows_form windows_shell windows_verdict windows_join verdict_mode row; do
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
