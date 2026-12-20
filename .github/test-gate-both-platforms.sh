#!/bin/sh
# Feed .github/gate-both-platforms.sh job listings through a stand-in `gh` and
# check its verdict and how many times it listed. The stand-in answers the
# runs query with one run id and the jobs query with the fixture of the
# current listing (jobs.N, the last fixture once N runs past them), as gh's
# --jq would print it; it answers only the queries the script must make
# (workflow gate.yml, the head_sha, filter=latest, --paginate). FAKE_FAIL_FIRST
# makes that many calls fail before it answers, and FAKE_FAIL_ALWAYS makes
# every call fail. GATE_RUN_RESULT, set per case, is the result of the run's own
# group matrix: `success` is judged without a listing, anything else lists as
# before. Waits are zero, so each case takes a moment.
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
script=$here/gate-both-platforms.sh
work=$(mktemp -d "${TMPDIR:-/tmp}/whitefoot-gate-both.XXXXXX")
trap 'rm -rf "$work"' EXIT

mkdir "$work/bin"
cat > "$work/bin/gh" <<'STANDIN'
#!/bin/sh
echo "$*" >> "$FAKE_DIR/calls"
n=$(wc -l < "$FAKE_DIR/calls" | tr -d ' ')
if [ -n "${FAKE_FAIL_ALWAYS:-}" ] || [ "$n" -le "${FAKE_FAIL_FIRST:-0}" ]; then
    echo "gh: HTTP 502 (stand-in)" >&2
    exit 1
fi
case "$*" in
    *--paginate*) ;;
    *) echo "gh: stand-in needs --paginate: $*" >&2; exit 2 ;;
esac
case "$*" in
    *repos/org/repo/actions/workflows/gate.yml/runs\?head_sha=abc123\&*)
        echo "$n" >> "$FAKE_DIR/runs-listings"
        echo 101
        ;;
    *repos/org/repo/actions/runs/101/jobs\?filter=latest\&*)
        k=$(wc -l < "$FAKE_DIR/runs-listings" | tr -d ' ')
        [ -f "$FAKE_DIR/jobs.$k" ] || k=$(ls "$FAKE_DIR" | sed -n 's/^jobs\.//p' | sort -n | tail -1)
        cat "$FAKE_DIR/jobs.$k"
        ;;
    *) echo "gh: unexpected query: $*" >&2; exit 2 ;;
esac
STANDIN
chmod +x "$work/bin/gh"

# The expected jobs, as gate-matrix.sh gives them: every group on both platforms.
jobs_expected='["static (ubuntu-24.04)","unit (ubuntu-24.04)","corpus (ubuntu-24.04)","static (macos-15)","unit (macos-15)","corpus (macos-15)"]'

# jobs FILE [NAME=CONCLUSION ...] -- write a listing with every job green,
# except the named ones; CONCLUSION `absent` leaves the job out.
jobs() {
    file=$1
    shift
    : > "$file"
    for g in static unit corpus; do
        for os in ubuntu-24.04 macos-15; do
            name="$g ($os)"
            conclusion=success
            for override in "$@"; do
                [ "${override%%=*}" != "$name" ] || conclusion=${override#*=}
            done
            [ "$conclusion" = absent ] || printf '2026-10-13T10:00:00Z\t%s\t%s\n' "$name" "$conclusion" >> "$file"
        done
    done
}

fail() {
    {
        echo "test-gate-both-platforms: $1"
        echo '--- output:'; cat "$work/out"
        echo '--- stderr:'; cat "$work/err"
        echo '--- gh calls:'; cat "$FAKE_DIR/calls"
    } >&2
    exit 1
}

# gate [ENV=VALUE ...] -- run the script on the fixtures in $FAKE_DIR; sets
# status and listings (the number of runs queries).
gate() {
    status=0
    env FAKE_DIR="$FAKE_DIR" PATH="$work/bin:$PATH" GH_TOKEN=x HEAD_SHA=abc123 \
        GATE_JOBS="$jobs_expected" GITHUB_REPOSITORY=org/repo RUNNER_TEMP="$work" \
        GATE_RETRY_WAIT=0 GATE_RELIST_WAIT=0 "$@" \
        sh "$script" > "$work/out" 2> "$work/err" || status=$?
    listings=0
    [ ! -f "$FAKE_DIR/runs-listings" ] || listings=$(wc -l < "$FAKE_DIR/runs-listings" | tr -d ' ')
}

# newcase NAME -- a fresh fixture directory with no fixtures and no calls.
newcase() {
    FAKE_DIR=$work/case-$1
    rm -rf "$FAKE_DIR"
    mkdir "$FAKE_DIR"
    : > "$FAKE_DIR/calls"
    export FAKE_DIR
}

want() { # NAME PATTERN -- the output holds a line matching PATTERN
    grep -q -- "$2" "$work/out" "$work/err" || fail "$1: expected output matching '$2'"
}

# (a) All green on the first try: pass with one listing.
newcase a
jobs "$FAKE_DIR/jobs.1"
gate
[ "$status" -eq 0 ] || fail 'a: expected a pass'
[ "$listings" -eq 1 ] || fail "a: expected 1 listing, got $listings"
want a '^ok      corpus (macos-15)$'

# (b) gh fails twice, then answers: the calls are retried.
newcase b
jobs "$FAKE_DIR/jobs.1"
gate FAKE_FAIL_FIRST=2
[ "$status" -eq 0 ] || fail 'b: expected a pass after two failed calls'
want b 'gh api call failed (try 2 of 5)'
want b '^ok      static (ubuntu-24.04)$'

# (c) The first listing lacks macOS unit and corpus; the second is complete.
newcase c
jobs "$FAKE_DIR/jobs.1" 'unit (macos-15)=absent' 'corpus (macos-15)=absent'
jobs "$FAKE_DIR/jobs.2"
gate
[ "$status" -eq 0 ] || fail 'c: expected a pass after the second listing'
[ "$listings" -eq 2 ] || fail "c: expected 2 listings, got $listings"
want c '^MISSING unit (macos-15): no gate job$'
want c '^ok      unit (macos-15)$'

# (d) A job failed: fail at once, with one listing, and still print every line.
newcase d
jobs "$FAKE_DIR/jobs.1" 'unit (macos-15)=failure' 'corpus (macos-15)=absent'
jobs "$FAKE_DIR/jobs.2"
gate
[ "$status" -ne 0 ] || fail 'd: expected a failure'
[ "$listings" -eq 1 ] || fail "d: expected 1 listing, got $listings"
want d '^MISSING unit (macos-15): failure$'
want d '^MISSING corpus (macos-15): no gate job$'
want d '^ok      static (ubuntu-24.04)$'
want d 'is not green on both platforms'

# (e) A job never appears: fail after 4 listings.
newcase e
jobs "$FAKE_DIR/jobs.1" 'corpus (macos-15)=absent'
gate
[ "$status" -ne 0 ] || fail 'e: expected a failure'
[ "$listings" -eq 4 ] || fail "e: expected 4 listings, got $listings"
want e '^MISSING corpus (macos-15): no gate job$'

# (f) gh always fails: fail after 5 tries, naming the call.
newcase f
jobs "$FAKE_DIR/jobs.1"
gate FAKE_FAIL_ALWAYS=1
[ "$status" -ne 0 ] || fail 'f: expected a failure'
[ "$(wc -l < "$FAKE_DIR/calls" | tr -d ' ')" -eq 5 ] || fail 'f: expected 5 tries'
want f '::error::gh api call failed 5 times: list gate.yml runs for abc123'

# (g) The latest completed job of a name decides, whichever way round: a later
# success supersedes an earlier failure, and a later failure an earlier
# success, as a re-run or a later run of the same revision does.
newcase g1
jobs "$FAKE_DIR/jobs.1" 'unit (macos-15)=failure'
printf '2026-10-13T11:00:00Z\tunit (macos-15)\tsuccess\n' >> "$FAKE_DIR/jobs.1"
gate
[ "$status" -eq 0 ] || fail 'g1: expected the later success to decide'
want g1 '^ok      unit (macos-15)$'
newcase g2
jobs "$FAKE_DIR/jobs.1"
printf '2026-10-13T11:00:00Z\tunit (macos-15)\tfailure\n' >> "$FAKE_DIR/jobs.1"
gate
[ "$status" -ne 0 ] || fail 'g2: expected the later failure to decide'
want g2 '^MISSING unit (macos-15): failure$'

# (h) A cancelled job is no result: one cancelled after a success of the same
# name, as a duplicate run cancelled a second after the run it duplicates
# finished that job, leaves the success deciding; a name whose only job was
# cancelled is listed again and then fails as having no gate job.
newcase h1
jobs "$FAKE_DIR/jobs.1"
printf '2026-10-13T11:00:00Z\tunit (macos-15)\tcancelled\n' >> "$FAKE_DIR/jobs.1"
gate
[ "$status" -eq 0 ] || fail 'h1: expected the earlier success to decide over a later cancellation'
[ "$listings" -eq 1 ] || fail "h1: expected 1 listing, got $listings"
want h1 '^ok      unit (macos-15)$'
newcase h2
jobs "$FAKE_DIR/jobs.1" 'unit (macos-15)=cancelled'
gate
[ "$status" -ne 0 ] || fail 'h2: expected a failure'
[ "$listings" -eq 4 ] || fail "h2: expected 4 listings, got $listings"
want h2 '^MISSING unit (macos-15): no gate job$'

# (i) GATE_JOBS names the jobs a run was asked for, as gate.yml sets it: with
# the Linux jobs alone, a run that has no macOS job passes and says nothing of
# macOS, while a missing Linux job still fails.
linux_jobs='["static (ubuntu-24.04)","unit (ubuntu-24.04)","corpus (ubuntu-24.04)"]'
newcase i1
jobs "$FAKE_DIR/jobs.1" 'static (macos-15)=absent' 'unit (macos-15)=absent' 'corpus (macos-15)=absent'
gate GATE_JOBS="$linux_jobs"
[ "$status" -eq 0 ] || fail 'i1: expected a pass on Linux alone'
[ "$listings" -eq 1 ] || fail "i1: expected 1 listing, got $listings"
want i1 '^ok      corpus (ubuntu-24.04)$'
! grep -q 'macos-15' "$work/out" "$work/err" || fail 'i1: macOS is not asked for and must not be read'
newcase i2
jobs "$FAKE_DIR/jobs.1" 'static (macos-15)=absent' 'unit (macos-15)=absent' 'corpus (macos-15)=absent' 'unit (ubuntu-24.04)=absent'
gate GATE_JOBS="$linux_jobs"
[ "$status" -ne 0 ] || fail 'i2: expected a failure for a missing Linux job'
[ "$listings" -eq 4 ] || fail "i2: expected 4 listings, got $listings"
want i2 '^MISSING unit (ubuntu-24.04): no gate job$'

# (j) With the macOS jobs named too, as for a run started with the macos input,
# a missing macOS job fails.
newcase j
jobs "$FAKE_DIR/jobs.1" 'corpus (macos-15)=absent'
gate
[ "$status" -ne 0 ] || fail 'j: expected a failure for a missing macOS job'
[ "$listings" -eq 4 ] || fail "j: expected 4 listings, got $listings"
want j '^MISSING corpus (macos-15): no gate job$'

# (k) A group name may hold spaces, as a shard's does (`unit 1 of 3`): each
# name is one job, never split on white space. All named jobs green pass; one
# failed, or one without an entry, fails with its whole name.
spaced='["static (ubuntu-24.04)","unit 1 of 3 (ubuntu-24.04)","unit 2 of 3 (ubuntu-24.04)","corpus proof receipts (ubuntu-24.04)"]'
spaced_jobs() { # FILE [NAME=CONCLUSION ...] -- Linux alone, every job green but the named
    file=$1
    shift
    : > "$file"
    for g in 'static' 'unit 1 of 3' 'unit 2 of 3' 'corpus proof receipts'; do
        name="$g (ubuntu-24.04)"
        conclusion=success
        for override in "$@"; do
            [ "${override%%=*}" != "$name" ] || conclusion=${override#*=}
        done
        [ "$conclusion" = absent ] || printf '2026-10-13T10:00:00Z\t%s\t%s\n' "$name" "$conclusion" >> "$file"
    done
}
newcase k1
spaced_jobs "$FAKE_DIR/jobs.1"
gate GATE_JOBS="$spaced"
[ "$status" -eq 0 ] || fail 'k1: expected a pass for names with spaces'
[ "$listings" -eq 1 ] || fail "k1: expected 1 listing, got $listings"
want k1 '^ok      unit 1 of 3 (ubuntu-24.04)$'
want k1 '^ok      corpus proof receipts (ubuntu-24.04)$'
newcase k2
spaced_jobs "$FAKE_DIR/jobs.1" 'unit 2 of 3 (ubuntu-24.04)=failure'
gate GATE_JOBS="$spaced"
[ "$status" -ne 0 ] || fail 'k2: expected a failure for a failed job with spaces in its name'
[ "$listings" -eq 1 ] || fail "k2: expected 1 listing, got $listings"
want k2 '^MISSING unit 2 of 3 (ubuntu-24.04): failure$'
newcase k3
spaced_jobs "$FAKE_DIR/jobs.1" 'corpus proof receipts (ubuntu-24.04)=absent'
gate GATE_JOBS="$spaced"
[ "$status" -ne 0 ] || fail 'k3: expected a failure for a missing job with spaces in its name'
[ "$listings" -eq 4 ] || fail "k3: expected 4 listings, got $listings"
want k3 '^MISSING corpus proof receipts (ubuntu-24.04): no gate job$'

# GATE_RUN_RESULT is the result of this run's own group jobs (gate.yml gives
# it `needs.gate.result`). Only `success` is taken for the verdict without a
# listing: GitHub may show a finished job complete minutes late, and a group
# listed too late must not read as absent in a run whose groups all passed.

# (l1) A run whose groups did not succeed still reads the listing: a group
# absent from every listing fails after 4 listings.
newcase l1
jobs "$FAKE_DIR/jobs.1" 'corpus (ubuntu-24.04)=absent'
gate GATE_RUN_RESULT=failure
[ "$status" -ne 0 ] || fail 'l1: expected a failure for a missing group in a failed run'
[ "$listings" -eq 4 ] || fail "l1: expected 4 listings, got $listings"
want l1 '^MISSING corpus (ubuntu-24.04): no gate job$'

# (l3) A cancelled run is not a success: the listing is read, once when it is
# complete and green.
newcase l3
jobs "$FAKE_DIR/jobs.1"
gate GATE_RUN_RESULT=cancelled
[ "$status" -eq 0 ] || fail 'l3: expected the green listing to pass'
[ "$listings" -eq 1 ] || fail "l3: expected 1 listing, got $listings"
want l3 '^ok      corpus (macos-15)$'

# (m2) The verdict of a run whose groups all succeeded needs no GitHub call:
# with every call failing, it still passes.
newcase m2
jobs "$FAKE_DIR/jobs.1"
gate GATE_RUN_RESULT=success FAKE_FAIL_ALWAYS=1
[ "$status" -eq 0 ] || fail 'm2: expected a pass on the success of the run'
[ ! -s "$FAKE_DIR/calls" ] || fail 'm2: expected no gh call'

# (m1) A run whose groups all succeeded passes on its own result: the listing
# never shows the finished group `corpus (ubuntu-24.04)` complete, and no
# listing is made.
newcase m1
jobs "$FAKE_DIR/jobs.1" 'corpus (ubuntu-24.04)=absent'
gate GATE_RUN_RESULT=success
[ "$status" -eq 0 ] || fail 'm1: expected a pass on the success of the run'
[ "$listings" -eq 0 ] || fail "m1: expected no listing, got $listings"
want m1 '^ok      corpus (ubuntu-24.04)$'
want m1 '^ok      corpus (macos-15)$'
want m1 '^ok      static (ubuntu-24.04)$'

# (m3) The names a successful run prints are the whole job names, spaces and
# all, as for a run that has parts: one line a job, no listing.
newcase m3
jobs "$FAKE_DIR/jobs.1"
gate GATE_RUN_RESULT=success GATE_JOBS="$spaced" FAKE_FAIL_ALWAYS=1
[ "$status" -eq 0 ] || fail 'm3: expected a pass on the success of the run'
[ ! -s "$FAKE_DIR/calls" ] || fail 'm3: expected no gh call'
want m3 '^ok      unit 1 of 3 (ubuntu-24.04)$'
want m3 '^ok      corpus proof receipts (ubuntu-24.04)$'
[ "$(grep -c '^ok  ' "$work/out")" -eq 4 ] || fail 'm3: expected one ok line for each of the four jobs'

newcase review-base
static_only='["static (ubuntu-24.04)"]'
printf '2026-10-13T10:00:00Z\tstatic (ubuntu-24.04)\tsuccess\tReview abc123 against old\n' > "$FAKE_DIR/jobs.1"
printf '2026-10-13T10:00:01Z\tstatic (ubuntu-24.04)\tsuccess\tReview def456 against new\n' >> "$FAKE_DIR/jobs.1"
printf '2026-10-13T10:00:02Z\tstatic (ubuntu-24.04)\tsuccess\t\n' >> "$FAKE_DIR/jobs.1"
gate GATE_JOBS="$static_only" GATE_REVIEW_BASE=new
[ "$status" -ne 0 ] || fail 'a static job without a matching review decided the current gate'
want review-base '^MISSING static (ubuntu-24.04): no gate job$'
printf '2026-10-13T10:01:00Z\tstatic (ubuntu-24.04)\tsuccess\tReview abc123 against new\n' >> "$FAKE_DIR/jobs.1"
gate GATE_JOBS="$static_only" GATE_REVIEW_BASE=new
[ "$status" -eq 0 ] || fail 'static passed at the right base but the scoped gate failed'
want review-base '^ok      static (ubuntu-24.04)$'
[ "$(grep -c '^ok  ' "$work/out")" -eq 1 ] || fail 'an unselected job took part in the verdict'

# The stand-in above prints rows as gh's --jq would, so the filter the script
# hands gh, which picks each job's review step, never ran. This stand-in holds
# the API's own JSON (FAKE_RAW_JOBS, one object a page) and applies the filter
# the script passes with real jq, as gh does.
mkdir "$work/bin-raw"
cat > "$work/bin-raw/gh" <<'STANDIN'
#!/bin/sh
filter=.
path=
previous=
for arg in "$@"; do
    [ "$previous" != --jq ] || filter=$arg
    case "$arg" in repos/*) path=$arg ;; esac
    previous=$arg
done
case "$path" in
    *actions/workflows/gate.yml/runs\?head_sha=abc123\&*) echo '{"workflow_runs":[{"id":101}]}' | jq -r "$filter" ;;
    *actions/runs/101/jobs\?filter=latest\&*) printf '%s\n' "$FAKE_RAW_JOBS" | jq -r "$filter" ;;
    *) echo "gh: unexpected query: $*" >&2; exit 2 ;;
esac
STANDIN
chmod +x "$work/bin-raw/gh"
newcase raw
static_and_unit='["static (ubuntu-24.04)","unit (ubuntu-24.04)"]'
raw_gate() { # raw_gate JOBS-JSON [ENV=VALUE ...] -- the script over the API's JSON
    raw_jobs=$1
    shift
    status=0
    env FAKE_DIR="$FAKE_DIR" FAKE_RAW_JOBS="$raw_jobs" PATH="$work/bin-raw:$PATH" GH_TOKEN=x HEAD_SHA=abc123 \
        GATE_JOBS="$static_and_unit" GITHUB_REPOSITORY=org/repo RUNNER_TEMP="$work" \
        GATE_RETRY_WAIT=0 GATE_RELIST_WAIT=0 GATE_REVIEW_BASE=new "$@" \
        sh "$script" > "$work/out" 2> "$work/err" || status=$?
}
# raw_job NAME CONCLUSION COMPLETED STEP-NAME STEP-CONCLUSION: a job as the API
# lists it; an empty COMPLETED is a job still running.
raw_job() {
    jq -cn --arg name "$1" --arg conclusion "$2" --arg completed "$3" --arg step "$4" --arg sc "$5" '
        {name: $name, conclusion: $conclusion, completed_at: (if $completed == "" then null else $completed end),
         steps: [{name: "Set up job", conclusion: "success"}, {name: $step, conclusion: $sc}]}'
}
raw_page() { printf '{"jobs":[%s,%s]}' "$1" "$2"; }
good_review='Review abc123 against new'
done_at=2026-10-13T10:00:00Z
unit_job=$(raw_job 'unit (ubuntu-24.04)' success "$done_at" 'Run tests' success)

raw_gate "$(raw_page "$(raw_job 'static (ubuntu-24.04)' success "$done_at" "$good_review" success)" "$unit_job")"
[ "$status" -eq 0 ] || fail 'raw: a static job whose review step names this head and base was refused'
want raw '^ok      static (ubuntu-24.04)$'
# Each near miss leaves the static job out of the verdict, as a job with no entry.
raw_near_miss() { # raw_near_miss LABEL JOB-CONCLUSION COMPLETED STEP-NAME STEP-CONCLUSION
    raw_gate "$(raw_page "$(raw_job 'static (ubuntu-24.04)' "$2" "$3" "$4" "$5")" "$unit_job")"
    [ "$status" -ne 0 ] || fail "raw: a static job whose review step is '$1' decided the current gate"
    want raw '^MISSING static (ubuntu-24.04): no gate job$'
}
raw_near_miss 'failed' success "$done_at" "$good_review" failure
raw_near_miss 'skipped' success "$done_at" "$good_review" skipped
raw_near_miss 'for another head' success "$done_at" 'Review def456 against new' success
raw_near_miss 'for another base' success "$done_at" 'Review abc123 against old' success
raw_near_miss 'for a longer base' success "$done_at" 'Review abc123 against newer' success
raw_near_miss 'absent' success "$done_at" 'Run tests' success
raw_near_miss 'on a job still running' '' '' "$good_review" success
# A static job with no steps at all is no match, and does not break the filter.
raw_gate '{"jobs":[{"name":"static (ubuntu-24.04)","conclusion":"success","completed_at":"2026-10-13T10:00:00Z"}]}'
[ "$status" -ne 0 ] || fail 'raw: a static job with no steps decided the current gate'
want raw '^MISSING static (ubuntu-24.04): no gate job$'
# The base binds only static jobs: a unit job of any run counts, whatever steps it has.
raw_gate "$(raw_page "$(raw_job 'static (ubuntu-24.04)' success "$done_at" "$good_review" success)" "$(raw_job 'unit (ubuntu-24.04)' success "$done_at" 'Review abc123 against old' success)")"
[ "$status" -eq 0 ] || fail 'raw: a unit job was held to the review base'
# A static job of an engine run, named for its commit, is held to the base too.
raw_gate "$(raw_page "$(raw_job 'static (ubuntu-24.04) of abc123' success "$done_at" 'Review abc123 against old' success)" "$unit_job")" \
    GATE_JOBS='["static (ubuntu-24.04) of abc123","unit (ubuntu-24.04)"]'
[ "$status" -ne 0 ] || fail 'raw: an engine static job at another base decided the current gate'
# Without a review base every static job counts, as before the pair was recorded.
raw_gate "$(raw_page "$(raw_job 'static (ubuntu-24.04)' success "$done_at" 'Run tests' success)" "$unit_job")" GATE_REVIEW_BASE=
[ "$status" -eq 0 ] || fail 'raw: without a review base a static job was refused'

echo 'test-gate-both-platforms: ok'
