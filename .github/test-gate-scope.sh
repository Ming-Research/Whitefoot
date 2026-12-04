#!/bin/sh
# Feed .github/gate-scope.sh the events gate.yml, io-hosts.yml and
# sanitizers.yml receive, with a stand-in `gh` that answers from fixtures, and
# check each decision.
# A stand-in that fails marks the events that must decide without a query. The
# stand-in reads its arguments as gh does: only --paginate returns every page
# of a list, and fields given with -f reach a list only under --method GET, so
# a script that drops either gets the wrong answer. Every call's arguments are
# logged one per line, to check that a branch name travels as one field.
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
script=$here/gate-scope.sh
work=$(mktemp -d "${TMPDIR:-/tmp}/whitefoot-gate-scope.XXXXXX")
trap 'rm -rf "$work"' EXIT

mkdir "$work/bin"
cat > "$work/bin/gh" <<'EOF'
#!/bin/sh
echo "$*" >> "$FAKE_GH_LOG"
{ for arg in "$@"; do printf '%s\n' "$arg"; done; echo '--'; } >> "$FAKE_GH_ARGV"
if [ -n "$FAKE_GH_FAIL" ]; then
    echo "gh: stand-in refused: $*" >&2
    exit 1
fi
paginate=
method=
path=
previous=
for arg in "$@"; do
    [ "$previous" != --method ] || method=$arg
    case "$arg" in
        --paginate) paginate=1 ;;
        repos/*) path=$arg ;;
    esac
    previous=$arg
done
case "$path" in
    */actions/runs/*) printf '%s\n' "$FAKE_RUN_CREATED" ;;
    */actions/workflows/*/runs)
        if [ "$method" != GET ]; then
            echo "gh: fields without --method GET are sent as a body: $*" >&2
            exit 2
        fi
        printf '%s\n' "$FAKE_MANUAL_RUN"
        ;;
    */pulls/[0-9]*) printf '%s\n' "$FAKE_TIP" ;;
    */pulls)
        if [ "$method" != GET ]; then
            echo "gh: fields without --method GET are sent as a body: $*" >&2
            exit 2
        fi
        if [ -n "$paginate" ]; then
            printf '%s\n' "$FAKE_PULLS"
        else
            printf '%s' "$FAKE_PULLS" | jq -c -s '.[0]'
        fi
        ;;
    *) echo "gh: unexpected query: $*" >&2; exit 2 ;;
esac
EOF
chmod +x "$work/bin/gh"
FAKE_GH_LOG=$work/gh.log
FAKE_GH_ARGV=$work/gh.argv
export FAKE_GH_LOG FAKE_GH_ARGV

# The run under test was created at 10:00:05; pull requests are made around it.
run_created=2026-10-12T10:00:05Z
early_draft='{"number":11,"draft":true,"created_at":"2026-10-12T09:00:00Z"}'
early_ready='{"number":12,"draft":false,"created_at":"2026-10-12T09:00:00Z"}'
same_draft='{"number":13,"draft":true,"created_at":"2026-10-12T10:00:05Z"}'
late_draft='{"number":14,"draft":true,"created_at":"2026-10-12T10:00:06Z"}'
late_ready='{"number":15,"draft":false,"created_at":"2026-10-12T10:00:06Z"}'
run_time=$run_created

# A pull request's head, the tip the stand-in reports for its branch, and the
# successful manual run it reports for the head (none by default).
head_a=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
head_b=bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb
tip=$head_a
manual_run=
workflow=gate.yml

# scope EVENT REF EVENT-JSON PULLS [refuse-queries]
scope() {
    printf '%s\n' "$3" > "$work/event.json"
    : > "$FAKE_GH_LOG"
    : > "$FAKE_GH_ARGV"
    FAKE_PULLS=$4 FAKE_RUN_CREATED=$run_time FAKE_TIP=$tip FAKE_MANUAL_RUN=$manual_run \
        FAKE_GH_FAIL=${5:-} GITHUB_WORKFLOW_REF=org/repo/.github/workflows/$workflow@$2 \
        GITHUB_EVENT_NAME=$1 GITHUB_REF=$2 GITHUB_REF_NAME=${2#refs/*/} \
        GITHUB_EVENT_PATH=$work/event.json GITHUB_REPOSITORY=org/repo \
        GITHUB_REPOSITORY_OWNER=org GITHUB_RUN_ID=7 PATH="$work/bin:$PATH" \
        sh "$script" > "$work/out" 2> "$work/err"
}

fail() {
    {
        echo "gate-scope: $1"
        echo '--- decision:'; cat "$work/out"
        echo '--- stderr:'; cat "$work/err"
        echo '--- gh queries:'; cat "$FAKE_GH_LOG"
    } >&2
    exit 1
}

# expect NAME RUN [REASON-FRAGMENT] -- after a scope call that succeeded
expect() {
    grep -qx "run=$2" "$work/out" || fail "$1: expected run=$2"
    [ "$(grep -c '' "$work/out")" = 2 ] || fail "$1: expected only run= and reason= lines"
    [ -z "${3:-}" ] || grep -q "^reason=.*$3" "$work/out" || fail "$1: expected a reason naming '$3'"
}

decides() {
    name=$1
    shift
    scope "$@" || fail "$name: the decision failed"
}

refuses() {
    name=$1
    shift
    if scope "$@"; then
        fail "$name: expected the decision to fail"
    fi
}

dispatch='{}'
# pr_event ACTION DRAFT [HEAD-REPOSITORY] [HEAD-BRANCH]: a pull request whose
# head is head_a.
pr_event() {
    printf '{"action":"%s","pull_request":{"number":5,"draft":%s,"head":{"sha":"%s","ref":"%s","repo":{"full_name":"%s"}}}}' \
        "$1" "$2" "$head_a" "${4:-claude/topic}" "${3:-org/repo}"
}
opened_draft=$(pr_event opened true)
opened_ready=$(pr_event opened false)
reopened_draft=$(pr_event reopened true)
reopened_ready=$(pr_event reopened false)
opened_from_fork=$(pr_event opened false fork/repo)
ready=$(pr_event ready_for_review false)
synchronize='{"action":"synchronize","pull_request":{"number":5,"draft":true}}'

# Main, tags, manual runs, a draft's opening or reopening and a fork's
# opening decide without a query. No workflow that calls the script runs on a
# schedule, so a scheduled run is an event it does not handle.
decides 'push to main' push refs/heads/main '{}' '[]' refuse
expect 'push to main' true 'push to main'
refuses 'scheduled run' schedule refs/heads/main '{}' '[]' refuse
decides 'push of a tag' push refs/tags/v1 '{}' '[]' refuse
expect 'push of a tag' false 'not a branch'
decides 'manual run' workflow_dispatch refs/heads/feature/x "$dispatch" '[]' refuse
expect 'manual run' true 'manual run'
tip=$head_b
decides 'ready opened from a fork' pull_request refs/pull/5/merge "$opened_from_fork" '[]' refuse
expect 'ready opened from a fork' true 'opened, ready'
decides 'draft opened' pull_request refs/pull/5/merge "$opened_draft" '[]' refuse
expect 'draft opened' false 'opened as a draft'
decides 'draft reopened' pull_request refs/pull/5/merge "$reopened_draft" '[]' refuse
expect 'draft reopened' false 'reopened as a draft'
tip=$head_a

# Marking a pull request ready asks for a successful manual run of the same
# workflow at the head, and skips only when there is one. The question names
# the workflow the run belongs to, the head, and the manual event.
decides 'marked ready, nothing run by hand' pull_request refs/pull/5/merge "$ready" '[]'
expect 'marked ready, nothing run by hand' true 'pull request 5 marked ready'
grep -q 'repos/org/repo/actions/workflows/gate.yml/runs' "$FAKE_GH_LOG" || fail 'marked ready: the gate workflow was not queried'
for line in GET head_sha=$head_a event=workflow_dispatch status=success; do
    grep -qxF -- "$line" "$FAKE_GH_ARGV" || fail "marked ready: the query lacks '$line'"
done
manual_run=4242
decides 'marked ready, run by hand' pull_request refs/pull/5/merge "$ready" '[]'
expect 'marked ready, run by hand' false "head aaaaaaaaaaaa has the successful manual run 4242"
workflow=io-hosts.yml
decides 'io-hosts marked ready, run by hand' pull_request refs/pull/5/merge "$ready" '[]'
expect 'io-hosts marked ready, run by hand' false 'successful manual run 4242'
grep -q 'repos/org/repo/actions/workflows/io-hosts.yml/runs' "$FAKE_GH_LOG" || fail 'io-hosts marked ready: the io-hosts workflow was not queried'
workflow=gate.yml
manual_run='not a run'
refuses 'unreadable manual run' pull_request refs/pull/5/merge "$ready" '[]'
grep -q 'unexpected manual run of gate.yml' "$work/err" || fail 'unreadable manual run: wrong refusal'
manual_run=4242
refuses 'failed manual run query' pull_request refs/pull/5/merge "$ready" '[]' refuse
manual_run=

# The opening of a ready pull request of this repository asks for the pull
# request's current head and runs while it is the head the run was for; a
# reopening runs without asking, as a push while it was closed was skipped.
decides 'ready opened' pull_request refs/pull/5/merge "$opened_ready" '[]'
expect 'ready opened' true 'opened, ready'
grep -q 'repos/org/repo/pulls/5' "$FAKE_GH_LOG" || fail 'ready opened: the pull request was not queried'
decides 'ready reopened' pull_request refs/pull/5/merge "$reopened_ready" '[]' refuse
expect 'ready reopened' true 'reopened, ready'
tip=$head_b
decides 'ready opened, branch moved' pull_request refs/pull/5/merge "$opened_ready" '[]'
expect 'ready opened, branch moved' false 'opened at aaaaaaaaaaaa, its branch has moved to bbbbbbbbbbbb, whose push run checks it'
decides 'draft opened, branch moved' pull_request refs/pull/5/merge "$opened_draft" '[]' refuse
expect 'draft opened, branch moved' false 'opened as a draft'
tip=null
refuses 'unreadable head' pull_request refs/pull/5/merge "$opened_ready" '[]'
grep -q 'unexpected head of pull request 5' "$work/err" || fail 'unreadable head: wrong refusal'
tip=$head_a
refuses 'failed head query' pull_request refs/pull/5/merge "$opened_ready" '[]' refuse
refuses 'unhandled pull request action' pull_request refs/pull/5/merge "$synchronize" '[]' refuse
grep -q 'unsupported pull request action: synchronize' "$work/err" || fail 'unhandled pull request action: wrong refusal'
refuses 'unhandled event' release refs/tags/v1 '{}' '[]' refuse
grep -q 'unsupported event: release' "$work/err" || fail 'unhandled event: wrong refusal'

# A push to any other branch asks GitHub for the branch's open pull requests.
decides 'no pull request' push refs/heads/feature/topic '{}' '[]'
expect 'no pull request' false 'has no open pull request'
grep -q 'repos/org/repo/actions/runs/7' "$FAKE_GH_LOG" || fail 'no pull request: the run was not queried'
for line in GET --paginate repos/org/repo/pulls state=open per_page=100 head=org:feature/topic; do
    grep -qxF -- "$line" "$FAKE_GH_ARGV" || fail "no pull request: the branch query lacks '$line'"
done
decides 'earlier draft' push refs/heads/claude/topic '{}' "[$early_draft]"
expect 'earlier draft' false 'draft pull request 11'
decides 'earlier ready' push refs/heads/claude/topic '{}' "[$early_ready]"
expect 'earlier ready' true 'ready pull request 12'
decides 'draft and ready' push refs/heads/claude/topic '{}' "[$early_draft,$early_ready]"
expect 'draft and ready' true 'ready pull request 12'
decides 'same second' push refs/heads/claude/topic '{}' "[$same_draft]"
expect 'same second' false 'draft pull request 13'
decides 'opened after the push' push refs/heads/claude/topic '{}' "[$late_ready]"
expect 'opened after the push' false 'pull request 15 was opened'
decides 'earlier draft, later ready' push refs/heads/claude/topic '{}' "[$early_draft,$late_ready]"
expect 'earlier draft, later ready' false 'draft pull request 11'
decides 'second page' push refs/heads/claude/topic '{}' "[$late_draft][$early_ready]"
expect 'second page' true 'ready pull request 12'

# A branch name made of query separators still travels as the one field.
odd='claude/a&b#c+d%e'
decides 'branch name with separators' push "refs/heads/$odd" '{}' "[$early_ready]"
expect 'branch name with separators' true 'ready pull request 12'
grep -qxF -- "head=org:$odd" "$FAKE_GH_ARGV" || fail 'branch name with separators: not sent as one field'
if grep -q 'pulls?' "$FAKE_GH_ARGV"; then
    fail 'branch name with separators: the query was written into the URL'
fi

# A branch of a work of the wf-agents engine skips without a query, pushed to
# or with its pull request opened, reopened or marked ready, whatever its pull
# requests are; a fork's branch of that name is decided as any other.
engine=work-12-0a1b2c3d
decides 'push to an engine work' push "refs/heads/$engine" '{}' "[$early_ready]" refuse
expect 'push to an engine work' false "push to $engine, a work of the wf-agents engine"
for action in opened reopened ready_for_review; do
    decides "engine work $action" pull_request refs/pull/5/merge "$(pr_event "$action" false org/repo "$engine")" '[]' refuse
    expect "engine work $action" false "pull request 5 from $engine, a work of the wf-agents engine"
done
decides 'engine-named branch of a fork' pull_request refs/pull/5/merge "$(pr_event opened false fork/repo "$engine")" '[]' refuse
expect 'engine-named branch of a fork' true 'opened, ready'
decides 'branch named work/ is no engine work' push refs/heads/work/topic '{}' "[$early_ready]"
expect 'branch named work/ is no engine work' true 'ready pull request 12'

refuses 'failed query' push refs/heads/claude/topic '{}' "[$early_ready]" refuse
run_time=null
refuses 'missing creation time' push refs/heads/claude/topic '{}' "[$early_ready]"
grep -q 'unexpected creation time' "$work/err" || fail 'missing creation time: wrong refusal'
run_time=$run_created

echo "gate-scope: every event decided as expected"
