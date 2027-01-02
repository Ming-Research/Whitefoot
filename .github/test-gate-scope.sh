#!/bin/sh
# Feed .github/gate-scope.sh the events gate.yml, io-hosts.yml and
# sanitizers.yml receive, with a stand-in `gh` that answers from fixtures, and
# check each decision.
# A stand-in that fails marks the events that must decide without a query
# (`refuse` fails every query; any other text fails the queries whose arguments
# contain it, so that each query of a push to main fails alone). The stand-in
# reads its arguments as gh does: only --paginate returns every page
# of a list, and fields given with -f reach a list only under --method GET, so
# a script that drops either gets the wrong answer. Every call's arguments are
# logged one per line, to check that a branch name travels as one field. A push
# to main is answered from the fixtures of its head commit (its tree and its
# parents as the commit's JSON, which the stand-in filters with the `--jq`
# expression it is given, as gh does, the second parent's tree and the pull
# requests recorded for it), so each condition of an engine merge is made to
# fail alone and a wrong expression changes an answer.
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/whitefoot-gate-scope.XXXXXX")
trap 'rm -rf "$work"' EXIT

mkdir "$work/bin"
cat > "$work/bin/gh" <<'EOF'
#!/bin/sh
echo "$*" >> "$FAKE_GH_LOG"
{ for arg in "$@"; do printf '%s\n' "$arg"; done; echo '--'; } >> "$FAKE_GH_ARGV"
fails=
[ "$FAKE_GH_FAIL" != refuse ] || fails=1
[ -z "$FAKE_GH_FAIL" ] || case "$*" in *"$FAKE_GH_FAIL"*) fails=1 ;; esac
if [ -n "$fails" ]; then
    echo "gh: stand-in refused: $*" >&2
    exit 1
fi
case "$FAKE_GH_FAIL:$*" in
    404:*check-runs* | 410:*check-runs*) echo "gh: unavailable (HTTP $FAKE_GH_FAIL)" >&2; exit 1 ;;
    missing-attempt:*/actions/runs/101/attempts/2*) echo 'gh: unavailable (HTTP 404)' >&2; exit 1 ;;
esac
paginate=
method=
path=
filter=.
previous=
for arg in "$@"; do
    [ "$previous" != --method ] || method=$arg
    [ "$previous" != --jq ] || filter=$arg
    case "$arg" in
        --paginate) paginate=1 ;;
        repos/*) path=$arg ;;
    esac
    previous=$arg
done
case "$path" in
    */actions/runs/*/jobs\?*)
        [ -n "$paginate" ] || exit 2
        printf '%s\n' "$FAKE_MANUAL_JOBS"
        ;;
    */commits/*/check-runs) cat "$FAKE_LOT/check-runs" ;;
    */actions/runs/*/attempts/* | */actions/runs/*/artifacts | */actions/artifacts/*/zip)
        cat "$FAKE_LOT/${path#*/actions/}" ;;
    */actions/runs/*) printf '%s\n' "$FAKE_RUN_CREATED" ;;
    */actions/workflows/*/runs)
        if [ "$method" != GET ]; then
            echo "gh: fields without --method GET are sent as a body: $*" >&2
            exit 2
        fi
        printf '%s\n' "$FAKE_MANUAL_RUN"
        ;;
    */commits/*/pulls) printf '%s\n' "$FAKE_COMMIT_PULLS" ;;
    */commits/"$FAKE_HEAD_COMMIT") printf '%s\n' "$FAKE_HEAD_JSON" | jq -r "$filter" ;;
    */commits/"$FAKE_SECOND_COMMIT") printf '%s\n' "$FAKE_SECOND_JSON" | jq -r "$filter" ;;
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
FAKE_LOT=$work/lot
export FAKE_GH_LOG FAKE_GH_ARGV FAKE_LOT

# gate-scope.sh reads the declaration that lies beside its .github directory.
# The cases run a copy of the scripts over a declaration of their own, which does
# not publish runs until the publication cases below say so, so that no case reads
# the project's own setting of `publish_runs`.
mkdir -p "$work/project/.github" "$FAKE_LOT"
cp "$here/gate-scope.sh" "$here/gate-matrix.sh" "$here/lot-check.py" "$here/lot_manifest.py" "$work/project/.github/"
script=$work/project/.github/gate-scope.sh
cat > "$work/project/wf-agents.toml" <<'EOF'
[ci.full]
workflows = ["gate.yml", "io-hosts.yml"]
EOF
# Reusing a manual gate run needs the jobs of a full gate, which gate-matrix.sh
# reads from the Makefile's `check-parts` as the checked-out project declares
# it. The project here declares four jobs, so that each case names them.
tab=$(printf '\t')
cat > "$work/project/Makefile" <<EOF
check-parts:
${tab}@printf '%s\n' '[{"group":"static","shard":"all","name":"static"},{"group":"unit","shard":"1/2","name":"unit 1 of 2"},{"group":"unit","shard":"2/2","name":"unit 2 of 2"},{"group":"runtime","shard":"all","name":"runtime"}]'
EOF
static_job='static (ubuntu-24.04)'
unit1_job='unit 1 of 2 (ubuntu-24.04)'
unit2_job='unit 2 of 2 (ubuntu-24.04)'
runtime_job='runtime (ubuntu-24.04)'
# listing STEP JOB...: one page of the jobs API for a run, each named job
# successful, and the static job holding a successful step named STEP.
listing() {
    step=$1
    shift
    jq -cn --arg step "$step" '
        {jobs: [$ARGS.positional[] | {name: ., conclusion: "success",
            steps: ([{name: "Set up job", conclusion: "success"}]
                + (if startswith("static ") then [{name: $step, conclusion: "success"}] else [] end))}]}' --args "$@"
}
# full_listing STEP: the run of a full gate.
full_listing() {
    listing "$1" "$static_job" "$unit1_job" "$unit2_job" "$runtime_job"
}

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
manual_jobs='{"jobs":[]}'
review_base=
workflow=gate.yml

# A push to main: its head commit, the commit's tree and parents, the tree of
# the second parent and the pull requests recorded for the commit. The
# defaults are the engine's merge: two parents, the second with the commit's
# own tree, and a merged pull request of this repository from a work's branch.
# commit_json TREE [PARENT...] is what GitHub answers for a commit.
commit_json() {
    tree=$1
    shift
    jq -n -c --arg tree "$tree" '{commit: {tree: {sha: $tree}}, parents: ($ARGS.positional | map({sha: .}))}' --args "$@"
}
main_head=cccccccccccccccccccccccccccccccccccccccc
head_tree=1111111111111111111111111111111111111111
first_parent=eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
second_parent=dddddddddddddddddddddddddddddddddddddddd
third_parent=ffffffffffffffffffffffffffffffffffffffff
head_parents="$first_parent $second_parent"
second_tree=$head_tree
work_pull='{"merged_at":"2026-10-12T10:00:00Z","base":{"ref":"main"},"head":{"ref":"work-12-0a1b2c3d","repo":{"full_name":"org/repo"}}}'
commit_pulls="[$work_pull]"

# scope EVENT REF EVENT-JSON PULLS [refuse | text of the queries to fail]
scope() {
    printf '%s\n' "$3" > "$work/event.json"
    : > "$FAKE_GH_LOG"
    : > "$FAKE_GH_ARGV"
    FAKE_COMMIT_PULLS=$commit_pulls FAKE_HEAD_COMMIT=$main_head GITHUB_SHA=$main_head \
        FAKE_HEAD_JSON=$(commit_json "$head_tree" $head_parents) \
        FAKE_SECOND_COMMIT=$second_parent FAKE_SECOND_JSON=$(commit_json "$second_tree") \
        FAKE_PULLS=$4 FAKE_RUN_CREATED=$run_time FAKE_TIP=$tip FAKE_MANUAL_RUN=$manual_run \
        FAKE_MANUAL_JOBS=$manual_jobs GATE_REVIEW_BASE=$review_base \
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

# Main, tags, manual runs, the weekly run, a draft's opening or reopening
# and a fork's opening decide without a query. The weekly run is the manual
# run of weekly.yml, which the engine starts, and which calls these workflows
# on main: to them it is a workflow_dispatch event on main. A scheduled run
# is no event they take.
decides 'weekly run' workflow_dispatch refs/heads/main "$dispatch" '[]' refuse
expect 'weekly run' true 'manual run'
refuses 'scheduled run' schedule refs/heads/main '{}' '[]' refuse
grep -q 'unsupported event: schedule' "$work/err" || fail 'scheduled run: wrong refusal'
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

# The same PR head passes at B and fails at I. The real README check reads the
# pinned base even after origin/main moves, and ready must require a new check.
repo=$work/review
git init -q -b main "$repo"
review_git() { git -C "$repo" -c user.name=test -c user.email=test@example.invalid -c commit.gpgsign=false "$@"; }
review_commit() {
    review_git add -A
    review_git commit -qm "$1"
}
printf 'english\n' > "$repo/README.md"
printf 'chinese\n' > "$repo/README.zh-CN.md"
review_commit base
review_base=$(review_git rev-parse HEAD)
original_base=$review_base
review_git update-ref refs/remotes/origin/main "$original_base"
printf 'first\n' >> "$repo/README.md"
printf 'first\n' >> "$repo/README.zh-CN.md"
review_commit paired
intermediate=$(review_git rev-parse HEAD)
printf 'second\n' >> "$repo/README.md"
review_commit unpaired
fixture_head=$head_a
head_a=$(review_git rev-parse HEAD)
ready=$(pr_event ready_for_review false)
manual_jobs=$(full_listing "Review $head_a against $original_base")
decides 'marked ready, manually checked at this base' pull_request refs/pull/5/merge "$ready" '[]'
expect 'marked ready, manually checked at this base' false 'successful manual run 4242'
review_git update-ref refs/remotes/origin/main "$intermediate"
(cd "$repo" && sh "$here/check-readme-translation.sh" "$original_base") > "$work/translation" ||
    fail 'static lost its pinned base after main advanced'
review_base=$(cd "$repo" && GITHUB_ACTIONS=true sh "$here/merge-base.sh")
[ "$review_base" = "$intermediate" ] || fail 'new review base is not the intermediate commit'
decides 'marked ready, manually checked at an older base' pull_request refs/pull/5/merge "$ready" '[]'
expect 'marked ready, manually checked at an older base' true 'no successful static job for review base'
if (cd "$repo" && sh "$here/check-readme-translation.sh" "$review_base") > "$work/translation" 2>&1; then
    fail 'fresh static accepted a README change without its translation'
fi
grep -qF 'update the translation in the same change' "$work/translation" ||
    fail 'fresh static rejected the README for another reason'
head_a=$fixture_head
ready=$(pr_event ready_for_review false)
manual_jobs='{"jobs":[]}'
decides 'marked ready, unstamped manual run' pull_request refs/pull/5/merge "$ready" '[]'
expect 'marked ready, unstamped manual run' true 'no successful static job for review base'
refuses 'failed review base query' pull_request refs/pull/5/merge "$ready" '[]' '/jobs?'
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

# Reusing a manual gate run at the ready event needs two things: a successful
# static job of that run whose successful review step names this head and this
# base exactly, and a successful job for every job of a full gate. Every near
# miss must run the gate again, and a listing of several pages is read whole.
# The jobs below are what the jobs API lists for a run; only the cases that
# say so may skip.
reuse_head=$head_a
reuse_base=0123456789abcdef0123456789abcdef01234567
reuse_job() { # reuse_job JOB JOB-CONCLUSION STEP STEP-CONCLUSION
    jq -cn --arg job "$1" --arg jc "$2" --arg step "$3" --arg sc "$4" \
        '{jobs:[{name:$job,conclusion:$jc,steps:[{name:"Set up job",conclusion:"success"},{name:$step,conclusion:$sc}]}]}'
}
ready=$(pr_event ready_for_review false)
review_base=$reuse_base
manual_run=4242
reuse_runs() { # reuse_runs NAME JOBS-JSON
    manual_jobs=$2
    decides "reuse: $1" pull_request refs/pull/5/merge "$ready" '[]'
    expect "reuse: $1" true 'no successful static job for review base'
}
manual_jobs=$(full_listing "Review $reuse_head against $reuse_base")
decides 'reuse: the run checked this head against this base' pull_request refs/pull/5/merge "$ready" '[]'
expect 'reuse: the run checked this head against this base' false 'successful manual run 4242'
reuse_runs 'the static job failed' "$(reuse_job 'static (ubuntu-24.04)' failure "Review $reuse_head against $reuse_base" success)"
reuse_runs 'the review step failed' "$(reuse_job 'static (ubuntu-24.04)' success "Review $reuse_head against $reuse_base" failure)"
reuse_runs 'the review step was skipped' "$(reuse_job 'static (ubuntu-24.04)' success "Review $reuse_head against $reuse_base" skipped)"
reuse_runs 'another job holds the step' "$(reuse_job 'unit 1 of 4 (ubuntu-24.04)' success "Review $reuse_head against $reuse_base" success)"
reuse_runs 'an engine job of another commit' "$(reuse_job "static (ubuntu-24.04) of $head_b" success "Review $reuse_head against $reuse_base" success)"
reuse_runs 'another head' "$(reuse_job 'static (ubuntu-24.04)' success "Review $head_b against $reuse_base" success)"
reuse_runs 'another base' "$(reuse_job 'static (ubuntu-24.04)' success "Review $reuse_head against 0123456789abcdef0123456789abcdef01234568" success)"
reuse_runs 'a base this one is a prefix of' "$(reuse_job 'static (ubuntu-24.04)' success "Review $reuse_head against ${reuse_base}0" success)"
reuse_runs 'a base that is a prefix of this one' "$(reuse_job 'static (ubuntu-24.04)' success "Review $reuse_head against ${reuse_base%?}" success)"
reuse_runs 'no base in the step' "$(reuse_job 'static (ubuntu-24.04)' success "Review $reuse_head against " success)"
reuse_runs 'a job with no steps' '{"jobs":[{"name":"static (ubuntu-24.04)","conclusion":"success"}]}'
reuse_runs 'no jobs at all' '{"jobs":[]}'
# The match may be on a later page; --paginate prints one object a page.
page_one=$(listing "Review $reuse_head against $reuse_base" "$unit1_job" "$unit2_job")
page_two=$(listing "Review $reuse_head against $reuse_base" "$static_job" "$runtime_job")
manual_jobs=$(printf '%s\n%s' "$page_one" "$page_two")
decides 'reuse: the matching job is on the second page' pull_request refs/pull/5/merge "$ready" '[]'
expect 'reuse: the matching job is on the second page' false 'successful manual run 4242'
# A run that selected only some groups, as a `call` or a batch input makes it
# when someone dispatches the gate on the branch by hand, has the matching
# static job too. It checked less than a full gate, so the gate runs again and
# names the jobs the run lacks.
step="Review $reuse_head against $reuse_base"
reuse_partial() { # reuse_partial NAME JOBS-JSON MISSING-FRAGMENT
    manual_jobs=$2
    decides "reuse: $1" pull_request refs/pull/5/merge "$ready" '[]'
    expect "reuse: $1" true "did not run every group: no successful job for .*$3"
}
reuse_partial 'static alone, as a proof-only change selects it' "$(listing "$step" "$static_job")" "$unit1_job, $unit2_job, $runtime_job"
reuse_partial 'one group of the inventory is missing' "$(listing "$step" "$static_job" "$unit1_job" "$unit2_job")" "$runtime_job"
reuse_partial 'a part of a group is missing' "$(listing "$step" "$static_job" "$unit1_job" "$runtime_job")" "$unit2_job"
reuse_partial 'a job failed' "$(full_listing "$step" | jq -c '(.jobs[] | select(.name == "unit 2 of 2 (ubuntu-24.04)") | .conclusion) = "failure"')" "$unit2_job"
reuse_partial 'a job was skipped' "$(full_listing "$step" | jq -c '(.jobs[] | select(.name == "runtime (ubuntu-24.04)") | .conclusion) = "skipped"')" "$runtime_job"
reuse_partial 'a job was cancelled' "$(full_listing "$step" | jq -c '(.jobs[] | select(.name == "unit 1 of 2 (ubuntu-24.04)") | .conclusion) = "cancelled"')" "$unit1_job"
reuse_partial 'the other jobs are macOS jobs' "$(listing "$step" "$static_job" 'unit 1 of 2 (macos-15)' 'unit 2 of 2 (macos-15)' 'runtime (macos-15)')" "$unit1_job, $unit2_job, $runtime_job"
reuse_partial 'the missing jobs are on the second page' "$(printf '%s\n%s' "$(listing "$step" "$static_job")" "$(listing "$step" "$runtime_job")")" "$unit1_job, $unit2_job"
# A run of more than the inventory counts: a macOS run has every group on
# macOS besides its Linux jobs.
manual_jobs=$(printf '%s\n%s' "$(full_listing "$step")" "$(listing "$step" 'static (macos-15)' 'unit (macos-15)')")
decides 'reuse: the run also holds macOS jobs' pull_request refs/pull/5/merge "$ready" '[]'
expect 'reuse: the run also holds macOS jobs' false 'successful manual run 4242'
# The jobs of a full gate come from the checked-out project; without them the
# decision fails, not reuses.
manual_jobs=$(full_listing "$step")
mv "$work/project/Makefile" "$work/project/Makefile.away"
refuses 'reuse: no inventory to compare' pull_request refs/pull/5/merge "$ready" '[]'
grep -q 'gate-matrix.sh gave no jobs for a full gate' "$work/err" || fail 'reuse: no inventory to compare: wrong refusal'
mv "$work/project/Makefile.away" "$work/project/Makefile"
# Without a review base nothing can match, so the gate runs and says why.
review_base=
manual_jobs=$(reuse_job 'static (ubuntu-24.04)' success "Review $reuse_head against " success)
decides 'reuse: no review base' pull_request refs/pull/5/merge "$ready" '[]'
expect 'reuse: no review base' true 'without a review base for reusing gate run 4242'
review_base=
manual_jobs='{"jobs":[]}'
manual_run=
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

# A push to main is checked unless it is the merge of a work of the engine:
# two parents, the second with the commit's tree, and a merged pull request
# onto main from a `work-*` branch of this repository. Each condition alone
# failing leaves the push checked, as every push to main was.
decides 'push to main of an engine merge' push refs/heads/main '{}' '[]'
expect 'push to main of an engine merge' false 'push to main, the merge of work-12-0a1b2c3d, a work of the wf-agents engine, which checked its commit dddddddddddd'
expect 'push to main of an engine merge' false 'the weekly run checks the gate, I/O hosts and sanitizers on main'
for line in repos/org/repo/commits/$main_head repos/org/repo/commits/$second_parent repos/org/repo/commits/$main_head/pulls; do
    grep -qxF -- "$line" "$FAKE_GH_ARGV" || fail "push to main of an engine merge: the query lacks '$line'"
done
decides 'weekly run of an engine merge' workflow_dispatch refs/heads/main "$dispatch" '[]' refuse
expect 'weekly run of an engine merge' true 'manual run'
other_tree=2222222222222222222222222222222222222222
second_tree=$other_tree
decides 'push to main, merge with another tree than its second parent' push refs/heads/main '{}' '[]'
expect 'push to main, merge with another tree than its second parent' true 'push to main'
second_tree=$head_tree
head_parents=$first_parent
decides 'push to main, one parent' push refs/heads/main '{}' '[]'
expect 'push to main, one parent' true 'push to main'
head_parents="$first_parent $second_parent $third_parent"
decides 'push to main, three parents' push refs/heads/main '{}' '[]'
expect 'push to main, three parents' true 'push to main'
head_parents="$first_parent $second_parent"
commit_pulls='[]'
decides 'push to main, no pull request recorded' push refs/heads/main '{}' '[]'
expect 'push to main, no pull request recorded' true 'push to main'
commit_pulls="[$(printf '%s' "$work_pull" | sed 's/work-12-0a1b2c3d/claude\/topic/')]"
decides 'push to main, pull request from another branch' push refs/heads/main '{}' '[]'
expect 'push to main, pull request from another branch' true 'push to main'
commit_pulls="[$(printf '%s' "$work_pull" | sed 's/"org\/repo"/"fork\/repo"/')]"
decides 'push to main, pull request from a fork' push refs/heads/main '{}' '[]'
expect 'push to main, pull request from a fork' true 'push to main'
commit_pulls="[$(printf '%s' "$work_pull" | sed 's/"merged_at":"[^"]*"/"merged_at":null/')]"
decides 'push to main, pull request not merged' push refs/heads/main '{}' '[]'
expect 'push to main, pull request not merged' true 'push to main'
commit_pulls="[$(printf '%s' "$work_pull" | sed 's/"base":{"ref":"main"}/"base":{"ref":"release"}/')]"
decides 'push to main, pull request onto another branch' push refs/heads/main '{}' '[]'
expect 'push to main, pull request onto another branch' true 'push to main'
commit_pulls="[$(printf '%s' "$work_pull" | sed 's/work-12-0a1b2c3d/claude\/topic/'),$work_pull]"
decides 'push to main, one of two pull requests is the engine'"'"'s' push refs/heads/main '{}' '[]'
expect 'push to main, one of two pull requests is the engine'"'"'s' false 'the merge of work-12-0a1b2c3d'
commit_pulls="[$work_pull]"
refuses 'push to main, failed query' push refs/heads/main '{}' '[]' refuse
refuses 'push to main, failed query of the commit' push refs/heads/main '{}' '[]' "commits/$main_head --jq"
refuses 'push to main, failed query of the second parent' push refs/heads/main '{}' '[]' "commits/$second_parent"
refuses 'push to main, failed query of the pull requests' push refs/heads/main '{}' '[]' "/pulls"
head_tree=zz
refuses 'push to main, unreadable commit' push refs/heads/main '{}' '[]'
grep -q 'unexpected commit' "$work/err" || fail 'push to main, unreadable commit: wrong refusal'
head_tree=
refuses 'push to main, commit without a tree' push refs/heads/main '{}' '[]'
grep -q 'unexpected commit' "$work/err" || fail 'push to main, commit without a tree: wrong refusal'
head_tree=1111111111111111111111111111111111111111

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

# Publication replaces recognition from the shape of the merge. Use the same
# checked head and parents for the positive and the missing-record cases.
cat > "$work/project/wf-agents.toml" <<'EOF'
[ci.full]
publish_runs = true
workflows = ["gate.yml", "io-hosts.yml"]
EOF
export WHITEFOOT_AGENTS_APP_ID=14
main_push=$(jq -cn --arg before "$first_parent" '{before:$before, repository:{pushed_at: "2026-10-12T10:00:05Z"}}')
printf '[{"check_runs":[]}]\n' > "$FAKE_LOT/check-runs"
decides 'a work-shaped merge without a published record' push refs/heads/main "$main_push" '[]'
expect 'a work-shaped merge without a published record' true 'without a verified batch check record'
refuses 'failed batch record query' push refs/heads/main "$main_push" '[]' 'check-runs'
grep -q 'batch check record query failed' "$work/err" || fail 'failed batch record query: wrong refusal'

python3 -B - "$main_head" "$first_parent" "$second_parent" <<'PY'
import hashlib
import json
import os
from pathlib import Path
import sys
import zipfile

tail, base, branch = sys.argv[1:]
fixtures = Path(os.environ["FAKE_LOT"])
manifest = {"version": 1, "base": base, "works": [
    {"work": 12, "item": 42, "head": branch, "commit": tail},
], "tail": tail}
digest = hashlib.sha256(json.dumps(manifest, separators=(",", ":")).encode()).hexdigest()
adopted = [
    {"workflow": "gate.yml", "run": 101, "attempt": 2},
    {"workflow": "io-hosts.yml", "run": 102, "attempt": 1},
]
record = {"name": "wf-agents check", "head_sha": tail, "id": 17, "status": "completed", "conclusion": "success",
          "completed_at": "2026-10-12T10:00:04Z",
          "app": {"id": 14, "slug": "engine"}, "output": {"text": json.dumps({
              "version": 1, "manifest": manifest, "sha256": digest, "runs": adopted,
          })}}

def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value))

def write_receipt(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(path, "w") as opened:
        opened.writestr("lot-check.json", json.dumps(value))

write(fixtures / "check-runs", [{"check_runs": [record]}])
write(fixtures / "conflict", [{"check_runs": [record]}, {"check_runs": [record]}])
for entry in [*adopted, {"workflow": "proof.yml", "run": 104, "attempt": 1},
              {"workflow": "design-readiness.yml", "run": 105, "attempt": 1},
              {"workflow": "gate.yml", "run": 101, "attempt": 1},
              {"workflow": "gate.yml", "run": 103, "attempt": 1}]:
    workflow, run, attempt = entry.values()
    run_path = fixtures / "runs" / str(run)
    write(run_path / "attempts" / str(attempt), {
        "id": run, "run_attempt": attempt, "head_sha": base, "path": f".github/workflows/{workflow}",
        "event": "workflow_dispatch", "actor": {"login": "engine[bot]"}, "conclusion": "success",
    })
    artifact = run * 10 + attempt
    archive = fixtures / "artifacts" / str(artifact) / "zip"
    write_receipt(archive, {"commit": tail, "sha256": digest, **entry})
    listing = run_path / "artifacts"
    items = json.loads(listing.read_text())[0]["artifacts"] if listing.exists() else []
    write(listing, [{"artifacts": [*items, {"name": f"lot-check-{attempt}", "id": artifact, "expired": False}]}])

receipt = {"commit": tail, "sha256": digest, **adopted[0]}
write_receipt(fixtures / "wrong-commit.zip", {**receipt, "commit": base})
write_receipt(fixtures / "wrong-sha256.zip", {**receipt, "sha256": "0" * 64})
PY
second_tree=$other_tree
only_adopted_gate_run() {
    grep -qxF 'repos/org/repo/actions/runs/101/attempts/2' "$FAKE_GH_ARGV" ||
        fail 'the reader did not query the gate attempt named in the record'
    if grep -qE 'actions/(runs/103/|artifacts/1031/)' "$FAKE_GH_LOG"; then
        fail 'the reader queried another successful gate run'
    fi
}
decides 'two successful gate runs for one batch' push refs/heads/main "$main_push" '[]'
expect 'two successful gate runs for one batch' false 'verified batch check https://github.com/org/repo/runs/17'
only_adopted_gate_run
for line in 'check_name=wf-agents check' app_id=14 filter=all --paginate --slurp 'name=lot-check-2'; do
    grep -qxF -- "$line" "$FAKE_GH_ARGV" || fail "batch record: the query lacks '$line'"
done
if grep -q 'actions/artifacts/1011/zip' "$FAKE_GH_LOG"; then
    fail 'the reader downloaded the earlier successful attempt'
fi

cp "$FAKE_LOT/check-runs" "$work/unique-record"
decides 'adopted attempt lookup HTTP 404' push refs/heads/main "$main_push" '[]' missing-attempt
expect 'adopted attempt lookup HTTP 404' true 'without a verified batch check record'
review_failed=0
for status in 404 410; do
    (
        refuses "check-runs list HTTP $status" push refs/heads/main "$main_push" '[]' "$status"
        grep -q 'batch check record query failed' "$work/err" || fail 'wrong error for check-runs listing'
    ) || review_failed=1
done
jq '.[0].check_runs[0].completed_at = "2026-10-12T10:00:05Z"' "$work/unique-record" > "$FAKE_LOT/check-runs"
decides 'published in the push second' push refs/heads/main "$main_push" '[]'
expect 'published in the push second' false 'verified batch check'
for completed in null '"bad date"' '"2026-10-12T10:00:06Z"'; do
    jq --argjson completed "$completed" '.[0].check_runs[0].completed_at = $completed' \
        "$work/unique-record" > "$FAKE_LOT/check-runs"
    (
        decides "completion timestamp $completed" push refs/heads/main "$main_push" '[]'
        expect "completion timestamp $completed" true 'without a verified batch check record'
    ) || review_failed=1
done
for pushed in null 1791799205; do
    push=$(printf '%s' "$main_push" | jq --argjson pushed "$pushed" '.repository.pushed_at = $pushed')
    cp "$work/unique-record" "$FAKE_LOT/check-runs"
    (
        decides "push timestamp $pushed" push refs/heads/main "$push" '[]'
        if [ "$pushed" = null ]; then
            expect 'missing push timestamp' true 'without a verified batch check record'
        else
            expect 'Unix push timestamp' false 'verified batch check'
        fi
    ) || review_failed=1
done
[ "$review_failed" -eq 0 ] || fail 'batch record API and timing checks'
jq '.[0].check_runs[0].output.text |= (fromjson | .runs[0] |= (.run = 103 | .attempt = 1) | tojson)' \
    "$work/unique-record" > "$FAKE_LOT/check-runs"
decides 'the record chooses the other successful gate run' push refs/heads/main "$main_push" '[]'
expect 'the record chooses the other successful gate run' false 'verified batch check https://github.com/org/repo/runs/17'
grep -qxF 'repos/org/repo/actions/runs/103/attempts/1' "$FAKE_GH_ARGV" || fail 'the reader did not query the new selection'

cp "$FAKE_LOT/conflict" "$FAKE_LOT/check-runs"
decides 'conflicting records across pages' push refs/heads/main "$main_push" '[]'
expect 'conflicting records across pages' true 'without a verified batch check record'
cp "$work/unique-record" "$FAKE_LOT/check-runs"
attempt=$FAKE_LOT/runs/101/attempts/2
cp "$attempt" "$work/success"
jq '.conclusion = "cancelled"' "$work/success" > "$attempt"
decides 'the adopted gate run was cancelled and another succeeded' push refs/heads/main "$main_push" '[]'
expect 'the adopted gate run was cancelled and another succeeded' true 'without a verified batch check record'
only_adopted_gate_run
for mutation in '.actor.login = "wrong[bot]"' '.path = ".github/workflows/other.yml"'; do
    jq "$mutation" "$work/success" > "$attempt"
    decides "$mutation" push refs/heads/main "$main_push" '[]'
    expect "$mutation" true 'without a verified batch check record'
done
cp "$work/success" "$attempt"
receipt=$FAKE_LOT/artifacts/1012/zip
cp "$receipt" "$work/receipt.zip"
for field in commit sha256; do
    cp "$FAKE_LOT/wrong-$field.zip" "$receipt"
    decides "wrong receipt $field" push refs/heads/main "$main_push" '[]'
    expect "wrong receipt $field" true 'without a verified batch check record'
    only_adopted_gate_run
    grep -qxF 'repos/org/repo/actions/artifacts/1012/zip' "$FAKE_GH_ARGV" || fail 'the adopted receipt was not read'
    if grep -qE 'actions/(runs/101/attempts/1|artifacts/1011/zip)' "$FAKE_GH_LOG"; then
        fail 'the reader tried an older attempt after a receipt mismatch'
    fi
done
cp "$work/receipt.zip" "$receipt"
artifacts=$FAKE_LOT/runs/101/artifacts
cp "$artifacts" "$work/both-attempts"
jq '.[0].artifacts = []' "$work/both-attempts" > "$artifacts"
decides 'only the other gate run has a receipt' push refs/heads/main "$main_push" '[]'
expect 'only the other gate run has a receipt' true 'without a verified batch check record'
only_adopted_gate_run
jq '.[0].artifacts |= map(if .name == "lot-check-2" then .id = 1011 else . end)' "$work/both-attempts" > "$work/wrong-attempt"
mv "$work/wrong-attempt" "$artifacts"
decides 'artifact named for attempt two contains attempt one metadata' push refs/heads/main "$main_push" '[]'
expect 'artifact named for attempt two contains attempt one metadata' true 'without a verified batch check record'
cp "$work/both-attempts" "$artifacts"
jq '.[0].artifacts |= map(select(.name == "lot-check-1"))' "$artifacts" > "$work/only-first"
mv "$work/only-first" "$artifacts"
decides 'only the earlier attempt has an artifact' push refs/heads/main "$main_push" '[]'
expect 'only the earlier attempt has an artifact' true 'without a verified batch check record'

# A batch publishes even with publication off for lots. A lot's record is
# version 1, all hosted. Only a hosted pass needs a cache fill.
cp "$work/both-attempts" "$artifacts"
cat > "$work/project/wf-agents.toml" <<'EOF'
[pull_request]
batches = true
[ci.full]
publish_runs = false
workflows = ["gate.yml", "proof.yml", "design-readiness.yml", "io-hosts.yml"]
[ci.full.whole]
workflows = ["proof.yml"]
EOF
export WHITEFOOT_PROOF_MACHINE=builder
jq '.[0].check_runs[0].output.text |= (fromjson |
    .runs = [.runs[0], {workflow:"proof.yml",run:104,attempt:1},
             {workflow:"design-readiness.yml",run:105,attempt:1}, .runs[1]] | tojson)' \
    "$work/unique-record" > "$work/hosted"
jq '.[0].check_runs[0].completed_at = "2026-10-12T10:00:05.999Z" |
    .[0].check_runs[0].output.text |= (fromjson | .version = 2 |
    .runs[1] = {workflow:"proof.yml",machine:"builder",call:"40c082383c485ac1948bc6dc56ed8356"} | tojson)' \
    "$work/hosted" > "$work/mixed"
action_is() {
    result=$(GITHUB_SHA=$main_head GITHUB_EVENT_PATH="$work/event.json" GITHUB_REPOSITORY=org/repo \
        PATH="$work/bin:$PATH" FAKE_GH_FAIL= python3 -B "$work/project/.github/lot-check.py" "$1" 2>"$work/err")
    [ "$result" = "$2" ] || fail "$1: expected '$2', got '$result'"
}
receive() {
    GITHUB_SHA=$main_head GITHUB_REPOSITORY=org/repo MACHINE_CALL=$1 \
        PATH="$work/bin:$PATH" FAKE_GH_FAIL= python3 -B "$work/project/.github/lot-check.py" --receive 2>"$work/err"
}
machine_call=40c082383c485ac1948bc6dc56ed8356
cp "$work/hosted" "$FAKE_LOT/check-runs"
if receive "$machine_call"; then fail "hosted check accepted as a machine pass"; fi
decides 'hosted lot' push refs/heads/main "$main_push" '[]'
expect 'hosted lot' false 'verified batch check'
action_is proof.yml build
cp "$work/mixed" "$FAKE_LOT/check-runs"
decides 'machine proof with hosted checks' push refs/heads/main "$main_push" '[]'
expect 'machine proof with hosted checks' false 'verified batch check'
only_adopted_gate_run
grep -qxF 'repos/org/repo/actions/artifacts/1021/zip' "$FAKE_GH_ARGV" ||
    fail 'a machine proof bypassed a later hosted receipt'
action_is proof.yml skip
receive "$machine_call" || fail "machine proof refused"
if receive bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb; then fail "wrong machine call accepted"; fi
if (WHITEFOOT_PROOF_MACHINE=other; receive "$machine_call"); then fail "wrong machine accepted"; fi
action_is design-readiness.yml skip
action_is undeclared.yml ''
workflow=sanitizers.yml decides 'a push check absent from the declaration' push refs/heads/main "$main_push" '[]'
expect 'a push check absent from the declaration' true 'without a verified batch check record'
cp "$FAKE_LOT/wrong-commit.zip" "$receipt"
action_is proof.yml ''
cp "$work/receipt.zip" "$receipt"
# In a subshell: macOS's `sh` keeps a value set before a function's name after the call.
(WHITEFOOT_PROOF_MACHINE=; action_is proof.yml '')
(WHITEFOOT_AGENTS_APP_ID=15; action_is proof.yml '')
jq --arg sha "$head_b" '.[0].check_runs[0].head_sha = $sha' "$work/mixed" > "$FAKE_LOT/check-runs"
action_is proof.yml ''
jq '.[0].check_runs[0].output.text |= (fromjson | .version = 2 | tojson)' "$work/hosted" > "$FAKE_LOT/check-runs"
action_is proof.yml ''
for mutation in '.version = 1' '.version = 3' '.version = true' '.sha256 = "bad"' \
    '.runs[1].machine = "unknown"' '.runs[1].call = ""' '.runs[1].call = 1' 'del(.runs[1].call)' \
    '.runs[1].attempt = 1' '.runs[1].run = 104' '.runs[0] = (.runs[1] | .workflow = "gate.yml")' \
    '.runs |= reverse' 'del(.runs[-1])' '.runs += [.runs[1]]' '.manifest.tail = .manifest.base'; do
    jq ".[0].check_runs[0].output.text |= (fromjson | $mutation | tojson)" "$work/mixed" > "$FAKE_LOT/check-runs"
    decides "$mutation" push refs/heads/main "$main_push" '[]'
    expect "$mutation" true 'without a verified batch check record'
done
# The machine judges every workflow the declaration gives it, and a hosted run
# does not take its place.
sed 's/^workflows = \["proof.yml"\]$/workflows = ["gate.yml", "proof.yml"]/' "$work/project/wf-agents.toml" > "$work/two-whole"
cp "$work/project/wf-agents.toml" "$work/one-whole"
cp "$work/two-whole" "$work/project/wf-agents.toml"
workflow=gate.yml decides 'a hosted gate in place of the machine' push refs/heads/main "$main_push" '[]'
expect 'a hosted gate in place of the machine' true 'without a verified batch check record'
jq '.[0].check_runs[0].output.text |= (fromjson | .runs[0] = (.runs[1] | .workflow = "gate.yml") | tojson)' \
    "$work/mixed" > "$FAKE_LOT/check-runs"
workflow=gate.yml decides 'the gate on the machine' push refs/heads/main "$main_push" '[]'
expect 'the gate on the machine' false 'verified batch check'
cp "$work/one-whole" "$work/project/wf-agents.toml"
cp "$work/mixed" "$FAKE_LOT/check-runs"
decides 'wrong push base' push refs/heads/main "$(echo "$main_push" | jq --arg sha "$head_b" '.before = $sha')" '[]'
expect 'wrong push base' true 'without a verified batch check record'
sed '/^\[ci.full.whole\]/,$d' "$work/project/wf-agents.toml" > "$work/without-whole"
mv "$work/without-whole" "$work/project/wf-agents.toml"
decides 'undeclared machine workflow' push refs/heads/main "$main_push" '[]'
expect 'undeclared machine workflow' true 'without a verified batch check record'

# The periodic main workflow dispatches these scope checks through reusable
# calls. The live full check does not exercise this caller's own wiring.
python3 -B - "$here/.." <<'PY'
from pathlib import Path
import re
import sys
import tomllib

root = Path(sys.argv[1])
with (root / "wf-agents.toml").open("rb") as declaration:
    workflow, = tomllib.load(declaration)["ci"]["nightly"]["workflows"]
if workflow != "weekly.yml":
    raise SystemExit(f"expected the periodic workflow to be weekly.yml, found {workflow}")
text = (root / ".github" / "workflows" / workflow).read_text()
calls = ["gate.yml", "io-hosts.yml", "io-hosts-windows.yml", "sanitizers.yml", "runtime-model.yml"]

def check(text):
    found = re.findall(r"^    uses: \./\.github/workflows/(\S+)$", text, re.M)
    if sorted(found) != sorted(calls):
        raise ValueError(f"{workflow} calls {found}, expected {calls}")
    permissions = re.search(r"^permissions:\n((?:  [^\n]+\n)+)", text, re.M)
    if permissions is None or "  checks: read" not in permissions[1].splitlines():
        raise ValueError(f"{workflow} requires checks: read for its called workflows")

check(text)
for line, reason in [(f"    uses: ./.github/workflows/{name}\n", "calls") for name in calls] + [
    ("  checks: read\n", "requires checks: read"),
]:
    try:
        check(text.replace(line, "", 1))
    except ValueError as error:
        if reason not in str(error):
            raise
    else:
        raise SystemExit(f"{workflow}: wiring check accepted removal of {line.strip()}")

# The called gate takes every group through the dispatch rule of
# .github/gate-matrix.sh, which .github/test-gate-matrix.sh exercises, so
# gate.yml must accept the call, keep the weekly caller's runs apart from a
# manual run of the same commit, and select its jobs by the run's context.
gate = (root / ".github" / "workflows" / "gate.yml").read_text()

def check_gate(gate):
    if not re.search(r"^  workflow_call:$", gate, re.M):
        raise ValueError("gate.yml has no workflow_call trigger, so weekly.yml cannot call it")
    if "github.workflow == 'weekly' && 'weekly-'" not in gate:
        raise ValueError("gate.yml has no concurrency group of its own for the weekly caller")
    if '--run "$CHECKED_HEAD" "$REVIEW_BASE"' not in gate:
        raise ValueError("gate.yml does not select its jobs by the run's context")

check_gate(gate)
for line in ["  workflow_call:\n", "github.workflow == 'weekly' && 'weekly-'", '--run "$CHECKED_HEAD" "$REVIEW_BASE"']:
    try:
        check_gate(gate.replace(line, "", 1))
    except ValueError:
        pass
    else:
        raise SystemExit(f"gate.yml: wiring check accepted removal of {line.strip()}")

# The engine sends the kind of each full run in the input kind_input names and
# reads no workflow file, so every full workflow declares it here.
with (root / "wf-agents.toml").open("rb") as declaration:
    full = tomllib.load(declaration)["ci"]["full"]
if full.get("kind_input") != "kind":
    raise SystemExit("wf-agents.toml: ci.full.kind_input is not kind")

def check_kind(name, text):
    inputs = re.search(r"^  workflow_dispatch:\n    inputs:\n((?:(?:      .*)?\n)+)", text, re.M)
    kind = inputs and re.search(r"^      kind:\n((?:        .*\n)+)", inputs[1], re.M)
    lines = kind[1].splitlines() if kind else []
    if "        type: string" not in lines or "        default: check" not in lines:
        raise ValueError(f"{name} does not declare the input kind, a string with the default check")

for name in full["workflows"]:
    text = (root / ".github" / "workflows" / name).read_text()
    if "\n  push:\n" in text:
        for required in ("checks: read", "actions: read", "WHITEFOOT_AGENTS_APP_ID: ${{ vars.WF_AGENTS_APP_ID }}",
                         "WHITEFOOT_PROOF_MACHINE: ${{ vars.WF_AGENTS_PROOF_MACHINE }}",
                         f"lot-check.py {name}" if name in ("proof.yml", "design-readiness.yml") else "gate-scope.sh"):
            if required not in text:
                raise SystemExit(f"{name}: missing batch reuse wiring: {required}")
    check_kind(name, text)
    for line in ["      kind:\n", "        default: check\n"]:
        try:
            check_kind(name, text.replace(line, "", 1))
        except ValueError:
            pass
        else:
            raise SystemExit(f"{name}: kind check accepted removal of {line.strip()}")

# The first job fixes one head and one base, and the matrix and the verdict
# must carry that pair, not read the event or main again. The scripts take
# the pair from these lines, which no test of a script reaches, so a line lost
# in an edit would leave the jobs unpinned, unscoped or unreadable to a later
# run: the static group would review a base the selection did not use, the
# verdict would list another head, or the ready event could not match a run.
sections = [
    ("the first job", "jobs:\n  groups:\n", "\n  no-tmp-workflow:", [
        "      head: ${{ steps.scope.outputs.head }}\n",
        "      base: ${{ steps.scope.outputs.base }}\n",
        "          fetch-depth: 0\n",
        "          READY: ${{ github.event.action == 'ready_for_review' }}\n",
        'if [ "$READY" = true ]; then\n            base=$(sh .github/merge-base.sh)\n',
        'scope=$(GATE_REVIEW_BASE="$base" sh .github/gate-scope.sh)',
        "          GATE_CALL: ${{ inputs.call }}\n",
        "          CHECKED_HEAD: ${{ steps.scope.outputs.head }}\n",
        "          REVIEW_BASE: ${{ steps.scope.outputs.base }}\n",
    ]),
    ("the matrix job", "\n  gate:\n", "\n  platforms:\n", [
        "      - name: Review ${{ needs.groups.outputs.head }} against ${{ needs.groups.outputs.base }}\n",
        "          CHECKED_HEAD: ${{ needs.groups.outputs.head }}\n",
        "          REVIEW_BASE: ${{ needs.groups.outputs.base }}\n",
        'sh .github/merge-base.sh --verify "$CHECKED_HEAD" "$REVIEW_BASE"',
        'echo "REVIEW_BASE=$REVIEW_BASE" >> "$GITHUB_ENV"',
        "design_review_base=$REVIEW_BASE",
    ]),
    ("the final job", "\n  platforms:\n", None, [
        "          HEAD_SHA: ${{ needs.groups.outputs.head }}\n",
        "          GATE_REVIEW_BASE: ${{ needs.groups.outputs.base }}\n",
    ]),
]

def part(text, start, end):
    begin = text.find(start)
    if begin < 0:
        raise ValueError(f"gate.yml has no {start.strip()!r}")
    stop = len(text) if end is None else text.find(end, begin)
    if stop < 0:
        raise ValueError(f"gate.yml has no {end.strip()!r} after {start.strip()!r}")
    return text[begin:stop]

def check_pair(gate):
    for name, start, end, needles in sections:
        text = part(gate, start, end)
        for needle in needles:
            if needle not in text:
                raise ValueError(f"{name} of gate.yml lacks {needle.strip()!r}")
    final = part(gate, "\n  platforms:\n", None)
    if "HEAD_SHA: ${{ github.event" in final:
        raise ValueError("the final job of gate.yml lists the event's head, not the checked head")

check_pair(gate)
for name, start, end, needles in sections:
    for needle in needles:
        begin = gate.find(start)
        at = gate.find(needle, begin)
        mutated = gate[:at] + gate[at + len(needle):]
        try:
            check_pair(mutated)
        except ValueError:
            pass
        else:
            raise SystemExit(f"gate.yml: wiring check accepted removal of {needle.strip()!r} from {name}")
try:
    check_pair(gate.replace("HEAD_SHA: ${{ needs.groups.outputs.head }}", "HEAD_SHA: ${{ github.event.pull_request.head.sha || github.sha }}", 1))
except ValueError:
    pass
else:
    raise SystemExit("gate.yml: wiring check accepted the event's head in the final job")
PY

echo "gate-scope: every event decided as expected"
