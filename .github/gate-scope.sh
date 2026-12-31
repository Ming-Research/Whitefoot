#!/bin/sh
# Decide whether a run of gate.yml, an I/O host workflow or sanitizers.yml checks its
# revision. Prints `run=` and `reason=` lines for $GITHUB_OUTPUT; every one of
# them calls it, so they make one decision.
#
# A run checks what is about to merge: a push to main that is not the merge of
# a work of the wf-agents engine, a push to a branch with an open ready pull
# request, the opening or reopening of a ready pull request, the event of
# marking one ready, and a manual run. A draft pull request is still being
# written, and its author gets results from a temporary workflow (AGENTS.md,
# "Checks"), then starts the full check by hand once the review has passed. So
# a push to a draft pull request's branch and the opening or reopening of a
# draft skip, as does any other push, to a branch with no open pull request or
# to a tag. The event of marking a pull request ready
# skips when its head already has a successful manual run of the same
# workflow, and for gate.yml its static job used the same review base and the
# run held a successful job for every job of a full gate on Linux (a manual run
# that selected only some groups, by a `call` or a batch input, is not reused).
# A manual run never skips here, so a successful one checked what the change
# needs (.github/change-scope.sh); the runs of other events do not count,
# because a run that skipped also succeeds. The weekly run of weekly.yml, which
# the engine starts and which calls gate.yml, io-hosts.yml and sanitizers.yml
# on main's head, is a manual run to them, and so checks main whole: it is what
# checks an engine merge's push, skipped below, for all three (the engine
# checked the merged commit with the gate, but selected its groups from the
# paths the commit changed, and the weekly gate takes every group).
#
# A pull request opened after a push starts its own run on its head, so the
# push run counts only pull requests created no later than itself: a branch
# pushed and given a ready pull request moments apart is then checked once, by
# the opening's run, rather than twice. The comparison errs only toward
# checking twice: a run is created after its push, so a pull request it treats
# as earlier really is.
#
# The run of an opening checks the head it was raised for only while the pull
# request still has that head when the run decides. It is created some seconds
# after the pull request, and a push right after the opening has a run of its
# own that counts the pull request as earlier and checks the new head, so the
# opening's run decides run=false once the pull request's head has moved; this
# assumes every move of the branch is a push that starts a run, which a push
# made with a workflow's own token would not. The run has a concurrency group
# apart from the pushes' (gate.yml, io-hosts.yml, sanitizers.yml), so it never
# cancels a push run. A ready pull request's reopening always runs: a push
# while it was closed was skipped as having no open pull request, so no other
# run may check its head. A ready pull request from a fork is not asked: no
# push to the fork starts a run here, so its opening always runs.
#
# A branch of this repository named `work-<n>-<tag>` belongs to a work of the
# wf-agents engine (wf-agents.toml), which starts these workflows by hand on
# the commit it is about to merge and merges only on their result. So a push
# to such a branch, and the opening, reopening or marking ready of its pull
# request, skip without a query: a run there would check the same change a
# second time. A pull request from a fork's branch of that name is not the
# engine's, and is decided as any other.
#
# With run publication enabled, a push to main skips only after lot-check.py
# verifies the engine's adopted runs from a successful record completed in
# the same second as the push or earlier. A missing or unverified record
# makes the push check. Before publication
# is enabled, an engine merge is a commit with two parents, the tree of its
# second parent, and a merged pull request onto main from a `work-*` branch
# of this repository. The three conditions show that the push holds a pull
# request's head and that the pull request is the engine's; that the engine
# checked that head is trusted, as it is for a push to a work's branch. A
# `work-*` pull request merged by hand on the web is skipped as well, and the
# weekly run covers it for the gate, the I/O hosts and the sanitizers. Anything the
# queries do not show (another branch name, a fork, a head with one parent or
# another tree, a commit with no pull request yet recorded) is checked as a
# push to main always was, so a doubtful push errs toward checking.
#
# It reads GITHUB_EVENT_NAME, GITHUB_EVENT_PATH, GITHUB_REF, GITHUB_REF_NAME,
# GITHUB_REPOSITORY, GITHUB_REPOSITORY_OWNER, GITHUB_RUN_ID, GITHUB_SHA and
# GITHUB_WORKFLOW_REF, as Actions sets them, and queries GitHub with `gh`
# (GH_TOKEN) for a push to main, for a push to a branch other than main and the
# engine's, for the opening of a pull request from this repository and for the
# marking of one ready, but not from the engine's branches. A 404 or 410 for
# a named batch attempt or receipt means the push runs its checks. Other
# query errors, including a failed check-run listing, fail the step and run.
# .github/test-gate-scope.sh exercises it.
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)

event() {
    jq -r "$1" "$GITHUB_EVENT_PATH"
}

decide() {
    printf 'run=%s\nreason=%s\n' "$1" "$2"
}

# Prints `<branch> <second parent>` when the push to main is the merge of a
# work of the engine (the three conditions in the header), and nothing when it
# is not. It is called only as the value of an assignment, so a failed query
# stops the script instead of reading as no merge. The filter of the first
# query is the one place that counts parents: it answers nothing for a commit
# with other than two, and its tree and its second parent for one with two.
engine_merge() {
    commit=$(gh api "repos/$GITHUB_REPOSITORY/commits/$GITHUB_SHA" \
        --jq 'if (.parents | length) == 2 then [.commit.tree.sha, .parents[1].sha] | @tsv else empty end') || exit 1
    [ -n "$commit" ] || return 0
    set -- $commit
    [ "$#" = 2 ] || { echo "unexpected commit $GITHUB_SHA: $commit" >&2; exit 1; }
    tree=$1
    second=$2
    case "$tree$second" in
        *[!0-9a-f]*) echo "unexpected commit $GITHUB_SHA: $commit" >&2; exit 1 ;;
    esac
    second_tree=$(gh api "repos/$GITHUB_REPOSITORY/commits/$second" --jq .commit.tree.sha) || exit 1
    case "$second_tree" in
        '' | *[!0-9a-f]*) echo "unexpected tree of $second: $second_tree" >&2; exit 1 ;;
    esac
    [ "$tree" = "$second_tree" ] || return 0
    pulls=$(gh api "repos/$GITHUB_REPOSITORY/commits/$GITHUB_SHA/pulls") || exit 1
    branches=$(printf '%s' "$pulls" | jq -r --arg repo "$GITHUB_REPOSITORY" --arg base "$GITHUB_REF_NAME" \
        '.[] | select(.merged_at != null and .base.ref == $base and .head.repo.full_name == $repo) | .head.ref')
    for branch in $branches; do
        if engine_branch "$branch"; then
            echo "$branch $second"
            return 0
        fi
    done
}

# Whether a branch name is one of the wf-agents engine's works.
engine_branch() {
    case "$1" in
        work-*) return 0 ;;
        *) return 1 ;;
    esac
}

case "$GITHUB_EVENT_NAME" in
    workflow_dispatch)
        decide true 'manual run'
        ;;
    pull_request)
        action=$(event .action)
        number=$(event .pull_request.number)
        draft=$(event .pull_request.draft)
        head_ref=$(event .pull_request.head.ref)
        from=$(event .pull_request.head.repo.full_name)
        case "$action" in
            ready_for_review | opened | reopened)
                if [ "$from" = "$GITHUB_REPOSITORY" ] && engine_branch "$head_ref"; then
                    decide false "pull request $number from $head_ref, a work of the wf-agents engine, which runs these checks by hand before it merges"
                    exit 0
                fi
                ;;
        esac
        case "$action" in
            ready_for_review)
                head_sha=$(event .pull_request.head.sha)
                workflow=$(basename "${GITHUB_WORKFLOW_REF%@*}")
                # With --method GET, gh sends each -f field as a query
                # parameter. The first run, if any, is the newest.
                manual=$(gh api --method GET "repos/$GITHUB_REPOSITORY/actions/workflows/$workflow/runs" \
                    -f head_sha="$head_sha" -f event=workflow_dispatch -f status=success -f per_page=1 \
                    --jq '.workflow_runs[0].id // empty')
                case "$manual" in
                    *[!0-9]*) echo "unexpected manual run of $workflow at $head_sha: $manual" >&2; exit 1 ;;
                esac
                if [ "$workflow" = gate.yml ] && [ -n "$manual" ]; then
                    if [ -z "${GATE_REVIEW_BASE:-}" ]; then
                        decide true "pull request $number marked ready, without a review base for reusing gate run $manual"
                        exit 0
                    fi
                    jobs=$(gh api --paginate "repos/$GITHUB_REPOSITORY/actions/runs/$manual/jobs?filter=latest&per_page=100")
                    matches=$(printf '%s\n' "$jobs" | jq -s --arg step "Review $head_sha against $GATE_REVIEW_BASE" '
                        any(.[].jobs[]; .name == "static (ubuntu-24.04)" and .conclusion == "success"
                            and any(.steps[]?; .name == $step and .conclusion == "success"))')
                    if [ "$matches" != true ]; then
                        decide true "pull request $number marked ready, and manual gate run $manual has no successful static job for review base $GATE_REVIEW_BASE"
                        exit 0
                    fi
                    # A manual run may have selected only some groups (a `call`
                    # or a batch input on the branch), and its static job then
                    # matches too. It counts only when every job of a full
                    # gate on Linux, which gate-matrix.sh gives for this
                    # checkout's inventory, succeeded in it; a macOS run holds
                    # those jobs as well.
                    full=$(sh "$here/gate-matrix.sh" '["ubuntu-24.04"]' | sed -n 's/^jobs=//p')
                    [ -n "$full" ] || { echo 'gate-matrix.sh gave no jobs for a full gate' >&2; exit 1; }
                    missing=$(printf '%s\n' "$jobs" | jq -s -r --argjson full "$full" '
                        ([.[].jobs[] | select(.conclusion == "success") | .name]) as $ok
                        | $full - $ok | join(", ")')
                    if [ -n "$missing" ]; then
                        decide true "pull request $number marked ready, and manual gate run $manual did not run every group: no successful job for $missing"
                        exit 0
                    fi
                fi
                case "$manual" in
                    '')
                        decide true "pull request $number marked ready"
                        ;;
                    *)
                        decide false "pull request $number marked ready, and its head $(printf '%.12s' "$head_sha") has the successful manual run $manual"
                        ;;
                esac
                ;;
            opened | reopened)
                head_sha=$(event .pull_request.head.sha)
                head_repo=$(event .pull_request.head.repo.full_name)
                tip=$head_sha
                if [ "$draft" = false ] && [ "$action" = opened ] && [ "$head_repo" = "$GITHUB_REPOSITORY" ]; then
                    tip=$(gh api "repos/$GITHUB_REPOSITORY/pulls/$number" --jq .head.sha)
                    case "$tip" in
                        '' | *[!0-9a-f]*)
                            echo "unexpected head of pull request $number: $tip" >&2
                            exit 1
                            ;;
                    esac
                fi
                if [ "$draft" != false ]; then
                    decide false "pull request $number $action as a draft"
                elif [ "$tip" != "$head_sha" ]; then
                    decide false "pull request $number $action at $(printf '%.12s' "$head_sha"), its branch has moved to $(printf '%.12s' "$tip"), whose push run checks it"
                else
                    decide true "pull request $number $action, ready"
                fi
                ;;
            *)
                echo "unsupported pull request action: $action" >&2
                exit 1
                ;;
        esac
        ;;
    push)
        if [ "$GITHUB_REF" = refs/heads/main ]; then
            record=$(python3 -B "$here/lot-check.py")
            if [ -z "$record" ]; then
                decide true 'push to main without a verified batch check record'
            elif [ "$record" != disabled ]; then
                decide false "push to main with the verified batch check $record; the weekly run checks the gate, I/O hosts and sanitizers on main"
            else
                merged=$(engine_merge)
                if [ -n "$merged" ]; then
                    set -- $merged
                    decide false "push to main, the merge of $1, a work of the wf-agents engine, which checked its commit $(printf '%.12s' "$2") by hand and whose tree the merge keeps; the weekly run checks the gate, I/O hosts and sanitizers on main"
                else
                    decide true 'push to main'
                fi
            fi
        elif [ "${GITHUB_REF#refs/heads/}" = "$GITHUB_REF" ]; then
            decide false "push to $GITHUB_REF, which is not a branch"
        elif engine_branch "${GITHUB_REF#refs/heads/}"; then
            decide false "push to ${GITHUB_REF#refs/heads/}, a work of the wf-agents engine, which runs these checks by hand before it merges"
        else
            created=$(gh api "repos/$GITHUB_REPOSITORY/actions/runs/$GITHUB_RUN_ID" --jq .created_at)
            case "$created" in
                [0-9][0-9][0-9][0-9]-[0-9][0-9]-[0-9][0-9]T[0-9][0-9]:[0-9][0-9]:[0-9][0-9]Z) ;;
                *)
                    echo "unexpected creation time of run $GITHUB_RUN_ID: $created" >&2
                    exit 1
                    ;;
            esac
            # With --method GET, gh sends each -f field as an encoded query
            # parameter, so a branch name with `&`, `#`, `+` or `%` reaches
            # GitHub as written. --paginate prints one array per page; -s and
            # add join them.
            pulls=$(gh api --method GET --paginate "repos/$GITHUB_REPOSITORY/pulls" \
                -f state=open -f per_page=100 -f head="$GITHUB_REPOSITORY_OWNER:$GITHUB_REF_NAME")
            # GitHub writes both times as UTC seconds ending in Z, so string
            # order is time order.
            pulls_where() {
                printf '%s' "$pulls" | jq -r -s --arg created "$created" \
                    "[add // [] | .[] | select($1) | .number | tostring] | join(\" \")"
            }
            ready=$(pulls_where '.created_at <= $created and .draft == false')
            drafts=$(pulls_where '.created_at <= $created and .draft != false')
            later=$(pulls_where '.created_at > $created')
            if [ -n "$ready" ]; then
                decide true "push to ready pull request $ready"
            elif [ -n "$drafts" ]; then
                decide false "push to draft pull request $drafts, whose full check is started by hand or by marking it ready"
            elif [ -n "$later" ]; then
                decide false "push before pull request $later was opened; the run of its opening checks the head"
            else
                decide false "push to $GITHUB_REF_NAME, which has no open pull request"
            fi
        fi
        ;;
    *)
        echo "unsupported event: $GITHUB_EVENT_NAME" >&2
        exit 1
        ;;
esac
