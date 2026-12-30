#!/bin/sh
# The jobs of one gate run, for the platforms it was asked for: the one place
# that decides which host runs a group in parts and which runs it whole.
#
#   sh .github/gate-matrix.sh '["ubuntu-24.04","macos-15"]'
#
# With --changed after the platforms, take changed paths from stdin or, if a
# base is supplied, from that commit to HEAD in the current checkout, and keep
# only the groups those paths need (.github/change-scope.sh).
#
#   sh .github/gate-matrix.sh PLATFORMS --run HEAD BASE
#
# is the choice gate.yml makes for a checked revision (HEAD is the checked-out
# commit, and any other head is refused): the groups its changes
# need against BASE for an engine candidate (GATE_CALL set) and for an
# automatic pull request or branch check, and every group for an author's
# manual run, a push to main (the weekly run of weekly.yml is a manual run of
# main, its called gate has the caller's event and no call), a run that asks
# for macOS and a head equal to its base. It reads GATE_CALL, GITHUB_REF and
# GITHUB_EVENT_NAME.
#
# Prints lines for gate.yml to append to $GITHUB_OUTPUT:
#   matrix=<JSON array of {group, shard, name, os}, one object a job>
#   jobs=<JSON array of "<name> (<os>)", the jobs the final job requires>
#   reason=<why these groups>, selected=<JSON array>, skipped=<JSON array>
#
# The groups and their parts come from the root Makefile's `check-parts`,
# which names no host. The Linux host runs every part the inventory lists; any
# other host runs each group once, whole (`all`), under the group's name. The
# job name is what gate-both-platforms.sh looks for and what compiler-release.yml
# matches by its `(macos-15)` ending. .github/test-gate-matrix.sh exercises it.
set -eu

split_hosts='["ubuntu-24.04"]'
platforms=${1:?usage: gate-matrix.sh PLATFORMS_JSON}
root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
inventory=$(make -C "$root" --no-print-directory --silent check-parts)

groups=all
reason='This run requires the full inventory.'
mode=${2:-}
if [ "$mode" = --run ]; then
    [ "$#" -eq 4 ] || { echo 'usage: gate-matrix.sh PLATFORMS_JSON --run HEAD BASE' >&2; exit 1; }
    # The changes are read from the checkout, so a head that is not the checked-out
    # commit would select groups for another revision. A run that checks nothing
    # has no head, and takes the full inventory.
    if [ -n "$3" ] && [ "$3" != "$(git rev-parse HEAD)" ]; then
        echo "gate-matrix: the head $3 is not the checked-out commit" >&2
        exit 1
    fi
    full=
    case $platforms in
        *macos*) full='the run asks for macOS, as a release does' ;;
    esac
    if [ -z "$full" ] && [ "$3" = "$4" ]; then
        full='the head is its own review base, so no change names the groups'
    elif [ -z "$full" ] && [ -z "${GATE_CALL:-}" ] &&
        { [ "${GITHUB_REF:-}" = refs/heads/main ] || [ "${GITHUB_EVENT_NAME:-}" = workflow_dispatch ]; }; then
        full="an author's manual run or a checked push to main"
    fi
    if [ -n "$full" ]; then
        mode=
        reason="This run requires the full inventory: $full."
    else
        mode=--changed
        set -- "$1" --changed "$4"
    fi
fi
case "$mode" in
    --changed)
        if [ "$#" -eq 3 ]; then
            paths=$(git -c core.quotePath=false diff --name-only --no-renames "$3" HEAD --)
            groups=$(printf '%s\n' "$paths" | sh "$root/.github/change-scope.sh" --gate-groups)
        else
            groups=$(sh "$root/.github/change-scope.sh" --gate-groups)
        fi
        if [ "$groups" = all ]; then
            reason='A changed path requires the full inventory. The selection log names the paths and their group requirements.'
        else
            unmapped=$(printf '%s' "$inventory" | jq -c 'map(.group) | unique - ["static","unit","corpus","runtime"]')
            if [ "$unmapped" != '[]' ]; then
                groups=all
                reason="The full inventory covers groups with unmapped dependencies: $unmapped."
            else
                reason='Static always runs. The selection log names the paths that require other groups. Skipped groups have no matching paths.'
            fi
        fi
        ;;
    '') ;;
    *) echo "gate-matrix: unknown option $mode" >&2; exit 1 ;;
esac

matrix=$(jq -cn --argjson platforms "$platforms" --argjson inventory "$inventory" \
    --argjson split "$split_hosts" --arg groups "$groups" '
    def whole: reduce .[] as $part ([];
        if any(.[]; .group == $part.group) then .
        else . + [{group: $part.group, shard: "all", name: $part.group}] end);
    ($groups | split(" ")) as $selected
    | ($inventory | if $groups == "all" then .
        else map(select(.group as $g | $selected | index($g))) end) as $parts
    | [$platforms[] as $os
        | ($parts | if $split | index($os) then . else whole end)[]
        | . + {os: $os}]')
test "$(printf '%s' "$matrix" | jq 'length')" -gt 0
echo "matrix=$matrix"
echo "jobs=$(printf '%s' "$matrix" | jq -c 'map("\(.name) (\(.os))")')"
echo "reason=$reason"
echo "selected=$(printf '%s' "$matrix" | jq -c 'map(.group) | unique')"
echo "skipped=$(printf '%s' "$matrix" | jq -c --argjson inventory "$inventory" \
    '($inventory | map(.group) | unique) - (map(.group) | unique)')"
