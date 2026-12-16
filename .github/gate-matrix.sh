#!/bin/sh
# The jobs of one gate run, for the platforms it was asked for: the one place
# that decides which host runs a group in parts and which runs it whole.
#
#   sh .github/gate-matrix.sh '["ubuntu-24.04","macos-15"]'
#
# With --changed after the platforms, read the changed paths from stdin.
# Prints lines for gate.yml to append to $GITHUB_OUTPUT:
#   matrix=<JSON array of {group, shard, name, os}, one object a job>
#   jobs=<JSON array of "<name> (<os>)", the jobs the final job requires>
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
case "${2:-}" in
    --changed) groups=$(sh "$root/.github/change-scope.sh" --gate-groups) ;;
    '') ;;
    *) echo "gate-matrix: unknown option $2" >&2; exit 1 ;;
esac

matrix=$(jq -cn --argjson platforms "$platforms" --argjson inventory "$inventory" \
    --argjson split "$split_hosts" --arg groups "$groups" '
    def whole: reduce .[] as $part ([];
        if any(.[]; .group == $part.group) then .
        else . + [{group: $part.group, shard: "all", name: $part.group}] end);
    ($groups | split(" ")) as $selected
    | ($inventory | if $groups == "all" or any(.[]; .group as $g |
          ["static", "unit", "corpus", "runtime"] | index($g) == null)
        then . else map(select(.group as $g | $selected | index($g))) end) as $parts
    | [$platforms[] as $os
        | ($parts | if $split | index($os) then . else whole end)[]
        | . + {os: $os}]')
test "$(printf '%s' "$matrix" | jq 'length')" -gt 0
echo "matrix=$matrix"
echo "jobs=$(printf '%s' "$matrix" | jq -c 'map("\(.name) (\(.os))")')"
echo "selected=$(printf '%s' "$matrix" | jq -c 'map(.group) | unique')"
echo "skipped=$(printf '%s' "$matrix" | jq -c --argjson inventory "$inventory" \
    '($inventory | map(.group) | unique) - (map(.group) | unique)')"
