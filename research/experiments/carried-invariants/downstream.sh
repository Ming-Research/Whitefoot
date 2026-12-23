# Run in the temporary extraction job. Like measure-firn, take one pinned
# checkout for all arms, with Firn's pinned Halo submodule.
set -euo pipefail
name=$1
case "$name" in
    halo-e2e) module=tests/halo-e2e entry=test ;;
    firn-test) module=firn entry=firn ;;
    snowghost|snowghost-lead) module=renderer entry=layout_oracle ;;
    *) exit 2 ;;
esac
read -r program url revision < <(awk -v n="${name%-lead}" '$1 == n' .github/measure-programs.pin)
if [[ "$name" == snowghost-lead ]]; then
    revision=7b48e44e64ef2a35a86693e5b1c3e2edeb420ef9
fi
echo "$program $url $revision $module $entry"
root="$RUNNER_TEMP/program-$name"
git init -q "$root"
git -C "$root" fetch -q --depth 1 "$url" "$revision"
git -C "$root" checkout -q --detach FETCH_HEAD
test "$(git -C "$root" rev-parse HEAD)" = "$revision"
if [[ "$name" == firn-test ]]; then
    git -C "$root" submodule update --init --depth 1 deps/halo-wf
    git -C "$root" submodule status
fi
(
    cd "$root"
    sha256sum "$module/modules.wfg"
    wc -c "$module/modules.wfg"
    find . -type f \( -name '*.wfg' -o -name '*.wfm' -o -name '*.wf' \) -print0 |
        LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
)
export CARRY_INPUTS="$RUNNER_TEMP/$name.tsv"
export CARRY_DUMP="$RUNNER_TEMP/dump-$name"
printf '%s\tmodule\t%s\t%s\n' "$name" "$root/$module" "$entry" > "$CARRY_INPUTS"
WHITEFOOT_CHECK_TIMEOUT=240 bash "$PREPARE" extract
sha256sum "$CARRY_DUMP/$name.jsonl"
WHITEFOOT_CHECK_TIMEOUT=90 perl .github/run-check.pl carry-downstream python3 -I "$TOOL" dumps \
    --source "$MEASURE_SCRATCH/probe" "$CARRY_DUMP/$name.jsonl"
