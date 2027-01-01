#!/usr/bin/env bash
# Tests of .github/measure-build-cache.sh against a small repository whose
# builds are a counted stand-in for the compiler's.
#
# Reference: what the cache is for. A commit's compiler is built once and the
# later slices find it; a tree is the commit's own, with an overlay's library in
# its place; a build that did not end is no entry; and an input of the build
# that differs gives another entry, so that a side never runs another side's
# compiler. Each expectation is stated by that, not by the script's output.
#
# Each check is run again against a copy of the script with the condition it
# protects broken (the key without the overlay, the entry usable before its build
# ends, the key without the host's clang, the Rust toolchain or the root's
# declaration of it, no trim), and the run must fail at that check: a check that
# stopped detecting its condition is seen at the end of this file.
set -eu
LC_ALL=C
export LC_ALL
# A mutant run starts this file again: it must not take the trim a check below
# sets, or it fails at an earlier check whatever its mutation is.
unset MEASURE_CACHE_KEEP
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/test-measure-build-cache.XXXXXX")
trap 'rm -rf "$work"' EXIT
passed=0

die() {
    echo "test-measure-build-cache: $*" >&2
    exit 1
}

ok() {
    passed=$((passed + 1))
}

# The repository: two commits that differ in the compiler's source and one that
# differs only in the library.
repo=$work/repo
mkdir -p "$repo"
git -C "$repo" init -q
git -C "$repo" config user.email test@example.com
git -C "$repo" config user.name test
mkdir -p "$repo/.github" "$repo/compiler" "$repo/lib/std/collections/hash_map"
printf '22\n' > "$repo/.github/llvm-major"
printf '[toolchain]\nchannel = "stable"\n' > "$repo/compiler/rust-toolchain.toml"
printf 'compiler one\n' > "$repo/compiler/source.txt"
printf 'library one\n' > "$repo/lib/std/collections/hash_map/map.wf"
git -C "$repo" add -A
git -C "$repo" commit -q -m one
one=$(git -C "$repo" rev-parse HEAD)
printf 'compiler two\n' > "$repo/compiler/source.txt"
git -C "$repo" commit -q -am two
two=$(git -C "$repo" rev-parse HEAD)
printf 'library three\n' > "$repo/lib/std/collections/hash_map/map.wf"
git -C "$repo" commit -q -am three
three=$(git -C "$repo" rev-parse HEAD)

counter=$work/builds
: > "$counter"
export MEASURE_REPO=$repo
export MEASURE_CACHE_ROOT=$work/cache
# The host's clang and Rust toolchain are in the key. Reading the real ones
# costs a process each time, and the checks make the key a hundred times (rustc
# is a rustup shim that starts another program), so the checks read stand-ins
# whose versions they set. They are functions, exported so that the child bash
# of the host-lock check below reads the same ones.
stand_in_clang() {
    echo "stand-in clang version ${STAND_IN_CLANG_VERSION:-1}"
}
rustc() {
    local dir=$PWD
    while [ "$dir" != / ]; do
        if [ -f "$dir/rust-toolchain.toml" ]; then
            printf 'stand-in rustc %s\n' "$(cat "$dir/rust-toolchain.toml")"
            break
        fi
        dir=$(dirname "$dir")
    done
    # A declaration of `root-pin` selects a toolchain with a version of its own.
    if grep -qs root-pin "$dir/rust-toolchain.toml"; then
        echo "stand-in rustc revision ${STAND_IN_PINNED_VERSION:-1}"
    else
        echo "stand-in rustc revision ${STAND_IN_RUSTC_VERSION:-1}"
    fi
}
export -f stand_in_clang rustc
export MEASURE_CLANG=stand_in_clang
# The stand-in build: counts itself, and writes the compiler where the real one
# is, holding the library it was built beside.
recording_build="set -e; echo built >> '$counter'; mkdir -p compiler/target/gate; cp lib/std/collections/hash_map/map.wf compiler/target/gate/whitefootc; chmod +x compiler/target/gate/whitefootc; (cd compiler && rustc -vV) > compiler/target/gate/rust-version"
export MEASURE_BUILD_COMMAND="$recording_build"

# shellcheck disable=SC1091
. "${TEST_HELPER:-$here/measure-build-cache.sh}"

builds() {
    wc -l < "$counter" | tr -d ' '
}

# 1. The same key finds the build; no second build runs.
first=$(measure_tree "$one" 2> /dev/null)
[ "$(builds)" = 1 ] || die "the first call built $(builds) times, not once"
again=$(measure_tree "$one" 2> /dev/null)
[ "$(builds)" = 1 ] || die "a second call with the same key built again ($(builds) builds)"
[ "$first" = "$again" ] || die "the same key gave two trees: $first and $again"
[ -x "$first/compiler/target/gate/whitefootc" ] || die "the tree holds no built compiler"
[ "$(cat "$first/compiler/source.txt")" = "compiler one" ] || die "the tree is not the commit's"
ok

# 2. Another commit is another entry, with its own source.
other=$(measure_tree "$two" 2> /dev/null)
[ "$other" != "$first" ] || die "two commits share one entry"
[ "$(builds)" = 2 ] || die "a new commit did not build ($(builds) builds)"
[ "$(cat "$other/compiler/source.txt")" = "compiler two" ] || die "the second tree is not its commit's"
ok

# 3. An overlay is part of the key and of the tree: the commit's compiler built
# over another commit's library. The same commit with another library is
# another entry, and the same overlay again is found.
over=$(measure_tree "$one" "$three" lib/std/collections/hash_map 2> /dev/null)
[ "$over" != "$first" ] || die "an overlay shares the entry of the tree without it"
[ "$(builds)" = 3 ] || die "an overlay did not build ($(builds) builds)"
[ "$(cat "$over/lib/std/collections/hash_map/map.wf")" = "library three" ] || die "the overlay's library is not in the tree"
[ "$(cat "$over/compiler/source.txt")" = "compiler one" ] || die "an overlay changed the compiler's source"
[ "$(cat "$over/compiler/target/gate/whitefootc")" = "library three" ] || die "the compiler was not built over the overlay"
over_again=$(measure_tree "$one" "$three" lib/std/collections/hash_map 2> /dev/null)
[ "$(builds)" = 3 ] && [ "$over" = "$over_again" ] || die "the same overlay was built again"
ok

# 4. The key moves with an input the tree does not hold: the pinned LLVM major
# is read from the commit, so a commit with another one is another key even with
# the same tree otherwise.
key_one=$(measure_tree_key "$one")
printf '23\n' > "$repo/.github/llvm-major"
git -C "$repo" commit -q -am llvm
llvm=$(git -C "$repo" rev-parse HEAD)
[ "$(measure_tree_key "$llvm")" != "$key_one" ] || die "the key ignores the pinned LLVM major"
ok

# 4b. The key moves with the host's clang: the same commit under another version
# is another key, and under the same version the same one.
[ "$(export STAND_IN_CLANG_VERSION=2; measure_tree_key "$one")" != "$key_one" ] || die "the key ignores the host's clang"
[ "$(measure_tree_key "$one")" = "$key_one" ] || die "the same clang gave two keys"
ok

# 4c. The key moves with the Rust toolchain too.
[ "$(export STAND_IN_RUSTC_VERSION=2; measure_tree_key "$one")" != "$key_one" ] || die "the key ignores the Rust toolchain"
[ "$(measure_tree_key "$one")" = "$key_one" ] || die "the same toolchain gave two keys"
ok

# The caller can be another measurement side with its own Rust pin.
for side in base candidate; do
    mkdir -p "$work/$side"
    printf '[toolchain]\nchannel = "%s"\n' "$side" > "$work/$side/rust-toolchain.toml"
done
base_key=$(cd "$work/base" && measure_tree_key "$one" "$three" lib/std/collections/hash_map)
candidate_key=$(cd "$work/candidate" && measure_tree_key "$one" "$three" lib/std/collections/hash_map)
[ "$base_key" = "$candidate_key" ] || die "the cache key selects Rust from the caller's tree"
ok

# 5. A build that did not end is no entry: its call fails and prints no tree, the
# entry has no `done`, and the next call builds again and succeeds.
broken=$(git -C "$repo" commit-tree -m broken -p "$two" "$(git -C "$repo" rev-parse "$two^{tree}")")
export MEASURE_BUILD_COMMAND="echo attempt >> '$counter'; exit 7"
if printed=$(measure_tree "$broken" 2> /dev/null); then
    die "a failed build returned a tree: $printed"
fi
[ -z "${printed:-}" ] || die "a failed build printed $printed"
leftover=$(find "$MEASURE_CACHE_ROOT" -maxdepth 2 -name done | wc -l | tr -d ' ')
# The three built entries above have one `done` each, and the failed one none.
[ "$leftover" = 3 ] || die "a failed build left a usable entry ($leftover done files, expected 3)"
export MEASURE_BUILD_COMMAND="echo built >> '$counter'; mkdir -p compiler/target/gate; touch compiler/target/gate/whitefootc"
before=$(builds)
retry=$(measure_tree "$broken" 2> /dev/null)
[ "$(builds)" = $((before + 1)) ] || die "the entry of a failed build was not built again"
[ -f "$retry/../done" ] || die "the rebuilt entry has no done file"
ok

# 6. The cache keeps the newest entries only.
export MEASURE_CACHE_KEEP=2
trimmed=$(measure_tree "$llvm" 2> /dev/null)
count=$(find "$MEASURE_CACHE_ROOT" -maxdepth 2 -name done | wc -l | tr -d ' ')
[ "$count" = 2 ] || die "the cache holds $count entries after a trim to 2"
[ -f "$trimmed/../done" ] || die "the trim took away the entry it had just built"
ok

# 7. An entry a call found is the newest: the trees one slice uses stay while a
# later side builds another, so that a slice's time phase finds the tree its
# prepare phase used. Two entries are left; the older one is found, then a new
# commit is built, and the entry found stays while the other goes.
entry_a=$(dirname "$trimmed")
entry_b=$(find "$MEASURE_CACHE_ROOT" -maxdepth 2 -name done | grep -v -F "$entry_a/done" | sed 's|/done$||')
[ -n "$entry_b" ] || die "the cache holds no second entry for the check"
touch -t 202001010000 "$entry_a/done"
touch -t 202001020000 "$entry_b/done"
measure_tree "$llvm" > /dev/null 2>&1
measure_tree "$three" > /dev/null 2>&1
[ -f "$entry_a/done" ] || die "an entry a call had just found was taken away by the next build's trim"
[ ! -e "$entry_b" ] || die "the entry no call had found since stayed in place of the one found"
ok

# 8. A build reports its own length: a first build of a commit prints one line
# with the commit's key and a whole number of seconds on standard error, and a
# call that finds the entry prints no such line. Through the measure workflow
# (`ci/measure.py`) a measurement's output is kept and its last lines are printed
# only when the measurement fails, so the log of a run that succeeds does not
# hold the line. No measurement reads it: the seconds of a side's compiler reach a
# reader through the step the firn measurements note (`.github/measure-firn.py`).
fourth=$(git -C "$repo" commit-tree -m fourth -p "$three" "$(git -C "$repo" rev-parse "$three^{tree}")")
timed=$work/timed.err
measure_tree "$fourth" > /dev/null 2> "$timed" || die "the build of a new commit failed"
grep -q -E '^measure-build-cache: built [^ ]+ in [0-9]+ s$' "$timed" || die "a first build printed no built line with whole seconds: $(cat "$timed")"
measure_tree "$fourth" > /dev/null 2> "$timed"
grep -q '^measure-build-cache: built ' "$timed" && die "a call that found the entry printed a built line"
ok

# Both callers reuse the existing build, and a changed compiler version
# makes a new build even for the same commit and overlay.
(
    export MEASURE_CACHE_ROOT=$work/cross-toolchain-cache
    export MEASURE_BUILD_COMMAND="$recording_build"
    before=$(builds)
    from_base=$(cd "$work/base" && measure_tree "$one" "$three" lib/std/collections/hash_map)
    from_candidate=$(cd "$work/candidate" && measure_tree "$one" "$three" lib/std/collections/hash_map)
    [ "$from_base" = "$from_candidate" ] && [ "$(builds)" = $((before + 1)) ] || die "two callers did not reuse the build"
    grep -Fxq 'channel = "stable"' "$from_base/compiler/target/gate/rust-version" || die "the build did not use the compiler-local pin"
    export STAND_IN_RUSTC_VERSION=2
    updated=$(cd "$work/base" && measure_tree "$one" "$three" lib/std/collections/hash_map)
    [ "$updated" != "$from_base" ] && [ "$(builds)" = $((before + 2)) ] || die "a changed Rust version did not rebuild"
    grep -Fxq 'stand-in rustc revision 2' "$updated/compiler/target/gate/rust-version" || die "the rebuild did not use the changed version"
)
ok

# A commit that declares Rust only at its root: the key moves with the version
# that declaration selects, and the build uses it.
git -C "$repo" rm -q compiler/rust-toolchain.toml
printf '[toolchain]\nchannel = "root-pin"\n' > "$repo/rust-toolchain.toml"
git -C "$repo" add rust-toolchain.toml
git -C "$repo" commit -q -m root-pin
rooted=$(git -C "$repo" rev-parse HEAD)
rooted_key=$(measure_tree_key "$rooted")
[ "$(export STAND_IN_PINNED_VERSION=2; measure_tree_key "$rooted")" != "$rooted_key" ] || die "the key ignores the root declaration"
(
    export MEASURE_CACHE_ROOT=$work/root-pin-cache
    export MEASURE_BUILD_COMMAND="$recording_build"
    tree=$(measure_tree "$rooted" 2> /dev/null)
    grep -Fxq 'channel = "root-pin"' "$tree/compiler/target/gate/rust-version" || die "the build did not use the root declaration"
)
ok

echo "measure build cache: $passed checks passed"

# Each mutant must fail this file's checks. A named diagnostic pins the failure
# to the assertion the mutant exercises.
if [ -z "${TEST_HELPER:-}" ]; then
    mutant() {
        local name=$1 expression=$2 diagnostic=$3
        local copy=$work/mutant-$name.sh output=$work/mutant-$name.txt
        sed -e "$expression" "$here/measure-build-cache.sh" > "$copy"
        if cmp -s "$copy" "$here/measure-build-cache.sh"; then
            die "mutant $name: the expression changed nothing"
        fi
        if TEST_HELPER=$copy bash "$0" > "$output" 2>&1; then
            die "mutant $name: its checks passed, so they do not detect $name"
        fi
        if ! grep -Fq "test-measure-build-cache: $diagnostic" "$output"; then
            die "mutant $name: expected '$diagnostic', got: $(cat "$output")"
        fi
    }
    # The key without the overlay.
    mutant overlay-out-of-key 's|"\$full" "\$overlay_path" "\$overlay"|"$full" "" ""|' "an overlay shares the entry of the tree without it"
    # The entry usable before its build ends.
    mutant done-before-build 's|^    rm -rf "\$entry"$|    rm -rf "$entry"; mkdir -p "$entry"; : > "$entry/done"|' "a failed build left a usable entry"
    # The key without the host's clang.
    mutant clang-out-of-key 's|^    clang=.*$|    clang=none|' "the key ignores the host's clang"
    # The key without the Rust toolchain.
    mutant rustc-out-of-key 's|^    rustc -vV$|    true|' "the key ignores the Rust toolchain"
    mutant caller-rust 's|^    cd "\$probe/compiler" .*|    :|' "the cache key selects Rust from the caller's tree"
    # The key without the root's Rust declaration.
    mutant root-pin-out-of-key 's|^    for path in rust-toolchain rust-toolchain.toml |    for path in |' "the key ignores the root declaration"
    # No trim.
    mutant no-trim 's|^    measure_cache_trim "\$root".*$|    true|' "the cache holds 5 entries after a trim to 2"
    # An entry found is not refreshed.
    mutant no-refresh 's|^        touch "\$entry/done"$|        true|' "an entry a call had just found was taken away by the next build's trim"
    # The build's length is not reported on the log.
    mutant no-built-line 's|^    echo "measure-build-cache: built .*$|    true|' "a first build printed no built line with whole seconds"
    echo "measure build cache: 9 mutants were detected"
fi

# Run the workflow's prepare step with an incomplete entry and a real check
# holding the host lock. Preparing another slice must leave the entry alone.
prepare_respects_host_lock() (
    local workflow=$work/workflow holder attempt status=0 entry
    unset WHITEFOOT_CHECK_OWNER WHITEFOOT_CHECK_PGID WHITEFOOT_CHECK_STAGE_GROUP
    unset WHITEFOOT_TIME_BUDGET_RECORD
    export WHITEFOOT_CHECK_LOCK_DIR=$workflow/host.lock
    export MEASURE_CACHE_ROOT=$workflow/cache MEASURE_TEST_COMMIT=$one
    export RUNNER_TEMP=$workflow/tmp SCRATCH=$workflow/scratch
    export MEASURE=cache-test ARGUMENTS= PIECES= MEASURE_GUARD="$here/../ci/measure-lock.py"
    mkdir -p "$RUNNER_TEMP/base" "$RUNNER_TEMP/twin" "$workflow/candidate/measure"
    ln -s "$here/.." "$workflow/harness"
    cat > "$workflow/candidate/measure/cache-test" <<'MEASUREMENT'
set -eu
case "$MEASURE_PHASE" in
    pieces) printf 'cache\n' > "$MEASURE_ROWS" ;;
    prepare)
        . "$MEASURE_CANDIDATE/../harness/.github/measure-build-cache.sh"
        measure_tree "$MEASURE_TEST_COMMIT"
        ;;
esac
MEASUREMENT
    awk '
        /^      - name: Prepare the measurement$/ { step = 1; next }
        step && /^      - / { exit }
        step && /^        run: \|$/ { body = 1; next }
        body && /^          / { print substr($0, 11) }
    ' "$here/workflows/measure.yml" > "$workflow/prepare"
    [ -s "$workflow/prepare" ] || die "could not read the workflow prepare step"
    # Set up the entry the first side will request.
    entry=$MEASURE_CACHE_ROOT/$(cd "$RUNNER_TEMP/base" && measure_tree_key "$one")
    mkdir -p "$entry/tree"
    printf 'work in progress\n' > "$entry/tree/in-progress"

    mkfifo "$workflow/release"
    exec 9<>"$workflow/release"
    WHITEFOOT_CHECK_TIMEOUT=120 perl "$here/run-check.pl" compiler/build \
        bash -c ': > "$1"; read -r _ <&9' bash "$workflow/ready" > "$workflow/holder.log" 2>&1 &
    holder=$!
    trap 'printf "release\n" >&9; wait "$holder" || :' EXIT
    for ((attempt = 0; attempt < 3000; attempt++)); do
        [ ! -e "$workflow/ready" ] || break
        sleep 0.02
    done
    [ -e "$workflow/ready" ] && [ "$(cat "$WHITEFOOT_CHECK_LOCK_DIR/pid")" = "$holder" ] ||
        die "the check did not acquire its lock: $(cat "$workflow/holder.log")"

    (cd "$workflow" && bash prepare) > "$workflow/prepare.log" 2>&1 || status=$?
    [ -f "$entry/tree/in-progress" ] || die "prepare replaced an incomplete cache entry while a check owned the host lock"
    [ "$status" -ne 0 ] || die "prepare succeeded while a check owned the host lock"
    grep -Fq "$WHITEFOOT_CHECK_LOCK_DIR" "$workflow/prepare.log" ||
        die "prepare failed without identifying the host lock: $(cat "$workflow/prepare.log")"

    touch -t 202001010000 "$entry/done" "$workflow/original-done"
    status=0
    (cd "$workflow" && bash prepare) > "$workflow/prepare.log" 2>&1 || status=$?
    [ -f "$entry/done" ] || die "blocked prepare removed the completion marker"
    [[ ! "$entry/done" -nt "$workflow/original-done" && ! "$workflow/original-done" -nt "$entry/done" ]] ||
        die "blocked prepare changed the completion marker's timestamp"
    [ "$status" -ne 0 ] || die "prepare used a completed entry while a check owned the host lock"
)

if [ -z "${TEST_HELPER:-}" ] && [ "$(uname -s)" = Linux ]; then
    prepare_respects_host_lock
fi
