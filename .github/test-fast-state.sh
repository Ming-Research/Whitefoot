#!/usr/bin/env bash
# Exercise .github/fast-state.sh without cargo: a work's first run clones
# main's directory (and stops, saying why, where the file system cannot clone,
# without leaving a directory behind), a later run moves its sources to the new commit and
# keeps the files that did not change, two runs of one work take turns, a
# work's number is digits, and `clean` removes only what no run used for a day
# and no run holds. The builds and runs happen in the box, at one path, with
# rustc's cache on, and a machine where bubblewrap cannot make the box stops
# the run with its reason. The cargo settings of the fast builds (the profile
# and the crate's own ThinLTO off) are in one file beside the script,
# fast-cargo.toml, which `cargo-args` gives to cargo as its arguments, one to a
# line; a run with no such file stops, saying where it looked, and the fast
# workflow carries none of them itself; `select`
# builds only the test programs that hold the named tests; `clear` keeps what
# the jobs keep in the runner's checkout. A stand-in for bwrap, first on the
# path, records how it was called and runs the command where the box would
# put it; where the real bwrap can make a box on this machine, the test runs
# one real box as well. A stand-in for cp records how it was called and fails a
# clone as CLONE_SAYS tells it, since the directory the test runs in may not
# be on a file system that clones. The script runs on hosted Linux runners, with
# util-linux's flock; elsewhere, as on macOS, there is nothing to check.
# The test never sleeps for a set time: it waits on the locks themselves,
# with `flock -n` for a lock given back and /proc/locks for a run blocked on
# one, so that it takes about as long as the script's own runs.
set -euo pipefail
# A command that exits non-zero is named, with its line, because a stopped test would otherwise show only that it stopped;
# some commands of the test are meant to fail, and the test goes on after them.
trap 'echo "test-fast-state: line $LINENO exited non-zero: $BASH_COMMAND" >&2' ERR
set -o errtrace
if [ "$(uname -s)" != Linux ] || ! command -v flock > /dev/null; then
    echo "test-fast-state: not Linux with flock, nothing checked"
    exit 0
fi
script=$(cd -- "$(dirname -- "$0")" && pwd)/fast-state.sh
settings=$(dirname "$script")/fast-cargo.toml
work=$(mktemp -d "${TMPDIR:-/tmp}/whitefoot-fast-state.XXXXXX")
# The CI job's own runner directory and environment file stay out of reach:
# each run of the script below is given a job's own (job).
unset RUNNER_TEMP GITHUB_ENV
real_bwrap=$(command -v bwrap || :)
export HOME=$work/home
mkdir -p "$HOME" "$work/jobs" "$work/bin"
root=$HOME/fast-state/Whitefoot
waiting=

# The stand-in for bwrap. Asked whether it can make a box, it answers as
# BWRAP_SAYS tells it: yes where empty, or no with those words. Asked to run a
# command in a box, it appends its arguments and the fast builds' settings it
# was given to $WORK_LOG and runs the command in the directory the box would
# show, the bound directory itself.
cat > "$work/bin/bwrap" <<'STANDIN'
#!/usr/bin/env bash
if [ "$*" = "--dev-bind / / -- true" ]; then
    if [ -n "${BWRAP_SAYS:-}" ]; then echo "$BWRAP_SAYS" >&2; exit 1; fi
    exit 0
fi
from= to= here=
while [ "$1" != -- ]; do
    case $1 in
    --bind) from=$2 to=$3; shift 3 ;;
    --dev-bind) shift 3 ;;
    --chdir) here=$2; shift 2 ;;
    *) echo "bwrap stand-in: unexpected $1" >&2; exit 2 ;;
    esac
done
shift
echo "bind $from $to chdir $here target ${CARGO_TARGET_DIR:-} incremental ${CARGO_INCREMENTAL:-}" \
    "lto ${CARGO_PROFILE_GATE_LTO-unset} run $*" >> "$WORK_LOG"
cd "$from${here#"$to"}"
exec "$@"
STANDIN
chmod +x "$work/bin/bwrap"
export PATH="$work/bin:$PATH" WORK_LOG=$work/bwrap.log

# The stand-in for cp. It records its arguments in $CP_LOG. Asked for a clone
# (--reflink=always) while CLONE_SAYS is set, it leaves a part of the copy at
# the destination and fails with those words, as cp does where the file system
# cannot clone; otherwise it copies with the real
# cp, which clones where it can and copies where it cannot, since the
# directory the test runs in may not be on a file system that clones.
REAL_CP=$(command -v cp)
export REAL_CP
cat > "$work/bin/cp" <<'STANDIN'
#!/usr/bin/env bash
echo "$*" >> "$CP_LOG"
args=()
clone=
for arg in "$@"; do
    case $arg in
    --reflink=always) clone=1; args+=(--reflink=auto) ;;
    *) args+=("$arg") ;;
    esac
done
if [ -n "$clone" ] && [ -n "${CLONE_SAYS:-}" ]; then
    mkdir -p "${!#}"
    echo partial > "${!#}/partial"
    echo "$CLONE_SAYS" >&2
    exit 1
fi
exec "$REAL_CP" "${args[@]}"
STANDIN
chmod +x "$work/bin/cp"
export CP_LOG=$work/cp.log
: > "$CP_LOG"

# Runs fast-state.sh as the job $1. Each job has its own runner directory and
# environment file, as each job on a runner has.
job() {
    local name=$1
    shift
    mkdir -p "$work/jobs/$name"
    RUNNER_TEMP=$work/jobs/$name GITHUB_ENV=$work/jobs/$name/env bash "$script" "$@"
}

# Waits, for at most one minute, until no process holds the lock file $1.
free() {
    for _ in $(seq 1200); do
        flock -n "$1" true && return 0
        sleep 0.05
    done
    echo "the lock $1 was not given back" >&2
    return 1
}

# Waits, for at most one minute, until a process is blocked on the lock file
# $1. /proc/locks lists such a process under the lock's holder, as a line that
# starts "->" and names the file's inode.
blocked() {
    local inode
    inode=$(stat -c %i "$1")
    for _ in $(seq 1200); do
        grep -q -e "-> FLOCK .*:$inode " /proc/locks && return 0
        sleep 0.05
    done
    echo "no run is blocked on the lock $1" >&2
    return 1
}

# The job $1 gives back its lock, and the test waits until the lock of the
# work $2 is free.
release() {
    job "$1" release
    free "$root/$2.lock"
}

# On a runner, the end of a job ends the process that holds its lock. Here
# the test gives back every lock a run still holds, and waits for it, before
# it removes the directory that the process watches.
cleanup() {
    exec 8>&-
    if [ -n "$waiting" ]; then kill "$waiting" 2> /dev/null || :; fi
    for dir in "$work"/jobs/*/; do
        if [ -d "$dir" ]; then touch "$dir/fast-state-release"; fi
    done
    for lock in "$root"/*.lock; do
        if [ -e "$lock" ]; then free "$lock" || :; fi
    done
    rm -rf "$work"
}
trap cleanup EXIT

git init --quiet "$work/checkout"
cd "$work/checkout"
git config user.email test@example.invalid
git config user.name test
echo one > kept
echo one > changed
git add kept changed
git commit --quiet -m one
first=$(git rev-parse HEAD)

# Main's build, as `refresh` leaves it.
mkdir -p "$root/main/target"
git clone --quiet "$work/checkout" "$root/main/src"
echo built > "$root/main/target/built"

job first take 205 "$work/checkout" > /dev/null
test "$(cat "$root/205/target/built")" = built
test "$(git -C "$root/205/src" rev-parse HEAD)" = "$first"
grep -qx "FAST_STATE=$root/205" "$work/jobs/first/env"
# The seed is a clone of main's directory, never a copy that falls back
# silently.
grep -qF -e "--reflink=always $root/main $root/205.new" "$CP_LOG"
if grep -qF -e "--reflink=auto" "$CP_LOG"; then
    echo "the seed was copied with a fallback to a plain copy" >&2
    exit 1
fi
# Cargo's target is the one the box shows, at the box's path.
grep -qx "CARGO_TARGET_DIR=$root/box/target" "$work/jobs/first/env"
test -d "$root/box"
if flock -n "$root/205.lock" true; then
    echo "a taken work's lock was free" >&2
    exit 1
fi
release first 205

# Where the file system cannot clone, the run stops and says why, and leaves no
# directory behind, not even a part of main's, and gives the lock back.
status=0
said=$(export CLONE_SAYS="cp: failed to clone: Operation not supported"; job clonefail take 207 "$work/checkout" 2>&1) \
    || status=$?
test "$status" -ne 0
grep -q "could not be cloned" <<< "$said"
grep -q "cp: failed to clone: Operation not supported" <<< "$said"
test ! -e "$root/207"
test ! -e "$root/207.new"
release clonefail 207

# The next commit: only the changed file is written again, and what the last
# run left in the sources is gone.
touch -t 202001010000 "$root/205/src/kept"
echo left > "$root/205/src/left"
echo two > changed
git commit --quiet -am two
second=$(git rev-parse HEAD)
job next take 205 "$work/checkout" > /dev/null
test "$(git -C "$root/205/src" rev-parse HEAD)" = "$second"
test "$(cat "$root/205/src/changed")" = two
test -z "$(find "$root/205/src/kept" -newer "$root/205/src/changed")"
test -n "$(find "$root/205/src/kept" -mmin +1440)"
test ! -e "$root/205/src/left"

# A second run of the work waits for the first. It is blocked on the work's
# lock, and while the test runs a person's run, which has no work number, the
# second run does not go on. Once the first run gives the lock back, the
# second run goes on and holds the lock.
job waiting take 205 "$work/checkout" > /dev/null &
waiting=$!
blocked "$root/205.lock"

job manual take "" "$work/checkout" > /dev/null
test -d "$root/manual/src/.git"
release manual manual

kill -0 "$waiting"
test ! -s "$work/jobs/waiting/env"
job next release
wait "$waiting"
waiting=
if flock -n "$root/205.lock" true; then
    echo "the run that waited does not hold the work's lock" >&2
    exit 1
fi
grep -qx "FAST_STATE=$root/205" "$work/jobs/waiting/env"
release waiting 205

# A stand-in for cargo, which says how it was called and builds nothing.
cat > "$work/bin/cargo" <<'STANDIN'
#!/usr/bin/env bash
echo "cargo $*" >> "$CARGO_LOG"
STANDIN
chmod +x "$work/bin/cargo"
export CARGO_LOG=$work/cargo.log

# The fast builds' cargo settings are in one file beside the script, which
# `cargo-args` gives as the arguments cargo takes, one to a line: the profile
# and the file itself, by its absolute path. The file, not the environment,
# turns the crate's own ThinLTO off, and it is the only place that says so.
test "$(bash "$script" cargo-args)" = "--profile
gate
--config
$settings"
grep -qx 'lto = "off"' "$settings"
grep -qx '\[profile.gate\]' "$settings"
if grep -q -e CARGO_PROFILE_GATE_LTO "$script" "$(dirname "$script")/workflows/fast.yml"; then
    echo "the fast builds' ThinLTO setting is also written outside the settings file" >&2
    exit 1
fi
if grep -q -e '--profile gate' "$(dirname "$script")/workflows/fast.yml"; then
    echo "fast.yml spells the cargo profile itself, not through cargo-args" >&2
    exit 1
fi
# A script with no settings file beside it stops, naming where it looked, and
# builds nothing.
mkdir -p "$work/nofile"
cp "$script" "$work/nofile/fast-state.sh"
status=0
said=$(bash "$work/nofile/fast-state.sh" cargo-args 2>&1) || status=$?
test "$status" -ne 0
grep -qF "$work/nofile/fast-cargo.toml" <<< "$said"
: > "$CARGO_LOG"
status=0
said=$(FAST_STATE=$root/205 bash "$work/nofile/fast-state.sh" build --lib 2>&1) || status=$?
test "$status" -ne 0
grep -qF "$work/nofile/fast-cargo.toml" <<< "$said"
test ! -s "$CARGO_LOG"

# The box: a command runs from the place in the work's directory the caller
# stands in, seen at the box's path, with the cache on and no cargo profile
# setting in the environment.
: > "$WORK_LOG"
here=$(cd "$root/205/src" && FAST_STATE=$root/205 bash "$script" box pwd)
test "$here" = "$root/205/src"
grep -qxF "bind $root/205 $root/box chdir $root/box/src target $root/box/target incremental 1 lto unset run pwd" "$WORK_LOG"

# `build` builds in the box the programs it is given, and none where it is
# given none.
: > "$WORK_LOG"
: > "$CARGO_LOG"
FAST_STATE=$root/205 bash "$script" build --lib --test=corpus > /dev/null
grep -qxF "cargo test --manifest-path compiler/Cargo.toml --profile gate --config $settings --lib --test=corpus --no-run --locked --offline" "$CARGO_LOG"
grep -qF "bind $root/205 $root/box chdir $root/box/src target $root/box/target incremental 1 lto unset run cargo test" "$WORK_LOG"
: > "$CARGO_LOG"
FAST_STATE=$root/205 bash "$script" build | grep -q "nothing is built"
test ! -s "$CARGO_LOG"

# `refresh` builds every test program of main's directory in the box.
: > "$WORK_LOG"
: > "$CARGO_LOG"
job refresh refresh "$work/checkout" > /dev/null
test "$(git -C "$root/main/src" rev-parse HEAD)" = "$second"
grep -qxF "cargo test --manifest-path compiler/Cargo.toml --profile gate --config $settings --lib --bins --test * --no-run --locked --offline" "$CARGO_LOG"
grep -qF "bind $root/main $root/box chdir $root/box/src target $root/box/target incremental 1 lto unset" "$WORK_LOG"

# Where bubblewrap cannot make the box, `take` and `refresh` stop and say why,
# before they take a lock or touch a directory.
for step in "take 206" refresh; do
    status=0
    # shellcheck disable=SC2086
    said=$(export BWRAP_SAYS="bwrap: setting up uid map: Permission denied"; job nobox $step "$work/checkout" 2>&1) \
        || status=$?
    test "$status" -ne 0
    grep -q "bubblewrap cannot make the box" <<< "$said"
    grep -q "setting up uid map: Permission denied" <<< "$said"
done
test ! -e "$root/206"
test ! -e "$root/206.lock"

# Where the real bwrap can make a box here, a command in it sees the work's
# sources at the box's path.
if [ -n "$real_bwrap" ] && "$real_bwrap" --dev-bind / / -- true 2> /dev/null; then
    mkdir -p "$work/real"
    ln -s "$real_bwrap" "$work/real/bwrap"
    seen=$(cd "$root/205/src" && PATH="$work/real:$PATH" FAST_STATE=$root/205 bash "$script" box sh -c 'pwd; cat changed')
    test "$seen" = "$root/box/src
two"
else
    echo "test-fast-state: bwrap cannot make a box on this machine, so no real box was checked"
fi

# `select`: the programs whose top modules begin the names, or whose roots
# hold a named test of their own at the top, the corpus test for named cases,
# and nothing for a name no root can hold.
mkdir -p "$work/select/compiler/src/bin" "$work/select/compiler/tests"
printf 'mod backend;\npub mod spec_identity {\n}\n#[cfg(test)]\nmod native_test_support;\n#[test]\nfn at_the_root() {}\n' \
    > "$work/select/compiler/src/lib.rs"
printf '#[cfg(test)]\nmod tests {\n    mod inner;\n    #[test]\n    fn nested() {}\n}\nmod runtime_frames;\n' \
    > "$work/select/compiler/src/bin/whitefootc.rs"
printf 'mod conformance {\n    mod adapter;\n}\nmod programs {\n}\n#[test]\npub fn corpus_root_test<T>() {}\n' \
    > "$work/select/compiler/tests/corpus.rs"
selected() {
    printf '%s\n' "$1" | sed '/^$/d' > "$work/select/names"
    printf '%s' "$2" > "$work/select/cases"
    (cd "$work/select" && bash "$script" select names cases 2> "$work/select/said" | tr '\n' ' ')
}
test "$(selected "backend::tests::one" "")" = "--lib "
test "$(selected "programs::wfgrep::two
conformance::adapter::walk" "")" = "--test=corpus "
test "$(selected "runtime_frames::probed
tests::one
backend::x::y" "")" = "--bin=whitefootc --lib "
test "$(selected "" "case-one
")" = "--test=corpus "
test "$(selected "inner::x
nothing::y" "")" = ""
grep -q "nothing::y begins with, so none holds it" "$work/select/said"
test "$(selected "" "")" = ""
# A test that stands in a root file is named by its function alone.
test "$(selected "at_the_root" "")" = "--lib "
test "$(selected "corpus_root_test" "")" = "--test=corpus "
test "$(selected "nested
tests" "")" = ""

# `select` reads the entries named too: the corpus test holds the ledger test.
printf '' > "$work/select/names"
printf '' > "$work/select/cases"
printf 'entry-one\n' > "$work/select/ledger"
test "$(cd "$work/select" && bash "$script" select names cases ledger 2> /dev/null | tr '\n' ' ')" = "--test=corpus "
printf '' > "$work/select/ledger"
test "$(cd "$work/select" && bash "$script" select names cases ledger 2> /dev/null | tr '\n' ' ')" = ""

# `names` sorts what was named into tests, conformance cases and ledger
# entries, skips a listed whole walk with the part to name instead, and refuses
# a case or an entry for a commit whose corpus or ledger test does not read the
# names named. The list is given as a file of its own, as main's copy is, so a
# tree that has no list is held to it too.
mkdir -p "$work/names/compiler/tests/conformance/adapter" "$work/names/out"
printf 'const CASES: &str = "WHITEFOOT_CONFORMANCE_CASES";\n' > "$work/names/compiler/tests/conformance/adapter.rs"
printf 'const ENTRIES: &str = "WHITEFOOT_LEDGER_ENTRIES";\n' > "$work/names/compiler/tests/conformance/adapter/ledger.rs"
printf '%s\n' \
    "# a comment names no test: backend::tests::commented	conformance/<id>	walks nothing" \
    "" \
    "conformance::adapter::walk_everything	conformance/<id>	walks every conformance case" \
    "conformance::adapter::ledger::walk_the_ledger	ledger/<id>	walks every entry of the verdict ledger" \
    "driver::tests::all_of_them	-	checks every conformance case with the new checker's recordings" \
    > "$work/names/walks"
printf '%s\n' \
    "backend::tests::one" \
    "  conformance/case-one  " \
    "ledger/entry-one" \
    "conformance::adapter::walk_everything" \
    "conformance::adapter::ledger::walk_the_ledger" \
    "driver::tests::all_of_them" \
    "backend::tests::commented" \
    "not a name!" \
    "driver::no_such_test!" \
    "conformance/Not-Lowercase" \
    > "$work/names/given"
(cd "$work/names" && bash "$script" names given walks out > said)
test "$(cat "$work/names/out/names")" = "backend::tests::one
backend::tests::commented"
test "$(cat "$work/names/out/cases")" = "case-one"
test "$(cat "$work/names/out/ledger")" = "entry-one"
test "$(cat "$work/names/out/named")" = "backend::tests::one
conformance/case-one
ledger/entry-one
backend::tests::commented"
test "$(cut -f1 "$work/names/out/skipped")" = "conformance::adapter::walk_everything
conformance::adapter::ledger::walk_the_ledger
driver::tests::all_of_them"
test ! -s "$work/names/out/refused"
grep -qF "walks every conformance case; name conformance/<id> for the part you changed; the full check runs the whole walk" \
    "$work/names/out/skipped"
grep -qF "walks every entry of the verdict ledger; name ledger/<id> for the part you changed" "$work/names/out/skipped"
grep -qF "checks every conformance case with the new checker's recordings and has no part to name; the full check runs it" \
    "$work/names/out/skipped"
grep -qF "Skipped, not run: conformance::adapter::walk_everything: " "$work/names/said"
grep -q "No test is named not a name!" "$work/names/said"
grep -q "No test is named driver::no_such_test!" "$work/names/said"
grep -q "No test is named conformance/Not-Lowercase" "$work/names/said"
test ! -e "$work/names/.github"

# A commit older than the names' naming has a corpus test and a ledger test that
# would walk the whole corpus and the whole ledger: a case and an entry are
# refused, a test is not.
mkdir -p "$work/old/compiler/tests/conformance/adapter" "$work/old/out"
printf 'fn the_corpus_test() {}\n' > "$work/old/compiler/tests/conformance/adapter.rs"
printf 'fn the_ledger_test() {}\n' > "$work/old/compiler/tests/conformance/adapter/ledger.rs"
printf '%s\n' "ledger/entry-one" "conformance/case-one" "backend::tests::one" > "$work/old/given"
(cd "$work/old" && bash "$script" names given "$work/names/walks" out > said)
test ! -s "$work/old/out/ledger"
grep -q "^ledger/entry-one	this commit predates ledger/<id> naming" "$work/old/out/refused"
test ! -s "$work/old/out/cases"
grep -q "^conformance/case-one" "$work/old/out/refused"
grep -qF "predates conformance/<id> naming" "$work/old/out/refused"
test "$(cat "$work/old/out/names")" = "backend::tests::one"
# A tree with no ledger test file at all is as old.
rm "$work/old/compiler/tests/conformance/adapter/ledger.rs"
(cd "$work/old" && bash "$script" names given "$work/names/walks" out > said)
test ! -s "$work/old/out/ledger"
test "$(wc -l < "$work/old/out/refused" | tr -d ' ')" = 2

# Every name on the list of whole walks is a test of this repository's own
# sources, at the module its name says, and the list opens by naming its
# decision; a name no test has makes the check fail.
repository=$(cd "$(dirname "$script")/.." && pwd)
list_names_exist() {
    local list=$1 root=$2 bad=0 line name function parent
    while IFS= read -r line; do
        case $line in '#'* | '') continue ;; esac
        name=${line%%$'\t'*}
        function=${name##*::}
        # The module the function stands in, which an inline `tests` module is
        # not a file of: the last segment of the path before it that is not `tests`.
        parent=${name%::*}
        while [ "${parent##*::}" = tests ] && [ "$parent" != tests ]; do parent=${parent%::*}; done
        parent=${parent##*::}
        if [ "$name" = "$function" ] || [ "$(awk -F '\t' '{ print NF }' <<< "$line")" -ne 3 ]; then
            echo "the whole-walk list has a line that is not a full test name with its part and what it walks: $line" >&2
            bad=1
            continue
        fi
        if ! grep -rwl "fn $function" "$root/compiler/src" "$root/compiler/tests" 2> /dev/null \
            | grep -qE "/$parent(\.rs|/)"; then
            echo "the whole-walk list names $name, which no test of the sources is" >&2
            bad=1
        fi
    done < "$list"
    return "$bad"
}
head -1 "$repository/.github/fast-whole-walks.txt" | grep -q "fast-checks-never-run-a-whole-walk"
list_names_exist "$repository/.github/fast-whole-walks.txt" "$repository"
printf '%s\n' "conformance::adapter::there_is_no_such_test	conformance/<id>	walks nothing" > "$work/bogus-walks"
if list_names_exist "$work/bogus-walks" "$repository" 2> /dev/null; then
    echo "a name no test has was taken for a test of the sources" >&2
    exit 1
fi
printf '%s\n' "conformance::adapter::the_corpus_reaches_its_declared_verdict_through_the_ordinary_compiler_path" > "$work/bogus-walks"
if list_names_exist "$work/bogus-walks" "$repository" 2> /dev/null; then
    echo "a line with no part and no walk was taken for a whole-walk line" >&2
    exit 1
fi

# `clear` removes what the last job left in the runner's checkout but for
# `compiler/target` and `compiler/.scratch`, which the jobs keep.
git init --quiet "$work/runner"
(
    cd "$work/runner"
    git config user.email test@example.invalid
    git config user.name test
    echo kept > tracked
    git add tracked
    git commit --quiet -m one
    mkdir -p compiler/target compiler/.scratch/completion-test compiler/other
    echo built > compiler/target/built
    echo program > compiler/.scratch/completion-test/program
    echo left > compiler/other/left
    echo left > left
    bash "$script" clear
)
test -e "$work/runner/compiler/target/built"
test -e "$work/runner/compiler/.scratch/completion-test/program"
test ! -e "$work/runner/compiler/other"
test ! -e "$work/runner/left"
test -e "$work/runner/tracked"

status=0
job escape take ../escape "$work/checkout" > /dev/null 2>&1 || status=$?
test "$status" -ne 0
test ! -e "$root/../escape"

# Unused for a day and free: removed. Recent, held, main's or the box: kept.
# The test holds the lock of 302 itself, on a descriptor of its own.
mkdir -p "$root/301" "$root/302"
touch -t 202001010000 "$root/205/used" "$root/301/used" "$root/302/used" "$root/main/used" "$root/box"
exec 8> "$root/302.lock"
flock -n 8
bash "$script" clean > /dev/null
exec 8>&-
test ! -e "$root/205"
test ! -e "$root/301"
test -d "$root/302"
test -d "$root/manual"
test -d "$root/main"
test -d "$root/box"

# The two waits give up at their bound, with their message. A lock given back,
# or a run seen blocked, at a later poll still passes. Stand-ins count the
# polls, so each case takes no time and its count is the bound itself.
(
    lock=$work/waits.lock
    : > "$lock"
    flocks=0 sleeps=0 greps=0 late=0
    sleep() { sleeps=$((sleeps + 1)); }
    flock() { flocks=$((flocks + 1)); [ "$flocks" -gt "$late" ]; }

    late=100000
    status=0
    free "$lock" 2> "$work/waits.log" || status=$?
    test "$status" -eq 1
    grep -Fqx "the lock $lock was not given back" "$work/waits.log"
    test "$flocks" -eq 1200
    test "$sleeps" -eq 1200

    flocks=0 sleeps=0 late=599
    free "$lock"
    test "$flocks" -eq 600
    test "$sleeps" -eq 599

    # The stand-in for grep is set only for the two calls of blocked, since
    # the checks below read their output with grep.
    grep() { greps=$((greps + 1)); [ "$greps" -gt "$late" ]; }
    greps=0 sleeps=0 late=100000
    status=0
    blocked "$lock" 2> "$work/waits.log" || status=$?
    test "$status" -eq 1
    test "$greps" -eq 1200
    test "$sleeps" -eq 1200
    unset -f grep
    grep -Fqx "no run is blocked on the lock $lock" "$work/waits.log"

    grep() { greps=$((greps + 1)); [ "$greps" -gt "$late" ]; }
    greps=0 sleeps=0 late=599
    blocked "$lock"
    test "$greps" -eq 600
    test "$sleeps" -eq 599
    unset -f grep
)
echo "test-fast-state: ok"
