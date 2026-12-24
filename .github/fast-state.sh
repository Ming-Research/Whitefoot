#!/usr/bin/env bash
# The fast workflow's test selection, and the build a self-hosted runner kept for
# each work of the wf-agents engine, where every runner ran as one user with one
# home. The workflow runs on hosted runners and calls `names`, `select` and
# `cargo-args`.
#
#   fast-state.sh take WORK CHECKOUT
#   fast-state.sh release
#   fast-state.sh names GIVEN WALKS OUTDIR
#   fast-state.sh select NAMES CASES [LEDGER]
#   fast-state.sh build [SELECTION...]
#   fast-state.sh cargo-args
#   fast-state.sh box COMMAND...
#   fast-state.sh refresh CHECKOUT
#   fast-state.sh clear
#   fast-state.sh clean
#
# A work's state is the directory $HOME/fast-state/Whitefoot/<work>/, or
# .../manual/ where WORK is empty (a run a person asked for). It holds `src`,
# a clone of the repository at the commit to test, and `target`, cargo's
# target directory. `src` moves to a new commit by git, which rewrites only the
# files that changed, so cargo sees only those as newer than its build.
#
# Every build and every run of the tests happens in a box (bubblewrap), in
# which the directory of the work, or main's, is seen at one path,
# $HOME/fast-state/Whitefoot/box, whichever it is. rustc's cache of a crate
# and cargo's records of a build are good only at the path they were made at,
# and a compiled test reads the files of the checkout it was built in. Seen at
# one path, a work's first run, which starts from a clone of main's directory,
# compiles only what the work changed, and not the whole crate again. The box
# is a mount of the directory over that path, seen only by the processes in
# it; outside it the path is an empty directory. Where bubblewrap cannot make
# the box, `take` and `refresh` stop and say why: a build outside the box would
# throw away main's cache without a word.
#
# In the box the build keeps rustc's incremental cache (CARGO_INCREMENTAL=1,
# which GitHub's CI=true would turn off). The cache makes a one-line change
# compile again only what it reaches. The profile and every other setting of
# the fast builds' crate are in one file beside this script, fast-cargo.toml,
# which `cargo-args` gives to cargo; the fast workflow on either machine and
# the measurement `fast-check` read the settings only from it, so a change to
# that file is the whole change to what the fast check builds. Both the cache
# and the file belong to the fast workflow alone: the gate and every other
# check build the `gate` profile as its file says. The measurements are in
# research/investigations/test-economy/fast-check.md.
#
# `take` holds the lock <dir>.lock until `release` or the end of the job (the
# runner ends a job's processes when the job ends), so two runs of one work
# at once take turns; it makes the directory on a work's first run, as a clone
# (by the file system, copy on write) of .../main/, which `refresh` keeps at
# main's last commit, and where the file system cannot clone it stops and says
# so, leaving no directory, as it does where bubblewrap cannot make the box; it
# moves `src` to the commit CHECKOUT holds, marks the directory used, and gives the job
# FAST_STATE (the directory) and CARGO_TARGET_DIR (the target as the box shows
# it). `select` names the test programs that hold the named tests (below).
# `names` reads what the agent named (below). `build` builds those programs in the box, and `box` runs a command there,
# from the place in the work's directory the step stands in. `refresh` moves
# .../main/ to main's commit under its lock and builds every test program
# there, so that a work's first run finds main's build of every unit fresh but
# those it changed. `clear` clears the runner's own checkout for the next job,
# but for what the jobs keep in it. `clean` removes each work's directory that
# no run has used for 24 hours, where no run holds it.
#
# Builds take at most CARGO_BUILD_JOBS jobs where the runner's service sets it:
# cargo reads it, and nothing here names a number of jobs.
set -euo pipefail

root="$HOME/fast-state/Whitefoot"
# The one path at which a build sees the directory it works in.
box="$root/box"
# A directory unused this long is removed, in minutes.
unused_minutes=1440

# Stops, saying why, where bubblewrap cannot make a box on this machine.
can_box() {
    local said
    if ! said=$(bwrap --dev-bind / / -- true 2>&1); then
        echo "::error::bubblewrap cannot make the box the fast builds run in on this machine (bwrap must be" \
            "installed and allowed to make a user namespace): ${said:-bwrap failed and said nothing}"
        return 1
    fi
}

# Runs a command in the box of the directory $1, from the place in it the
# caller stands in, with the fast builds' settings.
in_box() {
    local dir=$1 here
    shift
    case $PWD in
    "$dir") here=$box ;;
    "$dir"/*) here=$box${PWD#"$dir"} ;;
    *) here=$PWD ;;
    esac
    mkdir -p "$box"
    CARGO_TARGET_DIR="$box/target" CARGO_INCREMENTAL=1 \
        bwrap --dev-bind / / --bind "$dir" "$box" --chdir "$here" -- "$@"
}

# The cargo arguments of the fast builds, one to a line: the profile and the
# settings file beside this script, by its absolute path. A script with no such
# file stops, saying where it looked.
cargo_args() {
    local file
    file=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)/fast-cargo.toml
    if [ ! -f "$file" ]; then
        echo "::error::The fast builds' cargo settings file $file does not exist, so no build is made: it is" \
            "copied beside the script wherever the script is copied" >&2
        return 1
    fi
    printf '%s\n' --profile gate --config "$file"
}

# The build of test programs in the box of the directory $1, from its `src`.
build_tests() {
    local dir=$1 args
    shift
    mapfile -t args < <(cargo_args)
    [ ${#args[@]} -gt 0 ] || return 1
    (cd "$dir/src" && in_box "$dir" cargo test --manifest-path compiler/Cargo.toml "${args[@]}" "$@" \
        --no-run --locked --offline)
}

# Whether the root file $1 of a test program can hold the test named $2. A
# test in a module is named from a module declared at the top of the root
# file; a test that stands in the root file itself is named by its function
# alone, which the root file declares at its top.
holds() {
    local file=$1 name=$2
    if [[ $name == *::* ]]; then
        grep -qxF -- "${name%%::*}" <<< "$(sed -nE 's/^(pub(\([a-z]+\))? )?mod ([A-Za-z_][A-Za-z0-9_]*) *[;{].*$/\3/p' "$file")"
    else
        grep -qxF -- "$name" <<< "$(sed -nE 's/^(pub(\([a-z]+\))? )?(async )?fn ([A-Za-z_][A-Za-z0-9_]*) *[(<].*$/\4/p' "$file")"
    fi
}

# Moves the clone in $1/src to the commit the checkout $2 holds.
sync_source() {
    local dir=$1 checkout=$2 commit
    commit=$(git -C "$checkout" rev-parse HEAD)
    if [ ! -d "$dir/src/.git" ]; then
        rm -rf "$dir/src"
        git clone --quiet --no-checkout "$checkout" "$dir/src"
    fi
    git -C "$dir/src" fetch --quiet --no-tags "$checkout" HEAD
    test "$(git -C "$dir/src" rev-parse FETCH_HEAD)" = "$commit"
    # A forced checkout writes again each file whose times or inode differ
    # from what the index recorded, as after a copy from main or a touch, and
    # cargo would then see it as newer than its build. The refresh reads those
    # files and records them as they are where their content is the same, so
    # the checkout writes only the files the commit changes.
    git -C "$dir/src" update-index -q --refresh > /dev/null || :
    git -C "$dir/src" checkout --quiet --force --detach "$commit"
    git -C "$dir/src" clean -ffdxq
    echo "$dir/src is at $commit"
}

case ${1:-} in
take)
    [ $# -eq 3 ] || { echo "usage: fast-state.sh take WORK CHECKOUT" >&2; exit 2; }
    work=${2:-manual}
    if [ "$work" != manual ] && ! [[ $work =~ ^[0-9]+$ ]]; then
        echo "::error::The work's number is digits, not $work"
        exit 1
    fi
    can_box
    dir="$root/$work"
    mkdir -p "$root" "$box"
    held="$RUNNER_TEMP/fast-state-held"
    rm -f "$held" "$RUNNER_TEMP/fast-state-release"
    echo "Waiting for $dir.lock"
    # Held by a process of its own, which outlives this step.
    nohup flock "$dir.lock" sh -c 'touch "$1"; while [ ! -e "$2" ]; do sleep 0.2; done' \
        sh "$held" "$RUNNER_TEMP/fast-state-release" > /dev/null 2>&1 &
    while [ ! -e "$held" ]; do sleep 0.2; done
    if [ ! -d "$dir/src/.git" ]; then
        rm -rf "$dir" "$dir.new"
        if [ -d "$root/main/src/.git" ]; then
            echo "Seeding $dir from $root/main"
            # Every file is a clone of the file system's (copy on write): the
            # two share the disk's blocks until one writes. Where the file
            # system cannot clone, the run stops and says so: a plain copy
            # would write main's whole directory, 1.8 GB, in the time and on
            # the disk the clones are there to save, without a word.
            if ! said=$(flock -s "$root/main.lock" cp -a --reflink=always "$root/main" "$dir.new" 2>&1); then
                rm -rf "$dir.new"
                echo "::error::$root/main could not be cloned to $dir.new (a work's directory is made by cloning" \
                    "main's, so the file system must clone files, as Btrfs does): ${said:-cp failed and said nothing}"
                exit 1
            fi
        else
            echo "$root/main holds no build yet: this run builds from nothing"
            mkdir -p "$dir.new"
        fi
        mv "$dir.new" "$dir"
    fi
    sync_source "$dir" "$3"
    touch "$dir/used"
    du -sh "$dir/target" 2>/dev/null || true
    {
        echo "FAST_STATE=$dir"
        echo "CARGO_TARGET_DIR=$box/target"
    } >> "$GITHUB_ENV"
    ;;
release)
    touch "$RUNNER_TEMP/fast-state-release"
    ;;
names)
    # What the agent named, read from the sources in the current directory,
    # the checkout at the commit to test, and sorted into the files of OUTDIR
    # (each a name a line): `names`, the tests, each the form of a libtest name,
    # words of letters, digits and `_` joined by `::`; `cases`, the ids of the
    # conformance cases, each named `conformance/<id>`; `ledger`, the ids of the
    # ledger's entries, each named `ledger/<id>`; `named`, every name taken,
    # as given; `skipped`, a name the fast check does not run, with the reason,
    # apart by a tab: a test the file WALKS, which walks the whole corpus or the
    # whole ledger or takes long, with the part to name instead where the file
    # gives one (decision
    # `fast-checks-never-run-a-whole-walk`; WALKS is main's copy, not the
    # commit's, so that a commit older than the list is held to it too); and
    # `refused`, a name this commit cannot read, with the reason, apart by a
    # tab: a `conformance/<id>` for a commit whose corpus test does not read the
    # cases named, and a `ledger/<id>` for a commit whose ledger test does not
    # read the entries named; each would walk the whole corpus or ledger. A name
    # of the form of none of these is no test's name: it is said and taken for
    # none.
    [ $# -eq 4 ] || { echo "usage: fast-state.sh names GIVEN WALKS OUTDIR" >&2; exit 2; }
    given=$2 walks=$3 out=$4
    mkdir -p "$out"
    : > "$out/names"; : > "$out/cases"; : > "$out/ledger"; : > "$out/named"
    : > "$out/skipped"; : > "$out/refused"
    cases_reads=
    if grep -qF WHITEFOOT_CONFORMANCE_CASES compiler/tests/conformance/adapter.rs 2> /dev/null; then
        cases_reads=1
    fi
    ledger_reads=
    if grep -qF WHITEFOOT_LEDGER_ENTRIES compiler/tests/conformance/adapter/ledger.rs 2> /dev/null; then
        ledger_reads=1
    fi
    refuse() {
        printf '%s\t%s\n' "$1" "$2" >> "$out/refused"
        echo "Refused $1: $2"
    }
    skip() {
        printf '%s\t%s\n' "$1" "$2" >> "$out/skipped"
        echo "Skipped, not run: $1: $2"
    }
    while IFS= read -r n || [ -n "$n" ]; do
        n=$(sed 's/^[[:space:]]*//; s/[[:space:]]*$//' <<< "$n")
        [ -n "$n" ] || continue
        walk=$(awk -F '\t' -v name="$n" '$1 == name { print; exit }' "$walks" 2> /dev/null || :)
        if [ -n "$walk" ]; then
            IFS=$'\t' read -r _ form what <<< "$walk"
            if [ "$form" = "-" ] || [ -z "$form" ]; then
                skip "$n" "$n $what and has no part to name; the full check runs it"
            else
                skip "$n" "$n $what; name $form for the part you changed; the full check runs the whole walk"
            fi
        elif [[ $n =~ ^[A-Za-z_][A-Za-z0-9_]*(::[A-Za-z_][A-Za-z0-9_]*)*$ ]]; then
            echo "Named: $n"
            printf '%s\n' "$n" >> "$out/names"
            printf '%s\n' "$n" >> "$out/named"
        elif [[ $n =~ ^conformance/[a-z0-9][a-z0-9-]*$ ]]; then
            if [ -n "$cases_reads" ]; then
                echo "Named the case: $n"
                printf '%s\n' "${n#conformance/}" >> "$out/cases"
                printf '%s\n' "$n" >> "$out/named"
            else
                refuse "$n" "this commit predates conformance/<id> naming, so its corpus test would walk the whole corpus; merge main into the branch, or name a test instead"
            fi
        elif [[ $n =~ ^ledger/[a-z0-9][a-z0-9-]*$ ]]; then
            if [ -n "$ledger_reads" ]; then
                echo "Named the ledger entry: $n"
                printf '%s\n' "${n#ledger/}" >> "$out/ledger"
                printf '%s\n' "$n" >> "$out/named"
            else
                refuse "$n" "this commit predates ledger/<id> naming, so its ledger test would walk the whole ledger; merge main into the branch, or name a test instead"
            fi
        else
            echo "No test is named $n: a test's name is words of letters, digits and _ joined by ::, or conformance/ and a case's id, or ledger/ and a ledger entry's id"
        fi
    done < "$given"
    ;;
select)
    # The test programs that hold the named tests, one cargo argument a line,
    # read from the sources in the current directory, the checkout at the
    # commit to test. A program's root is the library (compiler/src/lib.rs), a
    # binary (compiler/src/bin/<name>.rs) or a test program under
    # compiler/tests/, and a test is in the program whose root declares, at
    # its top, the module its name begins with, or the test's function where
    # the test stands in the root itself (holds). A named conformance case is
    # a case of the corpus test, and a named ledger entry an entry of the
    # ledger test, which is in the same program. A name that no root can hold
    # is in no program: nothing is built for it, and the job says that no test
    # has it.
    [ $# -eq 3 ] || [ $# -eq 4 ] || { echo "usage: fast-state.sh select NAMES CASES [LEDGER]" >&2; exit 2; }
    names=$2 cases=$3 ledger=${4:-/dev/null}
    want=()
    while IFS= read -r name; do
        [ -n "$name" ] || continue
        found=
        if holds compiler/src/lib.rs "$name"; then
            want+=(--lib)
            found=1
        fi
        for file in compiler/src/bin/*.rs compiler/tests/*.rs; do
            [ -e "$file" ] || continue
            if holds "$file" "$name"; then
                stem=${file##*/}
                stem=${stem%.rs}
                case $file in compiler/src/bin/*) want+=("--bin=$stem") ;; *) want+=("--test=$stem") ;; esac
                found=1
            fi
        done
        [ -n "$found" ] || echo "No test program's root declares the module or the function $name begins with, so none holds it" >&2
    done < "$names"
    if [ -s "$cases" ] || [ -s "$ledger" ]; then
        want+=(--test=corpus)
    fi
    [ ${#want[@]} -eq 0 ] || printf '%s\n' "${want[@]}" | sort -u
    ;;
cargo-args)
    cargo_args
    ;;
build)
    shift
    if [ $# -eq 0 ]; then
        echo "No test program holds a named test: nothing is built"
        exit 0
    fi
    build_tests "$FAST_STATE" "$@"
    ;;
box)
    shift
    [ $# -gt 0 ] || { echo "usage: fast-state.sh box COMMAND..." >&2; exit 2; }
    [ -n "${FAST_STATE:-}" ] || { echo "::error::No work's directory was taken, so there is no box to run in" >&2; exit 1; }
    in_box "$FAST_STATE" "$@"
    ;;
refresh)
    [ $# -eq 2 ] || { echo "usage: fast-state.sh refresh CHECKOUT" >&2; exit 2; }
    can_box
    dir="$root/main"
    mkdir -p "$dir"
    exec 9> "$root/main.lock"
    flock 9
    sync_source "$dir" "$2"
    (cd "$dir/src" && cargo fetch --locked --manifest-path compiler/Cargo.toml)
    build_tests "$dir" --lib --bins --test '*'
    touch "$dir/used"
    du -sh "$dir/target"
    ;;
clear)
    # The runner's own checkout, which every job of the fast workflow on the
    # runner shares, is cleared of what the last job left, but for the two
    # builds the jobs keep in it: `compiler/target`, the job `static`'s, and
    # `compiler/.scratch`, where the job `runtime` builds the runtime's test
    # programs (COMPLETION_TMP in compiler/Makefile). Those programs belong to
    # this checkout alone, and make builds again each one older than its
    # sources, which git writes anew as it moves the checkout to a commit.
    [ $# -eq 1 ] || { echo "usage: fast-state.sh clear" >&2; exit 2; }
    git clean -ffdxq -e /compiler/target/ -e /compiler/.scratch/
    ;;
clean)
    mkdir -p "$root"
    for dir in "$root"/*/ "$root"/*.new/; do
        dir=${dir%/}
        [ -d "$dir" ] || continue
        name=${dir##*/}
        [ "$name" != main ] && [ "$name" != box ] || continue
        lock="$dir.lock"
        case $name in *.new) lock="${dir%.new}.lock" ;; esac
        if [ -e "$dir/used" ] && [ -z "$(find "$dir/used" -mmin +"$unused_minutes")" ]; then
            continue
        fi
        if [ ! -e "$dir/used" ] && [ -z "$(find "$dir" -maxdepth 0 -mmin +"$unused_minutes")" ]; then
            continue
        fi
        # A run that holds it is using it.
        if flock -n "$lock" rm -rf "$dir"; then
            echo "Removed $dir, unused for 24 hours"
        else
            echo "Kept $dir: a run holds it"
        fi
    done
    df -h "$root"
    ;;
*)
    echo "usage: fast-state.sh take WORK CHECKOUT | release | names GIVEN WALKS OUTDIR | select NAMES CASES [LEDGER] | build [SELECTION...]" \
        "| cargo-args | box COMMAND... | refresh CHECKOUT | clear | clean" >&2
    exit 2
    ;;
esac
