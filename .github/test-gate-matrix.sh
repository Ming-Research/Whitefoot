#!/bin/sh
# Check .github/gate-matrix.sh against the real Makefile inventory and against a
# stand-in inventory: which host runs parts and which runs groups whole, the
# names the final job requires, and that every job name is one a file or
# artifact may carry, and that `make check-groups` is still the list of group
# names that main's gate.yml reads when the engine checks a commit with it. It
# runs `make` for the two inventories and jq, nothing heavier. It also reads the
# seams between the Makefile, the time budgets, gate.yml and the adapter's tests
# that the part runner names, with `make` printing the commands it would run
# (the stage runner replaced by `echo`) and starting no stage.
set -eu
# The static stage of a gate job runs with the host's toolchain wait in its
# environment; the checks below name the wait themselves.
unset TOOLCHAIN_READY
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
script=$here/gate-matrix.sh
work=$(mktemp -d "${TMPDIR:-/tmp}/whitefoot-gate-matrix.XXXXXX")
trap 'rm -rf "$work"' EXIT

fail() {
    echo "test-gate-matrix: $1" >&2
    exit 1
}

# output PLATFORMS -- the script's output for the platforms, in $work/out.
output() {
    sh "$script" "$1" > "$work/out" || fail "the script failed for $1"
    matrix=$(sed -n 's/^matrix=//p' "$work/out")
    jobs=$(sed -n 's/^jobs=//p' "$work/out")
}

# has JSON JQ-EXPRESSION MESSAGE -- the expression is true of the JSON.
has() {
    [ "$(printf '%s' "$1" | jq "$2")" = true ] || fail "$3"
}

linux='["ubuntu-24.04"]'
macos='["macos-15"]'
both='["ubuntu-24.04","macos-15"]'

# The real inventory: Linux runs every part, macOS each group once, whole.
inventory=$(make -C "$here/.." --no-print-directory --silent check-parts)
has "$inventory" 'length > 0 and all(.[]; (.group | length) > 0 and (.shard | length) > 0)' 'the inventory is empty or malformed'
# The group list is the parts' groups once each, in order, and only names: the
# engine runs main's gate.yml against a commit's Makefile, whose matrix takes
# each element of `check-groups` as a group name.
groups=$(make -C "$here/.." --no-print-directory --silent check-groups)
has "$groups" 'length > 0 and all(.[]; type == "string")' 'check-groups is not a list of group names'
has "$groups" "(. | length) == (. | unique | length) and . == ($inventory | map(.group) | reduce .[] as \$g ([]; if index(\$g) then . else . + [\$g] end))" 'check-groups differs from the groups of check-parts'
# The numbered parts of a group (`1/4`, `walk-2/2`) together cover its tests
# only when they are exactly i/N for i = 1..N with one N for each kind of part,
# so a mistyped or missing number in the Makefile fails here and not by running
# less than the group's tests. Both numbered kinds must exist.
numbered='[.[] | select(.shard | test("^(walk-)?[0-9]+/[0-9]+$"))
    | (.shard | capture("^(?<kind>walk-)?(?<i>[0-9]+)/(?<n>[0-9]+)$")) as $c
    | {kind: (.group + ":" + ($c.kind // "")), i: ($c.i | tonumber), n: ($c.n | tonumber)}]'
has "$inventory" "$numbered | map(.kind) | unique == [\"corpus:walk-\", \"unit:\"]" 'the inventory lacks the unit parts or the corpus walk parts'
has "$inventory" "$numbered | group_by(.kind) | all(.[]; ([.[].n] | unique | length) == 1 and ([.[].i] | sort) == [range(1; .[0].n + 1)])" 'the numbered parts of a group are not exactly 1/N to N/N'
output "$linux"
has "$matrix" "length == ($inventory | length) and all(.[]; .os == \"ubuntu-24.04\")" 'Linux does not run every part of the inventory'
has "$matrix" 'map(select(.group == "unit") | .shard) | sort == ["1/5","2/5","3/5","4/5","5/5"]' 'the shared unit setup requires five Linux parts'
# Each job's stage seconds and budgets are keyed by its name (`<name> (<os>)`,
# the unit of .github/junit.py stages), and the engine refuses an artifact that
# gives one step two budgets, so no two jobs of a run share a name. A name ends
# in its platform and macOS runs each group once (below), which covers a run
# asking for both.
has "$jobs" 'length == (unique | length)' 'two Linux jobs have one name'
has "$jobs" 'all(.[]; contains("/") | not)' 'a job name holds a slash'
has "$jobs" 'index("static (ubuntu-24.04)") != null and index("runtime (ubuntu-24.04)") != null' 'static and runtime are not run on Linux'
has "$jobs" 'map(select(startswith("corpus"))) | length >= 2' 'the corpus group is not split on Linux'
has "$jobs" 'index("corpus receipts (ubuntu-24.04)") != null' 'Linux does not run the whole proof-receipt test'
output "$macos"
has "$matrix" 'all(.[]; .shard == "all" and .name == .group and .os == "macos-15")' 'macOS does not run each group whole'
has "$matrix" "map(.group) == ($inventory | map(.group) | reduce .[] as \$g ([]; if index(\$g) then . else . + [\$g] end))" 'macOS groups are not the inventory groups once, in order'
output "$both"
has "$jobs" 'map(select(endswith("(macos-15)"))) | length >= 1' 'a run asking for macOS has no macOS job'

# A Lean proof change leaves the compiler and native tests' inputs alone.
# The static group checks the repository, and proof.yml checks the proof.
printf '%s\n' proof/Whitefoot.lean \
    | sh "$script" "$linux" --changed > "$work/out" || fail 'could not scope a proof change'
matrix=$(sed -n 's/^matrix=//p' "$work/out")
jobs=$(sed -n 's/^jobs=//p' "$work/out")
has "$matrix" 'map(.group) == ["static"]' 'a Lean proof change should run only static in the gate'
has "$jobs" '. == ["static (ubuntu-24.04)"]' 'the gate verdict should require only the selected static job'

scoped() {
    printf '%s\n' "$@" | sh "$script" "$linux" --changed > "$work/out" || fail 'could not scope the matrix'
    matrix=$(sed -n 's/^matrix=//p' "$work/out")
}
scoped docs/manual/01-program.md proof/Whitefoot.lean
has "$matrix" 'map(.group) | unique == ["corpus","static"]' 'a manual edit needs the corpus'
has "$matrix" 'map(select(.group == "corpus") | .shard) | sort == ["receipts","rest","walk-1/2","walk-2/2"]' 'scoping lost a corpus part'
for path in tests/conformance/manifest.jsonl .github/workflows/gate.yml unforeseen/input.txt; do
    scoped proof/Whitefoot.lean "$path"
    has "$matrix" "map(del(.os)) == $inventory" "$path did not keep the whole inventory"
done

# Use the same merge-base and net-diff path as an engine check. A reverted
# compiler edit in a batch needs no compiler tests. A later move across the
# boundary still includes the old compiler path, even if the last commit
# only changes proof.
repo=$work/batch
git init -q -b main "$repo"
batch_git() { git -C "$repo" -c user.name=test -c user.email=test@example.invalid -c commit.gpgsign=false "$@"; }
batch_commit() {
    batch_git add -A
    batch_git commit -qm "$1"
}
mkdir "$repo/proof" "$repo/compiler"
printf 'source\n' > "$repo/compiler/example.rs"
batch_commit main
base=$(batch_git rev-parse HEAD)
batch_git update-ref refs/remotes/origin/main "$base"
printf 'temporary edit\n' >> "$repo/compiler/example.rs"
batch_commit edit
batch_git checkout -q "$base" -- compiler/example.rs
printf 'proof\n' > "$repo/proof/Whitefoot.lean"
batch_commit proof
selected_base=$(cd "$repo" && GITHUB_ACTIONS=true sh "$here/merge-base.sh")
[ "$selected_base" = "$base" ] || fail 'the batch scope did not start at main'
batch_matrix() {
    (cd "$repo" && sh "$script" "$linux" --changed "$1") > "$work/out"
    matrix=$(sed -n 's/^matrix=//p' "$work/out")
}
batch_matrix "$selected_base"
has "$matrix" 'map(.group) == ["static"]' 'a reverted compiler edit counted in the net change'
# gate.yml chooses between the groups a change needs and every group by the
# run's context: an engine candidate and an automatic pull request or branch
# check select, and an author's manual run, a push to main, the weekly run (a
# dispatch of main), a run asking for macOS and a head equal to its base take the full inventory.
# The batch above changes only proof, so each answer is static alone or whole.
tip=$(batch_git rev-parse HEAD)
context() { # context PLATFORMS HEAD BASE EVENT REF WORKFLOW [CALL]
    (cd "$repo" && env -u GATE_CALL -u GITHUB_WORKFLOW -u GITHUB_REF -u GITHUB_EVENT_NAME \
        ${7:+GATE_CALL=$7} GITHUB_EVENT_NAME=$4 GITHUB_REF=$5 GITHUB_WORKFLOW=$6 \
        sh "$script" "$1" --run "$2" "$3") > "$work/out" || fail "could not select for $4 on $5"
    matrix=$(sed -n 's/^matrix=//p' "$work/out")
}
selects_static() { # selects_static EVENT REF WORKFLOW [CALL]
    context "$linux" "$tip" "$selected_base" "$@"
    has "$matrix" 'map(.group) == ["static"]' "$* did not select only the static group"
}
selects_all() { # selects_all EVENT REF WORKFLOW [CALL]
    context "$linux" "$tip" "$selected_base" "$@"
    has "$matrix" "map(del(.os)) == $inventory" "$* did not select the whole inventory"
}
selects_static workflow_dispatch refs/heads/main gate batch-call
selects_static pull_request refs/pull/5/merge gate
selects_static push refs/heads/feature gate
# The engine's candidate on a branch ref selects as a pull request does.
selects_static workflow_dispatch refs/heads/feature gate engine-call
selects_all workflow_dispatch refs/heads/feature gate
selects_all push refs/heads/main gate
selects_all workflow_dispatch refs/heads/main weekly
# weekly.yml's called gate takes every group only through the dispatch rule: its
# event is the caller's workflow_dispatch on main and it passes no call. A copy
# of the script without that rule must select static alone for that context,
# which shows the context assertion above fails when the rule is lost.
mutant=$work/mutant
mkdir -p "$mutant/.github"
cp "$here/../Makefile" "$mutant/Makefile"
cp "$here/change-scope.sh" "$mutant/.github/change-scope.sh"
sed 's/^    elif \[ -z "\$full" \] && \[ -z "\${GATE_CALL:-}" \] &&$/    elif false \&\&/' "$script" > "$mutant/.github/gate-matrix.sh"
cmp -s "$script" "$mutant/.github/gate-matrix.sh" && fail 'the dispatch rule was not found in the script'
(cd "$repo" && env -u GATE_CALL GITHUB_EVENT_NAME=workflow_dispatch GITHUB_REF=refs/heads/main GITHUB_WORKFLOW=weekly \
    sh "$mutant/.github/gate-matrix.sh" "$linux" --run "$tip" "$selected_base") > "$work/out" || fail 'the script without the dispatch rule failed'
matrix=$(sed -n 's/^matrix=//p' "$work/out")
has "$matrix" 'map(.group) == ["static"]' 'without the dispatch rule the weekly context should select only static'
context "$linux" "$tip" "$tip" workflow_dispatch refs/heads/main gate batch-call
has "$matrix" "map(del(.os)) == $inventory" 'a head equal to its base did not select the whole inventory'
context "$both" "$tip" "$selected_base" workflow_dispatch refs/heads/main gate batch-call
has "$matrix" "map(select(.os == \"ubuntu-24.04\") | del(.os)) == $inventory and (map(select(.os == \"macos-15\")) | length) > 0" \
    'a run asking for macOS did not select every group on both platforms'
grep -q '^reason=This run requires the full inventory: the run asks for macOS' "$work/out" || fail 'the macOS run did not say why it is full'
context "$linux" "$tip" "$selected_base" pull_request refs/pull/5/merge gate
grep -q '^selected=\["static"\]$' "$work/out" || fail 'the selection did not name the selected groups'
grep -q '^skipped=\["corpus","runtime","unit"\]$' "$work/out" || fail 'the selection did not name the skipped groups'
if (cd "$repo" && sh "$script" "$linux" --run onlyone) > "$work/out" 2> "$work/err"; then
    fail '--run accepted a missing base'
fi
# The head named on the command line is the commit whose changes are read: the
# script diffs the checkout's HEAD, so a head that is not the checked-out commit
# would select groups for a revision other than the one named. The first job
# names the checked-out commit, and a mismatch is a wrong input, not a choice.
earlier=$(batch_git rev-parse "$tip^")
[ "$earlier" != "$tip" ] || fail 'the mismatch fixture has no earlier commit'
if (cd "$repo" && env -u GATE_CALL GITHUB_EVENT_NAME=pull_request GITHUB_REF=refs/pull/5/merge GITHUB_WORKFLOW=gate \
    sh "$script" "$linux" --run "$earlier" "$selected_base") > "$work/out" 2> "$work/err"; then
    fail '--run read the changes of the checked-out commit for a head that is not the checked-out commit'
fi
[ ! -s "$work/out" ] || fail '--run printed a matrix for a head that is not the checked-out commit'

batch_git mv compiler/example.rs proof/example.rs
batch_commit move
printf 'proof edit\n' >> "$repo/proof/Whitefoot.lean"
batch_commit proof-edit
batch_matrix "$selected_base"
has "$matrix" "map(del(.os)) == $inventory" 'moving a compiler input into proof lost its readers'
if (cd "$repo" && sh "$script" "$linux" --changed missing-base) > "$work/out" 2> "$work/err"; then
    fail 'an unreadable diff produced a matrix'
fi
[ ! -s "$work/out" ] && grep -q 'bad revision' "$work/err" || fail 'an unreadable diff failed for an unexpected reason'

# A change to the manual and a proof file, read through the same net diff as a
# real run, selects static and every part of the corpus group and nothing else.
docs_repo=$work/docs-change
git init -q -b main "$docs_repo"
docs_git() { git -C "$docs_repo" -c user.name=test -c user.email=test@example.invalid -c commit.gpgsign=false "$@"; }
mkdir -p "$docs_repo/compiler" "$docs_repo/docs/manual" "$docs_repo/proof"
printf 'source\n' > "$docs_repo/compiler/example.rs"
printf 'manual\n' > "$docs_repo/docs/manual/a.md"
docs_git add -A
docs_git commit -qm base
docs_base=$(docs_git rev-parse HEAD)
printf 'edited\n' >> "$docs_repo/docs/manual/a.md"
printf 'proof\n' > "$docs_repo/proof/Whitefoot.lean"
docs_git add -A
docs_git commit -qm docs
docs_tip=$(docs_git rev-parse HEAD)
(cd "$docs_repo" && env -u GATE_CALL GITHUB_EVENT_NAME=pull_request GITHUB_REF=refs/pull/5/merge GITHUB_WORKFLOW=gate \
    sh "$script" "$linux" --run "$docs_tip" "$docs_base") > "$work/out" || fail 'could not select a manual change by its net diff'
matrix=$(sed -n 's/^matrix=//p' "$work/out")
has "$matrix" 'map(.group) | unique == ["corpus","static"]' 'a manual and proof change by its net diff needs static and the corpus'
has "$matrix" 'map(select(.group == "corpus") | .shard) | sort == ["receipts","rest","walk-1/2","walk-2/2"]' 'the net diff lost a corpus part'
grep -q '^skipped=\["runtime","unit"\]$' "$work/out" || fail 'the net diff did not name the skipped groups'
# The same edit made in a compiler file next to it needs everything.
printf 'edited\n' >> "$docs_repo/compiler/example.rs"
docs_git add -A
docs_git commit -qm compiler
docs_tip=$(docs_git rev-parse HEAD)
(cd "$docs_repo" && env -u GATE_CALL GITHUB_EVENT_NAME=pull_request GITHUB_REF=refs/pull/5/merge GITHUB_WORKFLOW=gate \
    sh "$script" "$linux" --run "$docs_tip" "$docs_base") > "$work/out" || fail 'could not select a compiler change by its net diff'
matrix=$(sed -n 's/^matrix=//p' "$work/out")
has "$matrix" "map(del(.os)) == $inventory" 'a compiler change beside a manual change did not select the whole inventory'

# A stand-in inventory with one split group between two whole groups, so the
# order and the one-whole-run-per-group rule do not depend on today's groups.
mkdir "$work/bin"
cat > "$work/bin/make" <<'STANDIN'
#!/bin/sh
echo '[{"group":"a","shard":"all","name":"a"},{"group":"b","shard":"1/2","name":"b 1 of 2"},{"group":"b","shard":"2/2","name":"b 2 of 2"},{"group":"c","shard":"all","name":"c"}]'
STANDIN
chmod +x "$work/bin/make"
standin() { # PLATFORMS -- output, with the stand-in make first on the path
    saved=$PATH
    PATH=$work/bin:$PATH
    output "$1"
    PATH=$saved
}
standin "$both"
[ "$jobs" = '["a (ubuntu-24.04)","b 1 of 2 (ubuntu-24.04)","b 2 of 2 (ubuntu-24.04)","c (ubuntu-24.04)","a (macos-15)","b (macos-15)","c (macos-15)"]' ] \
    || fail "stand-in inventory: wrong jobs $jobs"
has "$matrix" 'map(select(.os == "macos-15")) | map(.shard) == ["all","all","all"]' 'stand-in: macOS ran a part'
standin "$macos"
[ "$jobs" = '["a (macos-15)","b (macos-15)","c (macos-15)"]' ] || fail "stand-in macOS: wrong jobs $jobs"
printf '%s\n' proof/Whitefoot.lean | PATH=$work/bin:$PATH sh "$script" "$macos" --changed > "$work/out"
[ "$(sed -n 's/^jobs=//p' "$work/out")" = "$jobs" ] || fail 'unmapped groups did not trigger the full inventory'
grep -qF 'groups with unmapped dependencies: ["a","b","c"]' "$work/out" || fail 'the matrix did not explain the unmapped groups'

# An empty inventory is no gate: the script must not print an empty matrix.
cat > "$work/bin/make" <<'STANDIN'
#!/bin/sh
echo '[]'
STANDIN
if PATH=$work/bin:$PATH sh "$script" "$linux" > "$work/out" 2>/dev/null; then
    fail 'an empty inventory gave a matrix'
fi

# The Makefile inventory names parts. Only gate-matrix.sh assigns them
# to runner images.
! grep -nE 'ubuntu-|macos-|windows-|runs-on' "$here/../Makefile" || fail 'the root Makefile names a host or runner'

# What the matrix names must exist where it points. Each of these is the seam
# between two files that the others' self-tests cannot see across, and each
# failure is one that otherwise shows only after a gate run has compiled.
root=$here/..
budgets=$here/time-budgets.txt
workflow=$here/workflows/gate.yml

# gate_make ARGS... -- the root Makefile with the stage runner replaced by
# `echo`, so a recipe prints the stage label and command it would run and
# runs nothing; the output is in $work/make.out and its status is returned.
gate_make() {
    make -C "$root" --no-print-directory "$@" CHECK_RUN=echo > "$work/make.out" 2> "$work/make.err"
}

# budget_row LABEL -- a row of the time budgets with a number in each of the
# Linux CPU columns, which the gate's verdict needs for every labelled stage (a
# missing row fails the final verdict on every host, and a `-` in a CPU column
# fails every job that CPU is given). The Linux columns are the header's
# columns that a `cpu` line names, so a column the owner adds is required too.
budget_row() {
    awk -v want="$1" '
        $1 == "cpu" { class[$2] = 1; next }
        $1 == "label" { for (i = 2; i <= NF; i++) linux[i] = ($i in class); next }
        $1 == want { ok = 1; for (i in linux) if (linux[i] && $i !~ /^[0-9]+$/) ok = 0; if (ok) found = 1 }
        END { exit !found }' "$budgets"
}

# Every part's stage label, and the compiler stage label its tests run under,
# has a budget row; the whole group (`all`) keeps the label the group had.
printf '%s' "$inventory" | jq -r '.[] | "\(.group) \(.shard)"' > "$work/parts"
[ -s "$work/parts" ] || fail 'no part to check the budgets of'
while read -r group shard; do
    gate_make check-group GROUP="$group" SHARD="$shard" || fail "check-group $group $shard failed: $(cat "$work/make.err")"
    label=$(sed -n '1s/^\(check\/[^ ]*\) .*/\1/p' "$work/make.out")
    [ -n "$label" ] || fail "check-group $group $shard printed no stage label: $(cat "$work/make.out")"
    budget_row "$label" || fail "the part $group $shard runs under $label, which has no complete row in time-budgets.txt"
    case $group in
        unit | corpus)
            make -C "$root/compiler" --no-print-directory "test-$group" SHARD="$shard" CHECK_RUN=echo NO_CORE_DUMPS= > "$work/make.out" 2> "$work/make.err" \
                || fail "compiler test-$group $shard failed: $(cat "$work/make.err")"
            compiler_label=$(sed -n 's/^\(compiler\/[^ ]*\) .*/\1/p' "$work/make.out" | head -1)
            [ -n "$compiler_label" ] || fail "compiler test-$group $shard printed no stage label: $(cat "$work/make.out")"
            budget_row "$compiler_label" || fail "the part $group $shard runs its tests under $compiler_label, which has no complete row in time-budgets.txt"
            ;;
    esac
done < "$work/parts"
# A whole group still runs under the label it always had, and the parts of a
# kind share one label, so a part is not budgeted as a whole group.
gate_make check-group GROUP=unit || fail 'check-group unit failed'
[ "$(sed -n '1s/ .*//p' "$work/make.out")" = check/unit ] || fail "a whole unit group runs under $(sed -n '1p' "$work/make.out")"
gate_make check-group GROUP=corpus SHARD=walk-2/2 || fail 'check-group corpus walk-2/2 failed'
[ "$(sed -n '1s/ .*//p' "$work/make.out")" = check/corpus-walk ] || fail "a walk part runs under $(sed -n '1p' "$work/make.out")"
grep -q 'SHARD=walk-2/2' "$work/make.out" || fail 'check-group does not hand its part to the group recipe'

# Observe the whole corpus recipe's environment at its stage runner.
# An ambient shard must never reduce the cases of a whole-group check.
cat > "$work/corpus-environment" <<'STANDIN'
#!/bin/sh
printf '%s\n' "${WHITEFOOT_CONFORMANCE_SHARD-unset}"
STANDIN
chmod +x "$work/corpus-environment"
WHITEFOOT_CONFORMANCE_SHARD=1/2 make -s -C "$root/compiler" --no-print-directory test-corpus \
    SHARD=all CHECK_RUN="$work/corpus-environment" NO_CORE_DUMPS= > "$work/corpus-environment.out" \
    || fail 'could not read the whole corpus environment'
[ "$(cat "$work/corpus-environment.out")" = unset ] \
    || fail "the whole corpus inherited WHITEFOOT_CONFORMANCE_SHARD=$(cat "$work/corpus-environment.out")"

# A part the group does not have, a list of parts, an empty part and a group
# with no parts are refused before any stage starts and print no label.
for pair in 'unit 0/5' 'unit 6/5' 'unit walk-1/2' 'unit receipts' 'unit 1/4' 'corpus 1/2' 'corpus walk-3/2' 'corpus walk-1/3' \
    'corpus walk-1/2,receipts' 'corpus rest/2' 'static 1/5' 'runtime all2' 'unit 1/5 2/5'; do
    group=${pair%% *}
    shard=${pair#* }
    if gate_make check-group GROUP="$group" SHARD="$shard"; then
        fail "check-group accepted the part '$shard' of $group"
    fi
    grep -q 'SHARD must be' "$work/make.err" || fail "check-group refused '$shard' of $group for another reason: $(cat "$work/make.err")"
    [ ! -s "$work/make.out" ] || fail "check-group printed a stage for the refused part '$shard' of $group"
done
if gate_make check-group GROUP=unit SHARD=; then
    fail 'check-group took an empty part for the whole group'
fi
if gate_make check-group GROUP='unit corpus'; then
    fail 'check-group accepted two groups'
fi

# Observe the environment passed to both compiler submakes. The listing and
# exact run share the second submake, and must use the build's Cargo profile.
cat > "$work/profile" <<'PROFILE'
#!/bin/sh
printf '%s %s %s\n' "$3" "${CARGO_PROFILE_GATE_LTO-unset}" "${CARGO_PROFILE_GATE_OPT_LEVEL-unset}"
PROFILE
chmod +x "$work/profile"
unit_profile() (
    group=$1 shard=$2 environment=$3 os=$4 expected=$5
    unset CARGO_PROFILE_GATE_LTO CARGO_PROFILE_GATE_OPT_LEVEL GITHUB_ACTIONS RUNNER_OS RUNNER_ENVIRONMENT
    if [ -n "$environment" ]; then
        export GITHUB_ACTIONS=true RUNNER_ENVIRONMENT=$environment RUNNER_OS=$os
    fi
    make -s -C "$root" --no-print-directory \
        "_check-$group" SHARD="$shard" MAKE="$work/profile" > "$work/profile.out" \
        || fail "could not read the profile for $group $shard"
    [ "$(cat "$work/profile.out")" = "test-build-$group $expected
test-$group $expected" ] || fail "unexpected gate profile for $group $shard on $environment/$os: $(cat "$work/profile.out")"
)
unit_profile unit 1/5 github-hosted Linux 'off s'
for shard in 2/5 3/5 4/5 5/5; do
    unit_profile unit "$shard" github-hosted Linux 'off unset'
done
for shard in 1/5 2/5; do
    unit_profile unit "$shard" self-hosted Linux 'unset unset'
    unit_profile unit "$shard" '' Linux 'unset unset'
    unit_profile unit "$shard" github-hosted macOS 'unset unset'
done
unit_profile unit all github-hosted Linux 'unset unset'
unit_profile unit all github-hosted macOS 'unset unset'
for shard in walk-1/2 walk-2/2 receipts rest; do
    unit_profile corpus "$shard" github-hosted Linux 'off unset'
done
unit_profile corpus walk-2/2 self-hosted Linux 'unset unset'
unit_profile corpus walk-2/2 '' Linux 'unset unset'
unit_profile corpus walk-2/2 github-hosted macOS 'unset unset'
unit_profile corpus all github-hosted Linux 'unset unset'

# The toolchain wait runs where a group's tests begin if the group compiles
# first, and before its stage starts otherwise. The build comes
# first, then the wait, then the tests. `make -n` prints the commands.
for group in unit corpus; do
    if [ "$group" = unit ]; then shard=2/5; else shard=walk-2/2; fi
    make -n -C "$root" --no-print-directory "_check-$group" SHARD="$shard" CHECK_RUN=echo NO_CORE_DUMPS= TOOLCHAIN_READY='echo TOOLCHAIN-WAIT' > "$work/make.out" 2> "$work/make.err" \
        || fail "a dry run of _check-$group failed: $(cat "$work/make.err")"
    build=$(grep -n "compiler/test-build-$group" "$work/make.out" | head -1 | cut -d: -f1)
    waits=$(grep -c 'TOOLCHAIN-WAIT' "$work/make.out" || true)
    wait_at=$(grep -n 'TOOLCHAIN-WAIT' "$work/make.out" | head -1 | cut -d: -f1)
    tests=$(grep -n "shard-tests.pl $group" "$work/make.out" | head -1 | cut -d: -f1)
    [ -n "$build" ] && [ -n "$wait_at" ] && [ -n "$tests" ] || fail "_check-$group lacks its build, its wait or its tests: $(cat "$work/make.out")"
    [ "$waits" = 1 ] || fail "_check-$group waits for the toolchain $waits times"
    [ "$build" -lt "$wait_at" ] && [ "$wait_at" -lt "$tests" ] || fail "_check-$group does not run build, wait, tests in that order"
    gate_make check-group GROUP="$group" SHARD="$shard" TOOLCHAIN_READY='echo TOOLCHAIN-WAIT' || fail "check-group $group failed with a wait"
    ! grep -q 'TOOLCHAIN-WAIT' "$work/make.out" || fail "check-group $group waits before its stage, which compiles first"
done
for group in static runtime; do
    gate_make check-group GROUP="$group" TOOLCHAIN_READY='echo TOOLCHAIN-WAIT' || fail "check-group $group failed with a wait"
    [ "$(sed -n '1p' "$work/make.out")" = TOOLCHAIN-WAIT ] && sed -n '2p' "$work/make.out" | grep -q "^check/$group " \
        || fail "check-group $group does not wait before its stage starts: $(cat "$work/make.out")"
done
gate_make check-group GROUP=runtime || fail 'the default toolchain wait is not a no-op'

# The workflow reads the matrix by the fields the script writes, and names its
# jobs as the script names them (gate-both-platforms.sh and compiler-release.yml
# look for `<name> (<os>)` and a `(macos-15)` ending).
output "$both"
has "$matrix" 'all(.[]; (keys | sort) == ["group","name","os","shard"])' 'a matrix entry lacks one of group, name, os and shard, or has another field'
grep -v '^ *#' "$workflow" | grep -oE '(^|[^-A-Za-z_./])matrix\.[a-z_]+' | sed 's/.*matrix\.//' | sort -u > "$work/fields"
for field in $(cat "$work/fields"); do
    printf '%s' "$matrix" | jq -e --arg field "$field" 'all(.[]; has($field))' > /dev/null \
        || fail "gate.yml reads matrix.$field, which the matrix entries do not hold"
done
for field in name group shard os; do
    grep -qx "$field" "$work/fields" || fail "gate.yml never reads matrix.$field"
done
awk '/^  gate:$/ { job = 1; next } job && /^  [a-z-]+:$/ { job = 0 } job && /^    name: / { print; exit }' "$workflow" > "$work/job-name"
case $(cat "$work/job-name") in
    '    name: ${{ matrix.name }} (${{ matrix.os }})'*) : ;;
    *) fail "the gate job's name is not '<name> (<os>)': $(cat "$work/job-name")" ;;
esac
grep -q 'matrix: ${{ steps.select.outputs.matrix }}' "$workflow" || fail 'the groups job does not output the matrix of the select step'
grep -q 'jobs: ${{ steps.select.outputs.jobs }}' "$workflow" || fail 'the groups job does not output the jobs of the select step'
grep -q 'include: ${{ fromJSON(needs.groups.outputs.matrix) }}' "$workflow" || fail 'the gate job does not take its matrix from the groups job'
grep -q 'GATE_JOBS: ${{ needs.groups.outputs.jobs }}' "$workflow" || fail 'the final job is not given the jobs the matrix script names'
grep -q 'TOOLCHAIN_READY: sh .github/host-toolchain.sh wait' "$workflow" || fail 'the stage is not given the toolchain wait'
# A start line counts only as a command: a commented-out start installs nothing.
start_line='^ *([A-Za-z_]+="[^"]*" )*sh [^#]*host-toolchain\.sh start( |$)'
grep -Eq "$start_line" "$workflow" || fail 'the toolchain install is not started'
# Every Linux LLVM install goes through the host toolchain script, which owns
# the apt.llvm.org source and the major: no workflow runs the full installer,
# and each workflow that installs LLVM starts the script.
for workflow_file in "$here"/workflows/*.yml; do
    grep -q 'apt\.llvm\.org/llvm\.sh' "$workflow_file" && fail "$(basename "$workflow_file") runs the full LLVM installer; the host toolchain script installs only the packages a job needs"
done
for name in io-hosts interpreter-compare compute-bench compiler-release; do
    grep -Eq "$start_line" "$here/workflows/$name.yml" || fail "$name does not install its toolchain through the host toolchain script as a command"
done
# Check Ubuntu's own tool installs apart from the pinned LLVM installer. The
# job filter keeps shell commands apart from the release notes' examples.
check_ubuntu_apt() {
    awk -v job="$2" -v label="$3" -v installs="$4" '
        /^  [[:alnum:]_-]+:$/ {
            current_job = substr($0, 3, length($0) - 3)
        }
        job != "" && current_job != job { next }
        /^[[:space:]]*sudo apt-get[[:space:]]/ {
            command = $0
            while (command ~ /\\$/ && getline > 0) {
                sub(/\\$/, "", command)
                command = command " " $0
            }
            sub(/[[:space:]]+#.*$/, "", command)
            action = command
            sub(/^[[:space:]]*sudo apt-get[[:space:]]+/, "", action)
            sub(/^((-o[[:space:]]+[^[:space:]]+|--[^[:space:]]+)[[:space:]]+)*/, "", action)
            if (action ~ /^update([[:space:]]|$)/) update++
            else if (action ~ /^install([[:space:]]|$)/) install++
            if (command !~ /[[:space:]]-o[[:space:]]+Dir::Etc::sourcelist=\/etc\/apt\/sources\.list\.d\/ubuntu\.sources([[:space:]]|$)/ ||
                command !~ /[[:space:]]-o[[:space:]]+Dir::Etc::sourceparts=-([[:space:]]|$)/) {
                print "test-gate-matrix: " label " APT command must select only Ubuntu sources: " command
                failed = 1
            }
        }
        END {
            if (!update) print "test-gate-matrix: " label " has no recognized apt-get update command"
            if (!install) print "test-gate-matrix: " label " has no recognized apt-get install command"
            else if (install < installs)
                print "test-gate-matrix: " label " has fewer than " installs " recognized apt-get install commands"
            exit (failed || !update || install < installs)
        }
    ' "$1"
}

ubuntu_apt='sudo apt-get -o Dir::Etc::sourcelist=/etc/apt/sources.list.d/ubuntu.sources -o Dir::Etc::sourceparts=-'
printf '%s\n' "$ubuntu_apt \\" '    -o APT::Update::Error-Mode=any --no-list-cleanup update' \
    "$ubuntu_apt install -y --no-install-recommends clang" > "$work/apt"
check_ubuntu_apt "$work/apt" '' sample 1 || fail 'the Ubuntu APT check rejects two restricted commands'
if check_ubuntu_apt "$work/apt" '' sample 2 > "$work/apt-out"; then
    fail 'the Ubuntu APT check accepts a missing second install'
fi
grep -Fxq 'test-gate-matrix: sample has fewer than 2 recognized apt-get install commands' "$work/apt-out" ||
    fail 'the Ubuntu APT check rejects a missing second install for the wrong reason'

expect_missing_ubuntu_apt_phase() {
    printf '%s\n' "$2" "$3" > "$work/apt"
    if check_ubuntu_apt "$work/apt" '' sample 1 > "$work/apt-out"; then
        fail "the Ubuntu APT check accepts an unrecognized $1"
    fi
    grep -Fxq "test-gate-matrix: sample has no recognized apt-get $1 command" "$work/apt-out" ||
        fail "the Ubuntu APT check rejects an unrecognized $1 for the wrong reason"
    echo "test-gate-matrix: the Ubuntu APT check detects an unrecognized $1"
}
expect_missing_ubuntu_apt_phase update 'sudo apt update' "$ubuntu_apt install clang"
expect_missing_ubuntu_apt_phase install "$ubuntu_apt update" 'sudo apt install clang'
check_ubuntu_apt "$here/workflows/io-hosts.yml" '' io-hosts 1
apt_failed=0
check_ubuntu_apt "$here/workflows/io-bench.yml" compare-firn io-bench/compare-firn 2 || apt_failed=1
for job in bench-linux bench-linux-read; do
    check_ubuntu_apt "$here/workflows/io-bench.yml" "$job" "io-bench/$job" 1 || apt_failed=1
done
check_ubuntu_apt "$here/workflows/compiler-release.yml" build compiler-release/build 1 || apt_failed=1
[ "$apt_failed" = 0 ] || fail 'hosted Ubuntu tool setup does not select only Ubuntu sources'
! grep -qE 'matrix\.stage|GATE_GROUPS|GATE_PLATFORMS' "$workflow" "$here/gate-both-platforms.sh" || fail 'the workflow or the final job script still reads the group x platform inputs'

# The corpus selections resolve to test functions. The walks use the
# selector that reads the same variable as the runner sets.
for variable in walk receipts ledger ledger_receipts path_coverage; do
    name=$(sed -n "s/^my \\\$$variable = '\\(.*\\)';\$/\\1/p" "$here/shard-tests.pl")
    [ -n "$name" ] || fail "shard-tests.pl names no $variable test"
    function=${name##*::}
    case "${name%::*}:$variable" in
        conformance::adapter:walk|conformance::adapter:receipts) source=conformance/adapter.rs ;;
        conformance::adapter::ledger:ledger) source=conformance/adapter/ledger.rs ;;
        conformance::adapter::ledger::receipts:ledger_receipts) source=conformance/adapter/ledger/receipts.rs ;;
        receipt_coverage:path_coverage) source=receipt_coverage/mod.rs ;;
        *) fail "shard-tests.pl's $variable test is in an unexpected module: $name" ;;
    esac
    [ "$(grep -c "^fn $function()" "$root/compiler/tests/$source")" = 1 ] || fail "$source has no single test $function"
    grep -B1 "^fn $function()" "$root/compiler/tests/$source" | grep -qx '#\[test\]' || fail "$function is not a test"
done
for source in conformance/adapter.rs conformance/adapter/ledger.rs conformance/adapter/ledger/receipts.rs receipt_coverage/mod.rs; do
    grep -qF 'corpus::shard(' "$root/compiler/tests/$source" || fail "$source does not use the corpus shard selector"
done
grep -qF 'const SHARD_VARIABLE: &str = "WHITEFOOT_CONFORMANCE_SHARD";' "$root/compiler/tests/conformance/corpus.rs" || fail 'the corpus shard variable has changed'
grep -qF 'std::env::var(SHARD_VARIABLE)' "$root/compiler/tests/conformance/corpus.rs" || fail 'the corpus shard selector does not read its environment variable'
grep -qF 'ENV{WHITEFOOT_CONFORMANCE_SHARD} = $walk_shard' "$here/shard-tests.pl" || fail 'shard-tests.pl does not set WHITEFOOT_CONFORMANCE_SHARD'

echo 'test-gate-matrix: ok'
