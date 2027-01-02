#!/usr/bin/env bash
# Exercise .github/proof-check.sh with a stand-in for `lake`: it runs the five
# stages in order and all of them even after a failure, keeps each stage's
# output and exit status, prints one line naming the failed stages last and
# exits 1 when any failed, and prints no such line and exits 0 when none did. The
# stand-in fails the commands that FAKE_LAKE_FAILS names, joined by commas, and prints Lake's
# progress lines and an error for a failed `lake build`, and runs a child that
# needs FAKE_LAKE_HOG MiB in the build. It takes a leading `--no-build`, which
# the check passes after a build that finished with failures, and
# FAKE_LAKE_BUILD_STATUS ends `lake build` with that status. The build stage's
# label and budget row follow how much of the model a restored directory
# rebuilds. Small models with a budget table of their own check this with and
# without prior module timings. A small Git history and a stand-in for `gh` check
# which kept build a check starts from and which it keeps. The memory limit of
# each stage, which costs
# five sudo calls a stage on a host that gives it, is checked in its own
# section at the end; the cases before it run with no limit.
set -euo pipefail
script=$(cd -- "$(dirname -- "$0")" && pwd)/proof-check.sh
work=$(mktemp -d "${TMPDIR:-/tmp}/whitefoot-proof-check.XXXXXX")
trap 'rm -rf "$work"' EXIT
# A checkout of its own: `proof/` to run in, and the real .github beside it.
mkdir -p "$work/checkout/proof" "$work/bin"
ln -s "$(dirname "$script")" "$work/checkout/.github"
export WHITEFOOT_CHECK_LOCK_DIR=$work/lock
unset WHITEFOOT_CHECK_OWNER WHITEFOOT_TIME_BUDGET_RECORD WHITEFOOT_PROOF_CACHE WHITEFOOT_CHECK_TIMEOUT WHITEFOOT_PROOF_BUILD_TIMEOUT WHITEFOOT_PROOF_DEADLINE WHITEFOOT_PROOF_UNESTIMATED_TIMEOUT
unset WHITEFOOT_PROOF_BUILD_ONLY WHITEFOOT_PROOF_FILES
cat > "$work/bin/lake" <<'STANDIN'
#!/usr/bin/env bash
stage="$*"
echo "$stage" >> "$FAKE_LAKE_LOG"
stage=${stage#--no-build }
stage=${stage/#env .lake\/build\/bin\//exe }
# A part's build names its targets after the flag.
case $stage in "build --wfail"*) stage=build ;; esac
stage=${stage% --wfail}
# FAKE_LAKE_COVERAGE_BUILDS names modules the coverage check builds.
if [ "$stage" = "exe coverage" ]; then
    for stem in ${FAKE_LAKE_COVERAGE_BUILDS:-}; do
        : > ".lake/build/ir/$stem.setup.json"
        : > ".lake/build/lib/lean/$stem.trace"
    done
fi
if [ "$stage" = build ]; then
    # Lake writes a module's setup file before it builds the module and its
    # trace once the module has passed.
    for stem in ${FAKE_LAKE_FINISHED:-} ${FAKE_LAKE_BEGUN:-}; do
        : > ".lake/build/ir/$stem.setup.json"
    done
    for stem in ${FAKE_LAKE_FINISHED:-}; do
        : > ".lake/build/lib/lean/$stem.trace"
    done
    # A build that reports FAKE_LAKE_FAILED and never ends.
    if [ -n "${FAKE_LAKE_HANG:-}" ]; then
        [ -z "${FAKE_LAKE_FAILED:-}" ] || echo "✖ [2/3] Building $FAKE_LAKE_FAILED (1s)"
        exec sleep "$FAKE_LAKE_HANG"
    fi
    [ -z "${FAKE_LAKE_BUILD_STATUS:-}" ] || exit "$FAKE_LAKE_BUILD_STATUS"
    echo "✔ [1/3] Built Whitefoot.Value (0.2s)"
fi
# A process that needs FAKE_LAKE_HOG MiB in the stage FAKE_LAKE_HOG_STAGE, by
# default the build, where it is a `lean` that Lake runs and reports stopped; in
# another stage it is the program the stage runs, stopped with nothing of Lake's.
if [ -n "${FAKE_LAKE_HOG:-}" ] && [ "$stage" = "${FAKE_LAKE_HOG_STAGE:-build}" ]; then
    perl -e 'my $mib = shift; my $held = "x" x ($mib << 20)' "$FAKE_LAKE_HOG"
    code=$?
    if [ "$code" -gt 128 ] && [ "$stage" != build ]; then
        exit "$code"
    elif [ "$code" -gt 128 ]; then
        echo "✖ [2/3] Building Fixtures.Hog (3s)"
        echo "trace: .> LEAN_PATH=/proof/.lake/build/lib/lean lean /proof/Fixtures/Hog.lean --json"
        echo "error: Lean exited with code $code"
        echo "Some required targets logged failures:"
        echo "- Fixtures.Hog"
        # With `build` among the failures, another module's proof fails
        # in the same build, as Lake goes on past the stopped one.
        case ",$FAKE_LAKE_FAILS," in
        *,build,*) echo "error: ././././Whitefoot/Safety.lean:12:3: unsolved goals" ;;
        esac
        echo "error: build failed"
        exit 1
    fi
    [ "$stage" != build ] || echo "✔ [2/3] Built Fixtures.Hog (3s)"
fi
case ",$FAKE_LAKE_FAILS," in
*",$stage,"*)
    if [ "$stage" = build ]; then
        echo "trace: .> LEAN_PATH=/proof/.lake/build/lib/lean lean /proof/Whitefoot/Safety.lean --json"
        echo "error: ././././Whitefoot/Safety.lean:12:3: unsolved goals"
        echo "Some required targets logged failures:"
        echo "- Whitefoot.Safety"
        echo "error: build failed"
    else
        echo "the stage $stage failed"
    fi
    exit 1
    ;;
esac
exit 0
STANDIN
chmod +x "$work/bin/lake"
system_path=$PATH
export PATH=$work/bin:$PATH FAKE_LAKE_LOG=$work/lake.log
cd "$work/checkout"
fail() {
    echo "test-proof-check: $*" >&2
    exit 1
}

# Dispatches check each program's source bytes and reject a
# batch without a call before either scoped workflow starts its checks.
python3 -B - "$work" <<'PY'
from pathlib import Path
import re
import runpy
import sys

junit = runpy.run_path('.github/junit.py')
for workflow in ('proof', 'map-sanitizers'):
    text = Path(f'.github/workflows/{workflow}.yml').read_text()
    header = text.split('\n  scope:\n', 1)[1].split('\n    steps:', 1)[0]
    # The scope job of proof.yml runs for every event and compares for a dispatch
    # of the engine's.
    asked = {'proof': "          COMPARED: ${{ inputs.call != '' || inputs.batch_manifest != '' }}",
             'map-sanitizers': "    if: ${{ inputs.call || inputs.batch_manifest != '' }}"}[workflow]
    if asked not in (text if workflow == 'proof' else header).splitlines():
        raise SystemExit(f'{workflow}: scope must compare when the dispatch has a manifest and no call')
    [steps] = junit['results_job_steps'](text, 'Choose whether to check')
    [step] = [step for step in steps if step[0].strip() == '- name: Choose whether to check']
    (Path(sys.argv[1]) / f'{workflow}-scope.sh').write_text(junit['step_run'](step))
    if workflow == 'proof':
        if "steps.scope.outputs.build_only == 'true' && steps.start.outputs.kept == 'full'" not in header:
            raise SystemExit('proof: a cache fill must skip an already kept build')
        if "WHITEFOOT_PROOF_BUILD_ONLY: ${{ needs.scope.outputs.build_only }}" not in text:
            raise SystemExit('proof: the build step must receive the cache fill decision')
        cleanup = text.split('\n  cache:\n', 1)[1].split('\n  #', 1)[0]
        if "outputs.build_only != 'true'" not in cleanup:
            raise SystemExit('proof: a cache fill must skip the cleanup test')
        divide = text.split('      - name: Divide the build over the machines\n', 1)[1].split('        run:', 1)[0]
        if 'build_only' in divide:
            raise SystemExit('proof: a cache fill must be divided as a check is')
        [steps] = junit['results_job_steps'](text, 'scope')
        [step] = [step for step in steps if step[0].strip() == '- name: Divide the build over the machines']
        (Path(sys.argv[1]) / 'proof-divide.sh').write_text(junit['step_run'](step))
        [steps] = junit['results_job_steps'](text, 'part')
        [step] = [step for step in steps if step[0].strip() == '- name: Pack what this machine made']
        (Path(sys.argv[1]) / 'proof-pack.sh').write_text(junit['step_run'](step))
        [steps] = junit['results_job_steps'](text, 'proof')
        [step] = [step for step in steps if step[0].strip() == '- name: Name the build to keep']
        (Path(sys.argv[1]) / 'proof-keep.sh').write_text(junit['step_run'](step))
        # The tests below set KIND themselves; only this line takes it from
        # the dispatch.
        [steps] = junit['results_job_steps'](text, 'proof')
        [step] = [step for step in steps if step[0].strip() == '- name: Name the build to keep']
        if '          KIND: ${{ inputs.kind }}' not in [line.rstrip() for line in step]:
            raise SystemExit("proof: 'Name the build to keep' does not take the kind of the run")
fast = Path('.github/workflows/fast.yml').read_text()
for job, name, script in (('proof-start', 'Tell a small build', 'fast-size.sh'),
                          ('proof-start', 'Divide the build and look for room', 'fast-room.sh'),
                          ('proof-part', 'Pack what this machine made', 'fast-pack.sh'),
                          ('proof-part', 'Put the log with the products', 'fast-log.sh'),
                          ('proof', 'Name the build to keep', 'fast-keep.sh'),
                          ('proof', 'Report what the parts found', 'fast-report.sh'),
                          ('proof', 'Require every part', 'fast-require.sh'),
                          ('proof', 'Name the results', 'fast-result.sh'),
                          ('proof', 'Say that a divided build was broad', 'fast-broad.sh')):
    [steps] = junit['results_job_steps'](fast, job)
    [step] = [step for step in steps if step[0].strip() == f'- name: {name}']
    if not junit['step_run'](step):
        raise SystemExit(f"fast: '{name}' has no script to run")
    (Path(sys.argv[1]) / script).write_text(junit['step_run'](step))
# A machine of a divided build does the same in both workflows before its build:
# only the job that chose the start, and the fast build's own answers, differ.
def part_steps(text, job, start):
    [steps] = junit['results_job_steps'](text, job)
    return {step[0].strip().removeprefix('- name: '): (number, [line.replace(f'needs.{start}.', 'needs.START.') for line in step], step)
            for number, step in enumerate(steps)}
proof_part = part_steps(Path('.github/workflows/proof.yml').read_text(), 'part', 'scope')
fast_part = part_steps(fast, 'proof-part', 'proof-start')
before = ['Take the scripts of the exchange', "Measure this machine's speed",
          'Divide the build and exchange products with the other machines', "Take the workflow's restore action",
          'Restore the kept Lake build directory', 'Send the starting difference to the join',
          'Wait for the division', "Put the exchange in Lean's place", "Build this machine's modules"]
def told(step):
    lines = [line for line in step if line.strip() and not line.strip().startswith('#')]
    return [line for line in lines if not re.match(r' +(if: .*hashFiles|WHITEFOOT_PROOF_BUILD_TIMEOUT:|id: division|env:$)', line)]
for name, steps in (('proof', proof_part), ('fast', fast_part)):
    if [step for step in sorted(steps, key=lambda one: steps[one][0]) if step in before] != before:
        raise SystemExit(f'{name}: a machine of a divided build does not run {before} in this order')
    # A step without a condition does not run after one that failed.
    for late in before[-2:]:
        if any(re.match(r' +if:', line) for line in steps[late][2]):
            raise SystemExit(f"{name}: '{late}' has a condition, so it could run without a division")
restore = 'Restore the kept Lake build directory'
action = Path('.github/actions/proof-restore/action.yml').read_text()
for steps, workflow, use, start in ((proof_part, 'proof', 'formal', 'scope'), (fast_part, 'fast', 'fast', 'proof-start')):
    source = Path(f'.github/workflows/{workflow}.yml').read_text()
    join = part_steps(source, 'proof', start)[restore][1]
    for lines in (steps[restore][1], join):
        for setting in ('uses: ./.github/actions/proof-restore', f'use: {use}',
                        'key: ${{ needs.START.outputs.key }}', 'anchor: ${{ needs.START.outputs.anchor }}'):
            if setting not in [line.strip() for line in lines]:
                raise SystemExit(f'{use} restore lacks {setting}')
    # The fast join restores beside the parts, before there is a copy, unless the
    # job is run again or is `lean-files`, which starts after the parts.
    late = "(needs.proof-part.result || github.run_attempt != 1) && " if use == 'fast' else ''
    if '      copy: proof-start-${{ github.run_attempt }}' not in source or \
            "          copy: ${{ " + late + "needs.START.outputs.parts != '[]' && needs.START.outputs.copy || '' }}" not in join:
        raise SystemExit(f'{use} join does not request the copy from the planning attempt')
    carry = steps['Send the starting difference to the join'][1]
    zero = [line.replace('matrix.part', '0').replace('false', 'False') for line in carry]
    if not junit['Tests'].condition(zero, 8, **{
            'steps.base.outputs.matched': 'D', 'needs.START.outputs.key': 'D', 'steps.base.outputs.anchor': 'A'}):
        raise SystemExit(f'{use} part zero skips the chosen difference')
    if '          name: ${{ needs.START.outputs.copy }}' not in carry or '          path: proof-difference' not in carry:
        raise SystemExit(f'{use} part zero does not send the planned copy')
for setting in ('name: ${{ inputs.copy }}', 'path: proof-difference', 'github-token: ${{ github.token }}', 'run-id: ${{ github.run_id }}'):
    if setting not in action:
        raise SystemExit(f'cannot retrieve the copy across attempts without {setting}')
# The last fast job starts with the parts and waits for them itself, once it has
# restored the build and before it puts their products together.
source = Path('.github/workflows/fast.yml').read_text()
last = source[source.index('\n  proof:\n'):]
if not re.search(r'^    needs: proof-start$', last[:last.index('    steps:')], re.M):
    raise SystemExit('the last fast job does not start with the parts')
steps = part_steps(source, 'proof', 'proof-start')
waits, join = 'Wait for the parts', "Put the parts' products together"
if not steps[restore][0] < steps[waits][0] < steps[join][0]:
    raise SystemExit('the last fast job does not wait between its restore and the join')
for line in ('if: ${{ !cancelled() }}', "PARTS: ${{ needs.START.outputs.parts || '[]' }}", 'run: bash "$RUNNER_TEMP/proof-wait.sh"'):
    if line not in [one.strip() for one in steps[waits][1]]:
        raise SystemExit(f'the wait for the parts lacks {line}')
for step in before:
    if step == restore:
        continue
    if told(proof_part[step][1]) != told(fast_part[step][1]):
        raise SystemExit(f"the step '{step}' of a divided build differs between proof.yml and fast.yml")
for name, steps in (('proof', proof_part), ('fast', fast_part)):
    for step, script in (('Wait for the division', 'wait'), ("Build this machine's modules", 'build')):
        (Path(sys.argv[1]) / f'{name}-{script}.sh').write_text(junit['step_run'](steps[step][2]))
[steps] = junit['results_job_steps'](fast, 'proof')
[step] = [step for step in steps if step[0].strip() == '- name: Require every part']
(Path(sys.argv[1]) / 'fast-require.sh').write_text(junit['step_run'](step))
# The estimate before a check divides by the numbers the workflows give.
def limits(script, fast, proof):
    [table] = re.findall(r'^my %limits = \(\n(.*?)^\);', script, re.M | re.S)
    said = {use: (int(seconds), [int(one) for one in machines.split(',')]) for use, seconds, machines in
            re.findall(r'(\w+) => \{ seconds => (\d+), machines => \[([\d, ]+)\] \}', table)}
    [small] = re.findall(r'\[ "\$COST" -lt (\d+) \]', fast)
    [share] = re.findall(r'share "\$KEY" "\$1" (\d+) ', fast)
    [first] = re.findall(r'^ +divide (\d+)$', fast, re.M)
    [room] = re.findall(r'proof-room\.sh" \d+ \d+ ([\d ]+);', fast)
    [(most, seconds)] = re.findall(r'share "\$KEY" (\d+) (\d+) ', proof)
    asked = {'fast': (int(small), [int(one) for one in room.split()]), 'formal': (int(seconds), [int(most)])}
    return said == asked and small == share and first == room.split()[0]
script = Path('.github/proof-sources.pl').read_text()
proof = Path('.github/workflows/proof.yml').read_text()
if not limits(script, fast, proof):
    raise SystemExit('proof-sources.pl: %limits differs from what fast.yml or proof.yml gives')
for changed in ((script.replace('seconds => 600', 'seconds => 601'), fast, proof), (script, fast.replace('-lt 600 ]', '-lt 601 ]'), proof),
                (script, fast.replace(' 300 300 16 8 6 3;', ' 300 300 16 8 5 3;'), proof), (script, fast, proof.replace('"$KEY" 8 300 ', '"$KEY" 9 300 '))):
    if limits(*changed):
        raise SystemExit('a number changed alone was not told from the others')
# .github/proof-room.sh reads that a run was given its parts by this step's name.
[steps] = junit['results_job_steps'](fast, 'proof-start')
if not any(step[0].strip() == '- name: Give the parts' for step in steps):
    raise SystemExit('fast.yml: proof-room.sh reads the step "Give the parts" of proof-start, which is not there')
# .github/proof-join.sh reads that a part uploaded its products by this step's name.
[steps] = junit['results_job_steps'](fast, 'proof-part')
[step] = [step for step in steps if step[0].strip() == '- name: Upload what this machine made']
if '          name: proof-part-${{ matrix.part }}' not in step:
    raise SystemExit('fast.yml: the step "Upload what this machine made" does not upload the products')
# The report of a divided build names the stages that did not run.
stages = re.findall(r'^    "(proof-[a-z]+|\$build_label) lake (?:exe|build)', Path('.github/proof-check.sh').read_text(), re.M)
if [stage.replace('$build_label', 'proof-build') for stage in stages] != list(junit['LEAN_STAGES']):
    raise SystemExit(f"junit.py: LEAN_STAGES are not the stages of proof-check.sh: {stages}")
PY
for fixture in lib/std/modules.wfg lib/std/time/module.wfm lib/std/process/module.wfm tests/programs/bound_context_block_end.wf tests/programs/heap_run.wf; do
    scope="$work/proof-scope-${fixture//\//-}"
    mkdir "$scope"
    (
        cd "$scope"
        # The fixture supplies its own origin/main, even outside Actions.
        export GITHUB_ACTIONS=true GITHUB_EVENT_NAME=workflow_dispatch COMPARED=true
        git -c init.defaultBranch=main init -q
        git_as_test() {
            git -c user.name=test -c user.email=test@example.invalid -c commit.gpgsign=false "$@"
        }
        git_as_test commit -q --allow-empty -m base
        git update-ref refs/remotes/origin/main HEAD
        mkdir -p "$(dirname "$fixture")"
        printf 'fixture\n' > "$fixture"
        git add -- "$fixture"
        git_as_test commit -q -m "change $fixture"
        mkdir .github
        cp "$(dirname "$script")/merge-base.sh" "$(dirname "$script")/change-scope.sh" .github/
        WHITEFOOT_LOT_MANIFEST= GITHUB_OUTPUT="$scope.out" bash -e "$work/proof-scope.sh"

        base=$(git rev-parse refs/remotes/origin/main)
        head=$(git rev-parse HEAD)
        tail=$(git_as_test commit-tree 'HEAD^{tree}' -p "$base" -p "$head" -m 'land the work')
        git checkout -q --detach "$tail"
        cp "$(dirname "$script")/lot_manifest.py" .github/
        manifest=$(jq -cn --arg base "$base" --arg head "$head" --arg tail "$tail" \
            '{version:1, base:$base, works:[{work:1, item:1, head:$head, commit:$tail}], tail:$tail}')
        digest=$(printf '%s' "$manifest" | shasum -a 256)
        batch=$(printf '{"manifest":%s,"sha256":"%s"}' "$manifest" "${digest%% *}")
        jq -cn --arg commit "$tail" '{inputs:{commit:$commit,call:""}}' > "$work/dispatch"
        for workflow in proof map-sanitizers; do
            if WHITEFOOT_LOT_MANIFEST=$batch GITHUB_EVENT_PATH="$work/dispatch" \
                GITHUB_OUTPUT="$work/batch.out" GITHUB_RUN_ID=42 bash -e "$work/$workflow-scope.sh" > "$work/batch.log" 2>&1 ||
                ! grep -q 'batch dispatch requires a call' "$work/batch.log"; then
                cat "$work/batch.log" >&2
                fail "$workflow did not reject a batch dispatch for the missing call"
            fi
        done
        jq -cn --arg commit "$tail" '{inputs:{commit:$commit,call:"42"}}' > "$work/dispatch"
        WHITEFOOT_LOT_MANIFEST=$batch GITHUB_EVENT_PATH="$work/dispatch" \
            GITHUB_OUTPUT="$scope.batch" GITHUB_RUN_ID=42 bash -e "$work/proof-scope.sh"
        grep -qx 'run=true' "$scope.batch" || fail "the batch skipped a change to $fixture"
    )
    grep -qx 'run=true' "$scope.out" || fail "the proof dispatch skipped a change to $fixture"
done
# Only a verified push may skip the checks. Use the real scope step with a
# stand-in for the record reader, exercised separately in test-gate-scope.sh.
(
    cd "$scope"
    git checkout -q --detach refs/remotes/origin/main
    cat > .github/lot-check.py <<'PY'
import os, sys
assert sys.argv[1:] == ['proof.yml']
print(os.environ['ACTION'])
PY
    push_scope() {
        GITHUB_EVENT_NAME=$1 GITHUB_REF=refs/heads/main ACTION=$2 COMPARED=false WHITEFOOT_LOT_MANIFEST= \
            GITHUB_OUTPUT="$work/push-$1-$2" bash -e "$work/proof-scope.sh" > /dev/null
        cat "$work/push-$1-$2"
    }
    [ "$(push_scope push '')" = run=true ] || fail "an unverified push was not checked"
    [ "$(push_scope push build)" = "build_only=true
run=true" ] || fail "a verified pass did not request just a cache fill"
    [ "$(push_scope workflow_dispatch build)" = run=true ] || fail "a manual check reused a record"
)

# The cases up to the memory section check the stage order, the labels, the
# budget rows, the rebuild classification and the failed-stages line, none of which depends
# on the memory limit. They run with a sudo that asks for a password, so no stage
# makes a cgroup, as on any host that cannot give the limit; with the limit each
# stage costs five sudo calls, about a third of this test's time on a hosted
# runner. The memory section restores the real sudo.
mkdir -p "$work/nosudo"
printf '#!/bin/sh\nexit 1\n' > "$work/nosudo/sudo"
chmod +x "$work/nosudo/sudo"
PATH=$work/nosudo:$PATH

stage_cases() {
rm "$work/bin/nproc"
# Every stage passes: five stages in order, the build one failing on any warning,
# no failed-stages line, status 0.
: > "$FAKE_LAKE_LOG"
FAKE_LAKE_FAILS= bash "$script" "$work/logs-ok" > "$work/ok.txt" 2>&1 || fail "a check whose stages pass exited non-zero"
[ "$(tr '\n' ',' < "$FAKE_LAKE_LOG")" = "exe coverage,build --wfail,env .lake/build/bin/theorems,env .lake/build/bin/runs,env .lake/build/bin/syntax," ] \
    || fail "the stages did not run in order: $(tr '\n' ',' < "$FAKE_LAKE_LOG")"
[ "$(cat "$work/logs-ok/stages")" = "proof-coverage 0
proof-build-unestimated 0
proof-theorems 0
proof-runs 0
proof-syntax 0" ] || fail "the stages file of a passing check is wrong"
! grep -q "proof check failed" "$work/ok.txt" || fail "a passing check printed the failed-stages line"

: > "$FAKE_LAKE_LOG"
WHITEFOOT_PROOF_BUILD_ONLY=true bash "$script" "$work/logs-fill" > "$work/fill.txt" 2>&1 || fail "cache fill failed"
[ "$(cat "$FAKE_LAKE_LOG")" = 'build --wfail' ] || fail "cache fill ran other stages"
[ "$(cat "$work/logs-fill/stages")" = 'proof-build-unestimated 0' ] || fail "missing build result for keep"

# What Lake says again of a module it did not build stays in the stage's log. What
# it says of a module it built, and every fault, is printed.
said=$(printf '%s\n' 'ℹ [1/4] Replayed Whitefoot.Old' 'info: Old.lean:1:0: old depends on axioms: [propext,' ' Quot.sound]' \
    '⚠ [2/4] Replayed Whitefoot.Warned' 'warning: Warned.lean:1:0: unused' \
    'ℹ [3/4] Built Whitefoot.New (1s)' 'info: New.lean:1:0: new' '✖ [4/4] Building Whitefoot.Red' 'error: Red.lean:1:0: unsolved' ' ⊢ False' \
    'ℹ [5/5] Replayed Whitefoot.Last' 'info: Last.lean:1:0: last' 'coverage: 2 problems' '  the first' \
    | bash -c "$(sed -n '/^without_replayed() {/,/^}/p' .github/proof-check.sh); without_replayed")
[ "$said" = '⚠ [2/4] Replayed Whitefoot.Warned
warning: Warned.lean:1:0: unused
ℹ [3/4] Built Whitefoot.New (1s)
info: New.lean:1:0: new
✖ [4/4] Building Whitefoot.Red
error: Red.lean:1:0: unsolved
 ⊢ False
coverage: 2 problems
  the first' ] || fail "the messages of modules Lake did not build are printed, or others are lost: $said"

# WHITEFOOT_CHECK_TIMEOUT is every stage's limit; WHITEFOOT_PROOF_BUILD_TIMEOUT,
# where set, is the build stage's alone, and with it unset every stage keeps the
# limit it inherits (proof.yml sets neither, so its stages keep run-check.pl's
# default).
mkdir -p proof/.lake/build/lib/lean proof/.lake/build/ir
limits() {
    # limits FILE: the limit each stage's start line printed, in stage order.
    sed -n 's/^== START \(proof-[a-z-]*\) (limit \([0-9]*\)s).*/\1=\2/p' "$1" | tr '\n' ' '
}
: > "$FAKE_LAKE_LOG"
WHITEFOOT_PROOF_CACHE=restored WHITEFOOT_CHECK_TIMEOUT=900 WHITEFOOT_PROOF_BUILD_TIMEOUT=1260 FAKE_LAKE_FAILS= bash "$script" "$work/logs-limit" > "$work/limit.txt" 2>&1 \
    || fail "a check with a build limit exited non-zero"
[ "$(limits "$work/limit.txt")" = "proof-coverage=900 proof-build-unestimated=1260 proof-theorems=900 proof-runs=900 proof-syntax=900 " ] \
    || fail "the build limit did not reach the build stage alone: $(limits "$work/limit.txt")"
WHITEFOOT_PROOF_CACHE=restored WHITEFOOT_CHECK_TIMEOUT=900 FAKE_LAKE_FAILS= bash "$script" "$work/logs-limit" > "$work/limit.txt" 2>&1 \
    || fail "a check with no build limit exited non-zero"
[ "$(limits "$work/limit.txt")" = "proof-coverage=900 proof-build-unestimated=900 proof-theorems=900 proof-runs=900 proof-syntax=900 " ] \
    || fail "a build with no limit of its own did not keep the inherited limit: $(limits "$work/limit.txt")"
WHITEFOOT_PROOF_CACHE=restored FAKE_LAKE_FAILS= bash "$script" "$work/logs-limit" > "$work/limit.txt" 2>&1 || fail "a check with no limit exited non-zero"
[ "$(limits "$work/limit.txt")" = "proof-coverage=1800 proof-build-unestimated=1800 proof-theorems=1800 proof-runs=1800 proof-syntax=1800 " ] \
    || fail "a check with no limit set did not keep run-check.pl's default: $(limits "$work/limit.txt")"

# The build stage alone is stopped no earlier than 300 s past its budget: with
# a budget of 200 s for it and for the theorem check and a limit of 10 s, the
# build starts with 500 s and the theorem check with 10 s.
printf '%s\n' 'cpu fast  Test Fast CPU' 'label fast macos windows' \
    'proof-build-unestimated 200 200 200' 'proof-theorems 200 200 200' > "$work/margin-budgets"
printf 'model name\t: Test Fast CPU\n' > "$work/margin-cpuinfo"
: > "$FAKE_LAKE_LOG"
WHITEFOOT_PROOF_CACHE=restored WHITEFOOT_TIME_BUDGET_FILE=$work/margin-budgets WHITEFOOT_CPUINFO=$work/margin-cpuinfo WHITEFOOT_CHECK_TIMEOUT=10 \
    FAKE_LAKE_FAILS= bash "$script" "$work/logs-limit" > "$work/limit.txt" 2>&1 || fail "a check with a budgeted build exited non-zero"
[ "$(limits "$work/limit.txt")" = "proof-coverage=10 proof-build-unestimated=500 proof-theorems=10 proof-runs=10 proof-syntax=10 " ] \
    || fail "the build stage alone was not given its budget's margin: $(limits "$work/limit.txt")"

# With nothing restored and no estimate the build stage is given at least
# 2400 s: a shorter limit, the build's own or the inherited one, is raised to
# it, a longer one stands, and the other stages keep theirs.
rm -rf proof/.lake
for given in "WHITEFOOT_CHECK_TIMEOUT=900 WHITEFOOT_PROOF_BUILD_TIMEOUT=1260 900 2400" \
    "WHITEFOOT_CHECK_TIMEOUT=900 WHITEFOOT_PROOF_BUILD_TIMEOUT=3000 900 3000" \
    "WHITEFOOT_CHECK_TIMEOUT=900 WHITEFOOT_PROOF_BUILD_TIMEOUT= 900 2400"; do
    read -r -a case_words <<< "$given"
    env "${case_words[0]}" "${case_words[1]}" FAKE_LAKE_FAILS= bash "$script" "$work/logs-floor" > "$work/floor.txt" 2>&1 \
        || fail "a check with nothing restored exited non-zero"
    other=${case_words[2]}
    [ "$(limits "$work/floor.txt")" = "proof-coverage=$other proof-build-unestimated=${case_words[3]} proof-theorems=$other proof-runs=$other proof-syntax=$other " ] \
        || fail "the limit of a build with nothing restored and no estimate is wrong for $given: $(limits "$work/floor.txt")"
done

# The workflows set WHITEFOOT_PROOF_CACHE=restored after restoring the kept
# Lake build directory: the build stage then runs under its own label (here the
# directory has no record of its sources, so it has no estimate), the other
# stages and their order do not change, and any other value, or a stray
# `proof/.lake` with the variable unset, is nothing restored: with no module
# timings kept (as here) the build has no estimate and runs as
# `proof-build-unestimated`, cold.
mkdir -p proof/.lake/build/lib/lean/Sub proof/.lake/build/ir/Sub proof/Sub
: > proof/Kept.lean
: > proof/Sub/Kept2.lean
for f in Gone.olean Gone.ilean Gone.trace Sub/Gone2.olean Kept.olean Kept.hash Sub/Kept2.olean; do
    : > "proof/.lake/build/lib/lean/$f"
done
for f in Gone.c Sub/Gone2.c Kept.c Sub/Kept2.c.hash; do
    : > "proof/.lake/build/ir/$f"
done
: > "$FAKE_LAKE_LOG"
WHITEFOOT_PROOF_CACHE=restored FAKE_LAKE_FAILS= bash "$script" "$work/logs-cached" > "$work/cached.txt" 2>&1 || fail "a check with a restored cache exited non-zero"
[ "$(cat "$work/logs-cached/stages")" = "proof-coverage 0
proof-build-unestimated 0
proof-theorems 0
proof-runs 0
proof-syntax 0" ] || fail "a restored cache did not give the build stage its own label"
grep -q '^== START proof-build-unestimated ' "$work/cached.txt" || fail "run-check.pl did not run the build under proof-build-unestimated"
[ -s "$work/logs-cached/proof-build-unestimated.log" ] || fail "the cached build's output was not kept"
[ "$(cat "$work/logs-cached/build-class")" = wide ] || fail "a restored cache with no record of its sources was not classed wide: $(cat "$work/logs-cached/build-class")"
# A restored directory loses the built files of modules with no source and keeps the others.
for gone in lib/lean/Gone.olean lib/lean/Gone.ilean lib/lean/Gone.trace lib/lean/Sub/Gone2.olean ir/Gone.c ir/Sub/Gone2.c; do
    [ ! -e "proof/.lake/build/$gone" ] || fail "the built file $gone of a module with no source was kept"
done
for kept in lib/lean/Kept.olean lib/lean/Kept.hash lib/lean/Sub/Kept2.olean ir/Kept.c ir/Sub/Kept2.c.hash; do
    [ -e "proof/.lake/build/$kept" ] || fail "the built file $kept of a module with a source was deleted"
done
grep -q '^proof-check: deleted 6 built files of modules with no source$' "$work/cached.txt" || fail "the deletion was not reported"
: > "$FAKE_LAKE_LOG"
for f in lib/lean/Gone.olean ir/Gone.c; do : > "proof/.lake/build/$f"; done
WHITEFOOT_PROOF_CACHE=none FAKE_LAKE_FAILS= bash "$script" "$work/logs-other" > "$work/other.txt" 2>&1 || fail "a check with another cache value exited non-zero"
grep -q '^proof-build-unestimated 0$' "$work/logs-other/stages" || fail "a value other than restored changed the build label"
[ "$(cat "$work/logs-other/build-class")" = cold ] || fail "a build with nothing restored was not classed cold"
: > "$FAKE_LAKE_LOG"
FAKE_LAKE_FAILS= bash "$script" "$work/logs-stray" > "$work/stray.txt" 2>&1 || fail "a check with a stray proof/.lake exited non-zero"
grep -q '^proof-build-unestimated 0$' "$work/logs-stray/stages" || fail "a stray proof/.lake changed the build label"
for f in lib/lean/Gone.olean ir/Gone.c; do
    [ -e "proof/.lake/build/$f" ] || fail "a directory the variable does not name as restored lost $f"
done
# The build's limit follows the build stage under its restored-cache label too.
WHITEFOOT_PROOF_CACHE=restored WHITEFOOT_CHECK_TIMEOUT=900 WHITEFOOT_PROOF_BUILD_TIMEOUT=1260 FAKE_LAKE_FAILS= \
    bash "$script" "$work/logs-limit-cached" > "$work/limit-cached.txt" 2>&1 || fail "a restored check with a build limit exited non-zero"
# The label is the restored build's own, whichever the directory's record gives.
cached_label=$(sed -n 2p "$work/logs-limit-cached/stages" | cut -d' ' -f1)
case $cached_label in proof-build-cached | proof-build-unestimated) ;; *) fail "the restored build ran as $cached_label, not under a restored label" ;; esac
[ "$(limits "$work/limit-cached.txt")" = "proof-coverage=900 $cached_label=1260 proof-theorems=900 proof-runs=900 proof-syntax=900 " ] \
    || fail "the build limit did not follow the restored build's label: $(limits "$work/limit-cached.txt")"
deadline_cases
}

# How much a restored build rebuilds sets its estimate, its budget and its class.
# A model of nine modules (the arrows are imports, Sub.C and Sub.D are in a directory):
#
#   A <- B <- Sub.C        F <- G <- H        I
#   A <- Sub.D <- E
#
# The stand-in table holds the row of the build from nothing, which is scaled,
# at 100 s for an estimate of 70 s, the row of the cached build, which is
# scaled, at 200 s, and the row of the build with no estimate at 300 s, a value
# no other row has, so that the budget line of a stage names the row it was held
# to. A second table holds the cached row at 0 s, so that a stage held to it
# always overruns.
tree=$work/tree
mkdir -p "$tree/proof"
ln -s "$(dirname "$script")" "$tree/.github"
cat > "$work/proof-budgets" <<'BUDGETS'
cpu fast  Test Fast CPU
scale proof-build-cached 30 100
scale proof-build 30 100
label fast macos windows
proof-coverage 600 600 600
proof-build 100 100 100
proof-build-cached 200 200 200
proof-build-unestimated 300 300 300
proof-theorems 600 600 600
proof-runs 600 600 600
proof-syntax 600 600 600
BUDGETS
sed 's/^proof-build-cached 200 200 200$/proof-build-cached 0 0 0/' "$work/proof-budgets" > "$work/proof-budgets-zero"
# The budget in seconds of a scaled cell for an estimate printed with three
# decimals, as run-check.pl rounds it: scaled_budget CELL ESTIMATE.
scaled_budget() {
    local cell=$1 whole=${2%.*} fraction=${2#*.}
    echo $(( (cell * (30000 + whole * 1000 + 10#$fraction) + 99999) / 100000 ))
}
printf 'model name\t: Test Fast CPU\n' > "$work/proof-cpuinfo"
# Use exact historical weights and control the processors independently of the
# runner. The stand-in Lake leaves those weights alone.
cat > "$work/bin/nproc" <<'STANDIN'
#!/usr/bin/env bash
printf '%s\n' "$FAKE_PROCESSORS"
STANDIN
chmod +x "$work/bin/nproc"
export FAKE_PROCESSORS=4
time_pairs() {
    # time_pairs SECONDS STEM...: the setup and trace files of each module, as
    # many seconds apart. A stem must name a module file of the tree, so that a
    # stem a shell wrote differently (bash 3.2 does not zero-pad {01..16}) is a
    # failure here and not a fixture of other modules.
    perl -MTime::HiRes=utime -MFile::Basename=dirname -MFile::Path=make_path -e '
        my ($dir, $duration, @stems) = @ARGV;
        for my $stem (@stems) {
            -f "$dir/../../$stem.lean" or die "timing fixture names no module: $stem\n";
            my $start = 1700000000;
            for my $path ("ir/$stem.setup.json", "lib/lean/$stem.trace") {
                my $file = "$dir/$path";
                make_path(dirname($file));
                open my $out, ">", $file or die "$file: $!";
                close $out or die "$file: $!";
                utime($start, $start, $file) == 1 or die "$file: $!";
                $start += $duration;
            }
        }
    ' -- "$tree/proof/.lake/build" "$@" || fail 'could not write timing fixture'
}
module() {
    # module PATH [IMPORT ...]: a module file that imports the others named.
    # The directory and the name come from the path by expansion: this runs for
    # every module of every model, and a process for each cost more than the check.
    path=$1
    shift
    case $path in
    */*) mkdir -p "$tree/proof/${path%/*}" ;;
    esac
    # Not `name`: the cases that call this keep their own in a local, which a
    # function called from them would overwrite.
    local file=${path##*/}
    { for imported in "$@"; do echo "import $imported"; done; echo "def ${file%.lean} := 1"; } > "$tree/proof/$path"
}
model() {
    rm -rf "$tree/proof"
    mkdir -p "$tree/proof"
    module A.lean
    module B.lean A
    module Sub/C.lean B
    module Sub/D.lean A
    module E.lean Sub.D
    module F.lean
    module G.lean F
    module H.lean G
    module I.lean
    echo "-- not a module of the model" > "$tree/proof/lakefile.lean"
}
# The check, run in the model's checkout: check NAME [FAKE_LAKE_FAILS] with
# WHITEFOOT_PROOF_CACHE as the caller sets it; the output is $work/NAME.txt,
# the stages' file $work/logs-NAME/stages and the budget record $work/NAME-record.
run_model() {
    local name=$1
    (
        cd "$tree"
        WHITEFOOT_TIME_BUDGET_FILE=${BUDGET_TABLE:-$work/proof-budgets} WHITEFOOT_CPUINFO=$work/proof-cpuinfo \
            WHITEFOOT_TIME_BUDGET_RECORD=$work/$name-record FAKE_LAKE_FAILS=${2:-} \
            bash "$script" "$work/logs-$name" > "$work/$name.txt" 2>&1
    ) || true
}
# Restore the source record from the cold build of the same nine-module model,
# with one second of previous timing for each module, or with none (`untimed`).
keep_build() {
    model
    mkdir -p "$tree/proof/.lake/build/ir" "$tree/proof/.lake/build/lib/lean"
    cp "$work/model-sources" "$record"
    [ "${1:-}" = untimed ] || time_pairs 1 A B Sub/C Sub/D E F G H I
}
# What a restored run printed and ran: expect_build NAME LABEL "K of N modules ... built)" CLASS
expect_build() {
    name=$1 label=$2 line=$3 class=$4
    grep -q "^proof-check: $line; the build runs as $label, held to " "$work/$name.txt" \
        || fail "$name did not report '$line' and the label $label: $(grep '^proof-check:' "$work/$name.txt" | tr '\n' '|')"
    grep -q "^$label 0\$" "$work/logs-$name/stages" || fail "$name did not run the build as $label"
    grep -q "^== START $label " "$work/$name.txt" || fail "run-check.pl did not start the build as $label in $name"
    [ "$(cat "$work/logs-$name/build-class")" = "$class" ] \
        || fail "$name was classed $(cat "$work/logs-$name/build-class"), not $class"
}
# The budget of a scaled build follows its estimate: expect_budget NAME LABEL SECONDS
# is the line the stage printed and the budget it recorded for the engine.
expect_budget() {
    name=$1 label=$2 seconds=$3
    grep -q "^== BUDGET $label: [0-9.]* s of $seconds s ([a-z]*) ==\$" "$work/$name.txt" \
        || fail "$name was not held to $seconds s as $label: $(grep "^== BUDGET $label:" "$work/$name.txt")"
    expect_recorded_build "$name" "$label" "$seconds"
}

expect_recorded_build() {
    local name=$1 label=$2 budget=$3
    awk -F '\t' -v label="$label" -v budget="$budget" '
        /^proof-build(\t|-)/ {
            count++
            matched = (NF == 3 && $1 == label && $3 != "" && $3 == budget)
        }
        END { exit !(count == 1 && matched) }
    ' "$work/$name-record.stages" || fail "$name did not record $label with a $budget s budget"
}

# Nothing restored and no module timings kept: the build has no estimate and is
# held to the row of that, whatever proof/.lake holds, and a passing one leaves
# the record of every module file (and not the lakefile) in it, with the hash of
# its bytes. The stand-in Lake leaves no stamps, so no timings are written.
model
unset WHITEFOOT_PROOF_CACHE
run_model fresh
grep -q '^proof-check: nothing restored and no usable module timings kept; the build runs as proof-build-unestimated$' "$work/fresh.txt" \
    || fail "a build with nothing restored and no timings did not say so: $(grep '^proof-check:' "$work/fresh.txt" | tr '\n' '|')"
grep -q '^proof-build-unestimated 0$' "$work/logs-fresh/stages" || fail "a build with nothing restored and no timings was not labelled proof-build-unestimated"
grep -q '^== BUDGET proof-build-unestimated: [0-9.]* s of 300 s ([a-z]*) ==$' "$work/fresh.txt" || fail "a build with nothing restored and no timings was not held to the row of no estimate"
expect_recorded_build fresh proof-build-unestimated 300
[ "$(cat "$work/logs-fresh/build-class")" = cold ] || fail "a build with nothing restored and no timings was not classed cold"
[ ! -e "$tree/proof/whitefoot-times" ] || fail "a build with no stamps left module timings: $(cat "$tree/proof/whitefoot-times")"
record=$tree/proof/.lake/whitefoot-sources
[ "$(wc -l < "$record" | tr -d ' ')" -eq 9 ] || fail "the record does not hold one line for each of the nine module files: $(cat "$record")"
[ "$(cut -d' ' -f2 "$record" | tr '\n' ' ')" = "A.lean B.lean E.lean F.lean G.lean H.lean I.lean Sub/C.lean Sub/D.lean " ] \
    || fail "the record names the wrong files or not in order: $(cut -d' ' -f2 "$record" | tr '\n' ' ')"
[ "$(grep ' Sub/C.lean$' "$record" | cut -d' ' -f1)" = "$(perl -MDigest::SHA=sha1_hex -0777 -ne 'print sha1_hex($_)' "$tree/proof/Sub/C.lean")" ] \
    || fail "the record's hash of Sub/C.lean is not the SHA-1 of the file"
grep -q '^model name' "$work/fresh.txt" && grep -q 'Test Fast CPU' "$work/fresh.txt" || fail "the check did not print the CPU model line of WHITEFOOT_CPUINFO"
[ "$(head -n 1 "$work/fresh.txt")" = "$(printf 'model name\t: Test Fast CPU')" ] || fail "the CPU model line is not the first line of the output"
test ! -s "$work/fresh-record" || fail "a build within its row left an entry in the budget record: $(cat "$work/fresh-record")"
cp "$record" "$work/model-sources"

cold_cases() {
# A passing build leaves the interval of each module it has stamps for, as
# milliseconds and the module file, in proof/whitefoot-times.
model
mkdir -p "$tree/proof/.lake/build/ir" "$tree/proof/.lake/build/lib/lean"
time_pairs 2 A Sub/C F
time_pairs 3 B
run_model stamped
grep -q '^proof-build-unestimated 0$' "$work/logs-stamped/stages" || fail "the build that leaves timings did not pass"
[ "$(cat "$tree/proof/whitefoot-times")" = "2000 A.lean
3000 B.lean
2000 F.lean
2000 Sub/C.lean" ] || fail "a passing build did not leave the intervals of its stamped modules: $(cat "$tree/proof/whitefoot-times")"

# Nothing restored but module timings kept: the whole model is the rebuild and
# its estimate comes from them, as a restored build's comes from the stamps.
# A is 2 s, the other modules 1 s, I has no timing and takes the median of the
# eight known (1 s), a module the tree has no more and a line that is no timing
# are not read: 10 s of work over 2 processors, and the longest chain of 4 s over
# 2 processors is less, so the estimate is 5 s, wide by nothing but the count,
# and the build runs as proof-build with a budget that follows it.
model
cat > "$tree/proof/whitefoot-times" <<'TIMES'
2000 A.lean
1000 B.lean
1000 Sub/C.lean
1000 Sub/D.lean
1000 E.lean
1000 F.lean
1000 G.lean
1000 H.lean
7000 Gone.lean
not a timing
TIMES
FAKE_PROCESSORS=2 run_model cold-timed
grep -q '^proof-check: nothing restored; the build runs as proof-build$' "$work/cold-timed.txt" || fail "a build from nothing with timings did not say so: $(grep '^proof-check:' "$work/cold-timed.txt" | tr '\n' '|')"
grep -q '^proof-check: estimated rebuild 5.000 s of 5.000 s (2 processors, 8 of 9 previous module timings); every module to build$' "$work/cold-timed.txt" \
    || fail "a build from nothing did not report its estimate: $(grep '^proof-check:' "$work/cold-timed.txt" | tr '\n' '|')"
grep -q '^proof-build 0$' "$work/logs-cold-timed/stages" || fail "a build from nothing with timings was not labelled proof-build"
grep -q '^== START proof-build ' "$work/cold-timed.txt" || fail "run-check.pl did not start the build as proof-build"
[ "$(cat "$work/logs-cold-timed/build-class")" = cold ] || fail "a build from nothing with timings was not classed cold"
expect_budget cold-timed proof-build "$(scaled_budget 100 5.000)"
test ! -s "$work/cold-timed-record" || fail "a build from nothing within its budget left an entry in the budget record: $(cat "$work/cold-timed-record")"
# The stand-in Lake left no stamps, so the passing build leaves no timings
# either, and the build that follows has none to estimate from.
[ ! -e "$tree/proof/whitefoot-times" ] || fail "a build with no stamps kept the timings it started with"
# The same timings held to a row of 0 s overrun, and the record names the row.
model
printf '2000 A.lean\n1000 B.lean\n' > "$tree/proof/whitefoot-times"
sed 's/^proof-build 100 100 100$/proof-build 0 0 0/' "$work/proof-budgets" > "$work/proof-budgets-zero-cold"
BUDGET_TABLE=$work/proof-budgets-zero-cold FAKE_PROCESSORS=1 run_model cold-zero
grep -q '^  [A-Z-]*: proof-build took [0-9.]* s, over its 0 s [a-z]* budget$' "$work/cold-zero-record" \
    || fail "a build from nothing held to a cell of 0 s did not record an overrun: $(cat "$work/cold-zero-record")"
expect_recorded_build cold-zero proof-build 0
# Timings with no positive interval for any module of the tree are no estimate.
model
printf '1000 Gone.lean\n' > "$tree/proof/whitefoot-times"
run_model cold-gone
grep -q '^proof-build-unestimated 0$' "$work/logs-cold-gone/stages" || fail "timings of no module of the tree did not leave the build without an estimate"
# A failed build deletes the timings with the record of its sources, so that
# the next build does not estimate from what a failed one started with.
model
printf '2000 A.lean\n' > "$tree/proof/whitefoot-times"
FAKE_PROCESSORS=1 run_model cold-failed build
grep -q '^proof-build 1$' "$work/logs-cold-failed/stages" || fail "the failed build from nothing was not run as proof-build"
[ ! -e "$tree/proof/whitefoot-times" ] || fail "a failed build left module timings"
# The shipped table holds the build from nothing to a scaled row, so a build
# with its estimate has a budget and the record names no row problem. Linux
# only: the macos cell of the row is `-`, which gives no budget to print.
if [ "$(uname -s)" = Linux ]; then
    model
    printf '2000 A.lean\n1000 B.lean\n' > "$tree/proof/whitefoot-times"
    BUDGET_TABLE=$(dirname "$script")/time-budgets.txt FAKE_PROCESSORS=1 run_model cold-shipped
    grep -q '^== BUDGET proof-build: [0-9.]* s of [1-9][0-9]* s (linux) ==$' "$work/cold-shipped.txt" \
        || fail "the shipped table gave no budget to a build from nothing with an estimate: $(grep -i 'budget\|scaled row' "$work/cold-shipped.txt" | tr '\n' '|')"
    ! grep -q 'needs WHITEFOOT_BUDGET_ESTIMATE' "$work/cold-shipped.txt" "$work/cold-shipped-record" 2> /dev/null \
        || fail "the shipped row of the build from nothing was not given the estimate it scales by"
fi
}

restored_cases() {
# Every module took one second to build last time and the stand-in nproc says
# one processor, so a rebuild's estimate is its modules in seconds, or its longest
# chain if that is longer. A restored run that changes one module nothing imports
# rebuilds one of nine: it runs as proof-build-cached, narrow, with an estimate
# of 1 s and the budget the cell gives for it, and no change in the stages that
# follow.
export WHITEFOOT_PROOF_CACHE=restored
export FAKE_PROCESSORS=1
keep_build
echo "-- changed" >> "$tree/proof/Sub/C.lean"
run_model leaf
expect_build leaf proof-build-cached "1 of 9 modules to rebuild (1 changed since the kept directory was built)" narrow
grep -q 'held to proof-build-cached$' "$work/leaf.txt" || fail "a narrow build was not reported held to its own row"
grep -q '^proof-check: estimated rebuild 1.000 s of 9.000 s (1 processors, 9 of 9 previous module timings); narrow by count and estimated time$' "$work/leaf.txt" \
    || fail "a narrow build did not report its estimate: $(grep '^proof-check:' "$work/leaf.txt" | tr '\n' '|')"
expect_budget leaf proof-build-cached "$(scaled_budget 200 1.000)"
test ! -s "$work/leaf-record" || fail "a build within its budget left an entry in the budget record: $(cat "$work/leaf-record")"
[ "$(wc -l < "$work/logs-leaf/stages" | tr -d ' ')" -eq 5 ] || fail "a narrow build changed the stages"
# Held to a row of 0 s the same build overruns, and the record names the row.
BUDGET_TABLE=$work/proof-budgets-zero run_model leaf-zero
grep -q '^  [A-Z-]*: proof-build-cached took [0-9.]* s, over its 0 s [a-z]* budget$' "$work/leaf-zero-record" \
    || fail "a build held to a cell of 0 s did not record an overrun: $(cat "$work/leaf-zero-record")"
expect_recorded_build leaf-zero proof-build-cached 0

# The count follows imports through every step: a change of A rebuilds A, B,
# Sub.C, Sub.D and E, 5 of 9, which is more than a third, so the build is wide;
# it keeps the label and the row of every restored build, and its budget follows
# its larger estimate of 5 s.
keep_build
echo "-- changed" >> "$tree/proof/A.lean"
run_model wide
expect_build wide proof-build-cached "5 of 9 modules to rebuild (1 changed since the kept directory was built)" wide
grep -q 'held to proof-build-cached$' "$work/wide.txt" || fail "a wide build was not reported held to the restored build's row"
expect_budget wide proof-build-cached "$(scaled_budget 200 5.000)"
test ! -s "$work/wide-record" || fail "a wide build within its budget left an entry in the budget record: $(cat "$work/wide-record")"
[ "$(scaled_budget 200 5.000)" -gt "$(scaled_budget 200 1.000)" ] || fail "the budget of a larger rebuild is not larger"

# A third exactly is narrow and one module over it is wide: a change of F
# rebuilds F, G and H, 3 of 9 and then 3 of 8 once I is gone.
keep_build
echo "-- changed" >> "$tree/proof/F.lean"
run_model third
expect_build third proof-build-cached "3 of 9 modules to rebuild (1 changed since the kept directory was built)" narrow
expect_budget third proof-build-cached "$(scaled_budget 200 3.000)"
keep_build
echo "-- changed" >> "$tree/proof/F.lean"
rm "$tree/proof/I.lean"
run_model over
expect_build over proof-build-cached "3 of 8 modules to rebuild (1 changed since the kept directory was built)" wide
expect_budget over proof-build-cached "$(scaled_budget 200 3.000)"

# A new module is changed, and a deleted one adds nothing by itself.
keep_build
module J.lean A
run_model new
expect_build new proof-build-cached "1 of 10 modules to rebuild (1 changed since the kept directory was built)" narrow
keep_build
rm "$tree/proof/I.lean"
run_model deleted
expect_build deleted proof-build-cached "0 of 8 modules to rebuild (0 changed since the kept directory was built)" narrow
expect_budget deleted proof-build-cached "$(scaled_budget 200 0.000)"

# No change at all rebuilds nothing; a lakefile or a file that is not a module
# does not count as a module or as a change.
keep_build
echo "-- changed" >> "$tree/proof/lakefile.lean"
run_model same
expect_build same proof-build-cached "0 of 9 modules to rebuild (0 changed since the kept directory was built)" narrow

# A restored directory with no timing of any module, as one built before the
# estimate existed, has no estimate: the build runs as proof-build-unestimated,
# is wide and is held to the row of that name, not to the row of a build from
# nothing or to a scaled one.
keep_build untimed
echo "-- changed" >> "$tree/proof/Sub/C.lean"
run_model untimed
expect_build untimed proof-build-unestimated "1 of 9 modules to rebuild (1 changed since the kept directory was built)" wide
grep -q '^proof-check: using module count only; no positive previous module timings$' "$work/untimed.txt" \
    || fail "a restore with no timings did not say it has no estimate"
expect_budget untimed proof-build-unestimated 300

# A restored directory with no record of its sources, as one saved before
# the record, or after a failed build, has no estimate either.
keep_build
rm -f "$tree/proof/.lake/whitefoot-sources"
echo "-- changed" >> "$tree/proof/Sub/C.lean"
run_model norecord
grep -q '^proof-check: the kept directory has no record of its sources; the build runs as proof-build-unestimated, held to proof-build-unestimated$' "$work/norecord.txt" \
    || fail "a restored directory with no record was not reported without an estimate"
grep -q '^proof-build-unestimated 0$' "$work/logs-norecord/stages" || fail "a restored directory with no record was not labelled proof-build-unestimated"
[ "$(cat "$work/logs-norecord/build-class")" = wide ] || fail "a restored directory with no record was not classed wide"
expect_budget norecord proof-build-unestimated 300
}

unfinished_cases() {
export WHITEFOOT_PROOF_CACHE=restored FAKE_PROCESSORS=1
# A failed build leaves in the record what it finished and what it did not have
# to make, so that its directory can be kept. A change of B, F and I rebuilds
# six modules. The build finishes F, G and I and begins B and H, and Sub.C, which
# imports B, is never begun: the record leaves out those three, whose last times
# are 3, 5 and 4 s. The stages after the failed build still run.
keep_build
time_pairs 3 B
time_pairs 4 Sub/C
time_pairs 5 H
for changed in B F I; do echo "-- changed" >> "$tree/proof/$changed.lean"; done
FAKE_LAKE_FINISHED="F G I" FAKE_LAKE_BEGUN="B H" run_model failed build
grep -q '^proof-build-cached 1$' "$work/logs-failed/stages" || fail "the failed build was not in the stages file"
grep -q '^proof-syntax 0$' "$work/logs-failed/stages" || fail "the stages after a failed build did not run"
[ "$(cut -d' ' -f2 "$record" | tr '\n' ' ')" = "A.lean E.lean F.lean G.lean I.lean Sub/D.lean " ] \
    || fail "the record after a failed build does not name the finished and the untouched modules alone: $(cut -d' ' -f2 "$record" | tr '\n' ' ')"
[ "$(grep ' F.lean$' "$record" | cut -d' ' -f1)" = "$(perl -MDigest::SHA=sha1_hex -0777 -ne 'print sha1_hex($_)' "$tree/proof/F.lean")" ] \
    || fail "the record after a failed build does not hold the source F was built from"
[ "$(cat "$work/logs-failed/unfinished")" = 12 ] || fail "the failed build's unfinished modules were counted as $(cat "$work/logs-failed/unfinished") s, not 12"
[ ! -e "$tree/proof/whitefoot-times" ] || fail "a failed build left module timings"
# The next restore rebuilds those three. Their stamps give no interval, so
# their times come from the kept timings.
printf '3000 B.lean\n4000 Sub/C.lean\n5000 H.lean\n' > "$tree/proof/whitefoot-times"
run_model after-failed
expect_build after-failed proof-build-cached "3 of 9 modules to rebuild (3 changed since the kept directory was built)" wide
grep -q '^proof-check: estimated rebuild 12.000 s of ' "$work/after-failed.txt" \
    || fail "the restore of a failed build's directory did not estimate from the kept timings: $(grep '^proof-check: estimated' "$work/after-failed.txt")"
[ "$(wc -l < "$record" | tr -d ' ')" -eq 9 ] || fail "the passing build after a failed one did not record every module"
[ ! -e "$work/logs-after-failed/unfinished" ] || fail "a passing build left the seconds of unfinished modules"
# A build stopped at its limit: the modules Lake began and neither finished nor
# reported failed are named, B here and not H, and the check names the stages
# that did not run.
printf 'label fast macos windows\n' > "$work/no-budgets"
keep_build
for changed in B F I; do echo "-- changed" >> "$tree/proof/$changed.lean"; done
BUDGET_TABLE=$work/no-budgets WHITEFOOT_PROOF_BUILD_TIMEOUT=1 FAKE_LAKE_FINISHED="F G I" FAKE_LAKE_BEGUN="B H" \
    FAKE_LAKE_FAILED=H FAKE_LAKE_HANG=60 run_model hung
grep -q '^proof-build-cached 124$' "$work/logs-hung/stages" || fail "the hung build was not stopped at its limit: $(cat "$work/logs-hung/stages")"
[ "$(grep -c '^proof-check: compiling when the build was stopped: ' "$work/logs-hung/proof-build-cached.log")" -eq 1 ] \
    && grep -Eq '^proof-check: compiling when the build was stopped: B\.lean \(begun [0-9]+ s before\)$' "$work/logs-hung/proof-build-cached.log" \
    || fail "the stopped build did not name B alone: $(grep 'compiling\|being elaborated' "$work/hung.txt")"
[ "$(tail -n 3 "$work/hung.txt" | sed 's/begun [0-9]* s/begun N s/')" = "proof-check: compiling when the build was stopped: B.lean (begun N s before)
proof check failed in: proof-build-cached (exit 124)
proof check did not run: proof-theorems, proof-runs, proof-syntax" ] \
    || fail "a stopped check does not end with the module, the failure and what did not run: $(tail -n 3 "$work/hung.txt")"
[ "$(cat "$work/logs-hung/finished")" = 3 ] || fail "the stopped build finished 3 modules it had to make, not $(cat "$work/logs-hung/finished")"

# A module a stage before the build made is finished: it stays in the record.
keep_build
echo "-- changed" >> "$tree/proof/A.lean"
FAKE_LAKE_COVERAGE_BUILDS=A run_model before-build build
grep -q ' A\.lean$' "$record" || fail "a module built before the build stage was left out of the record: $(cut -d' ' -f2 "$record" | tr '\n' ' ')"

# A failed build of a directory with no record cannot tell what was up to date,
# so only what it finished is recorded.
keep_build
rm -f "$record"
FAKE_LAKE_FINISHED="F" run_model failed-unknown build
[ "$(cut -d' ' -f2 "$record")" = F.lean ] || fail "a failed build of a directory with no record recorded more than it finished: $(cut -d' ' -f2 "$record" | tr '\n' ' ')"
}

timing_cases() {
export WHITEFOOT_PROOF_CACHE=restored
# The cases above run every stage through run-check.pl. The timing cases need
# its real budget and exit handling for the build stage only.
basic_tree=$tree
tree=$work/timing-tree
export FAKE_PROCESSORS=4
mkdir -p "$tree/.github"
ln -s "$(dirname "$script")/run-check.pl" "$tree/.github/run-build-check.pl"
cat > "$tree/.github/run-check.pl" <<'STANDIN'
use strict;
use warnings;
use FindBin qw($Bin);
exit 0 if $ARGV[0] =~ /\Aproof-(?:coverage|theorems|runs|syntax)\z/;
exec $^X, "$Bin/run-build-check.pl", @ARGV or die "run build check: $!";
STANDIN
record=$tree/proof/.lake/whitefoot-sources

timed_model() {
    local count=$1 index stem
    local -a stems=()
    rm -rf "$tree/proof"
    mkdir -p "$tree/proof/.lake/build/ir" "$tree/proof/.lake/build/lib/lean"
    for ((index = 1; index <= count; index++)); do
        printf -v stem 'M%02d' "$index"
        printf 'def %s := 1\n' "$stem" > "$tree/proof/$stem.lean"
        stems+=("$stem")
    done
    time_pairs 1 "${stems[@]}"
}
keep_timed() {
    # The cold-build tests already check record creation. Prepare just the
    # previous hashes here so each fixture runs the five stages only once.
    ( cd "$tree/proof" && perl -MDigest::SHA=sha1_hex -0777 -ne 'print sha1_hex($_), " $ARGV\n"' *.lean ) \
        > "$record" || fail "$1 could not write a source record"
}
edit_modules() {
    local stem
    for stem in "$@"; do
        echo "-- changed" >> "$tree/proof/$stem.lean"
    done
}
check_estimate() {
    # check_estimate NAME KIND REBUILT CHANGED COUNT DIAGNOSTIC: KIND is the
    # class of a build with an estimate, narrow or wide, or `unestimated`, a
    # build with none. The first two run as proof-build-cached with a budget
    # scaled to the estimate the diagnostic prints; the last as
    # proof-build-unestimated with the cell of that row.
    local name=$1 kind=$2 rebuilt=$3 changed=$4 count=$5 diagnostic=$6
    local label=proof-build-cached class=$kind budget estimate
    if [ "$kind" = unestimated ]; then
        label=proof-build-unestimated class=wide budget=300
    else
        estimate=${diagnostic#estimated rebuild }
        estimate=${estimate%% s of *}
        budget=$(scaled_budget 200 "$estimate")
    fi
    run_model "$name"
    expect_build "$name" "$label" "$rebuilt of $count modules to rebuild ($changed changed since the kept directory was built)" "$class"
    grep -Fxq "proof-check: $diagnostic" "$work/$name.txt" || fail "$name did not report '$diagnostic'"
    expect_budget "$name" "$label" "$budget"
    test ! -s "$work/$name-record" || fail "$name left an unexpected overrun: $(cat "$work/$name-record")"
}

# Run independent cases in subshells so an old classifier exposes every case
# that distinguishes it in the same CI run.
timing_failures=0
timing_case() {
    ( "$@" ) || timing_failures=$((timing_failures + 1))
}
serial() {
    local name=$1 kind=$2 whole=$3 reason=$4
    timed_model 16
    module M02.lean M01
    keep_timed "$name"
    edit_modules M01
    check_estimate "$name" "$kind" 2 1 16 \
        "estimated rebuild 2.000 s of $whole s ($FAKE_PROCESSORS processors, 16 of 16 previous module timings); $reason"
}
timing_case serial serial-four wide 4.000 'wide by estimated time'
FAKE_PROCESSORS=2 timing_case serial serial-two narrow 8.000 'narrow by count and estimated time'

independent() {
    timed_model 16
    module M02.lean M01
    keep_timed independent
    edit_modules M03 M04
    check_estimate independent narrow 2 2 16 \
        'estimated rebuild 1.000 s of 4.000 s (4 processors, 16 of 16 previous module timings); narrow by count and estimated time'
}
timing_case independent

meta_import() {
    # Lean's module header accepts `public meta import`. Lake still builds
    # the imported module first, so the two rebuilt modules form a chain.
    timed_model 16
    printf 'module\n' > "$tree/proof/M01.lean"
    printf 'module\npublic meta import M01\n' > "$tree/proof/M02.lean"
    keep_timed meta-import
    edit_modules M01
    check_estimate meta-import wide 2 1 16 \
        'estimated rebuild 2.000 s of 4.000 s (4 processors, 16 of 16 previous module timings); wide by estimated time'
}
timing_case meta_import

commented_import() {
    # Lean skips block comments. The old count rule kept this build narrow,
    # and the example inside the comment cannot add a serial build step.
    timed_model 16
    cat > "$tree/proof/M02.lean" <<'LEAN'
/-
/- Nested comment. -/
import M01
-/
def exampleText := r#"
import M01
"#
LEAN
    keep_timed commented-import
    edit_modules M01
    check_estimate commented-import narrow 1 1 16 \
        'estimated rebuild 1.000 s of 4.000 s (4 processors, 16 of 16 previous module timings); narrow by count and estimated time'
}
timing_case commented_import

unicode_import() {
    local name=$1 edited=$2 kind=$3 rebuilt=$4 reason=$5
    timed_model 16
    mv "$tree/proof/M02.lean" "$tree/proof/M01℘.lean"
    mv "$tree/proof/M05.lean" "$tree/proof/all℘.lean"
    mv "$tree/proof/M06.lean" "$tree/proof/℘.lean"
    time_pairs 1 'M01℘' 'all℘' '℘'
    # Lake consumes the `all` prefix in its header parser and schedules ℘.
    printf 'module\nimport M01℘\nimport all℘\nimport M04\n' > "$tree/proof/M03.lean"
    keep_timed "$name"
    edit_modules "$edited"
    check_estimate "$name" "$kind" "$rebuilt" 1 16 \
        "estimated rebuild $rebuilt.000 s of 4.000 s (4 processors, 16 of 16 previous module timings); $reason"
}
timing_case unicode_import unicode-name 'M01℘' wide 2 'wide by estimated time'
timing_case unicode_import unicode-prefix M01 narrow 1 'narrow by count and estimated time'
timing_case unicode_import after-unicode M04 wide 2 'wide by estimated time'
timing_case unicode_import keyword-dependency '℘' wide 2 'wide by estimated time'
timing_case unicode_import keyword-prefix 'all℘' narrow 1 'narrow by count and estimated time'

full_chain() {
    local index predecessor name
    timed_model 12
    for ((index = 2; index <= 8; index++)); do
        printf -v predecessor 'M%02d' "$((index - 1))"
        printf -v name 'M%02d' "$index"
        module "$name.lean" "$predecessor"
    done
    keep_timed full-chain
    edit_modules M07
    # The whole chain costs eight seconds, but six members are already built.
    check_estimate full-chain narrow 2 1 12 \
        'estimated rebuild 2.000 s of 8.000 s (4 processors, 12 of 12 previous module timings); narrow by count and estimated time'
}
timing_case full_chain

parallel_work() {
    timed_model 18
    time_pairs 2 M01 M02 M03 M04 M05 M06
    keep_timed parallel-work
    edit_modules M01 M02 M03 M04 M05 M06
    check_estimate parallel-work wide 6 6 18 \
        'estimated rebuild 3.000 s of 6.000 s (4 processors, 18 of 18 previous module timings); wide by estimated time'
}
timing_case parallel_work

time_boundary() {
    local name=$1 duration=$2 kind=$3 rebuild=$4 whole=$5 reason=$6
    timed_model 12
    time_pairs "$duration" M01
    keep_timed "$name"
    edit_modules M01
    check_estimate "$name" "$kind" 1 1 12 \
        "estimated rebuild $rebuild s of $whole s (4 processors, 12 of 12 previous module timings); $reason"
}
timing_case time_boundary time-third 1 narrow 1.000 3.000 'narrow by count and estimated time'
timing_case time_boundary time-over 1.004 wide 1.004 3.001 'wide by estimated time'

all_stems=()
for index in {1..16}; do
    printf -v stem 'M%02d' "$index"
    all_stems+=("$stem")
done
absolute_chain() {
    local name=$1 duration=$2 kind=$3 reason=$4
    timed_model 16
    time_pairs 125 "${all_stems[@]}"
    time_pairs "$duration" M01
    keep_timed "$name"
    edit_modules M01
    check_estimate "$name" "$kind" 1 1 16 \
        "estimated rebuild $duration s of 500.000 s (4 processors, 16 of 16 previous module timings); $reason"
}
timing_case absolute_chain absolute-equal 125.000 narrow 'narrow by count and estimated time'
timing_case absolute_chain absolute-chain-over 125.001 wide 'wide by estimated time over 125 s'

absolute_parallel() {
    timed_model 16
    time_pairs 100 "${all_stems[@]}"
    time_pairs 100.004 M01
    keep_timed absolute-parallel-over
    edit_modules M01 M02 M03 M04 M05
    check_estimate absolute-parallel-over wide 5 5 16 \
        'estimated rebuild 125.001 s of 400.001 s (4 processors, 16 of 16 previous module timings); wide by estimated time over 125 s'
}
timing_case absolute_parallel

shared_predecessor() {
    timed_model 12
    module M02.lean M01
    module M03.lean M01
    module M04.lean M02 M03 M02
    keep_timed shared
    edit_modules M01
    FAKE_PROCESSORS=1 check_estimate shared narrow 4 1 12 \
        'estimated rebuild 4.000 s of 12.000 s (1 processors, 12 of 12 previous module timings); narrow by count and estimated time'
}
timing_case shared_predecessor

partial_history() {
    timed_model 8
    time_pairs 4 M01
    time_pairs 2 M02
    time_pairs 0.5 M03
    time_pairs -1 M05
    time_pairs 0 M06
    time_pairs 60 M07
    rm "$tree/proof/.lake/build/ir/M04.setup.json" "$tree/proof/.lake/build/lib/lean/M08.trace"
    keep_timed partial
    edit_modules M01
    rm "$tree/proof/M07.lean"
    module M09.lean
    FAKE_PROCESSORS=1 check_estimate partial wide 2 2 8 \
        'estimated rebuild 6.000 s of 17.000 s (1 processors, 3 of 8 previous module timings); wide by estimated time'
}
timing_case partial_history

count_wide() {
    timed_model 12
    time_pairs 100 M12
    keep_timed count-wide
    edit_modules M01 M02 M03 M04 M05
    check_estimate count-wide wide 5 5 12 \
        'estimated rebuild 1.250 s of 100.000 s (4 processors, 12 of 12 previous module timings); wide by module count'
}
timing_case count_wide

no_history() {
    keep_build untimed
    edit_modules Sub/C
    check_estimate no-history unestimated 1 1 9 'using module count only; no positive previous module timings'
}
timing_case no_history

no_processors() {
    timed_model 9
    keep_timed no-processors
    edit_modules M01
    FAKE_PROCESSORS=0 check_estimate no-processors unestimated 1 1 9 \
        'using module count only; could not determine the available processor count'
}
timing_case no_processors

cyclic_imports() {
    timed_model 9
    module M01.lean M02
    module M02.lean M01
    keep_timed cycle
    edit_modules M01
    check_estimate cycle unestimated 2 1 9 'using module count only; the import graph has a cycle'
}
timing_case cyclic_imports
[ "$timing_failures" -eq 0 ] || fail "$timing_failures timing cases failed"
tree=$basic_tree
record=$tree/proof/.lake/whitefoot-sources

# Without a CPU file the check prints no model line and goes on.
keep_build
( cd "$tree" && WHITEFOOT_CPUINFO=$work/absent WHITEFOOT_TIME_BUDGET_FILE=$work/proof-budgets \
    bash "$script" "$work/logs-nocpu" > "$work/nocpu.txt" 2>&1 ) || fail "a check without a CPU file failed"
if grep -q 'model name' "$work/nocpu.txt"; then fail "the check printed a model line with no CPU file"; fi
unset WHITEFOOT_PROOF_CACHE
}

failure_cases() {
# The build and the theorem check fail: the stages after them still run, the
# line naming the failed stages is the last of the output, and the status is 1.
: > "$FAKE_LAKE_LOG"
status=0
FAKE_LAKE_FAILS="build,exe theorems" bash "$script" "$work/logs-bad" > "$work/bad.txt" 2>&1 || status=$?
[ "$status" -eq 1 ] || fail "a failed check exited $status, not 1"
[ "$(wc -l < "$FAKE_LAKE_LOG")" -eq 5 ] || fail "a failed stage stopped the ones after it: $(tr '\n' ',' < "$FAKE_LAKE_LOG")"
grep -q '^proof-build-unestimated 1$' "$work/logs-bad/stages" || fail "the failed build is not in the stages file"
grep -q '^proof-syntax 0$' "$work/logs-bad/stages" || fail "the last stage after the failure did not run"
last_end=$(grep -n '^== END proof-syntax' "$work/bad.txt" | cut -d: -f1 || true)
last_line=$(wc -l < "$work/bad.txt")
[ -n "$last_end" ] && [ "$last_end" -lt "$last_line" ] || fail "the line naming the failed stages is not after the last stage's output"
[ "$(tail -n 1 "$work/bad.txt")" = "proof check failed in: proof-build-unestimated (exit 1), proof-theorems (exit 1)" ] \
    || fail "the last line of a failed check does not name the failed stages: $(tail -n 1 "$work/bad.txt")"
[ -s "$work/logs-bad/proof-build-unestimated.log" ] || fail "the build's output was not kept"
! grep -q 'lack of memory' "$work/bad.txt" || fail "a failed proof was said to be a lack of memory"
[ ! -e "$work/logs-bad/memory" ] || fail "a failed proof left a memory file"
# After a build that finished with failures (status 1) no later stage builds
# again what failed; after one that was stopped, here with the status of a
# killed process, the later stages finish the build.
[ "$(tr '\n' ',' < "$FAKE_LAKE_LOG")" = "exe coverage,build --wfail,--no-build exe theorems,--no-build exe runs,--no-build exe syntax," ] \
    || fail "the stages after a failed build built again: $(tr '\n' ',' < "$FAKE_LAKE_LOG")"
: > "$FAKE_LAKE_LOG"
status=0
FAKE_LAKE_FAILS= FAKE_LAKE_BUILD_STATUS=137 bash "$script" "$work/logs-stopped" > "$work/stopped.txt" 2>&1 || status=$?
[ "$status" -eq 1 ] || fail "a check whose build was stopped exited $status, not 1"
[ "$(tr '\n' ',' < "$FAKE_LAKE_LOG")" = "exe coverage,build --wfail,exe theorems,exe runs,exe syntax," ] \
    || fail "the stages after a killed build did not finish it: $(tr '\n' ',' < "$FAKE_LAKE_LOG")"

# A build stopped at its time limit (run-check.pl's status 124) is not finished
# by the later stages: they are not started, since each would spend its own limit
# on it, and the job's limit then cancels the run before the finished modules are
# saved (item 2052).
: > "$FAKE_LAKE_LOG"
status=0
FAKE_LAKE_FAILS= FAKE_LAKE_BUILD_STATUS=124 bash "$script" "$work/logs-deadline" > "$work/deadline.txt" 2>&1 || status=$?
[ "$status" -eq 1 ] || fail "a check whose build reached its time limit exited $status, not 1"
[ "$(tr '\n' ',' < "$FAKE_LAKE_LOG")" = "exe coverage,build --wfail," ] \
    || fail "a stage ran after a build stopped at its time limit: $(tr '\n' ',' < "$FAKE_LAKE_LOG")"
grep -qx 'proof-check: no module was being elaborated when the build was stopped' "$work/deadline.txt" \
    || fail "a stopped build that elaborated nothing did not say so"
}

# WHITEFOOT_PROOF_DEADLINE cuts every stage's limit, the build's margin over its
# budget and its floor included, and the build ends 300 s before it.
# within VALUE MOST: VALUE is MOST or up to 30 s less, as the clock has moved.
within() {
    [ -n "$1" ] && [ "$1" -le "$2" ] && [ "$1" -ge $(( $2 - 30 )) ]
}
limit_of() {
    sed -n "s/^== START $2 (limit \([0-9]*\)s).*/\1/p" "$1"
}
deadline_cases() {
rm -rf proof/.lake
: > "$FAKE_LAKE_LOG"
WHITEFOOT_PROOF_DEADLINE=$(( $(date +%s) + 700 )) WHITEFOOT_TIME_BUDGET_FILE=$work/margin-budgets WHITEFOOT_CPUINFO=$work/margin-cpuinfo \
    FAKE_LAKE_FAILS= bash "$script" "$work/logs-capped" > "$work/capped.txt" 2>&1 || fail "a check with a far deadline exited non-zero"
within "$(limit_of "$work/capped.txt" proof-build-unestimated)" 400 \
    || fail "the deadline did not end the build 300 s before it: $(limits "$work/capped.txt")"
for label in proof-coverage proof-theorems proof-syntax; do
    within "$(limit_of "$work/capped.txt" "$label")" 700 || fail "the deadline did not cut $label: $(limits "$work/capped.txt")"
done
# With no time left for the build, neither it nor a later stage starts; with
# none left at all, no stage does.
for case_of in "200 exe_coverage, proof-build-unestimated, proof-theorems, proof-runs, proof-syntax" \
    "-1 - proof-coverage, proof-build-unestimated, proof-theorems, proof-runs, proof-syntax"; do
    read -r left ran unrun <<< "$case_of"
    : > "$FAKE_LAKE_LOG"
    status=0
    WHITEFOOT_PROOF_DEADLINE=$(( $(date +%s) + left )) FAKE_LAKE_FAILS= bash "$script" "$work/logs-late" > "$work/late.txt" 2>&1 || status=$?
    [ "$status" -eq 1 ] || fail "a check with $left s to its deadline exited $status, not 1"
    said=$(tr '\n' ',' < "$FAKE_LAKE_LOG")
    [ "${said:--}" = "${ran/_/ }" ] || fail "with $left s to the deadline the stages run were: $said"
    [ "$(tail -n 1 "$work/late.txt")" = "proof check did not run: $unrun" ] \
        || fail "with $left s to the deadline the check did not name what did not run: $(tail -n 1 "$work/late.txt")"
done
}

# What the cases of the kept builds share: a stand-in for `gh` over a list of
# cache entries, the entries by the names of their commits, and a case that fails
# alone.
dummy=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
kept_builds() {
cat > "$work/bin/gh" <<'STANDIN'
#!/usr/bin/env bash
[ -z "${FAKE_GH_STATUS:-}" ] || { echo 'HTTP 503' >&2; exit "$FAKE_GH_STATUS"; }
if [ "$2" = --method ]; then
    [ "$3" = DELETE ] || { echo "unknown method $3" >&2; exit 2; }
    [ -z "${FAKE_GH_DELETE_STATUS:-}" ] || { echo 'HTTP 403' >&2; exit "$FAKE_GH_DELETE_STATUS"; }
    jq -r --arg id "${4##*/}" '.[] | select((.id | tostring) == $id) | "\(.ref) \(.key)"' "$FAKE_GH_ENTRIES" >> "$FAKE_GH_DELETED"
    exit 0
fi
query=${!#}
prefix=${query##*&key=}
[ -z "${FAKE_GH_ORDER:-}" ] || echo "$prefix" >> "$FAKE_GH_ORDER"
jq --arg prefix "$prefix" '[{actions_caches: [.[] | select(.key | startswith($prefix))]} |
    .total_count = ((.actions_caches | length) + (env.INCOMPLETE // "0" | tonumber))]' "$FAKE_GH_ENTRIES"
STANDIN
chmod +x "$work/bin/gh"
tree_of() { sed -n "s|^s/\(.*\)/$1/g\$|\1|p" "$work/tree-names"; }
# entries [REF:]SPACE:NAME[:SECONDS] ...: what the cache holds; SPACE is formal
# or fast, SECONDS makes a failed build's entry, and the ref is main's unless given.
# Use the last formal entry as the anchor. Without one fast builds are whole.
entries() {
    local word ref space name seconds base=
    for word in "$@"; do
        case $word in formal:*) base=$(tree_of "${word#formal:}") ;; esac
    done
    for word in "$@"; do
        case $word in
        formal:* | fast:*) ref=refs/heads/main ;;
        *) ref=refs/heads/${word%%:*} word=${word#*:} ;;
        esac
        IFS=: read -r space name seconds <<< "$word"
        case $space in formal) space=proof-lake-v2 ;; *) space=fast-proof-v3 ;; esac
        name=$(tree_of "$name")
        if [ -n "$base" ] && { [ "$space" != proof-lake-v2 ] || [ "$name" != "$base" ]; }; then
            name=on-a1.1-$base-$name
        elif [ -n "$base" ]; then
            name=a1.1-$name
        fi
        printf '%s %s-Linux-cfg-%s%s\n' "$ref" "$space" "$name" "${seconds:+-partial-$seconds}"
    done | jq -Rn '[inputs | split(" ") | {ref: .[0], key: .[1]}] | to_entries | map(.value + {id: (.key + 1), created_at:"2027-01-01T00:00:00Z"})' > "$work/entries"
}
start_case() { ( "$@" ) || start_failures=$((start_failures + 1)); }
start_failures=0
}

history_cases() {
kept_builds
# Which kept build a check starts from (.github/proof-sources.pl select), over a
# small history. The numbers are the seconds of each module, and Left and Right
# import Base:
#
#   Base 10   Left 20   Right 30   Solo 5   Far 40
#
#   old1 .. old9 -- root -- main1 (Right) ------------ main2 (Far)
#                      \         \
#                       work1 ---- merge -- head (Solo)
#                       (Left)          \
#                                        other (Solo, another work's)
#
# From main1 the checked commit `head` differs in Left and Solo, 25 s; from
# work1 in Right and Solo, 35 s; from merge in Solo, 5 s, and from other in
# Solo, 5 s, which no check may start from.
starts=$work/starts
mkdir -p "$starts/proof"
cd "$starts"
export GIT_ALLOW_PROTOCOL=file
git -c init.defaultBranch=main init -q
git config user.name test
git config user.email test@example.invalid
git config commit.gpgsign false
git config uploadpack.allowFilter true
printf '/whitefoot-times\n' > proof/.gitignore
for stem in Base Solo Far; do echo "def x$stem := 1" > "proof/$stem.lean"; done
for stem in Left Right; do printf 'import Base\ndef x%s := 1\n' "$stem" > "proof/$stem.lean"; done
# commit_as NAME MODULE: commits a change of the module and tags it.
commit_as() {
    echo "-- $1" >> "proof/$2.lean"
    git commit -q -a -m "$1"
    git tag "tree/$1"
}
git add proof
for index in 1 2 3 4 5 6 7 8 9; do commit_as "old$index" Base; done
commit_as root Base
git checkout -q -b work
commit_as work1 Left
git checkout -q main
commit_as main1 Right
git checkout -q work
git merge -q --no-edit main
git tag tree/merge
git checkout -q -b other
commit_as other Solo
git checkout -q main
commit_as main2 Far
git checkout -q work
commit_as head Solo
git update-ref refs/remotes/origin/main main
# Each name's tree, as edits that put the names in a key, and the keys' other parts.
git for-each-ref --format='%(refname):proof %(refname:strip=3)' refs/tags/tree \
    | git cat-file --batch-check='s/%(objectname)/%(rest)/g' > "$work/tree-names"
printf 's/%s-Linux-cfg-/%s:/g\n' proof-lake-v2 formal fast-proof-v3 fast > "$work/names"
echo 's/:a1[.]1-/:/g; s/:on-a[0-9]*[.][0-9]*-/:on-/g; s/:on-[0-9a-f]*-/:/g' >> "$work/names"
cat "$work/tree-names" >> "$work/names"
start_times() { printf '10000 Base.lean\n%s Left.lean\n30000 Right.lean\n5000 Solo.lean\n40000 Far.lean\n' "$1" > proof/whitefoot-times; }
# expect_start CASE USE "KEPT KEY ...": the choice, with each tree by its name.
expect_start() {
    local got wanted
    rm -f "$work/start-output"
    GITHUB_OUTPUT=$work/start-output GITHUB_REPOSITORY=o/r GITHUB_REF=refs/heads/try FAKE_GH_ENTRIES=$work/entries \
        perl "$sources" select Linux-cfg "$2" > "$work/start.txt" 2>&1 || fail "$1: the choice failed: $(cat "$work/start.txt")"
    got=$(perl -0777 -ne '
        my %v = /^(\w+)<<END_OF_KEYS\n(.*?)\nEND_OF_KEYS$/gms;
        my $anchor = $v{key};
        $anchor = "proof-lake-v2-Linux-cfg-$1" if $anchor =~ /-on-(.+?)-[0-9a-f]{40}(?:-partial-|$)/;
        die "wrong anchor for $v{key}" unless $anchor eq $v{anchor};
        print join(" ", $v{kept}, grep { $_ ne "" } $v{key});
    ' "$work/start-output" | sed -f "$work/names")
    [ "$got" = "$(echo "$3" | cut -d' ' -f1-2)" ] || fail "$1: chose '$got', not '$3': $(cat "$work/start.txt")"
    # `cost` is the work the choice printed for its first entry.
    got=$(sed -n '/^cost<</{n;p;}' "$work/start-output")
    [ "$got" = "$(sed -n 's/.* change, \([0-9]*\) s of work$/\1/p' "$work/start.txt" | head -1)" ] \
        || fail "$1: the cost is '$got': $(cat "$work/start.txt")"
    [ $# -lt 4 ] || [ "$got" = "$4" ] || fail "$1: the cost is '$got', not '$4'"
    [ -z "${MISSING:-}" ] || return 0
    # `estimate` makes the same choice from a saved list, and none where the list
    # or the history is not whole.
    request "$2" "$work/request.json" "${FAKE_GH_STATUS:+del(.caches.pages) | .caches.error = \"HTTP 503\" | }."
    estimated
    if [ -n "${FAKE_GH_STATUS:-}" ] || [ -e .git/shallow ]; then
        expect_answer "$1" '.state == "unknown" and .candidates == [] and .modules == null'
        return
    fi
    # The keys and then the work of the first, as `select` gave them.
    wanted="${3#"${3%% *}"} |$got"
    got=$(jq -r '([.candidates[].key | " " + sub("Linux--"; "Linux-cfg-")] | join("")) + " |"
        + (.candidates[0].work_seconds | if . == null then "" else round | tostring end)' "$work/answer.json" | sed -f "$work/names")
    [ "$got" = "$wanted" ] || fail "$1: the estimate chose '$got', not '$wanted'"
}
# request USE OUT [OPTIONS] [CHANGE]: what a check of HEAD would be estimated from,
# with the entries of $work/entries and the kept timings, changed by the jq filter
# CHANGE. The model names no toolchain, so the configuration in its keys is empty.
request() {
    local use=$1 out=$2 head main base='' change=.
    shift 2
    if [ $# -gt 0 ]; then change=${!#}; set -- "${@:1:$#-1}"; fi
    { read -r head; read -r main || main=$head; } <<< "$(git rev-parse --revs-only HEAD refs/remotes/origin/main)"
    [ "$use" = fast ] || base=$(git rev-list --max-parents=0 HEAD)
    jq -n "$@" --arg use "$use" --arg repository "$PWD" --arg commit "$head" --arg main "$main" --arg base "${base##*$'\n'}" \
        --slurpfile entries "$work/entries" '
        def page($prefix): [$entries[0] | to_entries[] | {id: .key} + .value | .key |= sub("Linux-cfg-"; "Linux--") | select(.key | startswith($prefix))]
            | [{total_count: length, actions_caches: .}];
        {version: 1, repository: $repository, commit: $commit, main: $main, check: $use, ref: "refs/heads/try",
         caches: {read_at: "2026-12-31T00:00:00Z", pages: ({"proof-times-Linux-": [{total_count: 1, actions_caches:
             [{id: 99, key: "proof-times-Linux-1", ref: "refs/heads/main", created_at: "2026-12-31T00:00:00Z"}]}]}
             + ([("proof-lake-v2-Linux-", "fast-proof-v3-Linux-") | {key: ., value: page(.)}] | from_entries))},
         timings: {path: "proof/whitefoot-times", key: "proof-times-Linux-1"}}
        | if $base == "" then . else .base = $base end | '"$change" > "$out"
}
edit_request() {
    jq "$@" "$work/request.json" > "$work/edited.json"
    mv "$work/edited.json" "$work/request.json"
}
# The estimate may run neither `gh` nor a Git command that fetches. Git names in
# the trace each command that it or the estimate starts.
mkdir "$work/offline"
printf '#!/bin/sh\necho "$0 $*" >> "%s"\nexit 1\n' "$work/asked" > "$work/offline/gh"
chmod +x "$work/offline/gh"
asks_nothing() {
    [ ! -e "$work/asked" ] && ! grep -Eq 'git (.* )?(fetch|fetch-pack|clone|pull|ls-remote|remote-[a-z]+)( |$)' "$work/git-trace"
}
echo 'trace: built-in: git -C there fetch origin' > "$work/git-trace"
! asks_nothing || fail 'a fetch in the trace was not told'
estimated() {
    : > "$work/git-trace"
    GIT_TRACE=$work/git-trace PATH=$work/offline:$PATH perl "$sources" estimate "$work/request.json" > "$work/answer.json" 2> "$work/answer.txt" \
        || fail "the estimate failed: $(cat "$work/answer.txt")"
    asks_nothing || fail "the estimate asked for more than it was given: $(cat "$work/git-trace")"
}
# expect_answer CASE FILTER: the answer meets the filter.
expect_answer() {
    jq -e "$2" "$work/answer.json" > /dev/null || fail "$1: not $2: $(cat "$work/answer.json" "$work/answer.txt")"
}

start_times 50000
# A missing key may still be listed. A missing anchor rules out all
# differences on it, even a full one of these sources.
entries fast:head formal:main1
MISSING="fast-proof-v3-Linux-cfg-on-a1.1-$(tree_of main1)-$(tree_of head)" start_case expect_start 'difference gone' fast 'none formal:main1'
MISSING="proof-lake-v2-Linux-cfg-a1.1-$(tree_of main1)" start_case expect_start 'anchor gone' fast none
jq '.[0:1]' "$work/entries" > "$work/orphan"
mv "$work/orphan" "$work/entries"
start_case expect_start 'an orphan cannot suppress a save' fast none
add_anchor() {
    jq --arg key "proof-lake-v2-Linux-cfg-$1" '. + [{id: (length + 1), created_at:"2027-01-01T00:00:00Z", ref: "refs/heads/main", key: $key}]' "$work/entries" > "$work/new"
    mv "$work/new" "$work/entries"
}
entries fast:head formal:main1
sed 's/a1[.]1-//g' "$work/entries" > "$work/new"
mv "$work/new" "$work/entries"
start_case expect_start 'old keys cannot carry differences' fast 'none formal:main1'
entries formal:main1
add_anchor "a2.1-$(tree_of other)"
start_case expect_start 'unmerged anchor leaves main available' formal 'none formal:main1'
start_case expect_start 'unmerged anchor leaves works on main' fast 'none formal:main1'
entries fast:head
start_case expect_start 'a whole work cannot seed main' formal none
add_anchor "a1.1-$(tree_of main1)"
start_case expect_start 'a whole work stays eligible beside an anchor' fast 'full fast:head formal:main1'
entries fast:head:9
add_anchor "a1.1-$(tree_of main1)"
start_case expect_start 'a whole partial stays eligible' fast 'partial-9 fast:head-partial-9 formal:main1'
entries formal:main1 formal:root
add_anchor "$(tree_of head)"
start_case expect_start 'an old formal whole stays eligible' formal 'full formal:head formal:main1 formal:root'
entries formal:main2
add_anchor "$(tree_of main2)"
start_case expect_start 'equal work favors an anchor over an old whole' fast 'none formal:main2 formal:main2'
grep -Fq "proof-lake-v2-Linux-cfg-a1.1-$(tree_of main2)" "$work/start-output" || start_case fail 'the old whole was chosen'
entries fast:head:5 formal:main1
add_anchor "$(tree_of merge)"
start_case expect_start 'equal work favors a difference' fast 'partial-5 fast:head-partial-5 formal:merge formal:main1' 5
entries fast:head formal:main1
add_anchor "a15.1-$(tree_of main2)"
MISSING="proof-lake-v2-Linux-cfg-a1.1-$(tree_of main1)" start_case expect_start 'anchor gone, new one available' fast 'none formal:a15.1-main2'
start_case expect_start 'work on previous anchor' fast 'full fast:head'
grep -Fxq "fast-proof-v3-Linux-cfg-on-a1.1-$(tree_of main1)-$(tree_of head)" "$work/start-output" &&
    grep -Fxq "proof-lake-v2-Linux-cfg-a1.1-$(tree_of main1)" "$work/start-output" || start_case fail 'previous anchor changed'
start_case expect_start 'formal on current only' formal 'none formal:a15.1-main2'
add_anchor "a16.2-$(tree_of root)"
start_case expect_start 'retired anchor' fast 'none formal:a16.2-root'
start_case expect_start 'concurrent anchors break a tie by id' formal 'none formal:a16.2-root'
start_times 20000
entries fast:work1 formal:main1 formal:root
start_case expect_start "main's ancestor is closer than the work's build" fast 'none formal:main1 fast:work1 formal:root' 25
start_times 50000
start_case expect_start "the work's build is closer than main's ancestor" fast 'none fast:work1 formal:main1 formal:root'
start_case expect_start 'a formal check reads no build of the fast check' formal 'none formal:main1 formal:root'
start_times 20000
entries fast:other formal:other formal:main1
start_case expect_start "another work's unmerged sources" fast 'none formal:main1'
start_case expect_start "another work's unmerged sources, formal" formal 'none formal:main1'
entries elsewhere:fast:merge formal:main1
start_case expect_start 'an entry under another ref' fast 'none formal:main1'
entries try:fast:merge formal:main1
start_case expect_start "an entry under the run's ref" fast 'none fast:merge formal:main1'
entries fast:merge:60 formal:main1
start_case expect_start "a failed build with much unfinished" fast 'none formal:main1 fast:merge-partial-60'
entries fast:merge:2 formal:main1
start_case expect_start "a failed build with little unfinished" fast 'none fast:merge-partial-2 formal:main1' 5
entries fast:head formal:main1
start_case expect_start 'the same sources' fast 'full fast:head formal:main1'
start_case expect_start 'the same sources built by the fast check, formal' formal 'none formal:main1'
entries fast:head:9 formal:main1
start_case expect_start 'a failed build of the same sources' fast 'partial-9 fast:head-partial-9 formal:main1'
entries fast:head:9 fast:head:5
start_case expect_start 'two failed builds of the same sources' fast 'partial-5 fast:head-partial-5 fast:head-partial-9'
# make_partial UNFINISHED_STEM ...: sets partial_key to the key the driver gives
# a failed build of `merge` that did not finish these modules, from a checkout of
# `merge`.
make_partial() {
    local stem
    git checkout -q tree/merge
    rm -rf proof/.lake "$work/partial-logs" "$work/partial-output"
    mkdir -p proof/.lake/build/lib/lean proof/.lake/build/ir "$work/partial-logs"
    : > "$work/partial-logs/plan"
    : > "$work/partial-logs/build.log"
    for stem in Base Left Right Solo Far; do
        case " $* " in
        *" $stem "*) awk -v name="$stem.lean" '$2 == name' proof/whitefoot-times >> "$work/partial-logs/plan" ;;
        *) touch -t 202001010000 "proof/.lake/build/ir/$stem.setup.json" "proof/.lake/build/lib/lean/$stem.trace" ;;
        esac
    done
    printf 'proof-build-cached 1\n' > "$work/partial-logs/stages"
    echo wide > "$work/partial-logs/build-class"
    local unfinished count seconds finished roots now
    now=$(date +%s)
    unfinished=$(perl "$sources" partial "$now" "$now" "$work/partial-logs/plan" "$work/partial-logs/build.log")
    read -r count seconds finished roots <<< "$unfinished"
    echo "$seconds" > "$work/partial-logs/unfinished"
    echo "${roots:--}" > "$work/partial-logs/unfinished-roots"
    GITHUB_OUTPUT=$work/partial-output perl "$sources" keep "$work/partial-logs" Linux-cfg fast none "proof-lake-v2-Linux-cfg-a1.1-$(tree_of main1)" > "$work/keep.txt" 2>&1 \
        || fail "keeping a failed build: $(cat "$work/keep.txt")"
    partial_key=$(sed -n '/^key<</{n;p;}' "$work/partial-output")
    rm -rf proof/.lake
    git checkout -q work
    jq -Rn --arg partial "$partial_key" --arg main "proof-lake-v2-Linux-cfg-a1.1-$(tree_of main1)" \
        '[$partial, $main | {id: 1, ref: "refs/heads/main", key: .}]' > "$work/entries"
    partial_name=$(printf '%s' "$partial_key" | sed -f "$work/names")
}
start_times 2000
make_partial Solo
start_case expect_start 'a module both changed and unfinished counts once' fast "none $partial_name formal:main1"
# Changed since `merge` is Solo, 5 s, and unfinished is Right, 30 s: together
# 35 s, more than main's ancestor's 26 + 5.
start_times 26000
make_partial Right
start_case expect_start 'a change and other unfinished modules are both counted' fast "none formal:main1 $partial_name"
# Base and its importers were not finished: the key names Base alone, and the
# cost is that of all of them and of Solo, 10 + 26 + 30 + 5 s.
make_partial Base Left Right
[[ $partial_key =~ -partial-[0-9]+-[0-9a-f]{8}$ ]] || start_case fail "the key of an unfinished import chain does not name one root: $partial_key"
start_case expect_start "a root's importers are counted" fast "none formal:main1 $partial_name"
grep -qF 'partial-' "$work/start.txt" && grep -qE ': 4 modules changed or import a change, 71 s of work$' "$work/start.txt" \
    || start_case fail "the cost of an unfinished import chain: $(cat "$work/start.txt")"
# A key with no roots, as older builds have, takes the larger of the two.
entries fast:merge:30 formal:main1
start_case expect_start 'a failed build with no roots takes the larger cost' fast 'none fast:merge-partial-30 formal:main1'
start_times 20000

entries fast:other fast:main2 formal:main2 formal:other
start_case expect_start "a main difference on an unrelated anchor" fast none
entries fast:other fast:main2 formal:main2
start_case expect_start "no build of this history, one of main's" fast 'none formal:main2'
entries fast:other fast:main2
start_case expect_start 'no build a check may start from' fast none ''
entries
start_case expect_start 'an empty cache' fast none
entries formal:old1 formal:old2 formal:old3 formal:old4 formal:old5 formal:old6 formal:old7 formal:old8 formal:old9 formal:root formal:main1 formal:merge
start_case expect_start 'more builds than one request takes' fast \
    'none formal:merge formal:main1 formal:root formal:old9 formal:old8 formal:old7 formal:old6 formal:old5 formal:old4 formal:old3'
entries formal:head formal:old1 formal:old2 formal:old3 formal:old4 formal:old5 formal:old6 formal:old7 formal:old8 formal:old9 formal:main1 formal:root
jq '.[0].id=90 | .[0].created_at="2026-12-31T23:59:59Z"' "$work/entries" > "$work/new"
mv "$work/new" "$work/entries"
start_case expect_start 'an exact eleventh difference by time despite a higher ID' formal \
    'none formal:main1 formal:root formal:old9 formal:old8 formal:old7 formal:old6 formal:old5 formal:old4 formal:old3 formal:old2'
entries fast:other fast:head
FAKE_GH_STATUS=1 start_case expect_start 'the list fails' fast \
    'none formal:head'
FAKE_GH_STATUS=1 start_case expect_start 'the list fails, formal' formal \
    'none formal:head'
# A checkout of one commit fetches the history it needs; where it cannot, only
# a build of the same sources is a start.
git clone -q --depth 1 --branch work "file://$starts" "$work/one-commit"
cp -R "$work/one-commit" "$work/cut-off"
git -C "$work/cut-off" remote set-url origin "file://$work/nowhere"
for checkout in one-commit cut-off; do
    cp proof/whitefoot-times "$work/$checkout/proof/whitefoot-times"
done
entries fast:work1 formal:main1 fast:other
cd "$work/one-commit"
start_case expect_start 'a checkout of one commit' fast 'none formal:main1 fast:work1'
cd "$work/cut-off"
start_case expect_start 'a history that cannot be fetched' fast none
entries fast:head
start_case expect_start 'a history that cannot be fetched, the same sources' fast 'full fast:head'
cd "$starts"

# What else `estimate` answers.
no_seconds='([.work_seconds, .chain_seconds, .one_machine_seconds, .candidates[].work_seconds] | all(. == null))
    and (.division | tostring | test("seconds|[0-9] s ") | not)'
estimate_cases() {
    local filter wanted script made
    entries fast:head formal:main1
    request fast "$work/request.json"
    cp "$work/request.json" "$work/whole.json"
    estimated
    expect_answer 'a passed build of the same sources' '.state == "complete" and .modules == {rebuild: 0, total: 5} and .work_seconds == 0
        and .start.build == "passed" and .uncounted == 0 and .timings.known == 0 and .missing == []
        and (.uncertain | index("importers_may_stay")) == null
        and .division.one_machine == "the commit\u0027s check cannot build a part"'
    grep -q rev-list "$work/git-trace" || fail 'the trace names no command of the estimate'
    [ "$(jq -r .rules "$work/answer.json")" = "$(git hash-object "$sources")" ] || fail 'the answer does not name its script'
    entries fast:head:9 formal:main1
    request fast "$work/request.json"
    estimated
    expect_answer 'a failed build of the same sources' '.state == "partial" and .start.build == "failed" and .work_seconds == 9
        and (.uncertain | index("failed_build_without_roots")) != null'
    # Solo, 5 s, and Left, 20 s, changed: side by side on one machine.
    entries formal:main1 formal:root
    request fast "$work/request.json"
    estimated
    expect_answer 'a passed build of other sources' '.state == "rebuild" and .modules.rebuild == 2 and .work_seconds == 25
        and (.uncertain | index("importers_may_stay")) != null
        and (.uncertain | index("excluded_time")) != null and .chain_seconds == 20 and .one_machine_seconds == 20 and .timings == {key: "proof-times-Linux-1", ci_key: "proof-times-Linux-1", known: 2}'
    [ "$(jq -r .start.commit "$work/answer.json")" = "$(git rev-parse tree/main1)" ] || fail 'the start names another commit'
    # The first choice is evicted: the second one with the cost it had.
    wanted=$(jq -c '.candidates[1]' "$work/answer.json")
    edit_request '.caches.pages["proof-lake-v2-Linux-"][0] |= (.actions_caches |= .[1:] | .total_count = 1)'
    estimated
    [ "$(jq -c '.candidates[0]' "$work/answer.json")" = "$wanted" ] || fail "an evicted start: not $wanted: $(cat "$work/answer.json" "$work/request.json")"
    # Without times nothing is said in seconds, and never 0.
    jq 'del(.timings)' "$work/whole.json" > "$work/request.json"
    estimated
    expect_answer 'no timings' ".state == \"complete\" and .missing == [\"timings\"] and .modules.rebuild == 0 and $no_seconds"
    entries
    request fast "$work/request.json"
    estimated
    expect_answer 'an empty list' '.state == "cold" and .start == null and .modules == {rebuild: 5, total: 5} and .work_seconds == 105'
    edit_request '.timings.path = "/nowhere"'
    estimated
    expect_answer 'an empty list and no timings' ".state == \"cold\" and .modules.rebuild == 5 and $no_seconds"
    # Solo has no time and takes the median of the others, 25 s.
    sed '/Solo/d' proof/whitefoot-times > "$work/fewer-times"
    request fast "$work/request.json" --arg path "$work/fewer-times" '.timings = {path: $path, key: "proof-times-Linux-2"}'
    estimated
    expect_answer 'a module with no time' '.work_seconds == 125 and .timings.known == 4 and (.uncertain | contains(["median_times", "timings_differ"]))'

    # A list that is not whole is no list, and no history no choice. One jq makes
    # the requests of a table, a file for each, and one reads the answers.
    requests_of() {
        filter=$(sed 's/^[^|]*|\(.*\)$/($whole | \1),/' | tr '\n' ' ')
        rm -f "$work"/changed.*
        jq -c ". as \$whole | ${filter%, }" "$work/whole.json" | split -l 1 -a 1 - "$work/changed."
    }
    cat > "$work/unknown" <<'UNKNOWN'
an entry missing|.caches.pages["proof-lake-v2-Linux-"][0].total_count = 2
pages that count differently|.caches.pages["proof-lake-v2-Linux-"] += [{total_count: 7, actions_caches: []}]
an entry listed twice|.caches.pages["fast-proof-v3-Linux-"][0] |= (.actions_caches += .actions_caches | .total_count = 2)
a list left out|del(.caches.pages["fast-proof-v3-Linux-"])
no page|.caches.pages["fast-proof-v3-Linux-"] = []
an answer that is no list|.caches.pages["fast-proof-v3-Linux-"] = [{message: "rate limit"}]
a commit that is not there|.commit = "0123456789012345678901234567890123456789"
a main that is not there|.main = "0123456789012345678901234567890123456789"
no such repository|.repository = "/nowhere"
a formal check with no base|.check = "formal" | del(.base)
UNKNOWN
    requests_of < "$work/unknown"
    : > "$work/answers"
    for made in "$work"/changed.*; do
        mv "$made" "$work/request.json"
        estimated
        cat "$work/answer.json" >> "$work/answers"
    done
    wanted=$(jq -rs --rawfile cases "$work/unknown" '. as $answers | $cases | rtrimstr("\n") | split("\n") | to_entries[]
        | (.value | split("|")[0]) as $case | $answers[.key]
        | select((.state == "unknown" and .reason != null and .missing != [] and .candidates == [] and .modules == null and .work_seconds == null) | not)
        | "\($case): \(tojson)"' "$work/answers")
    [ -z "$wanted" ] || fail "not unknown: $wanted"
    requests_of <<'MALFORMED'
|.version = 2
|.commit = "HEAD"
|.check = "both"
|del(.caches.pages)
MALFORMED
    echo '{' > "$work/changed.e"
    for made in "$work"/changed.*; do
        status=0
        perl "$sources" estimate "$made" > "$work/answer.json" 2> /dev/null || status=$?
        [ "$status" -eq 2 ] && [ ! -s "$work/answer.json" ] || fail "a malformed request exited $status: $(cat "$made" "$work/answer.json")"
    done
    [ "$made" = "$work/changed.e" ] || fail "the last malformed request is $made"

    # What builds no model.
    jq '.requested = false' "$work/whole.json" > "$work/request.json"
    estimated
    expect_answer 'a fast check of other names' '.state == "not_needed"'
    request formal "$work/request.json" '.base = .commit'
    estimated
    expect_answer 'a commit of main with itself as its base' '.state == "not_needed"'
}
start_case estimate_cases

# The estimate of commits that have more than modules, on a copy of the history:
# a toolchain, inputs of the modules, scripts and a link that nothing may use.
estimated_inputs() {
    local made built hash check
    git clone -q --branch work "$starts" "$work/inputs"
    cd "$work/inputs"
    git config user.name test
    git config user.email test@example.invalid
    git config commit.gpgsign false
    commit() { git commit -q -a -m "$1"; }
    mkdir -p proof/Fixtures proof/Model lib .github
    echo 'toolchain' > proof/lean-toolchain
    echo 'lakefile' > proof/lakefile.lean
    for made in Reader Inner Quoting; do echo 'import Base' > "proof/Fixtures/$made.lean"; done
    echo 'import Fixtures.Reader' > proof/Fixtures/User.lean
    echo '-- reads a text' > proof/Model/Texts.lean
    echo 'import Model.Texts' > proof/Model/User.lean
    echo one > lib/input.wfm
    echo one > lib/texts.wfm
    echo one > proof/Fixtures/inner.wf
    printf '%s\n' '?lib/input.wfm Reader' 'proof/Fixtures/inner.wf Inner' 'proof/Solo.lean Quoting' \
        'lib/texts.wfm Model/Texts' > proof/fixture-inputs
    for made in proof-check.sh proof-sources.pl change-scope.sh; do printf 'touch "%s"\n' "$work/ran" > ".github/$made"; done
    ln -s "$work/secret" proof/Linked.lean
    echo 'import Base' > "$work/secret"
    git add -f .
    commit first
    built=$(git rev-parse HEAD:proof)
    echo unrelated > other
    git add other
    commit unrelated
    hash=$(python3 -B -c 'import hashlib, sys
print(hashlib.sha256(b"".join(hashlib.sha256(open(p, "rb").read()).digest() for p in sys.argv[1:])).hexdigest())' proof/lean-toolchain proof/lakefile.lean)
    inputs_request() {
        jq -n --arg key "proof-lake-v2-Linux-$hash-$1" '[{id: 1, key: $key, ref: "refs/heads/main"}]' > "$work/entries"
        request fast "$work/request.json" --arg path "$starts/proof/whitefoot-times" '.timings.path = $path'
        estimated
    }
    inputs_request "$built"
    expect_answer 'inputs as they were' '.state == "complete" and .uncounted == 0 and .modules.total == 11'
    # The same proof/ with another input: CI calls it the same sources, and the
    # newest commit with that tree is the checked one.
    echo 'another two' > lib/input.wfm
    commit outside
    inputs_request "$built"
    expect_answer 'an input changed outside proof/' '.state == "complete" and .modules.rebuild == 0 and .uncounted == 2 and (.uncertain | index("fixture_inputs")) != null'
    [ "$(jq -r .start.commit "$work/answer.json")" = "$(git rev-parse HEAD)" ] || fail 'the start is not the newest commit with its tree'
    echo '-- changed' >> proof/Far.lean
    commit later
    inputs_request "$built"
    expect_answer 'an input changed after an older start' '.state == "rebuild" and .modules.rebuild == 1 and .uncounted == 2'
    built=$(git rev-parse HEAD:proof)
    echo two > proof/Fixtures/inner.wf
    commit inside
    inputs_request "$built"
    expect_answer 'an input in proof/ that is no module' '.state == "rebuild" and .modules.rebuild == 0 and .uncounted == 1'
    built=$(git rev-parse HEAD:proof)
    echo '-- changed' >> proof/Solo.lean
    commit module
    inputs_request "$built"
    expect_answer 'a module that another reads and does not import' '.modules.rebuild == 1 and .uncounted == 1'
    # A line of proof/fixture-inputs more or less, with every listed file as it was.
    built=$(git rev-parse HEAD:proof)
    echo 'other Reader' >> proof/fixture-inputs
    commit added
    inputs_request "$built"
    expect_answer 'an input that the list gained' '.state == "rebuild" and .modules.rebuild == 0 and .uncounted == 2 and (.uncertain | index("fixture_inputs")) != null'
    built=$(git rev-parse HEAD:proof)
    git show HEAD~1:proof/fixture-inputs > proof/fixture-inputs
    commit removed
    inputs_request "$built"
    expect_answer 'an input that the list lost' '.state == "rebuild" and .modules.rebuild == 0 and .uncounted == 2 and (.uncertain | index("fixture_inputs")) != null'
    # A clone that has the contents of no commit's input, nor of an older list.
    echo three > lib/input.wfm
    commit partial
    git config uploadpack.allowFilter true
    git clone -q --no-checkout --filter=blob:none "file://$PWD" "$work/partial"
    cd "$work/partial"
    git checkout -q HEAD -- proof .github
    for made in HEAD:lib/input.wfm HEAD~1:lib/input.wfm HEAD~2:proof/fixture-inputs; do
        ! GIT_NO_LAZY_FETCH=1 git cat-file -e "$made" 2> /dev/null || fail "the partial clone has $made"
    done
    inputs_request "$(git rev-parse HEAD:proof)"
    expect_answer 'a changed input whose contents are not here' '.state == "complete" and .uncounted == 2 and (.uncertain | index("fixture_inputs")) != null'
    inputs_request "$built"
    expect_answer 'a kept build whose list is not here' '.state == "unknown" and .missing == ["history"]'
    cd "$work/inputs"
    git reset -q --hard HEAD~3
    # A program that imports one module of the library is made again with any other.
    printf 'import Far\nimport Solo\n' > proof/Whitefoot.lean
    echo 'import Far' > proof/Program.lean
    git add proof
    commit program
    built=$(git rev-parse HEAD:proof)
    echo '-- changed again' >> proof/Solo.lean
    commit library
    inputs_request "$built"
    expect_answer 'a program outside a changed library' '.modules.rebuild == 2 and .uncounted == 2 and (.uncertain | contains(["fixture_inputs", "shared_library"]))'
    built=$(git rev-parse HEAD:proof)
    echo '-- changed' >> proof/Program.lean
    commit alone
    inputs_request "$built"
    expect_answer 'a program changed alone' '.modules.rebuild == 1 and .uncounted == 0 and (.uncertain | index("shared_library")) == null'
    # A reader named by its path under proof/, outside Fixtures, and its importer.
    built=$(git rev-parse HEAD:proof)
    echo two > lib/texts.wfm
    commit text
    inputs_request "$built"
    expect_answer 'an input of a module outside Fixtures' '.state == "complete" and .modules.rebuild == 0 and .uncounted == 2 and (.uncertain | index("fixture_inputs")) != null'
    git reset -q --hard HEAD~4
    built=$(git rev-parse HEAD~1:proof)
    [ ! -e "$work/ran" ] || fail 'the estimate ran a script of the commit'
    [ -z "$(git status --porcelain)" ] || fail "the estimate wrote $(git status --porcelain)"
    # Two modules that import each other: no estimate in seconds.
    echo 'import Fixtures.User' >> proof/Fixtures/Reader.lean
    commit cycle
    inputs_request "$built"
    expect_answer 'an import cycle' "(.uncertain | index(\"import_cycle\")) != null and .modules.rebuild == 3 and $no_seconds"
    # Forty modules of 100 s that import one: enough work for several machines.
    echo WHITEFOOT_PROOF_TARGETS > .github/proof-check.sh
    git rm -q -r proof/Fixtures proof/Model proof/fixture-inputs proof/Linked.lean
    echo '10000 Base.lean' > "$work/wide-times"
    for made in {10..49}; do
        echo 'import Base' > "proof/M$made.lean"
        echo "import M$made" >> proof/Whitefoot.lean
        echo "100000 M$made.lean" >> "$work/wide-times"
    done
    git add proof
    commit wide
    jq -n '[]' > "$work/entries"
    # `share` divides it over as many machines, whichever check it is.
    cp "$work/wide-times" proof/whitefoot-times
    GITHUB_OUTPUT=$work/wide-output perl "$sources" share '' 8 300 "$work/wide-base" > "$work/share.txt" || fail 'share failed'
    read -r _ made < "$work/wide-base"
    GITHUB_OUTPUT=$work/wide-output perl "$sources" share '' 16 300 "$work/wide-base" > "$work/share.txt" || fail 'share failed'
    read -r _ wide < "$work/wide-base"
    rm proof/whitefoot-times
    for one in "fast 16 $wide" "formal 8 $made"; do
        read -r check most used <<< "$one"
        request "$check" "$work/request.json" --arg path "$work/wide-times" '.timings.path = $path'
        estimated
        expect_answer "a wide $check check" '.state == "cold" and .one_machine_seconds > 1000 and .division.by_machines[0].machines == '"$most"'
            and .division.by_machines[0].seconds < .one_machine_seconds and .division.by_machines[0].used == '"$used"
    done
    expect_answer 'the machines of a formal check' '[.division.by_machines[].machines] == [8]'
}
start_case estimated_inputs
cd "$starts"

# What the workflows keep: expect_keep CASE USE KEPT MATCHED STATUS CLASS UNFINISHED KEY [FINISHED]
# with `-` for a file the driver did not leave and for no key.
expect_keep() {
    local logs=$work/keep-logs matched='' got=''
    rm -rf "$logs" "$work/keep-output"
    mkdir "$logs"
    [ -z "${9:-}" ] || echo "$9" > "$logs/finished"
    [ "$5" = - ] || printf 'proof-coverage 0\nproof-build-cached %s\nproof-theorems 1\n' "$5" > "$logs/stages"
    [ "$6" = - ] || echo "$6" > "$logs/build-class"
    [ "$7" = - ] || echo "$7" > "$logs/unfinished"
    [ "$4" = - ] || matched=${4/:/-Linux-cfg-}
    [[ $matched != formal-* || $matched == *-on-* ]] || matched=${matched/cfg-/cfg-a1.1-}
    matched=${matched/legacy/proof-lake-v2}
    matched=${matched/formal/proof-lake-v2} matched=${matched/fast/fast-proof-v3}
    matched=${matched/head/$(tree_of head)} matched=${matched/main1/$(tree_of main1)}
    matched=${matched/fast-proof-v3-Linux-cfg-/fast-proof-v3-Linux-cfg-on-a1.1-$dummy-}
    matched=${matched/whole/fast-proof-v3}
    GITHUB_RUN_ID=17 GITHUB_RUN_ATTEMPT=1 GITHUB_OUTPUT=$work/keep-output perl "$sources" keep "$logs" Linux-cfg "$2" "$3" "$matched" > "$work/keep.txt" 2>&1 \
        || fail "$1: $(cat "$work/keep.txt")"
    got=$(sed -n '/^key<</{n;p;}' "$work/keep-output")
    if [[ -z $matched || $4 == whole:* || $4 == legacy:* ]]; then
        [[ $got != *-on-* ]] || fail "$1: unexpected difference $got"
    elif [ -n "$got" ]; then
        local anchor=${matched#proof-lake-v2-Linux-cfg-}
        if [[ $anchor == on-* ]]; then anchor=${anchor#on-}; anchor=${anchor%-*}; fi
        [[ $matched != fast-* ]] || anchor=a1.1-$dummy
        [[ $got == *"-on-$anchor-"* ]] || fail "$1: $got lost the anchor of $matched"
    fi
    got=$(echo "$got" | sed -f "$work/names")
    [ "${got:--}" = "$8" ] || fail "$1: kept as '$got', not '$8': $(cat "$work/keep.txt")"
}
mkdir -p proof/.lake/build/bin && : > proof/.lake/build/bin/runs
start_case expect_keep 'a build that is not kept' fast none formal:main1 0 narrow - -
[ -e proof/.lake/build/bin/runs ] || start_case fail 'a build that is not kept lost its executables'
start_case expect_keep 'a passed formal build' formal none formal:main1 0 narrow - formal:head
[ ! -e proof/.lake/build/bin ] || start_case fail 'a kept build holds its executables'
rm -rf proof/.lake
start_case expect_keep 'a failed formal build' formal none formal:main1 1 wide 9 -
start_case expect_keep 'a formal build of kept sources' formal full - 0 narrow - -
start_case expect_keep 'a build that never ran' formal none - - - - -
start_case expect_keep 'a wide fast build' fast none formal:main1 0 wide - fast:head
start_case expect_keep 'a work on a formal difference' fast none formal:on-a12.3-main1-$dummy 0 wide - fast:head
start_case expect_keep 'legacy formal start cannot carry a work difference' fast none legacy:main1 0 wide - fast:head
start_case expect_keep 'legacy formal start makes a fresh anchor' formal none legacy:main1 0 wide - formal:a17.1-head
start_case expect_keep 'a fast build from nothing' fast none - 0 cold - fast:head
start_case expect_keep 'work from a whole fast start stays whole' fast none whole:main1 0 wide - fast:head
start_case expect_keep 'finish a whole partial' fast partial-9 whole:head-partial-9 0 narrow - fast:head
start_case expect_keep 'a failed job before the build' fast none whole:main1 - - - -
start_case expect_keep 'cold formal anchor' formal none - 0 cold - formal:a17.1-head
start_case expect_keep 'a narrow fast build' fast none formal:main1 0 narrow - -
start_case expect_keep 'a failed wide fast build' fast none formal:main1 1 wide 9 fast:head-partial-9
start_case expect_keep 'a failed narrow fast build' fast none formal:main1 1 narrow 9 -
start_case expect_keep "a failed build of a driver that leaves no record" fast none formal:main1 1 wide - -
start_case expect_keep 'a second failed build that finished more' fast partial-9 fast:head-partial-9 1 wide 5 fast:head-partial-5 2
start_case expect_keep 'a second failed build that finished no more' fast partial-9 fast:head-partial-9 1 wide 9 - 2
# Started from another tree's build, the most complete one of this tree counts.
start_case expect_keep "beside one of these sources, finished more" fast partial-9 formal:main1 124 wide 5 fast:head-partial-5 2
start_case expect_keep "beside one of these sources, finished as much" fast partial-9 formal:main1 124 wide 9 - 2
start_case expect_keep "beside one of these sources, finished less" fast partial-9 fast:main1-partial-30 124 wide 12 - 2
start_case expect_keep 'a restored one of these sources that was not listed' fast none fast:head-partial-9 124 wide 12 - 2
start_case expect_keep 'a large build of named files' fast none formal:main1 0 files 9 fast:head-partial-9 2
start_case expect_keep 'a small build of named files' fast none formal:main1 0 files-narrow 9 - 2
start_case expect_keep 'a small failed build of named files' fast none fast:main1-partial-9 1 files-narrow 9 - 2
start_case expect_keep 'a stopped small build of named files' fast none formal:main1 124 files-narrow 9 fast:head-partial-9 2
start_case expect_keep 'a stopped narrow fast build' fast none formal:main1 124 narrow 9 fast:head-partial-9 1
start_case expect_keep 'a failed cold fast build' fast none - 1 cold 9 fast:head-partial-9 1
start_case expect_keep 'a stopped build that finished nothing' fast none formal:main1 124 narrow 9 - 0
start_case expect_keep 'a narrow pass after a failed build' fast none fast:main1-partial-9 0 narrow - fast:head
start_case expect_keep 'a passed build over a failed one' fast partial-9 fast:head-partial-9 0 wide - fast:head
start_case expect_keep 'a restored build of the same sources that was not listed' fast none formal:head 0 wide - -
# After the parts of a divided build little is left to the last machine, whose
# own class is then narrow; the fast workflow's step says what the whole was.
broad_build() {
    rm -rf "$work/proof-logs"
    mkdir "$work/proof-logs"
    echo narrow > "$work/proof-logs/build-class"
    RUNNER_TEMP=$work bash -e "$work/fast-broad.sh"
    expect_keep 'a joined build' fast none formal:main1 0 "$(cat "$work/proof-logs/build-class")" - fast:head
    [ ! -e "$work/proof-logs/finished" ] || fail 'a joined build that passed has a count of modules finished'
    # The build failed: how many modules the parts finished, then the last machine.
    while read -r parts last sum key; do
        echo "$parts" > "$work/parts-finished"
        echo "$last" > "$work/proof-logs/finished"
        RUNNER_TEMP=$work bash -e "$work/fast-broad.sh"
        [ "$(cat "$work/proof-logs/finished")" = "$sum" ] || fail "a joined build of $parts and $last modules counts $(cat "$work/proof-logs/finished")"
        expect_keep "a failed joined build of $parts and $last modules" fast none formal:main1 1 "$(cat "$work/proof-logs/build-class")" 9 "$key" "$sum"
    done <<'COUNTS'
3 0 3 fast:head-partial-9
0 2 2 fast:head-partial-9
0 0 0 -
COUNTS
}
start_case broad_build
# More roots than a key of GitHub's 512 characters holds: the key names none.
many=$work/many
mkdir -p "$many/proof/.lake/build"
cd "$many"
git -c init.defaultBranch=main init -q
git config user.name test
git config user.email test@example.invalid
git config commit.gpgsign false
: > plan
for index in $(seq 60); do echo "def x := 1" > "proof/M$index.lean"; echo "1000 M$index.lean" >> plan; done
git add proof && git commit -q -m many
mkdir logs
: > logs/build.log
read -r count seconds finished roots <<< "$(perl "$sources" partial "$(date +%s)" "$(date +%s)" plan logs/build.log)"
printf 'proof-build-cached 1\n' > logs/stages
echo wide > logs/build-class
echo "$seconds" > logs/unfinished
echo "$roots" > logs/unfinished-roots
GITHUB_OUTPUT=$many/output perl "$sources" keep logs Linux-cfg fast none "proof-lake-v2-Linux-cfg-a1.1-$dummy" > keep.txt || fail "keeping many roots: $(cat keep.txt)"
many_key=$(sed -n '/^key<</{n;p;}' output)
[[ $count = 60 && $many_key =~ -partial-60$ ]] || start_case fail "a build with 60 unfinished roots was kept as $many_key"
[ "$start_failures" -eq 0 ] || fail "$start_failures cases of the choice and keeping of kept builds failed"
}

sweep_cases() {
kept_builds
# What a kept fast build supersedes (.github/proof-sources.pl sweep).
#
#   root (main) -- a1 -- a2 ------ a3 (merges b1) -- trial (merges; no trailer)
#             \                  /
#              \-- b1 ----------/       d1 (no change to proof/) -- d2, from b1
#               \-- c1
#                \-- e1 (no change to proof/) -- e2
#
# Work W1 made a1 to a3, W2 b1, W3 c1, W4 d1 and d2 and W5 e1 and e2.
over=$work/sweep
mkdir -p "$over/proof"
cd "$over"
git -c init.defaultBranch=main init -q
git config user.name test
git config user.email test@example.invalid
git config commit.gpgsign false
for stem in A B C D Root Trial; do echo "def x$stem := 1" > "proof/$stem.lean"; done
git add proof && git commit -q -m root && git tag tree/root
git update-ref refs/remotes/origin/main main
# work_commit NAME MODULE WORK: a change of the module by the work, tagged.
work_commit() {
    echo "-- $1" >> "proof/$2.lean"
    git commit -q -a -m "$1" -m "Work: $3"
    git tag "tree/$1"
}
git checkout -q -b a
work_commit a1 A W1
work_commit a2 A W1
git checkout -q -b b main
work_commit b1 B W2
git checkout -q -b d
git commit -q --allow-empty -m d1 -m 'Work: W4' && git tag tree/d1
work_commit d2 D W4
git checkout -q -b c main
work_commit c1 C W3
# A commit that leaves proof/ as main has it, then one that changes it.
git checkout -q -b e main
git commit -q --allow-empty -m e1 -m 'Work: W5'
work_commit e2 D W5
git checkout -q a
git merge -q --no-commit b
echo '-- a3' >> proof/A.lean
git commit -q -a -m a3 -m 'Work: W1' && git tag tree/a3
# A trial merge has no trailer, with the work as its second or first parent.
git checkout -q -b trial main
git merge -q --no-ff --no-commit a
echo '-- trial' >> proof/Trial.lean
git commit -q -a -m 'Trial: not to be merged' && git tag tree/trial
git checkout -q -b trial2 a
git merge -q --no-ff --no-commit c
echo '-- trial2' >> proof/Trial.lean
git commit -q -a -m 'Trial: not to be merged either' && git tag tree/trial2
git for-each-ref --format='%(refname):proof %(refname:strip=3)' refs/tags/tree \
    | git cat-file --batch-check='s/%(objectname)/%(rest)/g' > "$work/tree-names"
printf 's/%s-Linux-cfg-/%s:/g\n' proof-lake-v2 formal fast-proof-v3 fast > "$work/names"
echo 's/:a1[.]1-/:/g; s/:on-a[0-9]*[.][0-9]*-/:on-/g; s/:on-[0-9a-f]*-/:/g' >> "$work/names"
cat "$work/tree-names" >> "$work/names"
# expect_sweep CASE NAME[:SECONDS] COMMIT "DELETED ...": the entries deleted when
# the fast build of NAME was just kept by a check of COMMIT, or where both are
# empty by a sweep that knows of no check.
expect_sweep() {
    local name seconds got base_for_sweep
    base_for_sweep=$(jq -r '[.[] | select(.key | startswith("proof-lake-")) | .key | split("-") | last][0] // empty' "$work/entries")
    local -a kept=()
    if [ -n "$2" ]; then
        IFS=: read -r name seconds <<< "$2"
        kept=("fast-proof-v3-Linux-cfg-${base_for_sweep:+on-a1.1-$base_for_sweep-}$(tree_of "$name")${seconds:+-partial-$seconds}" "$(git rev-parse "tree/$3")")
    fi
    # Include the save in the listing, except when testing its eviction.
    jq --arg key "${kept[0]:-}" --arg ref "${SWEEP_REF:-refs/heads/main}" '
        if $key == "" or any(.[]; .key == $key) or env.UNLISTED then .
        else . + [{key:$key,ref:$ref,id:100}] end' "$work/entries" > "$work/listed"
    : > "$work/deleted"
    CONFIG=${MAIN_CONFIG:-Linux-cfg} GITHUB_REPOSITORY=o/r GITHUB_REF=${SWEEP_REF:-refs/heads/main} FAKE_GH_ENTRIES=$work/listed FAKE_GH_DELETED=$work/deleted \
        perl "$sources" sweep ${kept[@]+"${kept[@]}"} > "$work/sweep.txt" 2>&1 \
        || fail "$1: it failed: $(cat "$work/sweep.txt")"
    got=$(sed 's/^refs\/heads\/main //' "$work/deleted" | sed -f "$work/names" | LC_ALL=C sort | tr '\n' ' ')
    [ "${got% }" = "$4" ] || fail "$1: deleted '${got% }', not '$4': $(cat "$work/sweep.txt")"
}
entries fast:root fast:a1 fast:a2 fast:b1 fast:c1 fast:a3 fast:a3:9 formal:a2 other:fast:a1
# No remote branch holds a work's commit here, so the build just kept is the only
# one whose commit is known.
FAKE_GH_ORDER=$work/order start_case expect_sweep "a work's older builds, not another's, main's or a formal one" a3 a3 'fast:a1 fast:a2 fast:a3-partial-9'
[ "$(paste -sd, "$work/order")" = fast-proof-v3-,proof-lake-v2- ] || start_case fail 'the sweep must list fast entries before their anchors'
start_case expect_sweep 'an older check finishing late' a2 a2 'fast:a1'
start_case expect_sweep 'a failed build over a passed one of the same sources' a3:9 a3 'fast:a1 fast:a2'
start_case expect_sweep 'a trial merge of a work' trial trial ''
start_case expect_sweep 'a trial merge from a work' trial2 trial2 ''
entries fast:a1 formal:root
INCOMPLETE=1 start_case expect_sweep 'a truncated list' a3 a3 ''
UNLISTED=1 start_case expect_sweep 'the save disappeared' a3 a3 ''
entries fast:a1 fast:a3:9 formal:root
jq 'map(if .key | startswith("fast-") then .key |= sub("a1.1-"; "a2.1-") else . end)
    + [ (.[-1] | .id=8 | .key |= sub("a1.1-";"a2.1-")), (.[-1] | .id=9 | .key |= sub("a1.1-";"a3.1-")) ]' "$work/entries" > "$work/new"
mv "$work/new" "$work/entries"
start_case expect_sweep 'a retired save cannot remove usable partial progress' a3:5 a3 ''
jq 'map(select(.id != 3))' "$work/entries" > "$work/new"
mv "$work/new" "$work/entries"
start_case expect_sweep 'a lost anchor cannot remove usable progress' a3 a3 ''
entries fast:a1 fast:a3:5 fast:a3:9 fast:a3:12
start_case expect_sweep 'a stopped build over less complete ones of the same sources only' a3:9 a3 'fast:a1 fast:a3-partial-12'
entries fast:b1 fast:d2
start_case expect_sweep "sources another work's commit has too" d2 d2 ''
entries fast:root fast:e2
start_case expect_sweep "sources main has too" e2 e2 ''
entries fast:a1 other:fast:a2
SWEEP_REF=refs/heads/other start_case expect_sweep "a run on another ref than main" a3 a3 'refs/heads/other fast:a2'
entries fast:a1 fast:a3
FAKE_GH_DELETE_STATUS=1 start_case expect_sweep 'a deletion that fails' a3 a3 ''
grep -q 'could not be deleted' "$work/sweep.txt" || start_case fail "a failed deletion was not said: $(cat "$work/sweep.txt")"
# held NAME=COMMIT...: the remote branches beside main.
held() {
    git for-each-ref --format='delete %(refname)' refs/remotes/origin/held | git update-ref --stdin
    for word in "$@"; do git update-ref "refs/remotes/origin/held/${word%%=*}" "${word#*=}"; done
}
entries fast:root fast:a1 fast:a2 fast:a3 fast:b1 fast:c1 fast:trial formal:a2 other:fast:a1
start_case expect_sweep 'a sweep where no branch holds a commit' '' '' ''
held w1=tree/a2 w3=tree/c1
start_case expect_sweep 'an entry whose commit no branch holds supersedes nothing' '' '' 'fast:a1'
start_case expect_sweep 'beside the older builds of others, those of the build just kept' a3 a3 'fast:a1 fast:a2'
start_case expect_sweep "another work's check deletes them too" c1 c1 'fast:a1'
held w1=tree/a3 w3=tree/c1 trial=tree/trial
start_case expect_sweep 'every entry whose commit a branch holds' '' '' 'fast:a1 fast:a2'
entries fast:a1 fast:a3 formal:root
jq '.[1].key |= sub("on-a1.1-[0-9a-f]+-"; "")' "$work/entries" > "$work/new"
mv "$work/new" "$work/entries"
start_case expect_sweep 'a newer whole work supersedes an older difference' '' '' 'fast:a1'
entries fast:a3:9 fast:a3:9 formal:root
jq '.[1].key |= sub("on-a1.1-[0-9a-f]+-"; "")' "$work/entries" > "$work/new"
mv "$work/new" "$work/entries"
start_case expect_sweep 'a whole build and its difference' '' '' 'fast:a3-partial-9'
! grep -q -- '-on-' "$work/deleted" || start_case fail 'the difference was deleted'
# A newer trial has the sources of a work's own commit and names no work.
held w1=tree/a3 trial="$(git commit-tree 'tree/a3^{tree}' -p tree/a3 -m trial)"
entries fast:a1 fast:a3
start_case expect_sweep "a trial with the sources of a work's own commit" '' '' 'fast:a1'
entries fast:a3:12 fast:a3:5 fast:a3:9
start_case expect_sweep 'the most complete of the stopped builds of the same sources stays' '' '' 'fast:a3-partial-12 fast:a3-partial-9'
entries fast:a3:12 fast:a3 fast:a3:5
start_case expect_sweep 'the passed build of the same sources stays' '' '' 'fast:a3-partial-12 fast:a3-partial-5'
# The newest commit goes back to the sources of a2.
held w1="$(git commit-tree 'tree/a2^{tree}' -p tree/a3 -m back -m 'Work: W1')"
entries fast:a2 fast:a3
start_case expect_sweep 'two builds of which each is in the history of the other' '' '' 'fast:a3'
start_case expect_sweep 'the older of them just kept' a3 a3 'fast:a2'
entries fast:a1 fast:a2
jq '.[0].key |= sub("Linux-cfg"; "Linux-other")' "$work/entries" > "$work/other-config"
mv "$work/other-config" "$work/entries"
held w1=tree/a2
MAIN_CONFIG=Linux-other start_case expect_sweep 'a work that tries a configuration main does not have' '' '' ''
start_case expect_sweep "a work's build of a configuration main has left" '' '' 'fast-proof-v3-Linux-other-a1'
jq '.[0].key |= sub("-[0-9a-f]+$"; "-'"$(tree_of a2)"'")' "$work/entries" > "$work/other-config"
mv "$work/other-config" "$work/entries"
start_case expect_sweep 'another configuration of the same sources' '' '' ''
FAKE_GH_STATUS=1 start_case expect_sweep 'a list that cannot be read' '' '' ''
grep -q 'No kept build is deleted: they could not be listed' "$work/sweep.txt" || start_case fail "a failed listing was not said: $(cat "$work/sweep.txt")"
[ "$start_failures" -eq 0 ] || fail "$start_failures cases of the deletion of kept builds failed"
}

# Split and join each start from a copy of this same miniature history.
export GIT_ALLOW_PROTOCOL=file
sources=$(dirname "$script")/proof-sources.pl
# How a build is divided over machines (.github/proof-sources.pl split). The
# numbers are the seconds of each module, and the arrows are imports:
#
#   Base 10 <- Mid 10 <- Left 20, Right 30     Solo 5     Far 40
#   Whitefoot (a root) imports Left, Right, Solo and Far
#   Checks 1 imports Mid and is in no root, as a library of its own is
#
# To build Checks, Lake first builds all of the shared library that Mid is in,
# so no machine is given it: it is left to the last one, as the root is.
#
# On two machines Right and what it needs is 50 s and Far is 40 s; Left then
# goes beside Right, whose machine has Base and Mid, or beside Far, for 80 s,
# and the first is less: 70 s. Solo goes beside Far.
divided=$work/divided
mkdir -p "$divided/proof"
cd "$divided"
git -c init.defaultBranch=main init -q
git config user.name test
git config user.email test@example.invalid
git config commit.gpgsign false
printf '/whitefoot-times\n/.lake\n' > proof/.gitignore
for stem in Base Solo Far; do echo "def x$stem := 1" > "proof/$stem.lean"; done
printf 'import Base\ndef xMid := 1\n' > proof/Mid.lean
mkdir proof/Sub
for stem in Left Right; do printf 'import Mid\ndef x%s := 1\n' "$stem" > "proof/Sub/$stem.lean"; done
printf 'import Sub.Left\nimport Sub.Right\nimport Solo\nimport Far\n' > proof/Whitefoot.lean
printf 'import Mid\ndef xChecks := 1\n' > proof/Checks.lean
git add proof
git commit -q -m base
base_tree=$(git rev-parse HEAD:proof)
echo '-- changed' >> proof/Far.lean
git commit -q -a -m far
far_tree=$(git rev-parse HEAD:proof)
echo '-- changed' >> proof/Mid.lean
git commit -q -a -m mid
divided_times() {
    printf '%s\n' '10000 Base.lean' '10000 Mid.lean' '20000 Sub/Left.lean' '30000 Sub/Right.lean' '5000 Solo.lean' \
        '40000 Far.lean' '1000 Whitefoot.lean' '1000 Checks.lean' > proof/whitefoot-times
}
split_cases() {
cd "$work/divided"
divided_times
# An existing source no target imports, a missing file, a path alias and
# the lakefile name no tests. A fixture in the glob needs no root import.
(
    mkdir proof/Fixtures
    touch proof/Fixtures/Only.lean proof/lakefile.lean
    TESTS=$'rust::test\n proof/Sub/Left.lean \r\nproof/Checks.lean\nproof/Sub/Left.lean\nproof/Absent.lean\nproof/../proof/Mid.lean\nproof/lakefile.lean\nproof/Fixtures/Only.lean' \
        GITHUB_OUTPUT="$work/names" perl "$sources" files > "$work/rejected"
    grep -qx 'Sub/Left.lean Fixtures/Only.lean' "$work/names" && grep -qx false "$work/names" || fail "wrong Lean names: $(cat "$work/names")"
    [ "$(grep -c '^No test is named ' "$work/rejected")" = 4 ] || fail "wrong unknown files: $(cat "$work/rejected")"
    rm -r proof/Fixtures proof/lakefile.lean

    # A cold build of Left only. Its sibling imports Mid too. Even a stale
    # trace of that sibling must stay out of the saved record.
    ln -s "$(dirname "$script")" .github
    mkdir -p proof/.lake/build/{ir,lib/lean}/Sub
    touch -t 200001010000 proof/.lake/build/lib/lean/Sub/Right.trace
    # Left and what it imports are estimated at 125 s, at a millisecond more, and
    # without times. Only the first is small; none counts as the whole check.
    while read -r left class kept; do
        divided_times
        sed -i.bak "s|^20000 Sub/Left|$left Sub/Left|" proof/whitefoot-times && rm proof/whitefoot-times.bak
        [ "$left" != - ] || rm proof/whitefoot-times
        mkdir -p proof/.lake/build/{ir,lib/lean}/Sub
        WHITEFOOT_PROOF_FILES=Sub/Left.lean FAKE_LAKE_FINISHED='Base Mid Sub/Left' FAKE_LAKE_FAILS= \
            bash "$script" "$work/class-logs" > "$work/class.log" 2>&1 || fail "a named build, Left $left: $(cat "$work/class.log")"
        grep -qx "$class" "$work/class-logs/build-class" || fail "a named build, Left $left, is $(cat "$work/class-logs/build-class")"
        rm -f "$work/class-key"
        GITHUB_OUTPUT="$work/class-key" perl "$sources" keep "$work/class-logs" Linux-cfg fast none "fast-proof-v3-Linux-cfg-on-a1.1-$dummy-$base_tree-partial-9" > "$work/class.txt"
        got=$(sed -n '/^key<</{n;p;}' "$work/class-key")
        [ "${got:+yes}" = "${kept#no}" ] && grep -qx false "$work/class-key" || fail "a named build, Left $left: kept as '$got': $(cat "$work/class.txt" "$work/class.log")"
        rm -rf "$work/class-logs" proof/.lake
    done <<'NAMED'
105000 files-narrow no
105001 files yes
- files yes
NAMED
    divided_times
    sed -i.bak 's|^20000 Sub/Left|105001 Sub/Left|' proof/whitefoot-times && rm proof/whitefoot-times.bak
    mkdir -p proof/.lake/build/{ir,lib/lean}/Sub
    touch -t 200001010000 proof/.lake/build/lib/lean/Sub/Right.trace
    : > "$FAKE_LAKE_LOG"
    WHITEFOOT_PROOF_FILES=Sub/Left.lean FAKE_LAKE_FINISHED='Base Mid Sub/Left' FAKE_LAKE_FAILS= \
        bash "$script" "$work/named-logs" > "$work/named.log" 2>&1 || fail "named build: $(cat "$work/named.log")"
    [ "$(cat "$FAKE_LAKE_LOG")" = 'build --wfail +Sub.Left' ] || fail "named stages: $(cat "$FAKE_LAKE_LOG")"
    [ "$(cut -d' ' -f2 proof/.lake/whitefoot-sources | paste -sd' ' -)" = 'Base.lean Mid.lean Sub/Left.lean' ] || fail 'wrong named record'
    GITHUB_OUTPUT="$work/named-key" perl "$sources" keep "$work/named-logs" Linux-cfg fast none "proof-lake-v2-Linux-cfg-a1.1-$dummy" > /dev/null
    key=$(sed -n '/^key<</{n;p;}' "$work/named-key")
    [[ "$key" == fast-proof-v3-Linux-cfg-*-partial-* ]] && grep -qx false "$work/named-key" || fail "passed as whole: $key"
    divided_times
    [ "$(perl "$sources" classify "$work/next" Sub/Left.lean Sub/Right.lean)" = '30.000 +Sub.Left +Sub.Right' ] || fail 'the next check counted a kept module'
    GITHUB_OUTPUT="$work/named-out" perl "$sources" share "$key" 8 31 "$work/named-base" Sub/Right.lean > "$work/named-share"
    grep -q 'estimated at 30 s, under 31 s' "$work/named-share" || fail "the named estimate: $(cat "$work/named-share")"
    rm -rf proof/.lake .github
)
# expect_split CASE KEY MACHINES SECONDS PARTS TARGETS ESTIMATES
expect_split() {
    local seed got
    for seed in 1 2; do
        rm -f "$work/split-output"
        PERL_HASH_SEED=$seed GITHUB_OUTPUT=$work/split-output perl "$sources" split "$2" "$3" "$4" > "$work/split.txt" 2>&1 \
            || fail "$1: the division failed: $(cat "$work/split.txt")"
        got=$(sed -n '/<<END_OF_KEYS$/{n;p;}' "$work/split-output")
        [ "$got" = "$5
$6
$7" ] || fail "$1 (hash seed $seed): divided as $got: $(cat "$work/split.txt")"
    done
}
# Each estimate is the larger of a quarter of the machine's seconds, on four
# processors, and its longest chain: Base, Mid and Right are 50 s.
expect_split 'a build from nothing on two machines' '' 2 5 '[0,1]' '["+Sub.Left +Sub.Right","+Far +Solo"]' '["50.000","40.000"]'
# The change since the entry's tree decides, though main or a closer entry may
# have less: Mid changed since `far`, and Far too since `base`.
expect_split 'a rebuild of Mid' "proof-lake-v2-Linux-cfg-$far_tree" 2 5 '[0,1]' '["+Sub.Right","+Sub.Left"]' '["40.000","30.000"]'
expect_split 'a rebuild of Mid and Far' "proof-lake-v2-Linux-cfg-$base_tree" 2 5 '[0,1]' '["+Far","+Sub.Left +Sub.Right"]' '["40.000","40.000"]'
expect_split 'more machines than modules to assign' "proof-lake-v2-Linux-cfg-$far_tree" 8 5 '[0,1]' '["+Sub.Right","+Sub.Left"]' '["40.000","30.000"]'
# The rebuild of Mid takes 41 s, its longest chain with the root.
expect_split 'a rebuild at the limit' "proof-lake-v2-Linux-cfg-$far_tree" 2 41 '[0,1]' '["+Sub.Right","+Sub.Left"]' '["40.000","30.000"]'
expect_split 'a rebuild under the limit' "proof-lake-v2-Linux-cfg-$far_tree" 2 42 '[]' '[]' '[]'
expect_split 'nothing to rebuild' "proof-lake-v2-Linux-cfg-$(git rev-parse HEAD:proof)" 2 0 '[]' '[]' '[]'
# A failed build's key names at most the roots of what it did not finish. Its
# record, where the directory is restored, leaves out Solo and Far: they are
# built with Mid, which changed since, and what imports it. With no record the
# key's tree decides, and a passed build's key never asks for the record.
mkdir proof/.lake
git ls-tree -r --name-only "$far_tree" | grep 'lean$' | grep -vx -e Solo.lean -e Far.lean | while read -r file; do
    printf '%s %s\n' "$(git show "$far_tree:$file" | perl -MDigest::SHA=sha1_hex -0777 -ne 'print sha1_hex($_)')" "$file"
done > proof/.lake/whitefoot-sources
expect_split "a failed build's unfinished modules" "fast-proof-v3-Linux-cfg-on-a1.1-$dummy-$far_tree-partial-45" 2 5 '[0,1]' '["+Far +Solo","+Sub.Left +Sub.Right"]' '["40.000","40.000"]'
expect_split "a failed build's key with its roots" "fast-proof-v3-Linux-cfg-on-a1.1-$dummy-$far_tree-partial-45-0a1b2c3d.4e5f6a7b" 2 5 '[0,1]' '["+Far +Solo","+Sub.Left +Sub.Right"]' '["40.000","40.000"]'
expect_split "a passed build's key beside a record" "fast-proof-v3-Linux-cfg-on-a1.1-$dummy-$far_tree" 2 5 '[0,1]' '["+Sub.Right","+Sub.Left"]' '["40.000","30.000"]'
rm -r proof/.lake
expect_split 'a failed build that was not restored' "fast-proof-v3-Linux-cfg-on-a1.1-$dummy-$far_tree-partial-45" 2 5 '[0,1]' '["+Sub.Right","+Sub.Left"]' '["40.000","30.000"]'
rm proof/whitefoot-times
expect_split 'no module timings' '' 2 5 '[]' '[]' '[]'

# How the workflows divide it (`share` and `assign`): each module on one machine.
# The checker reads the imports itself. A module needs a machine that makes it or
# takes it, and `shared` says exactly what another machine takes. With SPEEDS, how
# many times its last seconds a module takes on each machine, it also replays the
# plan: four processors a machine, and 15 s from one machine to another.
cat > "$work/check-plan.py" <<'PY'
import json, pathlib, re, sys
proof, output, wanted, speeds = pathlib.Path(sys.argv[1]), sys.argv[2], sys.argv[3].split(), [float(one) for one in sys.argv[4:]]
division = json.load(open(output))
rows = [line.split() for line in division['plan'].splitlines()]
place = {row[3]: (int(row[1]), number) for number, row in enumerate(rows)}
if len(place) != len(rows) or [int(row[0]) for row in rows] != list(range(len(rows))):
    sys.exit(f'a module is given to two machines: {rows}')
if sorted(place) != sorted(wanted):
    sys.exit(f'the plan makes {sorted(place)}, not {sorted(wanted)}')
imports = {name: [path for path in (found.replace('.', '/') + '.lean' for found in
                  re.findall(r'^import (\S+)', (proof / name).read_text(), re.M)) if path in place] for name in place}
for name, needed in imports.items():
    for path in needed:
        if place[path][1] >= place[name][1]:
            sys.exit(f'{name} is before {path}, which it imports')
targets = division['targets']
if not len(targets) == len(division['estimates']) == len(division['speeds']) or not all(targets):
    sys.exit(f'a machine has nothing to build: {division}')
if sorted({machine for machine, _ in place.values()}) != list(range(len(targets))):
    sys.exit(f'the plan has the machines {place}, not {len(targets)}')
taken = set()
for part, names in enumerate(targets):
    queue = [name[1:].replace('.', '/') + '.lean' for name in names.split()]
    reached = set()
    while queue:
        name = queue.pop()
        if name not in reached:
            reached.add(name)
            queue += imports[name]
    if not {name for name in place if place[name][0] == part} <= reached:
        sys.exit(f'the targets of machine {part} leave out a module of its own')
    taken |= {name for name in reached if place[name][0] != part}
if taken != {row[3] for row in rows if row[2] == 'shared'}:
    sys.exit(f'machines take {taken}, which is not what is marked shared')
if not speeds:
    print(len(targets), len(taken))
    sys.exit()
seconds = {name: int(took) / 1000 for took, name in (line.split() for line in open(proof / 'whitefoot-times'))}
free = [[0.0] * 4 for _ in speeds]
end = {}
work = [0.0] * len(speeds)
for name in sorted(place, key=lambda name: place[name][1]):
    machine = place[name][0]
    ready = max([end[path] + (15 if place[path][0] != machine else 0) for path in imports[name]], default=0)
    free[machine].sort()
    begin = max(ready, free[machine][0])
    free[machine][0] = end[name] = begin + max(1, seconds[name]) * speeds[machine]
    work[machine] += seconds[name]
print('%.0f' % max(end.values()), *('%.0f' % one for one in work))
PY
# assigned BASE SPEEDS OUT, whatever the order of a hash.
assigned() {
    local seed
    for seed in 1 2; do
        PERL_HASH_SEED=$seed perl "$sources" assign "$1" "$2" "$3-$seed" > "$work/assign.txt" 2>&1 \
            || fail "the assignment failed: $(cat "$work/assign.txt")"
    done
    cmp "$3-1" "$3-2" || fail 'the plan depends on the order of a hash'
    mv "$3-1" "$3"
}
# expect_share CASE KEY MACHINES SECONDS ANSWER MODULE...: ANSWER is how many
# machines there are and how many modules one takes from another, or 0 where one
# machine builds all.
expect_share() {
    local case=$1 key=$2 machines=$3 seconds=$4 want=$5 got seed
    shift 5
    for seed in 1 2; do
        rm -f "$work/share-output" "$work/share-base-$seed"
        PERL_HASH_SEED=$seed GITHUB_OUTPUT=$work/share-output perl "$sources" share "$key" "$machines" "$seconds" "$work/share-base-$seed" \
            > "$work/share.txt" 2>&1 || fail "$case: the division failed: $(cat "$work/share.txt")"
    done
    cmp "$work/share-base-1" "$work/share-base-2" || fail "$case: what is divided depends on the order of a hash"
    got=$(sed -n '/^parts<</{n;p;}' "$work/share-output")
    if [ "$want" = 0 ]; then
        [ "$got" = '[]' ] && [ ! -s "$work/share-base-1" ] || fail "$case: divided over $got: $(cat "$work/share.txt")"
        return
    fi
    [ "$got" = "[$(seq -s, 0 $((${want% *} - 1)) | sed 's/,$//')]" ] || fail "$case: the parts are $got"
    assigned "$work/share-base-1" /dev/null "$work/share-plan"
    got=$(python3 -B "$work/check-plan.py" proof "$work/share-plan" "$*") || fail "$case: $(cat "$work/share-plan")"
    [ "$got" = "$want" ] || fail "$case: machines and modules taken are $got, not $want: $(cat "$work/share-plan")"
}
divided_times
# Four processors build what is ready beside the longest chain, so nothing gains
# from a second machine.
expect_share 'a build that one machine ends as soon' '' 2 5 0
# Sixteen modules of 100 s that import one of 10 s: more than one
# machine has processors for, so the second takes Base from the first.
(
    mkdir -p "$work/shared/proof"
    cd "$work/shared"
    echo 'def x := 1' > proof/Base.lean
    echo '10000 Base.lean' > proof/whitefoot-times
    for leaf in A B C D E F G H I J K L M N O P; do
        echo 'import Base' > "proof/$leaf.lean"
        echo "import $leaf" >> proof/Whitefoot.lean
        echo "100000 $leaf.lean" >> proof/whitefoot-times
    done
    expect_share 'modules that share an import' '' 2 5 '2 1' Base.lean {A..P}.lean
    git -c init.defaultBranch=main init -q
    git add proof/*.lean
    git -c user.name=test -c user.email=test@example.invalid -c commit.gpgsign=false commit -q -m base
    kept=$(git rev-parse HEAD:proof)
    for leaf in A B C D E F; do echo '-- changed' >> "proof/$leaf.lean"; done
    git -c user.name=test -c user.email=test@example.invalid -c commit.gpgsign=false commit -q -a -m leaves
    expect_share 'a rebuild whose import is kept' "proof-lake-v2-Linux-cfg-$kept" 2 5 '2 0' {A..F}.lean
    expect_share 'a rebuild under the limit' "proof-lake-v2-Linux-cfg-$kept" 2 201 0
)

# By the machines' speeds: forty modules that import one, on four machines.
(
    mkdir -p "$work/speeds/proof"
    cd "$work/speeds"
    echo 'def x := 1' > proof/Base.lean
    echo '10000 Base.lean' > proof/whitefoot-times
    names='Base.lean'
    for leaf in {10..49}; do
        echo 'import Base' > "proof/M$leaf.lean"
        echo "import M$leaf" >> proof/Whitefoot.lean
        echo "$((leaf * 1000)) M$leaf.lean" >> proof/whitefoot-times
        names="$names M$leaf.lean"
    done
    GITHUB_OUTPUT=$work/speeds/output perl "$sources" share '' 4 5 "$PWD/base" > "$PWD/log" 2>&1 || fail "the speeds' build was not divided: $(cat log)"
    # replayed NAME SPEEDS_FILE SPEED...: the seconds to the last module's end and
    # the seconds of work of each machine, at these speeds.
    replayed() {
        assigned "$PWD/base" "$2" "$PWD/$1"
        python3 -B "$work/check-plan.py" proof "$PWD/$1" "$names" "${@:3}" || fail "$1: $(cat "$1")"
    }
    : > none
    printf '%s\n' '0 2.5' '1 2.5' '2 2.5' '3 2.5' > same
    printf '%s\n' '0 2' '1 2' '2 4' '3 2' > slow
    printf '%s\n' '3 2' '2 4' '1 2' '0 2' > turned
    printf '%s\n' '0 2' '1 2' '3 4' > silent
    printf '%s\n' '0 2' '1 2' '2 4' '3 4' > slowest
    printf '%s\n' '0 1' '1 1' '2 1' '3 900' > hopeless
    read -r equal _ <<< "$(replayed no-speeds none 1 1 2 1)"
    replayed equal-speeds same 1 1 1 1 > /dev/null
    cmp no-speeds equal-speeds || fail 'equal speeds give another plan than none'
    read -r last first second third _ <<< "$(replayed slow-machine slow 1 1 2 1)"
    # Work of 7/2 instead of 5/2 of the slow machine's own: at least a quarter less.
    [ $((last * 4)) -lt $((equal * 3)) ] || fail "with one machine twice as slow the build ends after $last s, and $equal s by the equal plan"
    [ $((third * 10)) -lt $((first * 7)) ] && [ $((third * 10)) -lt $((second * 7)) ] \
        || fail "a machine twice as slow makes $third s of work, and the others $first and $second"
    replayed turned-lines turned 1 1 2 1 > /dev/null
    cmp slow-machine turned-lines || fail 'the plan depends on the order of the speeds'
    # A machine that told no speed counts as the slowest that did.
    replayed one-silent silent 1 1 2 2 > /dev/null
    replayed two-slow slowest 1 1 2 2 > /dev/null
    [ "$(jq -r .plan one-silent)" = "$(jq -r .plan two-slow)" ] || fail 'a machine that told no speed is not taken as the slowest'
    # The checker requires a target for every machine.
    replayed hopeless-machine hopeless 1 1 1 900 > /dev/null
)
# The sample by which a machine tells its speed: the heaviest modules of the
# library that import nothing of the model, each under 1.5 s and together under
# 4.5 s, four at most, whether or not the build makes them.
(
    mkdir -p "$work/sample/proof"
    cd "$work/sample"
    for small in 1600:Heavy 1500:Large 1400:Middle 1300:Third 1200:Fourth 300:Light 100:Least; do
        echo 'def x := 1' > "proof/${small#*:}.lean"
        echo "import ${small#*:}" >> proof/Whitefoot.lean
        echo "${small%:*} ${small#*:}.lean" >> proof/whitefoot-times
    done
    # A module that no root imports is not of the library.
    echo 'def x := 1' > proof/Apart.lean
    echo '1450 Apart.lean' >> proof/whitefoot-times
    for leaf in {10..29}; do
        echo 'import Heavy' > "proof/M$leaf.lean"
        echo "import M$leaf" >> proof/Whitefoot.lean
        echo "100000 M$leaf.lean" >> proof/whitefoot-times
    done
    git -c init.defaultBranch=main init -q
    git add proof/*.lean
    git -c user.name=test -c user.email=test@example.invalid -c commit.gpgsign=false commit -q -m base
    kept=$(git rev-parse HEAD:proof)
    for leaf in {10..29}; do echo '-- changed' >> "proof/M$leaf.lean"; done
    git -c user.name=test -c user.email=test@example.invalid -c commit.gpgsign=false commit -q -a -m leaves
    for key in '' "proof-lake-v2-Linux-cfg-$kept"; do
        GITHUB_OUTPUT=$PWD/output perl "$sources" share "$key" 2 5 "$PWD/base" > log 2>&1 || fail "the build of the sample failed: $(cat log)"
        got=$(sed -n 's/^sample //p' base | tr '\n' ' ')
        [ "$got" = 'Large.lean Middle.lean Third.lean Light.lean ' ] || fail "the sample from '$key' is $got: $(cat log)"
    done
    # A model without such a module still divides, and says that it takes the
    # machines as equal.
    rm proof/{Large,Middle,Third,Fourth,Light,Least}.lean
    GITHUB_OUTPUT=$PWD/output perl "$sources" share '' 2 5 "$PWD/base" > log 2>&1 || fail "the build without a sample failed: $(cat log)"
    grep -q '^machines 2$' base && ! grep -q '^sample' base && grep -q '^::warning::No small module' log || fail "a model without small modules: $(cat log)"
)
# A machine times the sample, and waits for the division.
(
    mkdir -p "$work/machine/share"
    cd "$work/machine"
    share=$(dirname "$script")/proof-share.pl
    printf 'machines 2\nsample A.lean\nsample B.lean\n1000 A.lean\n' > share/base
    printf '#!/bin/sh\necho "$*" >> "$ASKED"\nsleep 0.1\nexit 1\n' > lean
    chmod +x lean
    ASKED=$PWD/asked perl "$share" sample share "$PWD/lean" > log || fail "the sample failed: $(cat log)"
    [ "$(sort asked | uniq -c | tr -s ' ' | tr '\n' ',')" = ' 4 -j1 A.lean, 4 -j1 B.lean,' ] || fail "the sample ran $(cat asked)"
    awk '$1 >= 0.2 && $1 < 20 { found = 1 } END { exit !found }' share/speed || fail "an error of Lean left the speed $(cat share/speed)"
    rm share/speed
    printf '#!/bin/sh\nexec sleep 600\n' > lean
    WHITEFOOT_SAMPLE_LIMIT=1 perl "$share" sample share "$PWD/lean" > log || fail "a sample that does not end failed: $(cat log)"
    [ ! -e share/speed ] && grep -q '^::warning::The sample was stopped' log || fail "a sample that does not end: $(cat log)"
    perl "$share" sample share "$PWD/no-lean" > log 2>&1 || fail "a sample without Lean failed: $(cat log)"
    [ ! -e share/speed ] && grep -q '^::warning::' log || fail "a sample without Lean: $(cat log)"

    # The workflows' own steps. The step after a wait that fails does not run, as
    # the reading of the workflows above requires.
    cp "$share" .
    printf 0 > share/machine
    echo '1.0 s: what the exchange said' > share/exchange.log
    mkdir -p .github
    printf 'echo "$WHITEFOOT_PROOF_TARGETS|$WHITEFOOT_PROOF_ESTIMATE|$LEAN_NUM_THREADS"\n' > .github/proof-check.sh
    export RUNNER_TEMP=$PWD GITHUB_OUTPUT=$PWD/output
    for workflow in proof fast; do
        rm -f share/plan; : > output
        touch -d '1 minute ago' share/machine 2>/dev/null || touch -t 200001010000 share/machine
        ! WHITEFOOT_PLAN_LIMIT=5 bash -e "$work/$workflow-wait.sh" > log 2>&1 || fail "$workflow: no division came, and the step passed: $(cat log)"
        grep -q '^::error::No division of the build came' log && grep -q 'what the exchange said' log || fail "$workflow: no division came: $(cat log)"
        printf '%s\n' '00000 0 own A.lean' '00001 1 own B.lean' > share/plan
        echo '+A' > share/targets
        echo 12.5 > share/estimate
        : > output
        bash -e "$work/$workflow-wait.sh" > log 2>&1 && [ ! -s output ] || fail "$workflow: the division was there: $(cat log)"
        [ "$(bash -e "$work/$workflow-build.sh")" = '+A|12.5|6' ] || fail "$workflow: the build does not make what the division gives"
        # A build that only ran out of memory leaves the verdict to the join.
        mkdir -p proof-logs
        cp .github/proof-check.sh check.kept
        printf 'printf "%%b" "$SAID" > "$1/proof-build-part.log"; exit 1\n' > .github/proof-check.sh
        killed='error: Lean exited with code 137\n'
        SAID="${killed}error: build failed\n" bash -e "$work/$workflow-build.sh" > log 2>&1 || fail "$workflow: a part out of memory decided: $(cat log)"
        grep -q '^::warning::Memory ran out' log || fail "$workflow: a part out of memory did not say so: $(cat log)"
        ! SAID="${killed}error: A.lean:1:2: no\nerror: build failed\n" bash -e "$work/$workflow-build.sh" > log 2>&1 || fail "$workflow: memory hid a rejected module"
        ! SAID='error: build failed\n' bash -e "$work/$workflow-build.sh" > log 2>&1 || fail "$workflow: a failed build passed"
        # Nothing builds the rest after a check of named files alone.
        ! JOINED=false SAID="${killed}error: build failed\n" bash -e "$work/$workflow-build.sh" > log 2>&1 || fail 'a named check passed a part out of memory'
        mv check.kept .github/proof-check.sh
    done
    # The fast check says why it failed.
    for undivided in true ''; do
        printf '0 failure - no\n1 success 7 yes\n' > parts.txt
        : > output
        ! RESULT=failure UNDIVIDED=$undivided bash -e "$work/fast-require.sh" > log 2>&1 || fail 'a part that failed was not required'
        grep -q '^said=not every Lean part passed: 0 ended in failure' output || fail "a failed part is not named: $(cat output)"
        want=0
        [ -z "$undivided" ] || want=1
        [ "$(grep -c 'the division of the build' output)" = "$want" ] || fail "with the division missing '$undivided': $(cat output)"
    done
)

# The program that stands in for Lean on a machine of a divided build
# (.github/proof-share.pl), over a Lean that writes its files, speaks on both
# streams and ends with 3. What machine 0 gives, machine 1 puts where its Lake
# asked, with the same words and status, and does not count as made there. A
# module of a machine that is given up is compiled.
(
    share=$(dirname "$script")/proof-share.pl
    mkdir -p "$work/stand-in/bin" "$work/stand-in/share"
    cd "$work/stand-in"
    cat > bin/lean <<'STANDIN'
#!/bin/sh
echo "$*" >> "$FAKE_LEAN"
while [ $# -gt 0 ]; do
    case $1 in
    -o) echo olean > "$2"; echo private > "$2.private" ;;
    -i) echo ilean > "$2" ;;
    -c) echo code > "$2" ;;
    esac
    shift
done
echo said
echo warned >&2
exit 3
STANDIN
    chmod +x bin/lean
    export FAKE_LEAN=$PWD/calls
    printf '%s\n' '00000 0 shared Sub/A.lean' '00001 0 own Sub/B.lean' '00002 2 shared Sub/C.lean' > share/plan
    perl "$share" install "$PWD/share" "$PWD/bin/lean"
    # compile MACHINE STEM: prints what Lake would see, and what Lean was asked.
    compile() {
        local status=0
        rm -rf .lake; mkdir -p .lake/build/lib/lean/Sub .lake/build/ir/Sub; : > calls
        printf '%s' "$1" > share/machine
        bin/lean "$PWD/proof/Sub/$2.lean" -o "$PWD/.lake/build/lib/lean/Sub/$2.olean" \
            -i "$PWD/.lake/build/lib/lean/Sub/$2.ilean" -c "$PWD/.lake/build/ir/Sub/$2.c" --json > said 2> warned || status=$?
        printf '%s ' "$status" "$(cat said)" "$(cat warned)" "$(wc -l < calls | tr -d ' ')"
        find .lake -type f | LC_ALL=C sort | xargs cat | tr '\n' ' '
    }
    expect_stand_in() {
        local got
        got=$(compile "$2" "$3")
        [ "$got" = "3 said warned $4 code ilean olean private " ] || fail "the stand-in for Lean, $1: $got"
    }
    touch share/alive
    expect_stand_in 'a module of its own that another needs' 0 A 1
    [ -f share/out/00000/status ] || fail 'the stand-in for Lean gave nothing to the other machines'
    expect_stand_in 'a module that no other needs' 0 B 1
    [ ! -e share/out/00001 ] || fail 'the stand-in for Lean gave a module that none needs'
    mv share/out/00000 share/in/
    expect_stand_in 'a module of another machine' 1 A 0
    got=$(printf '.lake/build/%s\0' lib/lean/Sub/A.olean.hash ir/Sub/A.setup.json lib/lean/Sub/B.trace \
        | perl "$share" made "$PWD/share" | tr '\0' ' ')
    [ "$got" = '.lake/build/lib/lean/Sub/B.trace ' ] || fail "the files of this machine's own modules are $got"
    : > share/gone/2
    expect_stand_in 'a module of a machine that is given up' 1 C 1
    [ "$(cat share/compiled-here)" = '2 Sub/C.lean' ] || fail 'the module compiled for another machine is not named'
)

# The workflow's own step divides a wide build. A module takes 100 times as long
# as above, so that the build is over the step's limit.
expect_divided() {
    local runner=$work/divide-step
    rm -rf "$runner"
    mkdir "$runner"
    cp "$sources" "$runner/proof-start.pl"
    RUNNER_TEMP=$runner GITHUB_OUTPUT=$runner/output KEY='' bash -e "$work/proof-divide.sh" > "$runner/log" 2>&1 \
        || fail "the division failed: $(cat "$runner/log")"
    grep -q '^began=[0-9]' "$runner/output" || fail 'the division has no time to begin from'
    grep -q '^part_jobs="Lean part (0)": "success", ' "$runner/output" \
        || fail "a wide build was not divided: $(cat "$runner/log" "$runner/output")"
}
divided_times
sed 's/^[0-9]*/&00/' proof/whitefoot-times > "$work/long-times"
mv "$work/long-times" proof/whitefoot-times
mkdir -p .github
cp "$script" .github/proof-check.sh
# The cases here and below commit; the reset after them returns to this commit,
# as later cases count commits back from it.
before_kinds=$(git rev-parse HEAD)
# More modules than one machine compiles at once.
for extra in 1 2 3 4 5; do
    echo 'def x := 1' > "proof/Extra$extra.lean"
    echo "import Extra$extra" >> proof/Whitefoot.lean
    echo "4000000 Extra$extra.lean" >> proof/whitefoot-times
done
expect_divided
rm proof/Extra?.lean
git checkout -q -- proof/Whitefoot.lean

# The step that names the build to keep: a check before its turn names none,
# and every other run asks for one, whatever the commit's subject says.
# expect_kept CALLS KIND SUBJECT
expect_kept() {
    local want=$1 runner=$work/keep-step
    rm -rf "$runner"
    mkdir "$runner"
    printf 'open my $log, ">>", "$ENV{RUNNER_TEMP}/asked"; print $log "@ARGV\\n";\n' > "$runner/proof-start.pl"
    : > "$runner/asked"
    git commit -q --allow-empty -m "$3"
    KIND=$2 RUNNER_TEMP=$runner GITHUB_OUTPUT=$runner/output CONFIG=cfg KEPT='' MATCHED='' \
        bash -e "$work/proof-keep.sh" > "$runner/log" 2>&1 || fail "naming the build of '$3' as '$2' failed: $(cat "$runner/log")"
    [ "$(grep -c '^keep ' "$runner/asked")" = "$want" ] \
        || fail "'$3' as '$2' named the build to keep wrongly: $(cat "$runner/log" "$runner/asked")"
}
expect_kept 0 precheck 'Land a lot (#1)'
expect_kept 1 check 'Check of W12 before its turn; never merged'
expect_kept 1 ahead 'Run of W12 before its turn; never merged'
expect_kept 1 '' 'Check of W12 before its turn; never merged'

# The fast workflow's steps: which build is large enough to ask about, and that
# it is divided only where .github/proof-room.sh finds room.
expect_large() {
    rm -f "$work/size-output"; : > "$work/size-output"
    COST=$2 GITHUB_OUTPUT=$work/size-output bash -e "$work/fast-size.sh" > "$work/size.txt" || fail "$1: $(cat "$work/size.txt")"
    [ "$(cat "$work/size-output")" = "$3" ] || fail "$1: said '$(cat "$work/size-output")': $(cat "$work/size.txt")"
}
expect_large 'a small build' 599 ''
expect_large 'a build at the limit' 600 large=true
expect_large 'a build of unknown work' '' large=true
mv .github/proof-check.sh .github/kept
echo '# no parts' > .github/proof-check.sh
expect_large 'a commit whose check builds no part' 9000 ''
mv .github/kept .github/proof-check.sh
# fast_room CASE STATUS MACHINES KEY SAID PARTS LIMIT, with a stand-in for
# .github/proof-room.sh that exits STATUS and gives MACHINES: the step's output,
# the parts it leaves and the exact request (an empty limit means no request).
fast_room() {
    local runner=$work/fast-room want=''
    rm -rf "$runner"
    mkdir "$runner"
    cp "$sources" "$runner/proof-start.pl"
    printf 'echo "asked $*"\n[ %s != 0 ] || echo machines=%s >> "$GITHUB_OUTPUT"\nexit %s\n' "$2" "$3" "$2" > "$runner/proof-room.sh"
    : > "$runner/output"
    RUNNER_TEMP=$runner GITHUB_OUTPUT=$runner/output KEY=$4 \
        bash -e "$work/fast-room.sh" > "$runner/log" 2>&1 || fail "$1: $(cat "$runner/log")"
    [ "$(cat "$runner/output")" = "$5" ] || fail "$1: said '$(cat "$runner/output")': $(cat "$runner/log")"
    [ "$(sed -n '/^parts<</{n;p;}' "$runner/split")" = "$6" ] || fail "$1: left the parts $(cat "$runner/split"): $(cat "$runner/log")"
    if [ -n "$7" ]; then want="asked $7 300 16 8 6 3"; fi
    [ "$(grep '^asked ' "$runner/log" || true)" = "$want" ] || fail "$1: expected '$want': $(cat "$runner/log")"
}
# More modules than sixteen machines compile at once.
for extra in {10..90}; do
    echo 'def x := 1' > "proof/Extra$extra.lean"
    echo "import Extra$extra" >> proof/Whitefoot.lean
    echo "4000000 Extra$extra.lean" >> proof/whitefoot-times
done
FILES='Sub/Left.lean' fast_room 'a small target of a large build' 0 8 '' '' '[]' ''
FILES='Extra10.lean Extra11.lean Extra12.lean Extra13.lean Extra14.lean' \
    fast_room 'only the five named leaves' 0 16 '' room=true '[0,1]' 300
[ "$(awk '/^[0-9]/ {print $2}' "$work/fast-room/base" | paste -sd' ' -)" = "$(echo Extra{10..14}.lean)" ] || fail "wrong modules divided: $(cat "$work/fast-room/base")"
FILES=Whitefoot.lean fast_room 'a named root has no later job to build it' 0 16 '' room=true '[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]' 300
grep -q ' Whitefoot.lean$' "$work/fast-room/base" || fail 'left the named root to another job'
fast_room 'a large build with room for sixteen' 0 16 '' room=true '[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]' 300
fast_room 'a large build with room for three' 0 3 '' room=true '[0,1,2]' 300
fast_room 'a large build without room' 1 16 '' '' '[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]' 300
rm proof/Extra??.lean
git checkout -q -- proof/Whitefoot.lean
fast_room 'nothing to divide' 0 8 "proof-lake-v2-Linux-cfg-$(git rev-parse HEAD:proof)" '' '[]' ''
git reset -q --hard "$before_kinds"
rm -r .github proof/whitefoot-times
}

room_cases() {
# When there is room (.github/proof-room.sh), with a stand-in for `gh`. The run
# is number 100. Another run is written `ID:KIND`, listed as in progress, or
# `ID:KIND:queued`; KIND says what its jobs are. Every listing comes in two
# pages, the first with one entry, so that the counts need the second.
mkdir "$work/room-bin"
cat > "$work/room-bin/gh" <<'STANDIN'
#!/usr/bin/env bash
query=${!#}
echo "$query" >> "$FAKE_ROOM/asked"
case $query in
rate_limit) listing=rate ;;
*/runs/*/jobs\?*) listing=${query%/jobs\?*}; listing=jobs-${listing##*/} ;;
*/workflows/fast.yml/runs\?*status=queued\&per_page=100) listing=queued ;;
*/workflows/fast.yml/runs\?*status=in_progress\&per_page=100) listing=running ;;
*) echo "gh $*" >&2; exit 1 ;;
esac
[ "$listing" != "${FAKE_ROOM_FAILS:-}" ] || { echo 'HTTP 503' >&2; exit 1; }
# Without --paginate, gh gives the first page only.
case "$listing $*" in
rate\ * | *--paginate*) exec cat "$FAKE_ROOM/$listing" ;;
*) jq '.[0]' "$FAKE_ROOM/$listing" ;;
esac
STANDIN
chmod +x "$work/room-bin/gh"
# The jobs of a run of each kind, as GitHub lists them.
cat > "$work/room-jobs.jq" <<'JQ'
def job($name; $status): {name: $name, status: $status, steps: []};
def start($gave): {name: "proof-start", status: "completed",
    steps: [{name: "Give the parts", status: "completed", conclusion: $gave}]};
def parts($count; $status): [range($count) | job("Lean part (\(.))"; $status)];
(
    if $kind == "tests" then [job("tests"; "in_progress"), job("proof-start"; "completed"),
        job("Lean part (${{ matrix.part }})"; "completed")]
    elif $kind == "several" then [job("tests"; "in_progress"), job("static"; "queued"), start("skipped"), job("proof"; "in_progress")]
    elif $kind == "alone" then [start("skipped"), job("proof"; "in_progress")]
    elif $kind == "fresh" then []
    elif $kind == "choosing" then [job("proof-start"; "in_progress")]
    elif $kind == "given" then [start("success")]
    elif $kind == "six" then [start("success")] + parts(6; "in_progress")
    elif $kind == "three" then [start("success")] + parts(3; "in_progress")
    elif $kind == "joining" then [start("success")] + parts(6; "completed") + [job("proof"; "in_progress")]
    else error("no kind \($kind)") end) | [{jobs: .[:1]}, {jobs: .[1:]}]
JQ
# expect_room CASE WAITED "RUN ..." STATUS SAID [OWN_TESTS [REMAINING]]
expect_room() {
    local status=0 run id kind state
    export FAKE_ROOM=$work/room
    rm -rf "$FAKE_ROOM"
    mkdir "$FAKE_ROOM"
    jq -n --argjson waited "$2" --arg tests "${6:-completed}" '("2026-12-25T12:00:05Z" | fromdate) as $made
        | [{jobs: [{name: "proof-start", status: "in_progress", created_at: ($made | todate), started_at: ($made + $waited | todate)}]},
           {jobs: [{name: "tests", status: $tests, created_at: ($made | todate), started_at: ($made + 500 | todate)}]}]' > "$FAKE_ROOM/jobs-100"
    jq -n --argjson remaining "${7:-5000}" '{resources: {core: {remaining: $remaining}}}' > "$FAKE_ROOM/rate"
    : > "$FAKE_ROOM/queued.ids"
    echo 100 > "$FAKE_ROOM/running.ids"
    for run in $3; do
        IFS=: read -r id kind state <<< "$run"
        echo "$id" >> "$FAKE_ROOM/${state:-running}.ids"
        # Every run of the same kind has the same two pages of jobs.
        if [ ! -f "$work/room-$kind.json" ]; then
            jq -n --arg kind "$kind" -f "$work/room-jobs.jq" > "$work/room-$kind.json"
        fi
        printf '%s\n' "$(<"$work/room-$kind.json")" > "$FAKE_ROOM/jobs-$id"
    done
    for state in queued running; do
        jq -Rn '[inputs | {id: tonumber, created_at: "2026-01-01T00:00:00Z"}] | [{workflow_runs: .[:1]}, {workflow_runs: .[1:]}]' < "$FAKE_ROOM/$state.ids" > "$FAKE_ROOM/$state"
    done
    : > "$FAKE_ROOM/output"
    PATH=$work/room-bin:$PATH RUNNER_TEMP=$work GITHUB_REPOSITORY=o/r GITHUB_RUN_ID=100 GITHUB_JOB=proof-start \
        GITHUB_WORKFLOW_REF=o/r/.github/workflows/fast.yml@refs/heads/main GITHUB_OUTPUT=$FAKE_ROOM/output \
        bash "$(dirname "$script")/proof-room.sh" "${room_limit:-20}" 30 ${room_sizes:-6 3} > "$work/room.txt" 2>&1 || status=$?
    [ "$status" = "$4" ] && grep -q "$5" "$work/room.txt" || fail "room, $1: status $status: $(cat "$work/room.txt")"
}
# expect_machines CASE "RUN ..." HELD MACHINES, one machine where MACHINES is 1.
expect_machines() {
    if [ "$4" = 1 ]; then
        expect_room "$1" 3 "$2" 1 "$3 jobs of fast.yml are held"
        [ ! -s "$FAKE_ROOM/output" ] || fail "room, $1: gave $(cat "$FAKE_ROOM/output")"
    else
        expect_room "$1" 3 "$2" 0 "over $4 machines: $3 jobs of fast.yml are held"
        [ "$(cat "$FAKE_ROOM/output")" = "machines=$4" ] || fail "room, $1: gave $(cat "$FAKE_ROOM/output")"
    fi
}
expect_machines 'nothing else runs' '' 0 6
for held in tests:1 alone:1 several:3 joining:1 six:6 three:3 given:7 choosing:7 fresh:7; do
    expect_machines "a run of kind ${held%:*}" "90:${held%:*}" "${held#*:}" 6
done
expect_machines 'a queued run' '90:several:queued' 3 6
expect_machines 'queued runs on two pages' '90:several:queued 91:alone:queued' 4 6
expect_machines 'a run in both listings' '90:several:queued 90:several' 3 6
fourteen='90:six 91:six 92:joining 93:tests'
expect_machines 'room for exactly six' "$fourteen" 14 6
expect_machines 'one job too many for six' "$fourteen 94:alone" 15 3
expect_machines 'room for exactly three' "$fourteen 94:several" 17 3
expect_machines 'one job too many for three' "$fourteen 94:several 95:alone" 18 1
expect_machines 'older runs that are not divided' '90:several 91:several 92:several 93:several 94:several' 15 3
expect_machines 'a full workflow' '90:six 91:six 92:six 93:six 94:six' 18 1
[ ! -e "$FAKE_ROOM/asked" ] || ! grep -q '/runs/93/jobs' "$FAKE_ROOM/asked" || fail 'listed jobs after no size fitted'
# fast.yml tries sixteen first, and then eight.
room_sizes='16 8 6 3' expect_machines 'room for exactly sixteen' '90:three 91:tests' 4 16
room_sizes='16 8 6 3' expect_machines 'one job too many for sixteen' '90:three 91:tests 92:alone' 5 8
room_sizes='8 6 3' expect_machines 'room for exactly eight' '90:six 91:six' 12 8
room_sizes='8 6 3' expect_machines 'one job too many for eight' '90:six 91:six 92:alone' 13 6
room_sizes='8 6 3' expect_machines 'three where eight was asked' "$fourteen 94:alone" 15 3
room_sizes='8 6 3' expect_machines 'one where eight was asked' "$fourteen 94:several 95:alone" 18 1
# Two simultaneous starts each count seven until their parts appear.
seventy='70:six 71:six 72:six 73:six 74:six 75:six 76:six 77:six 78:six 79:choosing 80:choosing 81:alone 82:alone'
seventy_five="$seventy 83:several 84:alone 85:alone"
seventy_seven="$seventy_five 86:alone 87:alone"
room_limit=81 expect_machines 'six at 70' "$seventy" 70 6
room_limit=81 expect_machines 'last six' "$seventy_five" 75 6
room_limit=81 expect_machines 'three at 77' "$seventy_seven" 77 3
room_limit=81 expect_machines 'last three' "$seventy_five 86:several" 78 3
room_limit=81 expect_machines 'only two free' "$seventy_five 86:several 87:alone" 79 1
expect_room "this run's own tests" 3 '' 0 ': 1 jobs of fast.yml' in_progress
expect_room 'requests enough' 3 '' 0 'over 6 machines' completed 1500
expect_room 'few requests left' 3 '' 1 '1499 requests are left' completed 1499
expect_room 'a wait under the limit' 29 '' 0 'waited 29 s'
expect_room 'a wait at the limit' 30 '' 1 'waited 30 s'
[ "$(wc -l < "$FAKE_ROOM/asked")" -eq 1 ] || fail 'a check that waited asked for more than its own jobs'
for listing in jobs-100 rate queued running jobs-90; do
    FAKE_ROOM_FAILS=$listing expect_room "no answer of $listing" 3 '90:alone' 1 'could not be'
done
}

wait_cases() {
# The wait for the parts of a fast build (.github/proof-wait.sh), with a stand-in
# for `gh` that gives the next listing at each look, in two pages.
local at=$work/wait said want
mkdir -p "$at/bin"
cat > "$at/bin/gh" <<'STANDIN'
#!/usr/bin/env bash
case "$*" in 'api --paginate --slurp repos/o/r/actions/runs/100/jobs?filter=latest&per_page=100') ;; *) echo "gh $*" >&2; exit 1 ;; esac
look=$(( $(cat "$FAKE_WAIT/look") + 1 ))
echo "$look" > "$FAKE_WAIT/look"
[ "$(sed -n "${look}p" "$FAKE_WAIT/looks")" != fails ] || { echo 'HTTP 503' >&2; exit 1; }
sed -n "${look}p" "$FAKE_WAIT/looks" | jq -R '
    [split(" ")[] | split(":") | {name: "Lean part (\(.[0]))", status: (if .[1] == "runs" then "in_progress" else "completed" end),
        conclusion: (if .[1] == "runs" then null elif .[1] == "undivided" then "failure" else .[1] end),
        steps: [{name: "Wait for the division", conclusion: (if .[1] == "undivided" then "failure" else "success" end)}]}]
    | [{jobs: ([{name: "tests", status: "in_progress", conclusion: null, steps: []}] + .[:1])}, {jobs: .[1:]}]'
STANDIN
chmod +x "$at/bin/gh"
printf '#!/usr/bin/env bash\nshift\nexec "$@"\n' > "$at/bin/timeout"
chmod +x "$at/bin/timeout"
# wait_over DEADLINE PARTS LOOK...
wait_over() {
    said=$at/output
    : > "$said"; : > "$at/env"; echo 0 > "$at/look"
    printf '%s\n' "${@:3}" > "$at/looks"
    FAKE_WAIT=$at PATH=$at/bin:$PATH RUNNER_TEMP=$at GITHUB_OUTPUT=$said GITHUB_ENV=$at/env GITHUB_REPOSITORY=o/r GITHUB_RUN_ID=100 \
        PARTS=$2 WHITEFOOT_PROOF_DEADLINE=$1 WHITEFOOT_LOOK_EVERY=0 perl -e 'alarm 20; exec @ARGV' bash "$(dirname "$script")/proof-wait.sh" > "$at/log" 2>&1
}
# expect_wait SAID PARTS LOOK..., the last look the one that ends the wait.
expect_wait() {
    want=$1
    wait_over $(($(date +%s) + 230 * 60)) "${@:2}" || fail "the wait for $2: $(cat "$at/log")"
    [ "$(paste -sd' ' "$said")" = "$want" ] || fail "the wait for $2 over '${*:3}' said '$(cat "$said")', not '$want'"
    [ "$(cat "$at/look")" = $(($# - 2)) ] || fail "the wait for $2 looked $(cat "$at/look") times over '${*:3}'"
}
expect_wait result=skipped '[]'
expect_wait result=success '[0,1]' 0:runs '0:success 1:runs' fails '0:success 1:success'
expect_wait result=failure '[0,1,2]' '0:failure 1:runs 2:success' '0:failure 1:cancelled 2:success'
expect_wait result=failure '[0,1]' '0:timed_out 1:success'
expect_wait result=cancelled '[0,1]' '0:success 1:cancelled'
expect_wait 'result=failure undivided=true' '[0,1]' '0:undivided 1:success'
# After the wait the stages have their time again, by minute 340 of the job at most.
local now
now=$(date +%s)
wait_over $((now + 220 * 60)) '[0]' 0:success || fail "the wait ten minutes in: $(cat "$at/log")"
within $(($(sed -n 's/^WHITEFOOT_PROOF_DEADLINE=//p' "$at/env") - now)) $((230 * 60 + 20)) || fail "ten minutes in the deadline is $(cat "$at/env")"
wait_over $((now - 60 * 60)) '[0]' 0:success || fail "the wait 290 minutes in: $(cat "$at/log")"
[ "$(cat "$at/env")" = "WHITEFOOT_PROOF_DEADLINE=$((now + 50 * 60))" ] || fail "290 minutes in the deadline is $(cat "$at/env")"
! wait_over $((now - 70 * 60)) '[0]' 0:runs && grep -q '^::error::.*had not ended' "$at/log" || fail "parts that never end: $(cat "$at/log")"
! wait_over $((now + 220 * 60)) '[0]' fails fails fails fails fails fails fails fails fails fails && grep -q '^::error::.*ten times' "$at/log" \
    || fail "a listing that always fails: $(cat "$at/log")"
}

join_cases() {
cd "$work/divided"
# The machines' products put together (.github/proof-join.sh): the parts
# above over a build of `far`, or over nothing. Each part's files are packed as
# the job `part` packs them and come back through the job list and the artifacts
# of a stand-in for `gh`. The record then holds all but what no part finished,
# and what proof-check.sh counts from it is what the last machine builds.
if tar --version 2>/dev/null | grep -q 'GNU tar'; then
    # What the machines of a divided build give each other while they build. The
    # action brings its own Node, and a hosted runner has one.
    if command -v node > /dev/null; then
        node "$(dirname "$script")/actions/proof-share/test.mjs" "$work/exchange" > "$work/exchange.txt" 2>&1 \
            || fail "the exchange between machines: $(cat "$work/exchange.txt")"
    else
        [ "${RUNNER_ENVIRONMENT:-}" != github-hosted ] || fail 'a hosted runner has no Node'
        echo 'test-proof-check: the exchange between machines is skipped: the host has no Node'
    fi
    join_failures=0
    cat > "$work/bin/sleep" <<'STANDIN'
#!/bin/sh
echo "$1" >> "$FAKE_JOIN/sleeps"
STANDIN
    chmod +x "$work/bin/sleep"
    cat > "$work/bin/lake" <<'STANDIN'
#!/bin/sh
echo "$*" >> "$FAKE_JOIN/asked"
cat "$FAKE_JOIN/answer"
exit "${FAKE_ANSWER:-3}"
STANDIN
    chmod +x "$work/bin/lake"
    cat > "$work/bin/gh" <<'STANDIN'
#!/usr/bin/env bash
[ -z "${FAKE_UNLISTED:-}" ] || { echo 'HTTP 503' >&2; exit 1; }
case "$*" in
*/jobs\?*) cat "$FAKE_JOIN/jobs" ;;
*/artifacts\?*)
    # The list lags: it is empty until as many waits as FAKE_LAG names.
    if [ "$(wc -l < "$FAKE_JOIN/sleeps")" -gt "${FAKE_LAG:-0}" ]; then cat "$FAKE_JOIN/artifacts"; else echo '[{"artifacts":[]}]'; fi ;;
*/artifacts/*/zip)
    id=${*%/zip}
    # The first fetch of the artifact FAKE_CUT ends early.
    if [ "${id##*/}" = "${FAKE_CUT:-}" ] && [ ! -e "$FAKE_JOIN/last/cut" ]; then
        : > "$FAKE_JOIN/last/cut"; head -c 100 "$FAKE_JOIN/${id##*/}.zip"
    else cat "$FAKE_JOIN/${id##*/}.zip"; fi ;;
*) echo "gh $*" >&2; exit 1 ;;
esac
STANDIN
    chmod +x "$work/bin/gh"
    # make_products DIRECTORY SECONDS STEM...: modules built one after another
    # from that time on, each 1.25 s.
    make_products() {
        perl -MTime::HiRes=utime -MFile::Basename=dirname -MFile::Path=make_path -e '
            my ($dir, $at, @stems) = @ARGV;
            for my $stem (@stems) {
                for my $path ("ir/$stem.setup.json", "lib/lean/$stem.trace") {
                    my $file = "$dir/proof/.lake/build/$path";
                    make_path(dirname($file));
                    open my $out, ">", $file or die "$file: $!";
                    close $out;
                    utime($at, $at, $file) == 1 or die "$file: $!";
                    $at += 1.25;
                }
            }
        ' "$@"
    }
    # part_made NUMBER CONCLUSION STEM...: that part's job, and its artifact.
    part_made() {
        local number=$1 conclusion=$2 runner=$FAKE_JOIN/runner-$1
        shift 2
        # A machine that took nothing from another.
        mkdir -p "$runner/proof" "$runner/temp/share"
        cp "$(dirname "$script")/proof-share.pl" "$runner/temp/"
        : > "$runner/temp/share/plan"
        touch -d '@1800000000' "$runner/temp/mark"
        make_products "$runner" 1800000010.5 "$@"
        ( cd "$runner" && RUNNER_TEMP=$runner/temp bash -e "$work/proof-pack.sh" > /dev/null ) || fail "part $number was not packed"
        ( cd "$runner/temp/products" && python3 -I -m zipfile -c "$FAKE_JOIN/$((number + 70)).zip" part.tar.zst )
        printf 'Lean part (%s) %s\n' "$number" "$conclusion" >> "$FAKE_JOIN/parts"
    }
    # expect_join CASE PLANNED LEFT WAITS FINISHED [MISSING]: LEFT is what the
    # record leaves out, FINISHED how many modules of the plan the parts
    # finished, and MISSING the parts waited for and not found.
    expect_join() {
        jq -Rn '[{jobs: [inputs | capture("^(?<name>.*\\)) (?<conclusion>[a-z]*)(?<uploaded> uploaded)?$")
            | {name, conclusion, started_at: "2027-01-15T08:00:00Z",
               steps: [select(.uploaded) | {name: "Upload what this machine made", conclusion: "success"}]}]}]' \
            < "$FAKE_JOIN/parts" > "$FAKE_JOIN/jobs"
        rm -f "$work/join-env" "$FAKE_JOIN/asked"; : > "$FAKE_JOIN/sleeps"
        rm -rf "$FAKE_JOIN/last"; mkdir "$FAKE_JOIN/last"
        cp "$sources" "$FAKE_JOIN/last/proof-start.pl"
        RUNNER_TEMP=$FAKE_JOIN/last GITHUB_OUTPUT=$FAKE_JOIN/last/output GITHUB_ENV=$work/join-env GITHUB_REPOSITORY=o/r GITHUB_RUN_ID=1 PARTS='[0,1]' \
            FAST_FALLBACK=${FALLBACK:-} BEGAN=1800000000 PLANNED=$2 START=${FAKE_START:-chosen} FAILED=${MATRIX_FAILED:-${FAKE_FAILED:-}} bash "$(dirname "$script")/proof-join.sh" > "$work/join.txt" 2>&1 || fail "$1: $(cat "$work/join.txt")"
        if [ -n "${MATRIX_FAILED:-${FAKE_FAILED:-}}" ]; then
            grep -qx "failed=${FAKE_FAILED:-false}" "$FAKE_JOIN/last/output" || fail "$1: wrong fast join verdict"
        fi
        grep -qx 'WHITEFOOT_PROOF_CACHE=restored' "$work/join-env" || fail "$1: the joined build is not said to be restored"
        [ "$(tr '\n' ' ' < "$FAKE_JOIN/sleeps")" = "$4 " ] || fail "$1: waited $(tr '\n' ' ' < "$FAKE_JOIN/sleeps"), not $4: $(cat "$work/join.txt")"
        got=$(find proof -name '*.lean' | sed 's|^proof/||' | LC_ALL=C sort | grep -vxF -f <(cut -d' ' -f2 proof/.lake/whitefoot-sources) | tr '\n' ' ') || true
        [ "$got" = "$3" ] || fail "$1: leaves out '$got', not '$3': $(cat "$work/join.txt")"
        got=$(tr '\n' ' ' < "$FAKE_JOIN/last/parts-missing")
        [ "$got" = "${6:-}" ] || fail "$1: names '$got' as not found, not '${6:-}': $(cat "$work/join.txt")"
        got=$(cat "$FAKE_JOIN/last/parts-finished")
        [ "$got" = "$5" ] || fail "$1: the parts finished $got modules, not $5: $(cat "$work/join.txt")"
        # Lake is asked for nothing but what is out of date, and only after a
        # part that did not pass.
        got=$(cat "$FAKE_JOIN/asked" 2>/dev/null) || true
        [ "$got" = "${FAKE_FAILED:+--no-build build}" ] || fail "$1: ran lake with '$got'"
    }
    new_join() {
        export FAKE_JOIN=$work/join-$1
        mkdir -p "$FAKE_JOIN"
        : > "$FAKE_JOIN/parts"
        rm -rf proof/.lake
        divided_times
    }
    # All the restored cases start from the same build of `far`. Keep its
    # source hashes and copy its files with their original times.
    make_products "$work/far" 1700000000 Base Mid Sub/Left Sub/Right Solo Far Whitefoot Checks
    git ls-tree -r --name-only "$far_tree" | grep 'lean$' | while read -r file; do
        printf '%s %s\n' "$(git show "$far_tree:$file" | perl -MDigest::SHA=sha1_hex -0777 -ne 'print sha1_hex($_)')" "$file"
    done > "$work/far/proof/.lake/whitefoot-sources"
    restored_far() {
        cp -Rp "$work/far/proof/.lake" proof/
    }
    listed() {
        # listed NUMBER...: the artifacts the run lists, made after their job began.
        for number in "$@"; do echo "$number"; done | jq -n '[{artifacts: [inputs | {id: (. + 70), name: "proof-part-\(.)", expired: false,
            created_at: "2027-01-15T08:05:00Z"}]}]' > "$FAKE_JOIN/artifacts"
    }

    new_join named
    restored_far
    part_made 0 success Mid
    part_made 1 success Sub/Left
    listed 0 1
    WHITEFOOT_PROOF_FILES=Sub/Left.lean MATRIX_FAILED=false expect_join 'named parts' classify 'Checks.lean Sub/Right.lean Whitefoot.lean ' 0 2
    grep -qx files "$FAKE_JOIN/last/proof-logs/build-class" || fail 'named join lost its partial status'

    new_join all
    restored_far
    part_made 0 success Mid Sub/Right
    part_made 1 success Mid Sub/Left
    listed 0 1
    MATRIX_FAILED=false expect_join 'every part over a restored build' classify 'Checks.lean Whitefoot.lean ' 0 3
    # The fractions of the files' times came through the archive.
    perl "$sources" record
    grep -qx '1250 Sub/Left.lean' proof/whitefoot-times || fail "a part's module lost its time: $(tr '\n' ' ' < proof/whitefoot-times)"
    divided_times
    rm -rf proof/.lake
    restored_far
    FAKE_LAG=2 expect_join 'the list lags' classify 'Checks.lean Whitefoot.lean ' '0 5 10' 3
    rm -rf proof/.lake
    restored_far
    FAKE_CUT=70 expect_join 'a fetch that ends early' classify 'Checks.lean Whitefoot.lean ' '0 5' 3
    rm -rf proof/.lake
    restored_far
    listed 1
    expect_join 'an artifact that never appears' classify 'Checks.lean Sub/Right.lean Whitefoot.lean ' '0 5 10 20 40' 2 '0 '
    grep -q '^::warning::' "$work/join.txt" || fail 'a part that never appeared was not said'
    # An artifact of an earlier attempt of the job is not this attempt's.
    rm -rf proof/.lake
    restored_far
    listed 0 1
    sed 's/"id":70,/&"early":1,/' <(jq -c . "$FAKE_JOIN/artifacts") | jq '.[0].artifacts |= map(if .early then .created_at = "2027-01-15T07:00:00Z" else . end)' > "$FAKE_JOIN/early"
    mv "$FAKE_JOIN/early" "$FAKE_JOIN/artifacts"
    expect_join "an earlier attempt's artifact" classify 'Checks.lean Sub/Right.lean Whitefoot.lean ' '0 5 10 20 40' 2 '0 '
    # A run that cannot be listed says nothing of any part, so all are named.
    rm -rf proof/.lake
    restored_far
    FAKE_UNLISTED=1 expect_join 'a run that cannot be listed' classify 'Checks.lean Mid.lean Sub/Left.lean Sub/Right.lean Whitefoot.lean ' '0 5 10 20 40' 0 '0 1 '

    # Lake finds a module up to date where what it imports came out the same, so
    # a part that passed has no new files of it: it is not left. Parts that
    # started from another build than the division's may not have covered it.
    new_join unchanged
    restored_far
    part_made 0 success Mid Sub/Right
    part_made 1 success Mid
    listed 0 1
    expect_join 'a module that a part found up to date' classify 'Checks.lean Whitefoot.lean ' 0 3
    rm -rf proof/.lake
    restored_far
    # A newer base trace is not evidence that the parts built Left.
    touch -d @1800000030 proof/.lake/build/lib/lean/Sub/Left.trace
    FALLBACK=1 FAKE_START=other expect_join 'newer main trace' classify 'Checks.lean Sub/Left.lean Whitefoot.lean ' 0 2
    rm -rf proof/.lake
    restored_far
    FAKE_START=other expect_join 'parts from another start' classify 'Checks.lean Sub/Left.lean Whitefoot.lean ' 0 2

    # A part stopped before it packed anything: nothing is waited for, and Mid,
    # which the other part built too, is not left.
    new_join stopped
    restored_far
    printf 'Lean part (0) cancelled\n' >> "$FAKE_JOIN/parts"
    part_made 1 success Mid Sub/Left
    listed 1
    expect_join 'a part that was stopped' classify 'Checks.lean Sub/Right.lean Whitefoot.lean ' 0 2
    # No division came to a part, which then failed with nothing to upload, or to
    # any part: what the others made is put together, and the rest is left.
    rm -rf proof/.lake
    restored_far
    sed 's/ cancelled$/ failure/' "$FAKE_JOIN/parts" > "$FAKE_JOIN/failed" && mv "$FAKE_JOIN/failed" "$FAKE_JOIN/parts"
    expect_join 'a part to which no division came' classify 'Checks.lean Sub/Right.lean Whitefoot.lean ' 0 2
    new_join undivided
    restored_far
    printf 'Lean part (%s) failure\n' 0 1 >> "$FAKE_JOIN/parts"
    listed
    expect_join 'no division came to any part' classify 'Checks.lean Mid.lean Sub/Left.lean Sub/Right.lean Whitefoot.lean ' 0 0
    # A part whose build failed leaves what it finished.
    new_join failed
    restored_far
    part_made 0 failure Mid
    part_made 1 failure Mid Sub/Left
    listed 0 1
    expect_join 'a part whose build failed' classify 'Checks.lean Sub/Right.lean Whitefoot.lean ' 0 2

    # Every part stopped at Mid, which they all make first.
    new_join broken
    restored_far
    part_made 0 failure
    part_made 1 failure
    listed 0 1
    expect_join 'parts that finished no module' classify 'Checks.lean Mid.lean Sub/Left.lean Sub/Right.lean Whitefoot.lean ' 0 0

    new_join nothing
    part_made 0 success Base Mid Sub/Left Sub/Right
    part_made 1 success Far Solo
    listed 0 1
    expect_join 'every part of a build from nothing' cold 'Checks.lean Whitefoot.lean ' 0 6
    rm -rf proof/.lake
    listed 0
    expect_join 'a part missing from a build from nothing' cold 'Checks.lean Far.lean Solo.lean Whitefoot.lean ' '0 5 10 20 40' 4 '1 '

    # Where a part did not pass, nothing is built: Lake says what is out of date.
    # logged_part NUMBER CONCLUSION FAILED STEM...: a part as fast.yml packs and
    # uploads it, whose log reports the module FAILED, or none where it is `-`.
    logged_part() {
        local number=$1 conclusion=$2 broken=$3 runner=$FAKE_JOIN/runner-$1
        shift 3
        mkdir -p "$runner/proof" "$runner/temp/proof-logs" "$runner/temp/share"
        cp "$(dirname "$script")/proof-share.pl" "$runner/temp/"
        : > "$runner/temp/share/plan"
        touch -d '@1800000000' "$runner/temp/mark"
        make_products "$runner" 1800000010.5 "$@"
        {
            [ "$broken" = - ] || printf '✖ [3/9] Building %s (1.9s)\nerror: %s.lean:2:0: unsolved goals\n' "$broken" "${broken//.//}"
            if [ "$conclusion" = success ]; then
                echo '== END proof-build-part: 9.00 s, exit 0 =='
            else
                echo '== END proof-build-part: 9.00 s, exit 1 =='
            fi
        } > "$runner/temp/proof-logs/proof-build-part.log"
        ( cd "$runner" && export RUNNER_TEMP=$runner/temp && bash -e "$work/fast-pack.sh" > /dev/null && bash -e "$work/fast-log.sh" ) \
            || fail "part $number was not packed"
        ( cd "$runner/temp/products" && python3 -I -m zipfile -c "$FAKE_JOIN/$((number + 70)).zip" part.tar.zst logs )
        printf 'Lean part (%s) %s uploaded\n' "$number" "$conclusion" >> "$FAKE_JOIN/parts"
    }
    # answered NAME...: Lake says that these are out of date.
    answered() {
        printf 'ℹ [1/9] Replayed Base\n' > "$FAKE_JOIN/answer"
        [ "$#" -eq 0 ] || printf '✖ [3/9] Building %s\nerror: target is out-of-date and needs to be rebuilt\n' "$@" >> "$FAKE_JOIN/answer"
    }
    # expect_failed CASE PLANNED LEFT WAITS FINISHED MISSING LINE...: the lines
    # are those of the list of the modules that are not built.
    expect_failed() {
        FAKE_FAILED=true expect_join "${@:1:6}"
        local name=$1
        shift 6
        [ "$(cat "$FAKE_JOIN/last/parts-left")" = "$(printf '%s\n' "$@")" ] || fail "$name: lists $(cat "$FAKE_JOIN/last/parts-left")"
    }
    # expect_kept CASE KEY [KEPT MATCHED CHOSEN]: the key after the fast keep step.
    expect_kept() {
        rm -f "$work/kept-output"
        GITHUB_OUTPUT=$work/kept-output RUNNER_TEMP=$FAKE_JOIN/last CONFIG=Linux-cfg KEPT=${3:-none} MATCHED=${4:-proof-lake-v2-Linux-cfg-a1.1-$far_tree} CHOSEN=${5:-} \
            bash -e "$work/fast-keep.sh" > "$work/kept.txt" \
            || fail "$1: naming the build failed: $(cat "$work/kept.txt")"
        got=$(sed -n '/^key<<END_OF_KEYS$/{n;p;}' "$work/kept-output" | sed "s/$(git rev-parse HEAD:proof)/TREE/")
        [ "$got" = "$2" ] || fail "$1: kept as '$got', not '$2': $(cat "$work/kept.txt" "$work/kept-output")"
    }
    hash_of() { perl -MDigest::SHA=sha1_hex -e 'print substr sha1_hex($ARGV[0]), 0, 8' "$1"; }

    # Checks imports nothing that failed, and Lake prints nothing of it: it waits
    # for the whole library. Alone is outside the library and imports none of it.
    new_join report
    restored_far
    echo 'def xAlone := 1' > proof/Alone.lean
    echo '1000 Alone.lean' >> proof/whitefoot-times
    make_products . 1700000000 Alone
    echo "$(perl -MDigest::SHA=sha1_hex -0777 -ne 'print sha1_hex($_)' proof/Alone.lean) Alone.lean" >> proof/.lake/whitefoot-sources
    logged_part 0 failure Sub.Right Mid
    logged_part 1 success - Mid Sub/Left
    listed 0 1
    answered Sub.Right
    broken=('library Checks.lean Sub/Right.lean' 'failed Sub/Right.lean' 'blocked Whitefoot.lean Sub/Right.lean')
    expect_failed 'a module that failed' classify 'Checks.lean Sub/Right.lean Whitefoot.lean ' 0 2 '' 'from lake' "${broken[@]}"
    grep -q '^✖ .*Sub.Right' "$FAKE_JOIN/last/parts/0/logs/proof-build-part.log" || fail "a part's log did not come with its products"
    rm proof/Alone.lean
    # What was finished is kept, and a check that starts from it makes the rest.
    # The three modules left took 1.25 s each in the restored build.
    roots=$(printf '%s\n' "$(hash_of Checks.lean)" "$(hash_of Sub/Right.lean)" | LC_ALL=C sort | paste -sd. -)
    expect_kept 'a module that failed' "fast-proof-v3-Linux-cfg-on-a1.1-$far_tree-TREE-partial-4-$roots"
    divided_times
    perl "$sources" classify "$work/after.plan" > "$work/after.txt" || fail 'the joined directory has no valid record'
    [ "$(cut -d' ' -f2 "$work/after.plan" | LC_ALL=C sort | tr '\n' ' ')" = 'Checks.lean Sub/Right.lean Whitefoot.lean ' ] \
        || fail "the next check makes $(cat "$work/after.plan"): $(cat "$work/after.txt")"
    # Lake gave no answer, so the files' times decide, and the list says so.
    for status in 127 1 124 3; do
        rm -rf proof/.lake
        restored_far
        answered
        case $status in
        124) why='lake was stopped at its time limit' ;;
        3) why='lake said that something is out of date and named nothing' ;;
        *) why="lake ended with $status" ;;
        esac
        FAKE_ANSWER=$status expect_failed "no answer, status $status" classify 'Checks.lean Sub/Right.lean Whitefoot.lean ' 0 2 '' \
            "from times: $why" "${broken[@]}"
        grep -q '^::warning::Lake did not say' "$work/join.txt" || fail "no answer, status $status: it was not said"
    done

    # Lake knows a module that is up to date with no new files, whatever build
    # the parts started from; the files' times do not.
    new_join current
    logged_part 0 failure Sub.Right Mid
    logged_part 1 success - Mid
    listed 0 1
    answered Sub.Right
    for start in chosen other; do
        rm -rf proof/.lake
        restored_far
        FAKE_START=$start expect_failed "an up-to-date module, $start start" classify 'Checks.lean Sub/Right.lean Whitefoot.lean ' 0 2 '' \
            'from lake' "${broken[@]}"
    done
    rm -rf proof/.lake
    restored_far
    FAKE_ANSWER=127 expect_failed 'an up-to-date module by its times' classify 'Checks.lean Sub/Left.lean Sub/Right.lean Whitefoot.lean ' 0 1 '' \
        'from times: lake ended with 127' "${broken[0]}" 'unreached Sub/Left.lean' "${broken[@]:1}"

    # A new trace does not make a module current that Lake calls out of date.
    new_join stale
    restored_far
    logged_part 0 failure - Mid Sub/Right
    logged_part 1 success - Mid Sub/Left Whitefoot
    listed 0 1
    answered Sub.Right
    expect_failed 'a stale module with a new trace' classify 'Checks.lean Sub/Right.lean Whitefoot.lean ' 0 2 '' \
        'from lake' 'library Checks.lean Sub.Right' 'unreached Sub/Right.lean' 'unreached Whitefoot.lean'
    # An object holds back what imports its module, and the shared file, which has
    # the name of a root, only what waits for the library.
    rm -rf proof/.lake
    restored_far
    answered Sub.Left:c.o
    expect_failed 'an object' classify 'Checks.lean Whitefoot.lean ' 0 3 '' \
        'from lake' 'library Checks.lean Sub.Left:c.o' 'unreached Whitefoot.lean'
    rm -rf proof/.lake
    restored_far
    answered Whitefoot:shared
    expect_failed 'the shared file' classify 'Checks.lean ' 0 4 '' 'from lake' 'library Checks.lean Whitefoot:shared'
    # Everything is current: a part failed for another reason than its modules.
    rm -rf proof/.lake
    restored_far
    answered
    FAKE_ANSWER=0 expect_failed 'nothing out of date' classify '' 0 5 '' 'from lake'

    # A part that ended with no products is not waited for, one that uploaded
    # them is, and one that never appears is named.
    new_join inconsistent
    logged_part 1 success - Mid Sub/Left
    answered Sub.Right
    listed 1
    for ended in skipped unknown success; do
        rm -rf proof/.lake
        restored_far
        printf '%s\n' "Lean part (0) $ended" 'Lean part (1) success uploaded' > "$FAKE_JOIN/parts"
        waits='0 5 10 20 40'
        missing='0 '
        if [ "$ended" = skipped ]; then waits=0; missing=''; fi
        MATRIX_FAILED=false expect_failed "matrix success with $ended and no product" classify \
            'Checks.lean Sub/Right.lean Whitefoot.lean ' "$waits" 2 "$missing" \
            'from lake' 'library Checks.lean Sub.Right' 'unreached Sub/Right.lean' 'unreached Whitefoot.lean'
    done

    # Even when Lake accepts every file from a replacement base, the
    # actual fast report and final XML must retain the part failure.
    failed_result() (
        export RUNNER_TEMP=$FAKE_JOIN/last PROOF_CHECK=$(dirname "$script") RESULT=$1
        export GITHUB_OUTPUT=$RUNNER_TEMP/require-output
        bash -e "$work/fast-report.sh"
        status=0
        bash -e "$work/fast-require.sh" > "$RUNNER_TEMP/required" || status=$?
        [ "$status" = 1 ] || fail "Require every part returned $status"
        export SAID=$(sed -n 's/^said=//p' "$GITHUB_OUTPUT")
        [[ $SAID = *"$2"* ]] || fail "expected $2 in $SAID"
        grep -Fq 'Modules not built: 0' "$RUNNER_TEMP/required" || fail 'missing Lake answer'
        CHOSEN=skipped LEAN=success WAITED=success JOIN=success REPORT=success PARTS=failure STAGE=skipped TIMING=skipped BUDGET=skipped \
            bash -e "$work/fast-result.sh"
        python3 -B - "$RUNNER_TEMP/junit" "$3" <<'PY_RESULT'
import os
import sys
import xml.etree.ElementTree as ET

directory, diagnostic = sys.argv[1:]
error = ET.parse(os.path.join(directory, 'proof.xml')).find('testsuite/error')
if error is None or os.environ['SAID'] not in error.get('message', ''):
    raise SystemExit('the final report lost the part failure')
parts = ET.parse(os.path.join(directory, 'proof-parts.xml'))
if not parts.findall('testsuite/error') or diagnostic not in ET.tostring(parts.getroot(), encoding='unicode'):
    raise SystemExit(f'the parts report lost {diagnostic}')
PY_RESULT
    )
    for ended in failure cancelled unknown success; do
        new_join "complete-$ended"
        restored_far
        perl "$sources" record
        answered
        matrix=success
        waits='0 5 10 20 40'
        missing='0 '
        reason="0 ended in $ended"
        diagnostic="Lean part 0 ended in $ended"
        case $ended in
        failure|cancelled)
            matrix=$ended
            waits=0
            missing=''
            ;;
        success)
            reason='products of these Lean parts were not found: 0'
            diagnostic='Lean part 0 passed'
            ;;
        esac
        if [ "$ended" = failure ]; then
            logged_part 0 failure Sub.Right
            diagnostic='Sub/Right.lean:2:0'
            listed 0 1
        else
            [ "$ended" = unknown ] || echo "Lean part (0) $ended" > "$FAKE_JOIN/parts"
            listed 1
        fi
        logged_part 1 success -
        failed=true
        [ "$matrix" != success ] || failed=false
        MATRIX_FAILED=$failed FALLBACK=1 FAKE_START=other FAKE_ANSWER=0 expect_failed \
            "complete fallback, $ended" classify '' "$waits" 0 "$missing" 'from lake'
        failed_result "$matrix" "$reason" "$diagnostic"
    done

    new_join absent
    logged_part 1 failure Sub.Right Mid Sub/Left
    answered Sub.Right
    for ended in cancelled failure; do
        rm -rf proof/.lake
        restored_far
        printf '%s\n' "Lean part (0) $ended" 'Lean part (1) failure uploaded' > "$FAKE_JOIN/parts"
        listed 1
        expect_failed "a part with no products, $ended" classify 'Checks.lean Sub/Right.lean Whitefoot.lean ' 0 2 '' 'from lake' "${broken[@]}"
        [ "$(cat "$FAKE_JOIN/last/parts.txt")" = "0 $ended - no
1 failure 71 yes" ] || fail "a part with no products, $ended: listed as $(cat "$FAKE_JOIN/last/parts.txt")"
    done
    rm -rf proof/.lake
    restored_far
    FAKE_LAG=1 expect_failed 'a failed part whose products lag' classify 'Checks.lean Sub/Right.lean Whitefoot.lean ' '0 5' 2 '' \
        'from lake' "${broken[@]}"
    rm -rf proof/.lake
    restored_far
    printf '%s\n' 'Lean part (0) failure uploaded' 'Lean part (1) failure uploaded' > "$FAKE_JOIN/parts"
    expect_failed 'products that never appear' classify 'Checks.lean Sub/Right.lean Whitefoot.lean ' '0 5 10 20 40' 2 '0 ' 'from lake' "${broken[@]}"
    grep -q '^::warning::.* are not checked:  *0$' "$work/join.txt" || fail 'products that never appear: the modules are said to be built'
    # Nothing is known of any part, and Lake finds the restored build as it was.
    rm -rf proof/.lake
    restored_far
    answered Mid
    FAKE_UNLISTED=1 expect_failed 'a failed run that cannot be listed' classify \
        'Checks.lean Mid.lean Sub/Left.lean Sub/Right.lean Whitefoot.lean ' '0 5 10 20 40' 0 '0 1 ' 'from lake' 'library Checks.lean Mid' \
        'unreached Mid.lean' 'unreached Sub/Left.lean' 'unreached Sub/Right.lean' 'unreached Whitefoot.lean'
    [ "$(cat "$FAKE_JOIN/last/parts.txt")" = '0 unknown - no
1 unknown - no' ] || fail "a failed run that cannot be listed: $(cat "$FAKE_JOIN/last/parts.txt")"
    expect_kept 'no module finished' ''

    # A setup without a trace must not inherit the newer fallback trace's
    # interval, even after this partial build is saved and restored.
    new_join fallback
    product=proof/.lake/build/lib/lean/Sub/Left.olean
    mkdir -p "$FAKE_JOIN/runner-0/$(dirname "$product")"
    echo joined > "$FAKE_JOIN/runner-0/$product"
    touch -d @1800000011 "$FAKE_JOIN/runner-0/$product"
    logged_part 0 success - Mid Sub/Left
    runner=$FAKE_JOIN/runner-1
    mkdir -p "$runner/proof/.lake/build/ir/Sub"
    touch -d @1800000010 "$runner/proof/.lake/build/ir/Sub/Right.setup.json"
    logged_part 1 failure Sub.Right Mid
    listed 0 1
    answered Sub.Right
    for answer in 3 127; do
        rm -rf proof/.lake
        restored_far
        make_products . 1800003608.75 Sub/Right
        echo old > "$product"
        make_products . 1800000010.5 Mid
        origin='from lake'
        [ "$answer" = 3 ] || origin='from times: lake ended with 127'
        FALLBACK=1 FAKE_START=other FAKE_ANSWER=$answer expect_failed 'mixed fallback' classify \
            'Checks.lean Sub/Right.lean Whitefoot.lean ' 0 2 '' "$origin" "${broken[@]}"
        # The original listing said full, but its entry disappeared before the join.
        expect_kept 'mixed fallback' "fast-proof-v3-Linux-cfg-on-a1.1-$far_tree-TREE-partial-4-$roots" full "proof-lake-v2-Linux-cfg-a1.1-$far_tree" gone
        tar --format=posix -cf "$work/saved.tar" -C proof .lake
        rm -rf proof/.lake
        tar -xf "$work/saved.tar" -C proof
        [ "$(cat "$product")" = joined ] || fail 'the fallback lost the joined olean'
        for trial in '3000 4.250' '1250 2.500'; do
            read -r weight seconds <<< "$trial"
            : > proof/whitefoot-times
            [ "$weight" = 1250 ] || echo '3000 Sub/Right.lean' > proof/whitefoot-times
            FAKE_PROCESSORS=2 perl "$sources" classify "$work/next.plan" > "$work/next.log"
            grep -qx "$weight Sub/Right.lean" "$work/next.plan" && grep -q "^estimated rebuild $seconds s " "$work/next.log" \
                || fail "mixed interval survived: $(cat "$work/next.plan" "$work/next.log")"
        done
    done

    # A trace without its setup, a second writer of only a setup, and
    # a complete pair must be distinguished even with nested UTF-8 paths.
    new_join writers
    restored_far
    echo 'def extra := 0' > proof/Sub/É.lean
    make_products . 1700000000 Sub/É
    make_products "$FAKE_JOIN/runner-0" 1800000010.5 Sub/É Sub/Left
    rm "$FAKE_JOIN/runner-0/proof/.lake/build/ir/Sub/É.setup.json"
    part_made 0 success Mid
    mkdir -p "$FAKE_JOIN/runner-1/proof/.lake/build/ir/Sub"
    touch -d @1800000005 "$FAKE_JOIN/runner-1/proof/.lake/build/ir/Sub/Left.setup.json"
    part_made 1 success
    listed 0 1
    FALLBACK=1 FAKE_START=other expect_join 'mixed writers' classify 'Checks.lean Sub/Right.lean Whitefoot.lean ' 0 3
    for stem in Sub/É Sub/Left Mid; do
        duration=0
        [ "$stem" != Mid ] || duration=1.25
        perl -MTime::HiRes=stat -e 'exit(((stat $ARGV[1])[9] - (stat $ARGV[0])[9]) == $ARGV[2] ? 0 : 1)' \
            "proof/.lake/build/ir/$stem.setup.json" "proof/.lake/build/lib/lean/$stem.trace" "$duration" \
            || fail "wrong interval for $stem after fallback"
    done
    rm proof/Sub/É.lean

    # No file list can be inferred from the fallback timestamps.
    if RUNNER_TEMP=$work WHITEFOOT_JOIN_LISTS=1 perl "$sources" partial 0 0 "$FAKE_JOIN/last/parts.plan" /dev/null \
        > "$work/absent-list" 2>&1; then fail 'an absent extraction list was ignored'; fi
    grep -Fq 'extracted-1' "$work/absent-list" || fail "unexpected missing list error: $(cat "$work/absent-list")"

    new_join fresh
    logged_part 0 failure Sub.Right Base Mid Sub/Left
    logged_part 1 cancelled -
    listed 0 1
    answered Far Solo Sub.Right
    expect_failed 'a failed build from nothing' cold 'Checks.lean Far.lean Solo.lean Sub/Right.lean Whitefoot.lean ' 0 3 '' \
        'from lake' "${broken[0]}" 'unreached Far.lean' 'unreached Solo.lean' "${broken[@]:1}"
else
    # The jobs that join parts run on Linux only.
    [ "${RUNNER_ENVIRONMENT:-}" != github-hosted ] || [ "$(uname -s)" != Linux ] || fail "a hosted Linux runner has no GNU tar"
    echo "test-proof-check: the joining of the parts is skipped: the host has no GNU tar"
fi
}

part_cases() {
# One machine's part: a single stage that builds the targets it is given, held
# to its scaled row by the estimate it is given, over a restored directory whose
# files of deleted modules it removes. It leaves the record alone, and ends
# with the build's status.
mkdir -p "$tree/proof/.lake/build/lib/lean"
model
mkdir -p "$tree/proof/.lake/build/lib/lean"
: > "$tree/proof/.lake/build/lib/lean/Gone.olean"
echo kept > "$tree/proof/.lake/whitefoot-sources"
sed -e 's/^scale proof-build 30 100$/&\nscale proof-build-part 30 100/' -e 's/^proof-build 100 100 100$/&\nproof-build-part 50 50 50/' \
    "$work/proof-budgets" > "$work/part-budgets"
: > "$FAKE_LAKE_LOG"
BUDGET_TABLE=$work/part-budgets WHITEFOOT_PROOF_CACHE=restored WHITEFOOT_PROOF_TARGETS='+Sub.C +H' WHITEFOOT_PROOF_ESTIMATE=70.000 run_model part
[ "$(cat "$FAKE_LAKE_LOG")" = 'build --wfail +Sub.C +H' ] || fail "a part ran $(tr '\n' ',' < "$FAKE_LAKE_LOG")"
[ "$(cat "$work/logs-part/stages")" = 'proof-build-part 0' ] || fail "a part's stages are $(cat "$work/logs-part/stages")"
[ ! -e "$tree/proof/.lake/build/lib/lean/Gone.olean" ] || fail 'a part kept the built file of a module with no source'
[ "$(cat "$tree/proof/.lake/whitefoot-sources")" = kept ] || fail 'a part wrote a record of the sources'
grep -q '^proof-check: estimated rebuild 70.000 s of ' "$work/part.txt" || fail 'a part did not print its estimate'
expect_budget part proof-build-part 50
FAKE_LAKE_BUILD_STATUS=1 BUDGET_TABLE=$work/part-budgets WHITEFOOT_PROOF_TARGETS='+H' WHITEFOOT_PROOF_ESTIMATE=1 run_model part-failed
[ "$(cat "$work/logs-part-failed/stages")" = 'proof-build-part 1' ] || fail 'a failed part did not fail its stage'
grep -q '^proof check failed in: proof-build-part (exit 1)$' "$work/part-failed.txt" || fail 'a failed part did not say so'
: > "$FAKE_LAKE_LOG"
WHITEFOOT_PROOF_DEADLINE=$(($(date +%s) + 299)) BUDGET_TABLE=$work/part-budgets WHITEFOOT_PROOF_TARGETS='+H' WHITEFOOT_PROOF_ESTIMATE=1 run_model part-late
[ ! -s "$FAKE_LAKE_LOG" ] || fail 'a part began its build after the time the deadline leaves it'
grep -q '^proof check did not run: proof-build-part$' "$work/part-late.txt" || fail 'a part with no time left did not say so'
# Replay 53 s of preparation from the formal part's first step. The
# observed estimate and slow CPU cell allow ceil(245 * 1798.619 / 100)
# plus 300 seconds. A larger build must still stop before uploads.
workflow=$(dirname "$script")/workflows/proof.yml
sed -n '/^  part:$/,/^  proof:$/s/^        run: \(echo "WHITEFOOT_PROOF_DEADLINE=.*\)$/\1/p' "$workflow" > "$work/set-deadline.sh"
GITHUB_ENV=$work/deadline-env bash -e "$work/set-deadline.sh"
deadline=$(sed -n 's/^WHITEFOOT_PROOF_DEADLINE=//p' "$work/deadline-env")
sed 's/^proof-build-part 50 50 50$/proof-build-part 245 245 245/' "$work/part-budgets" > "$work/slow-part"
for estimate in 1768.619 3000; do
    WHITEFOOT_PROOF_DEADLINE=$((deadline - 53)) BUDGET_TABLE=$work/slow-part WHITEFOOT_PROOF_TARGETS='+H' \
        WHITEFOOT_PROOF_ESTIMATE=$estimate run_model "formal-$estimate"
    limit=$(limit_of "$work/formal-$estimate.txt" proof-build-part)
    if [ "$estimate" = 1768.619 ]; then
        [ "$limit" = 4707 ] || fail "formal part allowed $limit s of the nominal 4707 s"
    else
        within "$limit" $((90 * 60 - 53)) || fail "formal build cutoff after preparation gave $limit s"
    fi
done
# A part that starts from nothing has at least 3600 s. One that starts from a
# kept build has its budget and 300 s, and its budget is the same.
for sample in ' 3600' 'restored 3160'; do
    cache=${sample% *}
    WHITEFOOT_PROOF_CACHE=$cache BUDGET_TABLE=$work/slow-part WHITEFOOT_PROOF_TARGETS='+H' \
        WHITEFOOT_PROOF_ESTIMATE=1137.090 run_model "part-from-${cache:-nothing}"
    limit=$(limit_of "$work/part-from-${cache:-nothing}.txt" proof-build-part)
    [ "$limit" = "${sample##* }" ] || fail "a part from ${cache:-nothing} was allowed $limit s"
    expect_budget "part-from-${cache:-nothing}" proof-build-part 2860
done
job_minutes() {
    sed -n "/^  $1:$/,/^  [a-z]/s/^    timeout-minutes: //p" "$workflow"
}
[ "$(job_minutes part)" = 100 ] || fail 'formal part must leave ten minutes for shutdown and upload'
serial=$(( $(job_minutes scope) + $(job_minutes part) + $(job_minutes proof) + $(job_minutes results) ))
wait_limit() {
    sed -n "/^\[ci.$1\]$/,/^\[/s/^too_long = \"\([0-9]*\)m\"/\1/p" "$(dirname "$script")/../wf-agents.toml"
}
[ "$(wait_limit full)" = 215 ] && [ "$serial" -le 205 ] \
    || fail "workflow waits do not leave room for the $serial minute formal path"
workflow=$(dirname "$script")/workflows/fast.yml
# The job `proof` runs beside the parts, within the six hours that GitHub gives a
# job. `lean-files` comes after them.
serial=$(( $(job_minutes proof-start) + $(job_minutes proof-part) + $(job_minutes lean-files) + $(job_minutes results) ))
[ "$(wait_limit fast)" = 435 ] && [ "$serial" = 415 ] && [ "$(job_minutes proof-part)" = 160 ] && [ "$(job_minutes proof)" = 350 ] \
    || fail "fast workflow has the wrong wait or serial path ($serial minutes)"
fast_deadline() {
    sed -n "/^  $1:$/,/^  [a-z]/s/^        run: \(echo .*WHITEFOOT_PROOF_DEADLINE=.*\)$/\1/p" "$workflow" > "$work/set-fast.sh"
    GITHUB_ENV=$work/fast-env bash -e "$work/set-fast.sh"
    sed -n 's/^WHITEFOOT_PROOF_DEADLINE=//p' "$work/fast-env" | tail -1
}
sed 's/^proof-build-cached 200 200 200$/proof-build-cached 245 245 245/' "$work/slow-part" > "$work/slow-fast"
# Estimates and preparation from lean-fast-deadlines.tsv, plus the finite caps.
for sample in '1883.173 53 4988' '3350.635 52 8583' '9999 53 cap'; do
    read -r estimate prep expected <<< "$sample"
    WHITEFOOT_PROOF_DEADLINE=$(( $(fast_deadline proof-part) - prep )) BUDGET_TABLE=$work/slow-fast \
        WHITEFOOT_PROOF_TARGETS='+H' WHITEFOOT_PROOF_ESTIMATE=$estimate run_model "fast-part-$estimate"
    limit=$(limit_of "$work/fast-part-$estimate.txt" proof-build-part)
    if [ "$expected" = cap ]; then within "$limit" $((150 * 60 - prep)); else [ "$limit" = "$expected" ]; fi \
        || fail "fast part $estimate allowed $limit s"
done
floor=$(sed -n '/^  proof:$/,/^  [a-z]/s/^          WHITEFOOT_PROOF_UNESTIMATED_TIMEOUT: //p' "$workflow")
for sample in '4642.921 98 11749' '4267.710 55 10830' '9999 55 cap' '1 0 1260'; do
    read -r estimate prep expected <<< "$sample"
    keep_build
    echo '-- changed' >> "$tree/proof/I.lean"
    time_pairs "$estimate" I
    WHITEFOOT_PROOF_DEADLINE=$(( $(fast_deadline proof) - prep )) BUDGET_TABLE=$work/slow-fast \
        WHITEFOOT_PROOF_CACHE=restored WHITEFOOT_PROOF_UNESTIMATED_TIMEOUT=$floor WHITEFOOT_PROOF_BUILD_TIMEOUT=1260 run_model "fast-$estimate"
    limit=$(limit_of "$work/fast-$estimate.txt" proof-build-cached)
    if [ "$expected" = cap ]; then within "$limit" $((225 * 60 - prep)); else [ "$limit" = "$expected" ]; fi \
        || fail "fast proof $estimate allowed $limit s"
done
for cache in cold restored; do
    model
    if [ "$cache" = restored ]; then keep_build; module A.lean B; fi
    WHITEFOOT_PROOF_CACHE=$cache WHITEFOOT_PROOF_UNESTIMATED_TIMEOUT=$floor WHITEFOOT_PROOF_BUILD_TIMEOUT=1260 run_model "fast-$cache"
    [ "$(limit_of "$work/fast-$cache.txt" proof-build-unestimated)" = 5400 ] || fail "fast $cache without an estimate"
done
cd "$work/checkout"
}

past_cases() {
# Past a failed module (.github/proof-past.sh): the errors of a module that imports it
# are printed, those the check showed and those of a proof that rests on a
# failed one are not, and the build directory is left as it was.
PATH=$with_sudo
if [ "$(uname -s)" = Linux ] && sudo -n true 2>/dev/null; then
    past=$work/past
    mkdir -p "$past/real/bin" "$past/bin" "$past/logs" "$past/tmp" "$past/checkout/proof/.lake/build" "$past/checkout/proof/Fixtures"
    : > "$past/checkout/proof/Fixtures/Case.lean"
    printf 'proof-build-cached 1\nproof-runs 3\n' > "$past/logs/stages"
    echo 'error: Whitefoot/Low.lean:1:0: unsolved' > "$past/logs/proof-build-cached.log"
    printf '#!/bin/sh\necho "%s"\n' "$past/real/bin/lean" > "$past/bin/elan"
    cat > "$past/real/bin/lean" <<'LEAN'
#!/usr/bin/env bash
[ "$1" != --run ] || { echo past > .lake/build/written; exit 0; }
case $1 in
    Whitefoot/Low.lean) said=unsolved ;;
    Whitefoot/High.lean) said='type mismatch' ;;
    Whitefoot/Axioms.lean) said='High depends on axioms: [sorryAx]' ;;
    Fixtures/Case.lean) echo '{"severity":"information","data":"fine"}'; exit 0 ;;
esac
echo "{\"severity\":\"error\",\"fileName\":\"$1\",\"pos\":{\"line\":4,\"column\":2},\"data\":\"$said\"}"
exit 1
LEAN
    cat > "$past/real/bin/lake" <<'LAKE'
#!/usr/bin/env bash
[ "$*" = "build ${FAKE_PAST_ASKED:-+Whitefoot:olean +Fixtures.Case:olean}" ] || { echo "asked: $*"; exit 2; }
for file in Whitefoot/Low Whitefoot/High Whitefoot/Axioms Fixtures/Case; do
    "$(dirname "$0")/lean" $file.lean --setup x > /dev/null || exit 1
done
[ -z "${FAKE_PAST_LATE:-}" ] || { setsid bash -c 'sleep 2; echo late > .lake/build/late' & sleep 9; }
[ -z "${FAKE_PAST_LEFT:-}" ] || { echo "✖ [2/3] Building $FAKE_PAST_LEFT (1s)"; exit 1; }
LAKE
    chmod +x "$past/bin/elan" "$past/real/bin/lean" "$past/real/bin/lake"
    past_failed() {
        local set=()
        while [[ "${1:-}" == [A-Z]*=* ]]; do set+=("$1"); shift; done
        (cd "$past/checkout" && env "${set[@]}" RUNNER_TEMP="$past/tmp" PATH="$past/bin:$PATH" bash "$(dirname "$script")/proof-past.sh" "$past/logs" "$@")
    }
    said=$(past_failed A=1) || fail 'going on past a failed module changes the verdict'
    [ "$said" = '
proof-past: compiling on past the modules that failed
proof-past: 1 more errors in 1 modules that import a failed one; some may only follow from the errors above
error: Whitefoot/High.lean:4:2: type mismatch' ] || fail "the errors past a failed module: $said"
    [ "$(cat "$past/logs/past-errors")" = "$(printf '%s\n' "$said" | sed 1,2d)" ] || fail 'the errors past a failed module are not left for the results'
    [ -z "$(ls "$past/tmp")" ] || fail 'going on past a failed module leaves its files'
    [ ! -e "$past/checkout/proof/.lake/build/written" ] || fail 'a file written past a failed module is left in the build directory'
    past_failed FAKE_PAST_LEFT=Whitefoot.Top | grep -qx 'proof-past: not compiled, nor what imports them: Whitefoot.Top' \
        || fail 'a module that could not be compiled past a failed one is not named'
    past_failed WHITEFOOT_PROOF_FILES='Whitefoot/High.lean Fixtures/Case.lean' FAKE_PAST_ASKED='+Whitefoot.High:olean +Fixtures.Case:olean' \
        | grep -qx 'error: Whitefoot/High.lean:4:2: type mismatch' || fail 'going on past a failed module compiles more than the named files'
    # A build stopped at its limit leaves no process that writes later.
    past_failed FAKE_PAST_LATE=1 WHITEFOOT_PROOF_PAST_SECONDS=1 | grep -qx 'proof-past: stopped at its time limit; modules it did not reach may have more' \
        || fail 'going on past a failed module does not say that it was stopped'
    sleep 1.5
    [ -z "$(find "$past/checkout/proof/.lake/build" "$past/tmp" -mindepth 1)" ] || fail 'a stopped build past a failed module left a file or a mount'
    # After a divided build the errors shown are those of the parts' logs.
    echo 'proof-build-parts 1' > "$past/logs/stages"
    echo 'error: Whitefoot/High.lean:4:2: type mismatch' > "$past/part.log"
    past_failed A=1 "$past/logs/proof-build-cached.log" "$past/part.log" "$past/none.log" | grep -qx 'proof-past: no more errors in the modules compiled' \
        || fail 'errors the parts showed are shown again past a failed module'
    echo 'proof-theorems 1' > "$past/logs/stages"
    [ -z "$(past_failed A=1)" ] || fail 'a check whose build passed goes on past a failed module'
else
    [ "${RUNNER_ENVIRONMENT:-}" != github-hosted ] || [ "$(uname -s)" != Linux ] || fail 'a hosted runner cannot mount'
    echo 'test-proof-check: past a failed module is skipped: the host is not Linux with sudo'
fi
}

memory_cases() {
# The memory limit of each stage. Where the host can give it (Linux with
# cgroup v2, the memory controller enabled for the root's children and sudo
# without a password), each stage runs in a cgroup whose limit
# WHITEFOOT_PROOF_MEMORY_MAX sets, here 128 MiB. A build whose child needs
# more fails with Lake's report of the stopped module and the line that says
# the limit was reached, and the other stages still run and say how much they
# used. The same holds on a hosted Linux runner, which this section requires
# to give the limit; elsewhere, a host that is not Linux included, it is
# skipped with its reason.
PATH=$with_sudo
cgroup_reason=
if [ "$(uname -s)" != Linux ]; then
    cgroup_reason="not Linux"
elif [ "$(stat -fc %T /sys/fs/cgroup 2>/dev/null)" != cgroup2fs ]; then
    cgroup_reason="no cgroup v2"
elif ! grep -qw memory /sys/fs/cgroup/cgroup.subtree_control 2>/dev/null; then
    cgroup_reason="the root's children have no memory controller"
elif ! sudo -n true 2>/dev/null; then
    cgroup_reason="sudo asks for a password"
fi
if [ -n "$cgroup_reason" ]; then
    [ "${RUNNER_ENVIRONMENT:-}" != github-hosted ] || [ "$cgroup_reason" = "not Linux" ] \
        || fail "a hosted runner cannot give the memory limit: $cgroup_reason"
    echo "test-proof-check: the memory limit is skipped: $cgroup_reason"
else
    # proof-check.sh names its cgroups with its own PID. Other checks
    # can be running on this host throughout the test.
    memory_check() {
        bash "$script" "$@" &
        echo "$!" >> "$work/checked-pids"
        wait "$!"
    }
    leftover() {
        while read -r pid; do
            find /sys/fs/cgroup -maxdepth 1 -name "whitefoot-proof-$pid-*"
        done < "$work/checked-pids"
    }
    status=0
    : > "$FAKE_LAKE_LOG"
    WHITEFOOT_PROOF_MEMORY_MAX=134217728 FAKE_LAKE_HOG=512 memory_check "$work/logs-hog" > "$work/hog.txt" 2>&1 || status=$?
    [ "$status" -eq 1 ] || fail "a build that needs more than its memory limit exited $status, not 1"
    [ "$(cat "$work/logs-hog/stages")" = "proof-coverage 0
proof-build-unestimated 1
proof-theorems 0
proof-runs 0
proof-syntax 0" ] || fail "the stages file of a build over its memory limit is wrong: $(tr '\n' ',' < "$work/logs-hog/stages")"
    grep -q '^✖ \[2/3\] Building Fixtures.Hog' "$work/hog.txt" || fail "the output does not name the stopped module"
    grep -q '^error: Lean exited with code 137$' "$work/hog.txt" || fail "the output does not say Lean was stopped"
    grep -q '^proof-check: proof-build-unestimated reached its memory limit of 128 MiB: ' "$work/hog.txt" || fail "the output does not say the limit was reached"
    memory="proof-check: lack of memory: proof-build-unestimated reached its memory limit of 128 MiB; the modules Lake reports with exit code 137, and what imports them, were not checked, which says nothing about their proofs"
    [ "$(tail -n 2 "$work/hog.txt" | head -n 1)" = "proof check failed in: proof-build-unestimated (exit 1)" ] || fail "a check over its memory limit does not name the failed stage"
    [ "$(tail -n 1 "$work/hog.txt")" = "$memory; no other error was reported" ] || fail "the last line of a check over its memory limit does not say it ran out of memory: $(tail -n 1 "$work/hog.txt")"
    [ "$(cat "$work/logs-hog/memory")" = "$memory; no other error was reported" ] || fail "the memory file of a check over its memory limit is wrong"
    for label in proof-coverage proof-theorems proof-runs proof-syntax; do
        grep -q "^proof-check: $label used at most [0-9]* MiB of its memory limit of 128 MiB\$" "$work/logs-hog/$label.log" \
            || fail "the stage $label did not say how much of its memory limit it used"
    done
    [ -z "$(leftover)" ] || fail "a cgroup of the check was left: $(leftover)"

    # over_limit FAILS [HOG_STAGE]: the last line of a check with a stage over
    # its memory limit and the stages FAILS failing.
    over_limit() {
        : > "$FAKE_LAKE_LOG"
        status=0
        WHITEFOOT_PROOF_MEMORY_MAX=134217728 FAKE_LAKE_HOG=512 FAKE_LAKE_HOG_STAGE=${2:-build} FAKE_LAKE_FAILS=$1 \
            memory_check "$work/logs-hog" > "$work/hog.txt" 2>&1 || status=$?
        [ "$status" -eq 1 ] || fail "a check over its memory limit ($1) exited $status, not 1"
        tail -n 1 "$work/hog.txt"
    }
    unbuilt="the later stages build nothing (--no-build), so their failures may only be the modules the build did not finish"

    # Case: a stage before the build that failed is said.
    said=$(over_limit 'exe coverage') || exit 1
    [ "$said" = "$memory; errors that are not from memory were reported in proof-coverage: read them" ] \
        || fail "a check over its memory limit with a failed coverage does not say so: $said"

    # Case: a stage other than the build stopped for memory, with no module of
    # Lake's stopped, is said to be unfinished.
    said=$(over_limit '' 'exe runs') || exit 1
    [ "$said" = "proof-check: lack of memory: proof-runs reached its memory limit of 128 MiB; its check did not finish, so its result is unknown; no other error was reported" ] \
        || fail "a run stopped for memory is not said to be unfinished: $said"

    # Case: a later stage that failed with --no-build may only lack the modules.
    said=$(over_limit 'exe theorems') || exit 1
    [ "$said" = "$memory; $unbuilt" ] \
        || fail "a check over its memory limit with a failed later stage is wrong: $said"

    # Case: a module stopped for memory and a proof that fails in the same build
    # are both said.
    said=$(over_limit 'build,exe theorems') || exit 1
    [ "$said" = "$memory; errors that are not from memory were reported in proof-build-unestimated: read them; $unbuilt" ] \
        || fail "a check over its memory limit with another error does not say both: $said"

    # A child that fits its limit passes, and its stage says how much it used.
    : > "$FAKE_LAKE_LOG"
    WHITEFOOT_PROOF_MEMORY_MAX=134217728 FAKE_LAKE_HOG=16 memory_check "$work/logs-fits" > "$work/fits.txt" 2>&1 || fail "a build that fits its memory limit failed"
    grep -q '^proof-build-unestimated 0$' "$work/logs-fits/stages" || fail "a build that fits its memory limit did not pass"
    grep -q '^proof-check: proof-build-unestimated used at most [0-9]* MiB of its memory limit of 128 MiB$' "$work/logs-fits/proof-build-unestimated.log" \
        || fail "the build that fits did not say how much it used"
    ! grep -q 'proof check failed' "$work/fits.txt" || fail "a build that fits printed the failed-stages line"
    ! grep -q 'lack of memory' "$work/fits.txt" || fail "a build that fits said it ran out of memory"
    [ ! -e "$work/logs-fits/memory" ] || fail "a build that fits left a memory file"
    [ -z "$(leftover)" ] || fail "a cgroup of the check was left after a passing check: $(leftover)"

    # The budget row and a failure of a stage that is not the build also hold
    # under the limit: a restored directory with no record of its sources runs
    # the build as proof-build-unestimated, held to that row, and a
    # failing theorem check is the one failed stage. The cases above that check
    # these run with no limit.
    rm -rf proof/.lake
    mkdir -p proof/.lake
    : > "$FAKE_LAKE_LOG"
    status=0
    WHITEFOOT_PROOF_CACHE=restored WHITEFOOT_PROOF_MEMORY_MAX=134217728 WHITEFOOT_TIME_BUDGET_FILE=$work/proof-budgets \
        WHITEFOOT_CPUINFO=$work/proof-cpuinfo FAKE_LAKE_FAILS='exe theorems' memory_check "$work/logs-limit-row" > "$work/limit-row.txt" 2>&1 || status=$?
    [ "$status" -eq 1 ] || fail "a failed theorem check under the memory limit exited $status, not 1: $(tail -n 5 "$work/limit-row.txt" | tr '\n' '|')"
    grep -q '^proof-check: the kept directory has no record of its sources; the build runs as proof-build-unestimated, held to proof-build-unestimated$' "$work/limit-row.txt" \
        || fail "the restored directory under the memory limit was not the build with no estimate: $(grep '^proof-check:' "$work/limit-row.txt" | tr '\n' '|')"
    [ "$(cat "$work/logs-limit-row/stages")" = "proof-coverage 0
proof-build-unestimated 0
proof-theorems 1
proof-runs 0
proof-syntax 0" ] || fail "the stages file of a failed theorem check under the memory limit is wrong: $(tr '\n' ',' < "$work/logs-limit-row/stages")"
    grep -q '^== BUDGET proof-build-unestimated: [0-9.]* s of 300 s ([a-z]*) ==$' "$work/limit-row.txt" \
        || fail "the build under the memory limit was not held to the row of proof-build-unestimated"
    for label in proof-coverage proof-build-unestimated proof-theorems proof-runs proof-syntax; do
        grep -q "^proof-check: $label used at most [0-9]* MiB of its memory limit of 128 MiB\$" "$work/logs-limit-row/$label.log" \
            || fail "the stage $label under the memory limit did not say how much it used"
    done
    [ "$(tail -n 1 "$work/limit-row.txt")" = "proof check failed in: proof-theorems (exit 1)" ] || fail "the last line after a failed theorem check under the memory limit does not name it"
    [ -z "$(leftover)" ] || fail "a cgroup of the check was left after a failed stage: $(leftover)"
    rm -rf proof/.lake

    # A build stage whose limit cannot be made, or whose process cannot be moved
    # into it, never ran `lake build`, so the later stages build what they need.
    # The second ends with status 1, as a build with failures does.
    for refused in '"-n mkdir "*-proof-build*' '"-n tee "*-proof-build*/cgroup.procs'; do
        mkdir -p "$work/nobuildcgroup"
        printf '#!/bin/sh\ncase "$*" in %s) exit 1 ;; esac\nexec %s "$@"\n' "$refused" "$(command -v sudo)" > "$work/nobuildcgroup/sudo"
        chmod +x "$work/nobuildcgroup/sudo"
        : > "$FAKE_LAKE_LOG"
        status=0
        PATH=$work/nobuildcgroup:$PATH WHITEFOOT_PROOF_MEMORY_MAX=134217728 FAKE_LAKE_FAILS= \
            memory_check "$work/logs-no-cgroup" > "$work/no-cgroup.txt" 2>&1 || status=$?
        [ "$status" -eq 1 ] || fail "a build stage with no memory limit ($refused) exited $status, not 1"
        grep -Eq '^proof-check: could not (make the memory limit of proof-build|move the stage into its memory limit)' "$work/no-cgroup.txt" \
            || fail "the build stage was given its memory limit ($refused)"
        [ "$(tr '\n' ',' < "$FAKE_LAKE_LOG")" = "exe coverage,exe theorems,exe runs,exe syntax," ] \
            || fail "the stages after a build that never ran ($refused) did not build: $(tr '\n' ',' < "$FAKE_LAKE_LOG")"
        [ -z "$(leftover)" ] || fail "a cgroup of the check was left after a limit that could not be used: $(leftover)"
    done

    # A setting that is no positive integer stops the check before any stage.
    : > "$FAKE_LAKE_LOG"
    status=0
    WHITEFOOT_PROOF_MEMORY_MAX=lots memory_check "$work/logs-bad-max" > "$work/bad-max.txt" 2>&1 || status=$?
    [ "$status" -eq 1 ] || fail "a memory limit that is no number exited $status, not 1"
    [ ! -s "$FAKE_LAKE_LOG" ] || fail "a memory limit that is no number still ran stages"
    grep -q 'WHITEFOOT_PROOF_MEMORY_MAX' "$work/bad-max.txt" || fail "a memory limit that is no number was not named"
fi

# Where sudo needs a password the stages run with no limit, as before.
: > "$FAKE_LAKE_LOG"
PATH=$work/nosudo:$PATH FAKE_LAKE_HOG=512 WHITEFOOT_PROOF_MEMORY_MAX=134217728 bash "$script" "$work/logs-nosudo" > "$work/nosudo.txt" 2>&1 || fail "a check where sudo asks for a password failed"
grep -q '^proof-check: no memory limit: ' "$work/nosudo.txt" || fail "the check did not say it ran with no memory limit"
if [ -z "$cgroup_reason" ]; then
    grep -q '^proof-check: no memory limit: .*sudo' "$work/nosudo.txt" || fail "the check did not name sudo as the reason"
fi
[ "$(wc -l < "$FAKE_LAKE_LOG")" -eq 5 ] || fail "a check with no memory limit did not run five stages"
grep -q '^proof-build-unestimated 0$' "$work/logs-nosudo/stages" || fail "a check with no memory limit did not run the build as before"
! grep -q 'memory limit of' "$work/logs-nosudo/proof-build-unestimated.log" || fail "a check with no memory limit reported a use of one"
}

# The cold build above makes the source record once. Each set of cases has
# its own copy of the inputs, stand-ins, logs, and lock. Keep dependent
# assertions together and wait for every child even if a sibling fails.
run_cases() {
    shared=$work
    work=$shared/$1
    mkdir -p "$work/checkout/proof" "$work/tree"
    cp -R "$shared/bin" "$shared/nosudo" "$shared"/*.sh "$shared"/proof-budgets* \
        "$shared/proof-cpuinfo" "$shared/model-sources" "$work/"
    case $1 in
        split_cases|join_cases) cp -R "$shared/divided" "$work/" ;;
    esac
    ln -s "$(dirname "$script")" "$work/checkout/.github"
    ln -s "$(dirname "$script")" "$work/tree/.github"
    tree=$work/tree
    record=$tree/proof/.lake/whitefoot-sources
    export WHITEFOOT_CHECK_LOCK_DIR=$work/lock FAKE_LAKE_LOG=$work/lake.log
    with_sudo=$work/bin:$system_path
    PATH=$work/nosudo:$with_sudo
    cd "$work/checkout"
    "$1"
}

difference_cases() { bash "$(dirname "$script")/test-proof-difference.sh"; }

pending=
for cases in difference_cases join_cases timing_cases stage_cases history_cases sweep_cases restored_cases unfinished_cases \
             split_cases room_cases wait_cases cold_cases failure_cases part_cases past_cases memory_cases; do
    run_cases "$cases" &
    pending="$pending $!:$cases"
done
failed=
for job in $pending; do
    wait "${job%%:*}" || failed="$failed ${job#*:}"
done
[ -z "$failed" ] || fail "failed groups:$failed"
# The exchange between the machines of a divided build where the artifact service
# holds up a call or keeps what cannot be read. "A fault of the exchange costs time and no result" (exchange.mjs), so
# every machine still gets the one division. The other cases are in actions/proof-share/test.mjs.
if command -v node > /dev/null; then
    mkdir -p "$work/faults/tree/proof"
    cat > "$work/faults/faults.mjs" <<'JS'
import assert from 'assert';
import fs from 'fs';
import path from 'path';
import { pathToFileURL } from 'url';

const [github, work] = process.argv.slice(2);
const { exchange, openings } = await import(pathToFileURL(path.join(github, 'actions/proof-share/exchange.mjs')).href);
// What the cases find is told together, so that one does not hide another.
const wrong = [];
const noting = (check) => { try { check(); } catch (error) { wrong.push(error.message); } };

const leaves = [...'ABCDEFGHIJKLMNOP'];
fs.writeFileSync(path.join(work, 'tree/proof/Base.lean'), 'def x := 1\n');
for (const leaf of leaves) fs.writeFileSync(path.join(work, `tree/proof/${leaf}.lean`), 'import Base\n');
fs.writeFileSync(path.join(work, 'tree/proof/Whitefoot.lean'), leaves.map((leaf) => `import ${leaf}\n`).join(''));
const base = ['machines 3', '10000 Base.lean', ...leaves.map((leaf) => `100000 ${leaf}.lean`), ''].join('\n');
const isPlan = openings(base).isPlan;
process.env.GITHUB_WORKSPACE = path.join(work, 'tree');
process.env.GITHUB_RUN_ATTEMPT = '1';

// Three machines over one store. `upload` says of machine and name whether an
// upload is `stuck`, never to end, or `unread`: it fails, and leaves an artifact
// that is listed and cannot be fetched.
async function divided(what, upload) {
  const root = path.join(work, what.replaceAll(' ', '-'));
  const artifacts = [];
  const place = (one) => path.join(root, String(one));
  const plan = (one) => (fs.existsSync(path.join(place(one), 'plan')) ? fs.readFileSync(path.join(place(one), 'plan'), 'utf8') : '');
  const running = [0, 1, 2].map((one) => {
    fs.mkdirSync(place(one), { recursive: true });
    fs.writeFileSync(path.join(place(one), 'base'), base);
    fs.writeFileSync(path.join(place(one), 'machine'), String(one));
    fs.writeFileSync(path.join(place(one), 'speed'), `${one + 2}\n`);
    fs.copyFileSync(path.join(github, 'proof-sources.pl'), path.join(place(one), 'proof-sources.pl'));
    return exchange(place(one), {
      listArtifacts: async () => ({ artifacts: [...artifacts] }),
      downloadArtifact: async (id, { path: into }) => {
        const { file, unread } = artifacts[id];
        if (unread) throw new Error('cannot be fetched');
        fs.copyFileSync(file, path.join(into, path.basename(file).replace(/^\d+-/, '')));
        return {};
      },
      uploadArtifact: async (name, [from]) => {
        const fate = upload(one, name);
        if (fate === 'stuck') return new Promise(() => {});
        const file = path.join(root, `${artifacts.length}-${path.basename(from)}`);
        fs.copyFileSync(from, file);
        artifacts.push({ name, file, id: artifacts.length, size: 1, unread: fate === 'unread' });
        if (fate === 'unread') throw new Error('no answer');
        return { size: 1 };
      },
    }, { pieceEvery: 100, decideAfter: 500, lookEvery: 50 });
  });
  const late = Date.now() + 6000;
  while (![0, 1, 2].every(plan) && Date.now() < late) await new Promise((done) => setTimeout(done, 50));
  for (const one of [0, 1, 2]) fs.writeFileSync(path.join(place(one), 'end'), '');
  // An exchange that a call holds up does not end.
  let timer;
  await Promise.race([Promise.all(running), new Promise((done) => { timer = setTimeout(done, 3000); })]);
  clearTimeout(timer);
  const without = [0, 1, 2].filter((one) => !plan(one));
  noting(() => assert.ok(!without.length, `${what}: no division came to machines ${without}`));
  noting(() => assert.ok(new Set([0, 1, 2].map(plan).filter(Boolean)).size <= 1, `${what}: the machines have different divisions`));
}
let failed = 0;
await Promise.all([
  divided('nothing fails', () => ''),
  // A speed is of use to machine 0 alone, and none has to come.
  ...[0, 2].map((stuck) => divided(`the upload of the speed of machine ${stuck} never ends`,
    (one, name) => (one === stuck && openings(base).readSpeed(name) ? 'stuck' : ''))),
  // An upload of the division that failed goes out again under a new name.
  divided('the first upload of the division fails and leaves what cannot be fetched',
    (one, name) => (isPlan(name) && !failed++ ? 'unread' : '')),
]);

// The exchange keeps most lines from the standard output.
for (const one of wrong) console.error(`wrong: ${one}`);
process.exit(wrong.length ? 1 : 0);
JS
    node "$work/faults/faults.mjs" "$(dirname "$script")" "$work/faults" > "$work/faults/log" 2>&1 \
        || fail "the exchange under faults: $(grep '^wrong: ' "$work/faults/log" || cat "$work/faults/log")"
else
    [ "${RUNNER_ENVIRONMENT:-}" != github-hosted ] || fail 'a hosted runner has no Node'
    echo 'test-proof-check: the exchange under faults is skipped: the host has no Node'
fi

echo "test-proof-check: ok"
