#!/usr/bin/env bash
# The five stages that check the Lean model of the specification, `proof/`,
# in the order proof.yml and the fast workflow's check `proof` both run them,
# so that the list is written once:
#
#   proof-check.sh [LOGDIR]
#
# Run it from the root of a checkout; each stage runs in `proof/` under
# .github/run-check.pl with its own label, which names its row of
# .github/time-budgets.txt. A stage that fails does not stop the ones after
# it, so that one run shows every failure, except a build stopped at its time
# limit: the later stages need the whole model and would each spend a limit of
# its own on what the build did not finish, so none of them starts, and the
# check's end names the stages that did not run. Each stage's output is printed and
# also kept in LOGDIR/LABEL.log, and LOGDIR/stages lists each stage with its
# exit status in the order it ran. When any stage failed, the script prints
# one last line naming the failed stages and exits 1; the whole output of the
# stages, every Lean error uncut, is what the wf-agents engine keeps of a
# failed step. On Linux it first prints the CPU model's line of
# /proc/cpuinfo (WHITEFOOT_CPUINFO names another file), so that the log names
# the CPU class its times belong to.
#
# Each stage runs under a memory limit where the host can give one: Linux with
# cgroup v2, the memory controller enabled for the root cgroup's children and
# sudo without a password, which GitHub's hosted runners have. The stage runs
# in a cgroup of its own whose memory.max is WHITEFOOT_PROOF_MEMORY_MAX bytes,
# or the machine's memory less 2 GiB, and whose memory.swap.max is 0. A
# stage whose processes together reach the limit has its largest process
# stopped by the kernel, which is the `lean` that grew without bound; Lake
# goes on with the other modules and reports the stopped one, the stage fails,
# and its output ends with a line that says the limit was reached. The check
# then writes, for each such stage, one line to LOGDIR/memory and prints it
# last, after the line naming the failed stages: the modules stopped for memory
# were not checked (or, where Lake stopped no module, that the stage's check did
# not finish), and which stages reported errors that are not from memory, so
# that a check stopped for memory is not read as a proof error, nor a proof
# error hidden behind it. Every stage's output ends with a line of how much of its
# limit its processes used at most. A host that cannot give the limit prints
# `no memory limit:` and its reason, and runs the stages as before. A hosted
# runner with no limit lost the runner, and with it the whole job's result,
# for a build that needed 15 GiB or more (runs 49491059251 and 49491378236, and
# the three 15 to 17.5 GiB trials), which is what the limit replaces by a
# failed stage that names its file; the record is
# research/investigations/test-economy/proof-memory.md, which also has the
# choices below:
#
#   no swap      on a runner whose swap is zram a stage that used swap left the
#                machine no memory before the kernel's global OOM killer ran
#   2 GiB left   with 1 GiB left, 203 MiB of memory were available at the kill
#   the cost     a build that needs between the limit (13.6 to 13.9 GiB on a
#                hosted runner) and 15 GiB fails here, and might have passed
#                with no limit; main's cold build peaks at 11.4 GiB
#   the kill     can come about 70 s after the processes reach the limit
#   shared limit the limit is the stage's, not a file's: two files that peak
#                at once can have the larger one stopped though it fits alone
#   memory.peak  counts page cache as well as the processes' own memory
#
# Every stage stops at the seconds of WHITEFOOT_CHECK_TIMEOUT, as run-check.pl
# reads it. WHITEFOOT_PROOF_BUILD_TIMEOUT, where set, gives the build stage
# alone its own limit in seconds, so that a workflow can give the build more
# time than the other stages. The build stage also runs with
# WHITEFOOT_CHECK_TIMEOUT_OVER_BUDGET=300, so that it is stopped no earlier
# than 300 s past its budget: a build that is slow is reported by its budget
# before it is stopped, however large the rebuild.
#
# WHITEFOOT_PROOF_DEADLINE, where set, is the second since 1970 by which every
# stage ends, whatever its own limit, so that the job that runs the check keeps
# time to save the build directory and report before its own limit stops it.
# The build ends 300 s before it, which leaves that for the later stages. A
# stage with no time left does not start and is named among those that did not
# run; a build cut by the deadline is a stopped build like any other.
#
# After a build that was stopped, the check prints the modules Lake was
# elaborating, those with a setup file and no trace of this build, and how long
# before the stop each began.
#
# The build stage is `lake build --wfail`: a warning of any module fails it,
# a module not rebuilt included, since Lake replays the log it kept for one.
# No linter is turned off for it.
#
# A build with nothing restored and no estimate may take as long as a whole
# model takes, so its stage is given at least 2400 s whatever the workflow's
# limit (research/investigations/test-economy/ci-check-reporting.md).
# A part of a divided build from nothing is given at least 3600 s: on
# 2026-12-31 such parts took up to 2186 s on an estimate of 1043 s, past the
# limit their budget gives on two classes of machine
# (research/investigations/test-economy/lean-stage-budgets.md, "Parts of a
# build from nothing"). The budget, which reports a slow part, stays as it is.
# WHITEFOOT_PROOF_UNESTIMATED_TIMEOUT raises the minimum for any build
# without an estimate, including restores, and for a build of named files that
# makes a module no build has timed. The job deadline still applies.
#
# The build stage's label, and the row of the budget table it is held to,
# follow what the build starts from; how much of the model a restored build
# rebuilds sets its budget and a class, `narrow` or `wide`, that LOGDIR/build-class
# keeps for the fast workflow's decision to save the directory
# (research/investigations/test-economy/proof-build-cache.md, "The build's
# time by how much a change rebuilds", and lean-stage-budgets.md, "Budgets that
# scale with the estimate"):
#
#   nothing restored, module timings kept  proof-build, a scaled row like the
#                                           restored build's: the estimate is
#                                           that of the whole model, from the
#                                           timings a passing build left in
#                                           proof/whitefoot-times; class cold
#   nothing restored, no usable timings     proof-build-unestimated, its own row;
#                                           class cold
#   restore with an estimate of the rebuild proof-build-cached, whose cells are
#                                           the seconds a build may take when its
#                                           estimate plus 30 s is 100 s, so that
#                                           its budget is the cell scaled to
#                                           this build's estimate (run-check.pl,
#                                           WHITEFOOT_BUDGET_ESTIMATE); class
#                                           narrow or wide
#   restore without a source record or      proof-build-unestimated, its own row;
#   without an estimate                     class wide
#   the files WHITEFOOT_PROOF_FILES names   class files-narrow where the estimate
#                                           is at most 125 s, files otherwise;
#                                           a narrow one is kept only where it
#                                           was stopped at its limit
#
# A workflow sets WHITEFOOT_PROOF_CACHE to `restored` after restoring the Lake
# build directory it keeps between runs. A restored directory may also hold the
# built files of a module whose source has since been deleted, so a restored
# run first prunes the artifacts of deleted modules from
# `proof/.lake/build/lib/lean` and `proof/.lake/build/ir` using Lake's artifact
# names and prints how many it deleted. An import of a deleted module then
# fails as it does in a build from nothing. A directory that the variable does
# not name as restored is left as it is.
#
# How much a restored build rebuilds is counted before it runs, from the
# record `proof/.lake/whitefoot-sources` that the build which made the
# directory left in it: one line `SHA1 PATH` for every module file. After a
# build stage that failed it leaves out the modules that build had to make and
# did not finish, LOGDIR/unfinished holds the seconds they last took and
# LOGDIR/unfinished-roots hashes of those that import none of the others, so
# that the fast workflow can keep a failed build too. A module the record leaves
# out counts as changed, and Lake checks its proof again. The
# modules to rebuild, k of the n module files, are those whose source differs
# from the record or is not in it, with every module that imports one of them,
# directly or not, read from the module headers. The time estimate uses the
# last build's interval between Lake's setup and trace files for each module,
# the time proof/whitefoot-times gives where a failed build left no interval,
# and the median of the known ones for modules without either. The estimate
# is the larger of the total divided by available processors and the longest
# import chain. The class is wide when more than a third of the modules, or more
# than a third of the whole model's estimate, rebuild or the estimate passes
# 125 s, and narrow otherwise. Without usable timing data, processor count or an
# acyclic import graph there is no estimate, and the build runs as
# proof-build-unestimated and is wide. Each label has a row of its own in the
# budget table, so that each row is recomputed from the builds that belong to
# it; a build from nothing is rare.
#
# A build from nothing has no stamps to read, so a passing build also writes
# `proof/whitefoot-times`, one line `MILLISECONDS PATH` for every module with an
# interval, which the workflows keep beside the Lake directory (proof.yml saves
# it on main in an entry of its own, small enough to outlast the directory, and
# both workflows restore it before they choose the directory to start from). A
# build that restored it estimates the whole model from it as it estimates a
# rebuild from the stamps, with every module to build, and prints the same
# `estimated rebuild Y s of Y s` line. The timings are those of main's last
# build, so a slowdown main has built is in the estimate; what a build from
# nothing reports against them is a machine, a toolchain or a degree of
# parallelism that got slower (research/investigations/test-economy/
# lean-stage-budgets.md, "Budgets for builds from nothing").
#
# proof.yml and fast.yml divide a large rebuild over several machines. On each
# of them they set WHITEFOOT_PROOF_TARGETS to the modules that machine builds, as
# Lake's targets, and WHITEFOOT_PROOF_ESTIMATE to their estimated seconds
# (`assign` of .github/proof-sources.pl). The script then runs one stage,
# `proof-build-part`, which is `lake build --wfail` of those targets, held to a
# scaled row of its own by that estimate, and leaves no record of the sources:
# the last machine puts the products together, records what they hold and runs
# the five stages over all of them.
#
# WHITEFOOT_PROOF_FILES names sources relative to proof/ on one machine.
# Only their build runs, and even a pass leaves a partial record.
#
# After a verified check, proof.yml sets WHITEFOOT_PROOF_BUILD_ONLY
# to true to populate the hosted cache with a complete build and its timings.
#
# .github/proof-sources.pl holds the reading of sources, imports and timings,
# the division of a build, and the workflows' choice of the kept directory.
#
# The fast workflow copies this driver and its helpers from the checked commit
# or takes main's for a commit older than the script. A helper that is not
# beside the driver comes from the checkout.
set -u
set -o pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
logs=${1:-$(mktemp -d "${TMPDIR:-/tmp}/proof-check.XXXXXX")}
mkdir -p "$logs"
: > "$logs/stages"
rm -f "$logs/memory" "$logs/unfinished" "$logs/unfinished-roots" "$logs/finished" "$logs/compiling"
now() {
    perl -MTime::HiRes=time -e 'printf "%.6f", time'
}
check_start=$(now)
deadline=${WHITEFOOT_PROOF_DEADLINE:-}
case $deadline in
*[!0-9]*)
    echo "proof-check: WHITEFOOT_PROOF_DEADLINE must be whole seconds since 1970, not '$deadline'" >&2
    exit 1
    ;;
esac
cpuinfo=${WHITEFOOT_CPUINFO:-/proc/cpuinfo}
[ -r "$cpuinfo" ] && grep -m 1 'model name' "$cpuinfo"

# The memory limit of each stage: memory_limit is its bytes, empty where the
# host cannot give one.
memory_limit=
case ${WHITEFOOT_PROOF_MEMORY_MAX:-1} in
0* | *[!0-9]*)
    echo "proof-check: WHITEFOOT_PROOF_MEMORY_MAX must be a positive whole number of bytes, not '$WHITEFOOT_PROOF_MEMORY_MAX'" >&2
    exit 1
    ;;
esac
memory_reason=
if [ "$(uname -s)" != Linux ]; then
    memory_reason='the host is not Linux'
elif [ "$(stat -fc %T /sys/fs/cgroup 2>/dev/null)" != cgroup2fs ]; then
    memory_reason='the host has no cgroup v2'
elif ! grep -qw memory /sys/fs/cgroup/cgroup.subtree_control 2>/dev/null; then
    memory_reason="the memory controller is not enabled for the root cgroup's children"
elif ! sudo -n true 2>/dev/null; then
    memory_reason='sudo asks for a password'
else
    memory_limit=${WHITEFOOT_PROOF_MEMORY_MAX:-}
    if [ -z "$memory_limit" ]; then
        memory_kb=$(awk '/^MemTotal:/ { print $2 }' /proc/meminfo)
        memory_limit=$(( ${memory_kb:-0} * 1024 - 2 * 1024 * 1024 * 1024 ))
        if [ "$memory_limit" -lt $(( 1024 * 1024 * 1024 )) ]; then
            memory_limit=
            memory_reason='the host has less than 3 GiB of memory'
        fi
    fi
fi
if [ -n "$memory_limit" ]; then
    echo "proof-check: each stage runs under a memory limit of $(( memory_limit / 1048576 )) MiB, with no swap"
else
    echo "proof-check: no memory limit: $memory_reason"
fi

# The driver's own copy of the tool where it has one, as the pruner's.
sources=$here/proof-sources.pl
[ -f "$sources" ] || sources=$PWD/.github/proof-sources.pl

build_label=proof-build
build_class=cold
build_estimate=
# The least seconds the build stage is given, where the start has one.
build_floor=
# The targets of one machine's part of a divided build, empty for the whole check.
part_targets=${WHITEFOOT_PROOF_TARGETS:-}
if [ "${WHITEFOOT_PROOF_CACHE:-}" = restored ]; then
    pruner=$here/proof-cache.pl
    [ -f "$pruner" ] || pruner=$PWD/.github/proof-cache.pl
    removed=$(cd proof && perl "$pruner") || { echo "proof-check: pruning the restored cache failed" >&2; exit 1; }
    echo "proof-check: deleted $removed built files of modules with no source"
fi
# A single named build needs the full plan for its partial record, but only
# the requested modules and their imports count toward its budget.
files=${WHITEFOOT_PROOF_FILES:-}
if [ -n "$files" ]; then
    plan=cold
    [ "${WHITEFOOT_PROOF_CACHE:-}" != restored ] || plan=classify
    read -r -a paths <<< "$files"
    selected=$(perl "$sources" "$plan" "$logs/plan" "${paths[@]}") || exit 1
    read -r build_estimate untimed targets <<< "$selected"
    [ -n "$targets" ] || exit 1
    build_class=files
    build_label=proof-build-part
    if [ "$build_estimate" = - ]; then
        build_label=proof-build-unestimated
        build_estimate=
    elif awk -v s="$build_estimate" 'BEGIN { exit !(s <= 125) }'; then
        build_class=files-narrow
    fi
    echo "proof-check: named modules $targets, estimated seconds: ${build_estimate:-unknown}, modules with no previous time: $untimed"
elif [ -n "$part_targets" ]; then
    build_label=proof-build-part
    build_class=part
    build_estimate=${WHITEFOOT_PROOF_ESTIMATE:-}
    [ -n "$build_estimate" ] || { echo "proof-check: WHITEFOOT_PROOF_TARGETS needs WHITEFOOT_PROOF_ESTIMATE" >&2; exit 1; }
    echo "proof-check: one machine's part of a divided build; it runs as $build_label"
    echo "proof-check: estimated rebuild $build_estimate s of $build_estimate s for this part"
    # A part of a build from nothing takes about twice its estimate.
    [ "${WHITEFOOT_PROOF_CACHE:-}" = restored ] || build_floor=3600
elif [ "${WHITEFOOT_PROOF_CACHE:-}" = restored ]; then
    classified=$(perl "$sources" classify "$logs/plan") || { echo "proof-check: classifying the modules to rebuild failed" >&2; exit 1; }
    if [ "$classified" = unknown ]; then
        build_label=proof-build-unestimated
        build_class=wide
        echo "proof-check: the kept directory has no record of its sources; the build runs as $build_label, held to $build_label"
    else
        read -r rebuilt changed modules rebuild_class rebuild_estimate <<< "${classified%%$'\n'*}"
        if [ "$rebuild_estimate" = - ]; then
            build_label=proof-build-unestimated
            build_class=wide
        else
            build_label=proof-build-cached
            build_class=$rebuild_class
            build_estimate=$rebuild_estimate
        fi
        echo "proof-check: $rebuilt of $modules modules to rebuild ($changed changed since the kept directory was built); the build runs as $build_label, held to $build_label"
        echo "proof-check: ${classified#*$'\n'}"
    fi
else
    cold=$(perl "$sources" cold "$logs/plan") || { echo "proof-check: estimating the build from nothing failed" >&2; exit 1; }
    cold_estimate=-
    [ "$cold" = unknown ] || read -r _ _ _ _ cold_estimate <<< "${cold%%$'\n'*}"
    if [ "$cold_estimate" = - ]; then
        build_label=proof-build-unestimated
        build_floor=2400
        echo "proof-check: nothing restored and no usable module timings kept; the build runs as $build_label"
        [ "$cold" = unknown ] || echo "proof-check: ${cold#*$'\n'}"
    else
        build_estimate=$cold_estimate
        echo "proof-check: nothing restored; the build runs as proof-build"
        echo "proof-check: ${cold#*$'\n'}"
    fi
fi
# A restore can still need almost a whole build when estimation fails.
if { [ "$build_label" = proof-build-unestimated ] || [ "${untimed:-0}" != 0 ]; } && [ -n "${WHITEFOOT_PROOF_UNESTIMATED_TIMEOUT:-}" ]; then
    floor=$WHITEFOOT_PROOF_UNESTIMATED_TIMEOUT
    [[ $floor =~ ^[1-9][0-9]*$ ]] || { echo "proof-check: invalid unestimated build timeout: $floor" >&2; exit 1; }
    [ "$floor" -le "${build_floor:-0}" ] || build_floor=$floor
fi
echo "$build_class" > "$logs/build-class"
stages=(
    "proof-coverage lake exe coverage"
    "$build_label lake build --wfail"
    "proof-theorems lake exe theorems"
    "proof-runs lake exe runs"
    "proof-syntax lake exe syntax"
)
if [ -n "$part_targets" ]; then
    stages=("$build_label lake build --wfail $part_targets")
elif [ -n "$files" ]; then
    stages=("$build_label lake build --wfail $targets")
elif [ "${WHITEFOOT_PROOF_BUILD_ONLY:-}" = true ]; then
    stages=("$build_label lake build --wfail")
fi
# What the build prints, less what Lake says again of modules it did not build:
# `ℹ [n/m] Replayed M` and the `info:` messages after it, with their indented
# lines, such as what each `#print axioms` says. They were a sixth of what agents
# were sent of test results. Any other line is printed, and the log keeps all.
without_replayed() {
    awk '/^ℹ \[[0-9]+\/[0-9]+\] Replayed / { again = 1; next }
        again && /^(info: |[ \t])/ { next }
        { again = 0; print; fflush() }'
}
failed=0
# The stages the kernel stopped a process of for memory, and those run with
# `--no-build`.
memory_stages=
unbuilt_stages=
# `--no-build` for the stages after a `lake build` that finished with failures.
# Lake keeps no record of a failed module, so each `lake exe` would elaborate it
# again; with the flag a stage that needs it fails at once and one whose targets
# are built runs as before. After a build that was stopped at its limit, or that
# the deadline left no time to start, no later stage starts (`build_stopped`).
# After a build that could not run for another reason, or that was killed, the
# later stages still build what they need.
no_build=
built=
build_stopped=
not_run=
for stage in "${stages[@]}"; do
    read -r -a words <<< "$stage"
    label=${words[0]}
    # `lake exe` looks at every module again before it runs a program. After a
    # `lake build` that passed, which builds the programs, there is nothing to look for.
    [ -z "$built" ] || words=("$label" lake env ".lake/build/bin/${words[3]}")
    cap_option=()
    if [ -n "$deadline" ]; then
        remaining=$(( deadline - $(date +%s) ))
        [ "$label" != "$build_label" ] || remaining=$(( remaining - 300 ))
        cap_option=(env "WHITEFOOT_CHECK_TIMEOUT_CAP=$remaining")
    fi
    if [ -n "$build_stopped" ] || { [ -n "$deadline" ] && [ "$remaining" -le 0 ]; }; then
        not_run="$not_run${not_run:+, }$label"
        [ "$label" != "$build_label" ] || build_stopped=1
        failed=1
        continue
    fi
    limit_option=()
    if [ "$label" = "$build_label" ]; then
        build_start=$(now)
        limit_option=(env WHITEFOOT_CHECK_TIMEOUT_OVER_BUDGET=300)
        build_limit=${WHITEFOOT_PROOF_BUILD_TIMEOUT:-}
        if [ -n "$build_floor" ]; then
            [ "${build_limit:-${WHITEFOOT_CHECK_TIMEOUT:-1800}}" -ge "$build_floor" ] || build_limit=$build_floor
        fi
        [ -z "$build_limit" ] || limit_option+=("WHITEFOOT_CHECK_TIMEOUT=$build_limit")
    fi
    [ -z "$no_build" ] || unbuilt_stages="$unbuilt_stages $label"
    # The build's estimate scales the budget of a scaled row (run-check.pl).
    estimate_option=()
    [ "$label" = "$build_label" ] && [ -n "$build_estimate" ] \
        && estimate_option=(env "WHITEFOOT_BUDGET_ESTIMATE=$build_estimate")
    status=0
    cg=
    enter=()
    if [ -n "$memory_limit" ]; then
        cg=/sys/fs/cgroup/whitefoot-proof-$$-$label
        # The stage's shell moves itself into the cgroup, then becomes the
        # command, so that every process of the stage is in it.
        enter=(bash -c 'echo $$ | sudo -n tee "$0/cgroup.procs" > /dev/null || { echo "proof-check: could not move the stage into its memory limit" >&2; exit 1; }; exec "$@"' "$cg")
        if ! { sudo -n mkdir "$cg" && echo "$memory_limit" | sudo -n tee "$cg/memory.max" > /dev/null \
                && { [ ! -e "$cg/memory.swap.max" ] || echo 0 | sudo -n tee "$cg/memory.swap.max" > /dev/null; }; }; then
            echo "proof-check: could not make the memory limit of $label at $cg; the stage did not run" | tee "$logs/$label.log"
            sudo -n rmdir "$cg" 2> /dev/null
            cg=
            status=1
        fi
    fi
    if [ "$status" -eq 0 ]; then
        shown=cat
        [ "$label" != "$build_label" ] || shown=without_replayed
        (cd proof && ${enter[@]+"${enter[@]}"} ${limit_option[@]+"${limit_option[@]}"} ${cap_option[@]+"${cap_option[@]}"} ${estimate_option[@]+"${estimate_option[@]}"} perl ../.github/run-check.pl "$label" "${words[1]}" ${no_build:+"$no_build"} "${words[@]:2}") 2>&1 | tee "$logs/$label.log" | "$shown" || status=$?
        # Lake exits 1 when it has tried every target and some failed. The status
        # run-check.pl prints for it says Lake ran: a stage that could not enter
        # its memory limit also ends with 1.
        if [ "$label" = "$build_label" ] && grep -q "^== END $label: .*, exit 1 ==\$" "$logs/$label.log"; then
            no_build=--no-build
        fi
        [ "$label" != "$build_label" ] || [ "$status" -ne 0 ] || built=1
    fi
    if [ -n "$cg" ]; then
        limit_mib=$(( memory_limit / 1048576 ))
        peak_mib=unknown
        peak=$(cat "$cg/memory.peak" 2> /dev/null) && peak_mib=$(( peak / 1048576 ))
        kills=$(awk '$1 == "oom_kill" { print $2 }' "$cg/memory.events" 2> /dev/null)
        if [ "${kills:-0}" -gt 0 ]; then
            echo "proof-check: $label reached its memory limit of $limit_mib MiB: its processes together needed more, and the kernel stopped the largest of them ($kills times)" | tee -a "$logs/$label.log"
            [ "$status" -ne 0 ] || status=1
            memory_stages="$memory_stages $label"
        else
            echo "proof-check: $label used at most $peak_mib MiB of its memory limit of $limit_mib MiB" | tee -a "$logs/$label.log"
        fi
        if ! sudo -n rmdir "$cg"; then
            echo "proof-check: could not remove the memory limit of $label at $cg" >&2
            failed=1
        fi
    fi
    echo "$label $status" >> "$logs/stages"
    [ "$status" -eq 0 ] || failed=1
    if [ "$label" = "$build_label" ] && [ -z "$part_targets" ]; then
        # What the directory was built from, and how long each module took,
        # for the next restore of it and for a build from nothing.
        if [ "$status" -eq 0 ] && [ -z "$files" ]; then
            perl "$sources" record || { echo "proof-check: writing the record of the sources failed" >&2; failed=1; }
        else
            rm -f proof/.lake/whitefoot-sources proof/whitefoot-times
            if partial=$(perl "$sources" partial "$check_start" "$build_start" "$logs/plan" "$logs/$label.log"); then
                read -r unfinished seconds finished roots <<< "${partial%%$'\n'*}"
                echo "$seconds" > "$logs/unfinished"
                echo "$finished" > "$logs/finished"
                echo "${roots:--}" > "$logs/unfinished-roots"
                echo "proof-check: the build did not finish $unfinished modules ($seconds s at their last times); the record of the kept sources leaves them out"
            else
                partial=
                echo "proof-check: writing the record of what the build finished failed" >&2
            fi
            # A build stopped at its limit (run-check.pl's status).
            if [ "$status" -eq 124 ]; then
                build_stopped=1
                if [ -n "$partial" ]; then
                    {
                        if [[ $partial == *$'\n'* ]]; then
                            while read -r module seconds; do
                                echo "proof-check: compiling when the build was stopped: $module (begun $seconds s before)"
                            done <<< "${partial#*$'\n'}"
                        else
                            echo "proof-check: no module was being elaborated when the build was stopped"
                        fi
                    } > "$logs/compiling"
                    tee -a "$logs/$label.log" < "$logs/compiling"
                fi
            fi
        fi
    fi
done
if [ "$failed" -ne 0 ]; then
    # Said again at the end, after the output of the stages in between.
    [ ! -s "$logs/compiling" ] || cat "$logs/compiling"
    failed_stages=$(awk '$2 != 0 { printf "%s%s (exit %s)", sep, $1, $2; sep = ", " }' "$logs/stages")
    [ -z "$failed_stages" ] || echo "proof check failed in: $failed_stages"
    [ -z "$not_run" ] || echo "proof check did not run: $not_run"
    if [ -n "$memory_stages" ]; then
        # The stages with an error that is not from memory: a stopped stage
        # whose log has an `error:` line of Lake's other than a stopped
        # module's and the summary of the failed build, and any other failed
        # stage that could build what it needed.
        others=
        unbuilt_failed=
        while read -r label status; do
            if [[ " $memory_stages " == *" $label "* ]]; then
                grep '^error: ' "$logs/$label.log" | grep -Evq '^error: (Lean exited with code 137|build failed)$' \
                    || continue
            elif [ "$status" -eq 0 ]; then
                continue
            elif [[ " $unbuilt_stages " == *" $label "* ]]; then
                unbuilt_failed=1
                continue
            fi
            others="$others${others:+, }$label"
        done < "$logs/stages"
    fi
    for label in $memory_stages; do
        line="proof-check: lack of memory: $label reached its memory limit of $(( memory_limit / 1048576 )) MiB"
        if grep -q '^error: Lean exited with code 137$' "$logs/$label.log"; then
            line="$line; the modules Lake reports with exit code 137, and what imports them, were not checked, which says nothing about their proofs"
        else
            line="$line; its check did not finish, so its result is unknown"
        fi
        if [ -n "$others" ]; then
            line="$line; errors that are not from memory were reported in $others: read them"
        elif [ -z "$unbuilt_failed" ]; then
            line="$line; no other error was reported"
        fi
        # After a build that finished with failures the later stages build
        # nothing, so one may fail only for a module the build did not finish.
        [ -z "$unbuilt_failed" ] \
            || line="$line; the later stages build nothing (--no-build), so their failures may only be the modules the build did not finish"
        echo "$line" | tee -a "$logs/memory"
    done
    exit 1
fi
