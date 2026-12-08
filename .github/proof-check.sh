#!/usr/bin/env bash
# Temporary probe of item 912, taken back by a later commit: in place of the six
# stages it runs the real build stage of the branch (tmp-proof-check-real.sh,
# cut down to the build stage) on hosted machines, over a kept Lake directory,
# for the cases of the control job, and prints one line for each last, exiting 1.
# PROBE_CASES (a word in the next line) names the cases of this commit.
set -u
CASES="i ii v cold"
started=$(date +%s)
logs=${1:-${RUNNER_TEMP:-/tmp}/proof-logs}
probe=$logs/probe
mkdir -p "$probe"
rows=()
model=$(grep -m 1 'model name' /proc/cpuinfo | sed 's/^[^:]*: *//')
rows+=("cpu $(nproc) x $model")
# The real script with only its build stage, beside the real one so that
# `here` and the checkout's run-check.pl are the ones the real run uses.
grep -v '"proof-\(coverage\|theorems\|conformance\|runs\|syntax\) lake exe' .github/tmp-proof-check-real.sh > .github/tmp-build-only.sh
grep -c 'lake build' .github/tmp-build-only.sh > /dev/null || { echo "no build stage"; exit 1; }
now() { date +%s.%N; }
run_case() {
    # run_case NAME restored|fresh
    name=$1
    record=$probe/$name.record
    : > "$record"
    if [ "$2" = restored ]; then export WHITEFOOT_PROOF_CACHE=restored; else unset WHITEFOOT_PROOF_CACHE; fi
    t0=$(now)
    WHITEFOOT_TIME_BUDGET_RECORD=$record bash .github/tmp-build-only.sh "$probe/logs-$name" > "$probe/$name.out" 2>&1
    rc=$?
    t1=$(now)
    GITHUB_EVENT_NAME=push GITHUB_REF=refs/heads/main perl .github/run-check.pl --budget-verdict "$record" > "$probe/$name.verdict" 2>&1
    vrc=$?
    line=$(grep -m 1 '^proof-check: .*the build runs as\|^proof-check: nothing restored' "$probe/$name.out" | cut -c1-230)
    end=$(grep -m 1 '^== END ' "$probe/$name.out" | sed 's/^== //; s/ ==$//')
    budget=$(grep -m 1 '^== BUDGET \|^== OVER BUDGET' "$probe/$name.out" | cut -c1-200)
    built=$(grep -c ' Built ' "$probe/$name.out")
    cobj=$(grep -c 'Built [^ ]*:c\.o' "$probe/$name.out")
    shared=$(grep -c 'Built [^ ]*:\(shared\|dynlib\)' "$probe/$name.out")
    rows+=("$name: rc=$rc wall=$(awk "BEGIN{print $t1 - $t0}") built=$built c.o=$cobj shared=$shared | $line | $end | $budget | verdict rc=$vrc")
}
put() {
    find proof -path proof/.lake -prune -o -type f -name '*.lean' -print0 | xargs -0 rm -f
    git archive "$1" proof | tar -x
}
# The directory main kept, up to date for this tree, with its record.
case " $CASES " in
*" i "*)
    unset WHITEFOOT_PROOF_CACHE
    (cd proof && lake build > "$probe/setup.log" 2>&1)
    run_case setup fresh
    rm -rf "$probe/lake-keep"
    cp -a proof/.lake "$probe/lake-keep"
    back() { rsync -a --delete "$probe/lake-keep/" proof/.lake/; git checkout -- proof; }
    # i: a theorem in a library module whose importers are few.
    printf '\ntheorem zzProbe912 : True := trivial\n' >> proof/Whitefoot/CarriedProofs.lean
    run_case i restored
    back
    # ii: the same, and a command that takes 90 s.
    printf '\ntheorem zzProbe912 : True := trivial\n#eval IO.sleep 90000\n' >> proof/Whitefoot/CarriedProofs.lean
    run_case ii restored
    back
    # v: a def with code in the module with the most importers within a third.
    printf '\ndef zzProbe912 (x : Nat) : Nat := x + 912\n' >> proof/Whitefoot/Segments.lean
    run_case v restored
    back
    rm -rf proof/.lake
    run_case cold fresh
    ;;
esac
case " $CASES " in
*" iii "*)
    git fetch --quiet --no-tags --depth=1 origin 7d2b357c226bc83dcb29337f57f12c71a96fe3be e41e8aa0bb9340d69fe11915479696a1aa77081d > "$probe/fetch.log" 2>&1 \
        || rows+=("fetch failed: $(tail -c 150 "$probe/fetch.log" | tr '\n' ' ')")
    rm -rf proof/.lake
    put 7d2b357c226bc83dcb29337f57f12c71a96fe3be
    run_case iii-cold fresh
    put e41e8aa0bb9340d69fe11915479696a1aa77081d
    run_case iii-wide restored
    # iv: main's head from nothing, then a def with code in every module.
    rm -rf proof/.lake
    git checkout -- proof 2>/dev/null
    put "$(git rev-parse HEAD)"
    run_case iv-cold fresh
    i=0
    while IFS= read -r -d '' f; do
        i=$((i + 1))
        printf '\ndef zzProbe912_%s (x : Nat) : Nat := x + %s\n' "$i" "$i" >> "$f"
    done < <(find proof -path proof/.lake -prune -o -type f -name '*.lean' ! -name lakefile.lean -print0)
    run_case iv-wide restored
    ;;
esac
echo
echo "== PROBE 912 CONTROL JOB =="
for row in "${rows[@]}"; do
    echo "$row"
done
echo "probe used $(( $(date +%s) - started )) s"
exit 1
