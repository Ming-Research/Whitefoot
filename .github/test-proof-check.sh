#!/usr/bin/env bash
# Exercise .github/proof-check.sh with a stand-in for `lake`: it runs the five
# stages in order and all of them even after a failure, keeps each stage's
# output and exit status, prints the summary of the failures last and exits 1
# when any failed, and prints no summary and exits 0 when none did. The
# stand-in fails the commands that FAKE_LAKE_FAILS names, joined by commas, and prints Lake's
# progress lines and an error for a failed `lake build`.
set -euo pipefail
script=$(cd -- "$(dirname -- "$0")" && pwd)/proof-check.sh
work=$(mktemp -d "${TMPDIR:-/tmp}/whitefoot-proof-check.XXXXXX")
trap 'rm -rf "$work"' EXIT
# A checkout of its own: `proof/` to run in, and the real .github beside it.
mkdir -p "$work/checkout/proof" "$work/bin"
ln -s "$(dirname "$script")" "$work/checkout/.github"
export WHITEFOOT_CHECK_LOCK_DIR=$work/lock
unset WHITEFOOT_CHECK_OWNER WHITEFOOT_TIME_BUDGET_RECORD WHITEFOOT_PROOF_CACHE
cat > "$work/bin/lake" <<'STANDIN'
#!/usr/bin/env bash
stage="$*"
echo "$stage" >> "$FAKE_LAKE_LOG"
if [ "$stage" = build ]; then
    echo "✔ [1/3] Built WhitefootProof.Syntax (0.2s)"
fi
case ",$FAKE_LAKE_FAILS," in
*",$stage,"*)
    if [ "$stage" = build ]; then
        echo "trace: .> LEAN_PATH=/proof/.lake/build/lib/lean lean /proof/WhitefootProof/Sealing.lean --json"
        echo "error: ././././WhitefootProof/Sealing.lean:12:3: unsolved goals"
        echo "Some required targets logged failures:"
        echo "- WhitefootProof.Sealing"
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
export PATH=$work/bin:$PATH FAKE_LAKE_LOG=$work/lake.log
cd "$work/checkout"
fail() {
    echo "test-proof-check: $*" >&2
    exit 1
}

# Every stage passes: five stages in order, no summary, status 0.
: > "$FAKE_LAKE_LOG"
FAKE_LAKE_FAILS= bash "$script" "$work/logs-ok" > "$work/ok.txt" 2>&1 || fail "a check whose stages pass exited non-zero"
[ "$(tr '\n' ',' < "$FAKE_LAKE_LOG")" = "exe coverage,build,exe theorems,exe conformance,exe runs," ] \
    || fail "the stages did not run in order: $(tr '\n' ',' < "$FAKE_LAKE_LOG")"
[ "$(cat "$work/logs-ok/stages")" = "proof-coverage 0
proof-build 0
proof-theorems 0
proof-conformance 0
proof-runs 0" ] || fail "the stages file of a passing check is wrong"
! grep -q "proof check failed" "$work/ok.txt" || fail "a passing check printed a summary"

# The workflows set WHITEFOOT_PROOF_CACHE=restored after restoring the kept
# Lake build directory: the build stage then runs under its own label, the
# other stages and their order do not change, and any other value, or a stray
# `proof/.lake` with the variable unset, keeps the label `proof-build`.
mkdir -p proof/.lake/build
: > "$FAKE_LAKE_LOG"
WHITEFOOT_PROOF_CACHE=restored FAKE_LAKE_FAILS= bash "$script" "$work/logs-cached" > "$work/cached.txt" 2>&1 || fail "a check with a restored cache exited non-zero"
[ "$(cat "$work/logs-cached/stages")" = "proof-coverage 0
proof-build-cached 0
proof-theorems 0
proof-conformance 0
proof-runs 0" ] || fail "a restored cache did not give the build stage its own label"
grep -q '^== START proof-build-cached ' "$work/cached.txt" || fail "run-check.pl did not run the build under proof-build-cached"
[ -s "$work/logs-cached/proof-build-cached.log" ] || fail "the cached build's output was not kept"
: > "$FAKE_LAKE_LOG"
WHITEFOOT_PROOF_CACHE=none FAKE_LAKE_FAILS= bash "$script" "$work/logs-other" > "$work/other.txt" 2>&1 || fail "a check with another cache value exited non-zero"
grep -q '^proof-build 0$' "$work/logs-other/stages" || fail "a value other than restored changed the build label"
: > "$FAKE_LAKE_LOG"
FAKE_LAKE_FAILS= bash "$script" "$work/logs-stray" > "$work/stray.txt" 2>&1 || fail "a check with a stray proof/.lake exited non-zero"
grep -q '^proof-build 0$' "$work/logs-stray/stages" || fail "a stray proof/.lake changed the build label"
rm -rf proof/.lake

# The build and the theorem table fail: the stages after them still run, the
# summary is the last of the output, and the status is 1.
: > "$FAKE_LAKE_LOG"
status=0
FAKE_LAKE_FAILS="build,exe theorems" bash "$script" "$work/logs-bad" > "$work/bad.txt" 2>&1 || status=$?
[ "$status" -eq 1 ] || fail "a failed check exited $status, not 1"
[ "$(wc -l < "$FAKE_LAKE_LOG")" -eq 5 ] || fail "a failed stage stopped the ones after it: $(tr '\n' ',' < "$FAKE_LAKE_LOG")"
grep -q '^proof-build 1$' "$work/logs-bad/stages" || fail "the failed build is not in the stages file"
grep -q '^proof-runs 0$' "$work/logs-bad/stages" || fail "the stage after the failure did not run"
last_end=$(grep -n '^== END proof-runs' "$work/bad.txt" | cut -d: -f1 || true)
summary=$(grep -n '^proof check failed in: proof-build (exit 1)' "$work/bad.txt" | cut -d: -f1 || true)
[ -n "$last_end" ] && [ -n "$summary" ] && [ "$summary" -gt "$last_end" ] || fail "the summary is not after the last stage's output"
tail -c 4000 "$work/bad.txt" | grep -q 'WhitefootProof/Sealing.lean:12:3: unsolved goals' || fail "the error is not in the last 4000 bytes of the output"
[ -s "$work/logs-bad/proof-build.log" ] || fail "the build's output was not kept"
echo "test-proof-check: ok"
