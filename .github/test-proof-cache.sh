#!/usr/bin/env bash
# Run the proof driver against a cache built by the pinned Lake. The driver's
# coverage executable observes the cache before the build can recreate files.
# A failed build's directory is then kept and restored as the workflows' cache
# does it: Lake must fail again while the wrong proof is there, and once it is
# corrected build that module and its importer and nothing the failed build
# finished.
set -euo pipefail
scripts=$(cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/whitefoot-proof-cache.XXXXXX")
trap 'cd / && perl -MFile::Path=remove_tree -e "remove_tree(shift)" "$work"' EXIT
mkdir -p "$work/proof/Whitefoot"
ln -s "$scripts" "$work/.github"
cp "$scripts/../proof/lean-toolchain" "$work/proof/lean-toolchain"
cd "$work"
export WHITEFOOT_CHECK_LOCK_DIR=$work/lock
unset WHITEFOOT_CHECK_OWNER WHITEFOOT_TIME_BUDGET_RECORD

cat > proof/lakefile.lean <<'LEAN'
import Lake
open Lake DSL

package «whitefoot-proof»

@[default_target] lean_lib Whitefoot where
  roots := #[`Whitefoot, `«whitefoot_x2dproof_Whitefoot_Absent.so», `«ModuleTrace.so»]
  precompileModules := true
  defaultFacets := #[LeanLib.leanArtsFacet, LeanLib.sharedFacet]

@[default_target] lean_exe coverage where root := `Probe
@[default_target] lean_exe theorems where root := `Theorems
@[default_target] lean_exe runs where root := `Runs
@[default_target] lean_exe «syntax» where root := `Syntax
LEAN
cat > proof/Whitefoot.lean <<'LEAN'
import Whitefoot.OpRows
import Whitefoot.«A.B»
import Whitefoot.Keep
import Whitefoot.«Keep.Gone»
LEAN
printf 'def opRows := 1\n' > proof/Whitefoot/OpRows.lean
printf 'def dotted := 2\n' > proof/Whitefoot/A.B.lean
printf 'def kept := 3\n' > proof/Whitefoot/Keep.lean
printf 'def gone := 4\n' > proof/Whitefoot/Keep.Gone.lean
printf 'def moduleTrace := 5\n' > proof/ModuleTrace.so.lean
# Its ordinary trace also names the plugin trace of Whitefoot.Absent.
printf 'def liveTrace := 6\n' > proof/whitefoot_x2dproof_Whitefoot_Absent.so.lean
for root in Theorems Runs Syntax; do
    printf 'def main : IO Unit := pure ()\n' > "proof/$root.lean"
done
cat > proof/Probe.lean <<'LEAN'
def main : IO Unit := do
  if let some paths ← IO.getEnv "PROOF_CACHE_TEST_ARTIFACTS" then
    if ← (System.FilePath.mk "../present").pathExists then
      return
    let mut present := ""
    for path in paths.splitOn "\n" do
      if ← (System.FilePath.mk (".lake/build/" ++ path)).pathExists then
        present := present ++ path ++ "\n"
    IO.FS.writeFile "../present" present
LEAN

run_driver() {
    local name=$1
    if ! bash "$scripts/proof-check.sh" "$work/$name" > "$work/$name.log" 2>&1; then
        cat "$work/$name.log" >&2
        return 1
    fi
}
unset WHITEFOOT_PROOF_CACHE PROOF_CACHE_TEST_ARTIFACTS
run_driver seed

build=proof/.lake/build
case $(uname -s) in
    Darwin) shared=dylib ;;
    *) shared=so ;;
esac
kept=(
    "lib/libwhitefoot_x2dproof_Whitefoot.$shared"
    "lib/lean/whitefoot_x2dproof_Whitefoot_OpRows.$shared"
    lib/lean/Whitefoot/A.B.olean
    ir/Whitefoot/A.B.setup.json
    "lib/lean/whitefoot_x2dproof_Whitefoot_A_x2eB.$shared"
    "lib/lean/whitefoot_x2dproof_Whitefoot_A_x2eB.$shared.trace"
    lib/lean/whitefoot_x2dproof_Whitefoot_Absent.so.trace
)
gone=(
    lib/lean/Whitefoot/Keep.Gone.olean
    ir/Whitefoot/Keep.Gone.setup.json
    "lib/lean/whitefoot_x2dproof_Whitefoot_Keep_x2eGone.$shared"
    "lib/lean/whitefoot_x2dproof_Whitefoot_Keep_x2eGone.$shared.trace"
    lib/lean/ModuleTrace.so.olean
    lib/lean/ModuleTrace.so.trace
)
for artifact in "${kept[@]}" "${gone[@]}"; do
    if [ ! -f "$build/$artifact" ]; then
        echo "test-proof-cache: Lake did not generate $artifact" >&2
        find "$build/lib/lean" "$build/ir" -type f | sort >&2
        exit 1
    fi
done
unowned=(lib/lean/cache-note.txt "lib/lean/cache_note.$shared.trace")
for artifact in "${unowned[@]}"; do
    printf 'unowned\n' > "$build/$artifact"
done
mv proof/.lake/whitefoot-sources "$work/source-record"
mv proof/Whitefoot/Keep.Gone.lean "$work/Keep.Gone.lean"
mv proof/ModuleTrace.so.lean "$work/ModuleTrace.so.lean"
sed 's/, `«ModuleTrace\.so»//' proof/lakefile.lean > lakefile.lean
mv lakefile.lean proof/lakefile.lean
sed '/^import Whitefoot\.«Keep\.Gone»$/d' proof/Whitefoot.lean > root.lean
mv root.lean proof/Whitefoot.lean
export WHITEFOOT_PROOF_CACHE=restored
PROOF_CACHE_TEST_ARTIFACTS=$(printf '%s\n' "${kept[@]}" "${gone[@]}" "${unowned[@]}")
export PROOF_CACHE_TEST_ARTIFACTS
run_driver restored
[ -f present ] || { echo 'test-proof-cache: the coverage executable did not observe the restored cache' >&2; exit 1; }

status=0
for artifact in "${kept[@]}"; do
    if ! grep -Fqx "$artifact" present; then
        echo "test-proof-cache: restore deleted $artifact with its source present" >&2
        status=1
    fi
done
for artifact in "${gone[@]}"; do
    if grep -Fqx "$artifact" present; then
        echo "test-proof-cache: restore kept $artifact after its source was removed" >&2
        status=1
    fi
done
for artifact in "${unowned[@]}"; do
    if ! grep -Fqx "$artifact" present; then
        echo "test-proof-cache: restore deleted unowned $artifact" >&2
        status=1
    fi
done
grep -q '^proof-check: the kept directory has no record of its sources;' "$work/restored.log"
grep '^proof-check: deleted ' "$work/restored.log"
[ "$status" -eq 0 ] || exit "$status"

# OpRows changes and passes, and A.B has a wrong proof, so its importer
# Whitefoot is not built.
keep_and_restore() {
    tar --format=posix -cf "$work/kept.tar" proof/.lake
    mv proof/.lake "$work/kept-$1"
    tar -xf "$work/kept.tar"
}
built() { grep -Eq "Built $2( |\$)" "$work/$1/"proof-build-*.log; }
expect_failed_build() {
    if bash "$scripts/proof-check.sh" "$work/$1" > "$work/$1.log" 2>&1; then
        echo "test-proof-cache: $1: a wrong proof passed" >&2
        exit 1
    fi
    if ! grep -Eq '^proof-build-(cached|unestimated) 1$' "$work/$1/stages" \
        || ! grep -q '^error: .*Whitefoot/A\.B\.lean:' "$work/$1.log"; then
        echo "test-proof-cache: $1: the build did not fail in A.B" >&2
        cat "$work/$1.log" >&2
        exit 1
    fi
}
printf 'def opRows := 7\n' > proof/Whitefoot/OpRows.lean
printf 'def dotted := 2\ntheorem wrong : dotted = 3 := rfl\n' > proof/Whitefoot/A.B.lean
expect_failed_build failed
keep_and_restore failed
expect_failed_build failed-again
keep_and_restore failed-again
printf 'def dotted := 2\ntheorem right : dotted = 2 := rfl\n' > proof/Whitefoot/A.B.lean
run_driver corrected
if ! built failed 'Whitefoot\.OpRows' || built failed-again 'Whitefoot\.OpRows' || built corrected 'Whitefoot\.OpRows' \
    || ! built corrected 'Whitefoot\.«A\.B»' || ! built corrected Whitefoot || built corrected 'Whitefoot\.Keep' \
    || ! grep '^proof-check: 2 of [0-9]* modules to rebuild (2 changed ' "$work/corrected.log"; then
    echo "test-proof-cache: the build from a failed build's directory did not build the failed module and its importer alone" >&2
    cat "$work/failed.log" "$work/failed-again.log" "$work/corrected.log" >&2
    exit 1
fi

# Use the actual lakefile. Change only an included file after a successful
# build. Both the reader and its importer must see the new bytes.
mkdir -p "$work/inputs/proof/Fixtures/RunLengths"
cd "$work/inputs/proof"
cp "$scripts"/../proof/{lakefile.lean,lean-toolchain} .
input=Fixtures/RunLengths/06-up-to-len-A.wf
echo "proof/$input StateJudgmentsTesting" > fixture-inputs
echo 'def captured := include_str "RunLengths/06-up-to-len-A.wf"' > Fixtures/StateJudgmentsTesting.lean
printf 'import Fixtures.StateJudgmentsTesting\n#guard captured == "old"\n' > Fixtures.lean
printf old > "$input"
lake build +Fixtures
(cd .. && perl "$scripts/proof-sources.pl" record)
printf new > "$input"
(cd .. && perl "$scripts/proof-sources.pl" classify plan) | grep '^2 1 2 '
if lake build +Fixtures > "$work/changed" 2>&1 || ! grep -q '^error: .*Fixtures.lean:' "$work/changed"; then
    cat "$work/changed" >&2
    echo 'test-proof-cache: the importer did not see the changed input' >&2
    exit 1
fi

# Restore a build with an embedded library interface. The production
# importer must see new bytes even though no Lean source changed.
mkdir -p "$work/interfaces"/{proof/Whitefoot/ReadProgram,lib/std/time}
cd "$work/interfaces/proof"
cp "$scripts"/../proof/{lakefile.lean,lean-toolchain} .
echo 'lib/std/time/module.wfm Whitefoot/ReadProgram/StandardInterfaces' > fixture-inputs
echo 'def face := include_str "../../../lib/std/time/module.wfm"' > Whitefoot/ReadProgram/StandardInterfaces.lean
printf 'import Whitefoot.ReadProgram.StandardInterfaces\n#guard face == "old"\n' > Whitefoot/Hosts.lean
printf old > ../lib/std/time/module.wfm
lake build +Whitefoot.Hosts
mv .lake "$work/interface-build"
printf new > ../lib/std/time/module.wfm
mv "$work/interface-build" .lake
if lake build +Whitefoot.Hosts > "$work/interface-change" 2>&1 ||
    ! grep -q '^error: .*Hosts.lean:' "$work/interface-change"; then
    cat "$work/interface-change" >&2
    echo 'test-proof-cache: a restored importer missed the changed interface' >&2
    exit 1
fi
