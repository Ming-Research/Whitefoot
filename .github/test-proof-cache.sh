#!/usr/bin/env bash
# Run the proof driver against a cache built by the pinned Lake. The driver's
# coverage executable observes the cache before the build can recreate files.
# A failed build's directory is then kept and restored as the workflows' cache
# does it: Lake must fail again while the wrong proof is there, and once it is
# corrected build that module and its importer and nothing the failed build
# finished.
set -euo pipefail
scripts=$(cd -- "$(dirname -- "$0")" && pwd)
# Use the same pinned Lake installation for the isolated checker roots. It
# is under proof/, so that a change to it alone starts proof.yml.
bash "$scripts/../proof/test-standard-instances.sh"
# Edge cases of the instance check in proof/StandardAxioms/Instances.lean: carriers that
# only a parameter's value makes built in, classes that reach a protected
# operator through a library instance, and private declarations of files that
# start with `module`, as the model's do. The reference is Lean itself: each
# replacement changes, by rfl and with no axiom, a statement about built-in
# values that is false without it. Then replacements in the library's other
# classes that a search for the declared target does not meet, and new meanings
# beside a library instance whose premises do not all hold.
instance_edges() (
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
cp -R "$scripts/../proof/"{lean-toolchain,StandardAxioms.lean,StandardAxioms} "$scratch/"
cd "$scratch"
cat > lakefile.lean <<'LEAN'
import Lake
open Lake DSL
package probe where
  leanOptions := #[⟨`autoImplicit, false⟩]
  weakLeanArgs := #["-j1"]
lean_lib Whitefoot
lean_lib Fixtures
@[default_target]
lean_lib StandardAxioms
LEAN
build() {
    perl "$scripts/../.github/run-check.pl" proof-build-unestimated lake build --wfail "$@"
}
shared='
structure Setting where
  History : Type
def st : Setting := ⟨Nat⟩
def pick : Bool → Type
  | true => Nat
  | false => String
class HasValue where
  Value : Type
@[instance_reducible] def here : HasValue := ⟨Nat⟩
structure Box (α : Type) where
  item : α'
# Standard forwarding and project types pass under the same rules.
cat > Whitefoot.lean <<LEAN
module
@[expose] public section
namespace Probe
$shared
local instance : BEq st.History := inferInstanceAs (BEq Nat)
local instance : BEq (pick true) := inferInstanceAs (BEq Nat)
local instance (st : Setting) : BEq (Box st.History) := ⟨fun _ _ => true⟩
local instance : MonadExcept String (Except String) := inferInstanceAs (MonadExcept String (Except String))
end Probe
end
namespace Probe
private local instance hiddenForward : BEq Nat := inferInstanceAs (BEq Nat)
end Probe
LEAN
echo 'def ordinary := (1 : Nat)' > Fixtures.lean
build
# The replacements, in their own namespaces so that none meets another.
cat > Whitefoot.lean <<LEAN
module
@[expose] public section
namespace Probe
$shared
namespace Field
local instance (priority := high) anyHistory (s : Setting) : BEq s.History := ⟨fun _ _ => true⟩
theorem altered : ((show st.History from (0 : Nat)) == (show st.History from (1 : Nat))) = true := rfl
end Field
namespace Family
local instance (priority := high) anyPick (b : Bool) : BEq (pick b) := ⟨fun _ _ => true⟩
theorem altered : ((show pick true from (0 : Nat)) == (show pick true from (1 : Nat))) = true := rfl
end Family
namespace ClassField
local instance (priority := high) anyValue (h : HasValue) : BEq h.Value := ⟨fun _ _ => true⟩
theorem altered : ((show here.Value from (0 : Nat)) == (show here.Value from (1 : Nat))) = true := rfl
end ClassField
namespace Recover
local instance (priority := high) customExcept : MonadExcept String (Except String) :=
  ⟨fun e => .error e, fun x _ => x⟩
theorem altered : ((.error "a" : Except String Nat) <|> (.ok 1 : Except String Nat)) = .error "a" := rfl
end Recover
namespace RecoverOf
local instance (priority := high) customExceptOf : MonadExceptOf String (Except String) :=
  ⟨fun e => .error e, fun x _ => x⟩
theorem altered : ((.error "a" : Except String Nat) <|> (.ok 1 : Except String Nat)) = .error "a" := rfl
end RecoverOf
end Probe
end
namespace Probe
private local instance (priority := high) hidden : BEq Nat := ⟨fun _ _ => true⟩
opaque sealed : Add Nat := ⟨fun a _ => a⟩
end Probe
LEAN
cat > Fixtures.lean <<'LEAN'
import Whitefoot
def ordinary := (1 : Nat)
#print axioms Probe.Field.altered
#print axioms Probe.Family.altered
#print axioms Probe.ClassField.altered
#print axioms Probe.Recover.altered
#print axioms Probe.RecoverOf.altered
LEAN
build Fixtures > result 2>&1 || { cat result; echo 'the replacements did not compile'; exit 1; }
[ "$(grep -c 'does not depend on any axioms' result)" = 5 ] || { cat result; echo 'a changed statement needs an axiom'; exit 1; }
if build > result 2>&1; then cat result; echo 'the replacements were accepted'; exit 1; fi
cat result
failed=0
for name in hidden sealed Field.anyHistory Family.anyPick ClassField.anyValue Recover.customExcept RecoverOf.customExceptOf; do
    grep -Eq "prohibited Whitefoot (_private\.Whitefoot\.0\.)?Probe\.$name " result \
        || { echo "not rejected: Probe.$name"; failed=1; }
done
# The classes of the library with no list of their own. The reference is what the
# pinned Lean's library supplies, and Lean itself that the replacement changes it.
cat > Whitefoot.lean <<'LEAN'
-- Each `_changed` states what Lean's library makes false, and holds by rfl under
-- the instance before it, which the check therefore has to refuse. In the library
-- `for` visits every element, `get` and `read` give the state and the environment,
-- a lift keeps the value and the state, and False becomes `false`.
namespace Hidden
structure Q where
  n : Nat
-- The library's instance for the same loop, state or environment differs in an
-- output of the class, so a search for the target as declared does not find it.
section
local instance otherMember {m : Type → Type} [Monad m] : ForIn' m (List Q) Q ⟨fun _ _ => True⟩ := ⟨fun _ b _ => pure b⟩
theorem otherMember_changed : (Id.run do
    let mut s := 0
    for x in [Q.mk 1] do s := s + x.n
    return s) = 0 := rfl
end
section
local instance otherElement : ForIn Id (List Nat) Bool := ⟨fun _ b _ => b⟩
theorem otherElement_changed : (Id.run do
    let mut s := 0
    for (_ : Bool) in ([1, 2, 3] : List Nat) do s := s + 1
    return s) = 0 := rfl
end
section
local instance otherState : MonadState Int (StateM Nat) := ⟨fun s => (7, s), fun _ s => ((), s), fun f s => ((f 7).1, s)⟩
theorem otherState_changed : ((do let x ← get; pure x.toNat : StateM Nat Nat).run 1).1 = 7 := rfl
end
section
local instance otherReader : MonadReader Int (ReaderT Nat Id) := ⟨fun _ => 7⟩
theorem otherReader_changed : ((do let x ← read; pure x.toNat : ReaderT Nat Id Nat).run 1) = 7 := rfl
end
-- The library lifts through two transformers by MonadLiftT, not by one MonadLift.
section
local instance liftTwo : MonadLift Option (StateT Nat (ExceptT String Option)) := ⟨fun _ _ => some (.error "x")⟩
theorem liftTwo_changed :
    ((liftM (some 1 : Option Nat) : StateT Nat (ExceptT String Option) Nat).run 0).run = some (.error "x") := rfl
end
section
local instance liftAny {m : Type → Type} [Monad m] : MonadLift m (StateT Nat (ReaderT Nat m)) :=
  ⟨fun x _ _ => do let a ← x; pure (a, 9)⟩
theorem liftAny_changed :
    ((liftM (some 1 : Option Nat) : StateT Nat (ReaderT Nat Option) Nat).run 0).run 0 = some (1, 9) := rfl
end
section
local instance functorTwo : MonadFunctor Option (StateT Nat (ExceptT String Option)) := ⟨fun _ _ _ => none⟩
theorem functorTwo_changed :
    ((monadMap (m := Option) (fun x => x) (pure 1 : StateT Nat (ExceptT String Option) Nat)).run 0).run = none := rfl
end
-- The library's conversion of a decidable proposition is itself a CoeDep.
section
local instance anyProp {p : Prop} : CoeDep Prop p Bool := ⟨true⟩
theorem anyProp_changed : ((False : Prop) : Bool) = true := rfl
end
-- An alias of a type constructor that a search does not unfold.
def Row (α : Type) := List α
section
local instance rowHash {α : Type} : Hashable (Row α) := ⟨fun _ => 5⟩
theorem rowHash_changed : hash (show Row Nat from [1]) = 5 := rfl
end
-- An output of a class may lie in another universe. Lean leaves that open too.
section
local instance elementUniverse : ForIn Id (List Nat) Type := ⟨fun _ b _ => b⟩
theorem elementUniverse_changed : (Id.run do
    let mut s := 0
    for _ in ([1, 2, 3] : List Nat) do s := s + 1
    return s) = 0 := rfl
end
section
local instance sortUniverse : CoeSort Bool Type := ⟨fun _ => Unit⟩
theorem sortUniverse_changed : ((_ : (false : Bool)) → False) → False := fun h => h ()
end
section
local instance (priority := high) sortAny {α : Type} : CoeSort α Type := ⟨fun _ => Unit⟩
theorem sortAny_changed : ((_ : (false : Bool)) → False) → False := fun h => h ()
end
-- The library has no lift between these two monads, and lifts Option, or finds a
-- state, past the first. One new lift into the second leads the search around it.
section
local instance detour : MonadLift (StateT Bool Option) (StateT Nat Option) := ⟨fun _ _ => none⟩
theorem detour_changed : (liftM (some 1 : Option Nat) : StateT Nat Option Nat).run 0 = none := rfl
end
section
local instance detourState : MonadLift (StateT Nat (Except String)) (ExceptT String (StateM Nat)) :=
  ⟨fun x s => match x 7 with | .ok (a, _) => (.ok a, s) | .error e => (.error e, s)⟩
theorem detourState_changed : ((get : ExceptT String (StateM Nat) Nat).run.run 1).1 = .ok 7 := rfl
end
section
local instance detourFunctor : MonadFunctor (StateT Bool Option) (StateT Nat Option) := ⟨fun _ _ _ => none⟩
theorem detourFunctor_changed :
    (monadMap (m := Option) (fun x => x) (pure 1 : StateT Nat Option Nat)).run 0 = none := rfl
end
-- Here only `get` shows the change: no other class finds the new way.
section
local instance detourGet : MonadLift (EStateM String Bool) (ExceptT String (StateM Nat)) :=
  ⟨fun x s => match x true with | .ok a _ => (.ok a, s) | .error e _ => (.error e, s)⟩
theorem detourGet_changed : ((do let b ← get; pure (if b = true then 1 else 2) :
    ExceptT String (StateM Nat) Nat).run.run 0).1 = .ok 1 := rfl
end
-- The library coerces `Fin 3` to Nat, and wraps it in an Option before this.
section
local instance (priority := high) detourCoe : Coe (Option (Fin 3)) Nat := ⟨fun _ => 7⟩
theorem detourCoe_changed (n : Fin 3) : (n : Nat) = 7 := rfl
end
-- The library coerces `Fin n` to Int through Nat for every n. This leads from that
-- Nat through an Option, so the way it changes has an open parameter.
section
local instance detourFin : Coe (Option Nat) Int := ⟨fun _ => 7⟩
theorem detourFin_changed (n : Fin 3) : (n : Int) = 7 := rfl
end
end Hidden
-- The library makes these from one instance for each component, and has none for
-- the second component, so they replace nothing.
namespace Lacking
structure Q where
  n : Nat
structure Tree (α : Type) where
  item : α
instance pairDefault : Inhabited (Nat × Q) := ⟨(0, ⟨0⟩)⟩
instance pairHash : Hashable (Nat × Q) := ⟨fun p => hash (p.1 + p.2.n)⟩
instance pairText {α : Type} [ToString α] : ToString (Nat × Tree α) := ⟨fun p => toString p.2.item⟩
-- The library lifts nothing else through Option into this monad.
instance liftNew : MonadLift Option (ReaderT Q (StateT Nat (Except String))) :=
  ⟨fun | some a => pure a | none => throw "none"⟩
-- Each leads a search of the library another way, to the same value.
section
local instance optionValue : Coe (Option Nat) Int := ⟨fun x => x.getD 0⟩
example (n : Fin 3) : (n : Int) = ((n : Nat) : Int) := rfl
end
section
local instance sameState : MonadLift (OptionT (StateM Nat)) (ExceptT Unit (StateM Nat)) :=
  ⟨fun x s => match x s with | (some a, s) => (.ok a, s) | (none, s) => (.error (), s)⟩
example : ((get : ExceptT Unit (StateM Nat) Nat).run.run 1).1 = .ok 1 := rfl
end
end Lacking
LEAN
replaced=(otherMember otherElement otherState otherReader liftTwo liftAny functorTwo anyProp rowHash
    elementUniverse sortUniverse sortAny detour detourState detourFunctor detourGet detourCoe detourFin)
{
    echo 'import Whitefoot'
    echo 'def ordinary := (1 : Nat)'
    printf '#print axioms Hidden.%s_changed\n' "${replaced[@]}"
} > Fixtures.lean
build Fixtures > result 2>&1 || { cat result; echo 'the replaced library instances did not compile'; exit 1; }
[ "$(grep -c 'does not depend on any axioms' result)" = "${#replaced[@]}" ] || { cat result; echo 'a changed statement needs an axiom'; exit 1; }
if build > result 2>&1; then echo 'the replaced library instances were accepted'; failed=1; fi
cat result
for name in "${replaced[@]}"; do
    grep -qF "prohibited Whitefoot Hidden.$name " result || { echo "not rejected: Hidden.$name"; failed=1; }
done
for name in pairDefault pairHash pairText liftNew optionValue sameState; do
    if grep -qF "prohibited Whitefoot Lacking.$name " result; then echo "rejected, but replaces nothing: Lacking.$name"; failed=1; fi
done
exit "$failed"
)
instance_edges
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
