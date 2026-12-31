#!/usr/bin/env bash
# Exercise the actual default checker on isolated, separately compiled roots.
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")/.." && pwd)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
cp "$root"/proof/{lean-toolchain,StandardAxioms.lean} "$scratch/"
cd "$scratch"
cat > lakefile.lean <<'EOF'
import Lake
open Lake DSL
package probe where
  leanOptions := #[⟨`autoImplicit, false⟩]
  weakLeanArgs := #["-j1"]
@[default_target]
lean_lib Whitefoot where
  roots := #[`Whitefoot, `Fixtures]
  precompileModules := true
@[default_target]
lean_lib StandardAxioms
EOF
build() {
    perl "$root/.github/run-check.pl" proof-build-unestimated lake build --wfail
}
reject() {
    local name
    if build > result 2>&1; then
        cat result
        echo "Unexpected success for $*"
        return 1
    fi
    cat result
    for name do grep -F "prohibited $name " result || return 1; done
}
cat > Whitefoot.lean <<'EOF'
namespace Probe
structure LastBinding where
  valid : Bool
  deriving DecidableEq
abbrev Digest := List LastBinding
structure Setting where
  History : Type
def st : Setting := ⟨Digest⟩
instance good : DecidableEq st.History := inferInstanceAs (DecidableEq Digest)
abbrev Alias := Nat
local instance viaEq : DecidableEq Alias := inferInstanceAs (DecidableEq Nat)
structure Custom (α : Type) where
  item : α
instance custom {α : Type} : BEq (Custom α) := ⟨fun _ _ => true⟩
local instance powForward : NatPow Int := inferInstanceAs (NatPow Int)
local instance dvdForward : Dvd Alias := inferInstanceAs (Dvd Nat)
local instance monadForward : Monad Option := inferInstanceAs (Monad Option)
local instance setoidForward : Setoid (List Nat) := inferInstanceAs (Setoid (List Nat))
abbrev Opt (α : Type) := Option α
abbrev Same (α : Type) := α
abbrev Reads := StateT Nat (Except String)
local instance optForward : Monad Opt := inferInstanceAs (Monad Option)
local instance exceptForward : Monad (Except Nat) := inferInstanceAs (Monad (Except Nat))
local instance stateForward : Monad (StateM Nat) := inferInstanceAs (Monad (StateM Nat))
local instance readsForward : Monad Reads := inferInstanceAs (Monad (StateT Nat (Except String)))
local instance exceptTForward : Monad (ExceptT Nat Id) := inferInstanceAs (Monad (ExceptT Nat Id))
local instance truthForward : CoeSort Bool Prop := inferInstanceAs (CoeSort Bool Prop)
instance : Coe Bool LastBinding := ⟨fun b => ⟨b⟩⟩
instance : CoeSort LastBinding Prop := ⟨fun b => b.valid = true⟩
local instance idForward : Monad Id := inferInstanceAs (Monad Id)
instance : NatPow LastBinding := ⟨fun a _ => a⟩
instance : Monad Custom where
  pure a := ⟨a⟩
  bind x f := f x.item
class PointReading (α : Type) where
  point : α
instance : PointReading Nat := ⟨0⟩
inductive Ready : Prop where
  | ready
instance : Decidable Ready := .isTrue .ready
-- A type nested in a list needs its decision written out. Lean equates it
-- with the standard decision by a theorem, not by unfolding.
inductive Tree where
  | node : List Tree → Tree
mutual
def Tree.decEq : (a b : Tree) → Decidable (a = b)
  | .node xs, .node ys =>
    match Tree.decEqList xs ys with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (fun e => h (Tree.node.inj e))
def Tree.decEqList : (a b : List Tree) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun e => nomatch e)
  | _ :: _, [] => isFalse (fun e => nomatch e)
  | a :: as, b :: bs =>
    match Tree.decEq a b with
    | isFalse h => isFalse (fun e => h (List.cons.inj e).1)
    | isTrue h =>
      match Tree.decEqList as bs with
      | isTrue k => isTrue (by rw [h, k])
      | isFalse k => isFalse (fun e => k (List.cons.inj e).2)
end
instance : DecidableEq Tree := Tree.decEq
abbrev Equality := DecidableEq Alias
local instance (priority := high) customEq : Equality := fun a b =>
  match Nat.decEq b a with
  | .isTrue h => .isTrue h.symm
  | .isFalse h => .isFalse (fun k => h k.symm)
theorem sameList : Tree.decEqList = (inferInstance : DecidableEq (List Tree)) :=
  funext fun _ => funext fun _ => Subsingleton.elim _ _
theorem sameNat : customEq = instDecidableEqNat :=
  funext fun _ => funext fun _ => Subsingleton.elim _ _
theorem normal : 0 + 1 = (1 : Nat) := rfl
end Probe
EOF
echo 'def ordinary := (1 : Nat)' > Fixtures.lean
build
echo 'theorem impossible : (0 : Nat) = 1 := rfl' > Ordinary.lean
if perl "$root/.github/run-check.pl" proof-build-unestimated lake env lean Ordinary.lean >ordinary.log 2>&1; then exit 1; fi
grep 'Ordinary.lean:.*error:' ordinary.log
cat >> Whitefoot.lean <<'EOF'
section
local instance (priority := high) crookedOne : OfNat Nat 1 := ⟨Nat.zero⟩
theorem altered : (0 : Nat) = 1 := rfl
end
#print axioms altered
EOF
failed=0
reject 'Whitefoot crookedOne OfNat on Nat' || failed=1
grep 'does not depend on any axioms' result || failed=1
cat > Whitefoot.lean <<'EOF'
namespace Probe
section
local instance unused : BEq Bool := ⟨fun _ _ => true⟩
end
scoped instance scopedInt : Add Int := ⟨fun a _ => a⟩
section
local instance (priority := high) generic {α : Type} : BEq α := ⟨fun _ _ => true⟩
theorem altered : ((0 : Nat) == 1) = true := rfl
end
end Probe
EOF
cat > Fixtures.lean <<'EOF'
namespace Other
structure Box where
  carrier : Type
def pick : Box := ⟨Nat⟩
abbrev Alias := pick.carrier
abbrev Op := Add Alias
abbrev indirect : Op := ⟨fun a _ => a⟩
section
attribute [local instance] indirect
end
structure Wrapped where
  op : BEq Nat
def wrapped : Wrapped := ⟨⟨fun _ _ => true⟩⟩
local instance (priority := high) projected : BEq Nat := wrapped.op
local instance nested : BEq (List Nat) := inferInstanceAs (BEq (List Nat))
local instance : BEq (List String) := ⟨fun _ _ => true⟩
local instance het : HAdd Box Nat Box := ⟨fun a _ => a⟩
instance (priority := high) globalBad : BEq Bool := ⟨fun _ _ => false⟩
instance (priority := low) alsoBad : BEq Bool := ⟨fun _ _ => false⟩
-- A decision follows its relation, so the relation must be the one rejected.
section
local instance (priority := high) customLt : LT Nat := ⟨fun _ _ => True⟩
def decideLt (a b : Nat) : Decidable (a < b) := .isTrue trivial
end
section
local instance (priority := high) customLe : LE Nat := ⟨fun _ _ => True⟩
def decideLe (a b : Nat) : Decidable (a ≤ b) := .isTrue trivial
end
section
local instance (priority := high) customDvd : Dvd Nat := ⟨fun _ _ => True⟩
def decideDvd (a b : Nat) : Decidable (a ∣ b) := .isTrue trivial
end
section
local instance customUnit : Ord Unit := ⟨fun _ _ => .lt⟩
local instance customPow : NatPow Int := ⟨fun _ _ => 0⟩
local instance customSetoid : Setoid (List Nat) :=
  ⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩⟩
local instance customBind : Bind Option := ⟨fun _ _ => none⟩
abbrev Opt (α : Type) := Option α
abbrev Same (α : Type) := α
local instance viaAlias : Bind Opt := ⟨fun _ _ => none⟩
local instance viaLambda : Functor (fun α : Type => List α) := ⟨fun _ _ => [], fun _ _ => []⟩
local instance viaArgument : Pure (fun α : Type => Option (Same α)) := ⟨fun _ => none⟩
local instance customExcept : Bind (Except Nat) := ⟨fun _ _ => .error 0⟩
local instance customState : Bind (StateM Nat) := ⟨fun x f s => f (x s).1 (x (x s).2).2⟩
local instance customStateT : Bind (StateT Nat (Except String)) := ⟨fun _ _ _ => .error "no"⟩
local instance customExceptT : Bind (ExceptT Nat Id) := ⟨fun _ _ => .error 0⟩
local instance customId : BEq (Id Nat) := ⟨fun _ _ => true⟩
local instance customBacktrack : EStateM.Backtrackable Unit Nat := ⟨fun _ => (), fun s _ => s + 1⟩
section
local instance (priority := high) customSort : CoeSort Bool Prop := ⟨fun _ => True⟩
theorem viaSort : (false : Bool) := trivial
end
section
local instance (priority := high) customTruth : Coe Bool Prop := ⟨fun _ => True⟩
end
local instance customFun : CoeFun Nat fun _ => Nat → Nat := ⟨fun _ _ => 0⟩
local instance customThunk : BEq (Thunk Nat) := ⟨fun _ _ => true⟩
local instance customOrder : Std.PreorderPackage Bool where
  le _ _ := True
  lt _ _ := False
  beq _ _ := true
  lt_iff _ _ := ⟨False.elim, fun h => h.2 trivial⟩
  beq_iff_le_and_ge _ _ := ⟨fun _ => ⟨trivial, trivial⟩, fun _ => rfl⟩
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial
  decidableLE _ _ := .isTrue trivial
  decidableLT _ _ := .isFalse id
end
end Other
EOF
cat >> StandardAxioms.lean <<'EOF'

run_cmd do
  liftTermElabM do
    let chosen ← Lean.Meta.synthInstance (← Lean.Meta.mkAppM ``BEq #[mkConst ``Bool])
    logInfo m!"restored instance {chosen}"
    unless chosen.isConstOf ``Other.globalBad do throwError "registry not restored"
EOF
reject 'Whitefoot Probe.unused' 'Whitefoot Probe.scopedInt' 'Whitefoot Probe.generic' \
    'Fixtures Other.indirect' 'Fixtures Other.Wrapped.op' 'Fixtures Other.projected' \
    'Fixtures Other.nested' 'Fixtures Other.instBEqListString_fixtures BEq on List String' \
    'Fixtures Other.het HAdd on Nat' 'Fixtures Other.globalBad' 'Fixtures Other.alsoBad' \
    'Fixtures Other.customLt LT on Nat' 'Fixtures Other.customLe LE on Nat' 'Fixtures Other.customDvd Dvd on Nat' \
    'Fixtures Other.customUnit Ord on Unit' 'Fixtures Other.customPow NatPow on Int' 'Fixtures Other.customSetoid Setoid on List Nat' \
    'Fixtures Other.viaAlias Bind on Option' 'Fixtures Other.viaLambda Functor on List' 'Fixtures Other.viaArgument Pure on Option' \
    'Fixtures Other.customExcept Bind on Except Nat' 'Fixtures Other.customState Bind on StateM Nat' \
    'Fixtures Other.customStateT Bind on StateT Nat (Except String)' 'Fixtures Other.customExceptT Bind on ExceptT Nat Id' \
    'Fixtures Other.customId BEq on Id Nat' 'Fixtures Other.customThunk BEq on Thunk Nat' \
    'Fixtures Other.customSort CoeSort on Bool' 'Fixtures Other.customTruth Coe on Bool' 'Fixtures Other.customFun CoeFun on Nat' \
    'Fixtures Other.customBacktrack EStateM.Backtrackable on Nat' \
    'Fixtures Other.customBind Bind on Option' 'Fixtures Other.customOrder Std.PreorderPackage on Bool' || failed=1
grep -F 'restored instance Other.globalBad' result || failed=1
if grep -F 'registry not restored' result; then exit 1; fi
echo 'axiom unsupported : False' > Whitefoot.lean
echo 'def ordinary := (1 : Nat)' > Fixtures.lean
sed -i.bak '/^run_cmd do/,$d' StandardAxioms.lean
if build > result 2>&1; then cat result; exit 1; fi
grep -F 'unsupported depends on [unsupported]' result || { cat result; exit 1; }
exit "$failed"
