import Fixtures.CallPremises
import Fixtures.FragmentRelations
import Fixtures.OwnWrites

/-!
# Exchange walks and the type needed at a crossed write [OP-11]
-/

namespace ExchangeWalks

open Kernel RelProbe StateProbe StateCounter.CallPremises
open StateCounter.CallValues (slots unitTy)

def operand (name index : String) : Tree :=
  .node "fieldinit" [wordLeaf name, wordLeaf ":",
    .node "atom" [.node "borrow_expr" [wordLeaf "&", element index]]]

def expr : Tree :=
  .node "expr" [.node "call" [.node "callee" [wordLeaf "swap"],
    .node "fieldinit_list" [operand "first" "i", operand "second" "j"]]]

def row : Row Unit :=
  withExpr { Fixture.params with callee := fun _ _ => .exchange } { aliases := [], fns := [] }
    act0 [("p", "p"), ("i", "i"), ("j", "j")] 20 expr fun h =>
      match h with
      | .owned w => .finish (.ret [w])
      | _ => .outside "the exchange returned a reference"

def slot (i : Nat) : Place := { pl "xs" with path := Layout.slotPath i }

def expected (i j : Nat) : List Access :=
  [pl "p", pl "i", pl "p", pl "j", slot i, slot j].map (fun p => { kind := .read, place := p }) ++
    [slot i, slot j].map (fun p => { kind := .write, place := p })

/-- Compare the machine's result to the symbolic exchange and the hand-written
window. A read or write of the same place twice still records two accesses. -/
def agrees (i j : Nat) (events : List Access) (values : List Int) : Bool :=
  let initial := (exchanging i j).2.1.store.beginActivation act0
  match execRow {} row initial [] with
  | .ok final records (.ret [.unit]) =>
    let result := final.get? (pl "xs")
    records.length == events.length && RowEvent.accesses records == events &&
      result == some (.owned (slots values 4)) && result == exchanged i j
  | _ => false

#guard agrees 0 2 (expected 0 2) [9, 8, 7]
#guard agrees 1 1 (expected 1 1) [7, 8, 9]
-- Reading the first slot after writing it would put 9 in both slots.
#guard !agrees 0 2 (expected 0 2) [9, 8, 9]
#guard !agrees 0 2 ((expected 0 2).take 5 ++ [⟨.write, slot 0, false, false⟩,
  ⟨.read, slot 2, false, false⟩, ⟨.write, slot 2, false, false⟩]) [9, 8, 7]

def stopped (i j : Int) : Bool :=
  match execRow {} row ((exchanging i j).2.1.store.beginActivation act0) [] with
  | .stuck why => why == "a read of a place that does not exist, holds no value or does not admit it" &&
      (exchanged i j).isNone
  | _ => false

#guard stopped 3 0 && stopped 0 3

/-! ## Formation and write typing

This tests the local implication from formation to write typing, without
assuming that a source with unequal operand types passes OP-11. -/

def writes : List (String × RowRegion) := [("a", { path := [] }), ("b", { path := [] })]

def referent (x : String) : Tree :=
  .node "place" [.node "pbase" [wordLeaf x], .node "psuffix" [wordLeaf "^"]]

def crossed (other : T) : Option (Bool × Bool × Bool) := do
  let rd : ActReads (OwnWrites.rows [] writes) :=
    { names := [("a", "a"), ("b", "b")], referent := fun r => some (referentName r),
      litTy := fun _ => some unitTy, exprTy := fun _ => none }
  let (acts, _) ← exchangeActs rd 20 "value" (referent "a") (referent "b")
  let initial := OwnWrites.body [] writes u64 other
  let before := initial.applyAll (acts.take 4)
  let first ← acts[4]?
  let .through ref path (.value x) _ := first | none
  let .through ref' path' (.value y) _ ← acts[5]? | none
  let after := before.perform first
  let fits := fun (st : State (OwnWrites.rows [] writes)) (r : String) (p : SPath) (v : String) =>
    let dest := ((st.tyOf (st.canon r)).bind (OwnWrites.rows [] writes).referent).bind (pathTy (OwnWrites.rows [] writes) · p)
    dest.isSome && (st.tyOf (st.canon v)).isSome &&
      OwnWrites.WrittenType.sameTyped dest (st.tyOf (st.canon v))
  return (initial.WellFormed && initial.actsFormed acts, fits before ref path x, fits after ref' path' y)

#guard crossed u64 == some (true, true, true)
#guard crossed T.bool == some (true, false, false)

end ExchangeWalks
