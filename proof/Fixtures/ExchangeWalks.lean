import Whitefoot.DescribeProof.Expressions.ExchangeTypes
import Fixtures.CallPremises
import Fixtures.FragmentRelations
import Fixtures.OwnWrites
import Whitefoot.StateTypesProof

/-!
# Exchange walks and the type needed at a crossed write [OP-11]
-/

namespace ExchangeWalks

open Kernel RelProbe StateProbe StateCounter.CallPremises
open StateCounter.CallValues (slots unitTy)

/-- The types of the two places of each exchange, each asked of the other. The
library proves them one from the exchange's own event and takes no equation.
These list what the source's typing says of the two arguments. -/
def exchangeEquations {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) :
    List (Option σ.Ty × Option σ.Ty) :=
  (typedExprs f).flatMap fun (pos, e) =>
    match e.kids with
    | [.node "call" ck] =>
      match resolveCall prm src (.node "call" ck) with
      | .exchange =>
        match callArgs ck with
        | [(_, a), (_, b)] =>
          let x := exchangedTy sp f pos a
          let y := exchangedTy sp f pos b
          [(x, y), (y, x)]
        | _ => []
      | _ => []
    | _ => []

def operand (name index : String) : Tree :=
  .node "fieldinit" [wordLeaf name, wordLeaf ":",
    .node "atom" [.node "borrow_expr" [wordLeaf "&", element index]]]

def expr : Tree :=
  .node "expr" [.node "call" [.node "callee" [wordLeaf "swap"],
    .node "fieldinit_list" [operand "first" "i", operand "second" "j"]]]

def row : Row Unit :=
  withExpr Fixture.params { aliases := [], fns := [] }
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

/-- Both slots exist. A missing index stops the walk while resolving
the corresponding operand, before the exchange can read the slots. -/
def missingIndex (name : String) : Bool :=
  let initial := (exchanging 0 2).2.1.store.beginActivation act0
  match execRow {} row (initial.setRoot (pl name).root none) [] with
  | .stuck why => why == "a read of a place that does not exist, holds no value or does not admit it"
  | _ => false

#guard missingIndex "i" && missingIndex "j"
#guard !missingIndex "unused"

/-! ## Taking a whole binding during the second walk

This exercises the model's operand grammar. OWN-16 does not admit
an explicit move on a copy index in an accepted source program. -/

private def movingElement : Tree :=
  .node "place" [.node "pbase" [wordLeaf "p"], .node "psuffix" [wordLeaf "^"],
    .node "psuffix" [wordLeaf "[", moveOf "j", wordLeaf "]"]]

private def consumingWalk (want : Place) : Bool := Id.run do
  let rd : ActReads (elements true) :=
    { names := [("p", "p"), ("i", "i"), ("j", "j")], referent := fun r => if r == "p" then some "p^" else none,
      litTy := fun _ => some unitTy, exprTy := fun _ => none }
  let some (as, l) := placeActs rd "left" 20 (element "i") | return false
  let some (bs, _) := placeActs rd "right" 20 movingElement | return false
  let some ref := l.through | return false
  let some (.write "j" [] .consumed _) := bs.getLast? | return false
  let (st, a, v) := exchanging 0 2
  let first := st.applyAll as
  let last := first.applyAll bs
  let some store := a.store.put (pl "j") none | return false
  let atSlot := fun (state : State (elements true)) (s : Store) => Id.run do
    let [t] := state.targetsOf state.nodes.length ref | return false
    return throughPlace (elements true) state v s ref t l.path == some want &&
      s.get? want == some (.owned (u 7))
  return st.actsFormed (as ++ bs) && atSlot first a.store && atSlot last store &&
    first.rootVer "j" != last.rootVer "j" && (store.get? (pl "j")).isNone

#guard consumingWalk (slot 0)
#guard !consumingWalk (slot 2)
#guard !consumingWalk (pl "j")

/-- Local translation only. The same syntax is an ordinary place
when the base has no descriptor. Compare both operand positions
with a plain binding on the other side. -/
private def descriptorOperand (sel : RunSelector) (enabled : Bool) : Bool × Bool × Bool :=
  let base := [Tree.node "pbase" [wordLeaf "p"], .node "psuffix" [wordLeaf "^"]]
  let field := fun x => Tree.node "psuffix" [wordLeaf ".", wordLeaf x]
  let index := Tree.node "psuffix" [wordLeaf "[", .node "atom" [.node "place" [.node "pbase" [wordLeaf "i"]]],
    wordLeaf "]"]
  let candidate := Tree.node "place" (base ++ match sel with
    | .all => [field "all"]
    | .segment => [index]
    | .page _ => [field "pages", index])
  let plain := Tree.node "place" [.node "pbase" [wordLeaf "j"]]
  let cells : SelectorCells := match sel with
    | .page n => ⟨false, n, ⟨true, false, fun _ _ i => i⟩⟩
    | _ => ⟨true, 0, ⟨true, false, fun _ _ i => i⟩⟩
  let rd : ActReads (elements true) :=
    { names := [("p", "p"), ("i", "i"), ("j", "j")], referent := fun r => if r == "p" then some "p^" else none,
      litTy := fun _ => some unitTy, exprTy := fun _ => none,
      storage := fun t => if enabled && t.kids.length == base.length then some cells else none }
  let translates := fun a b => (exchangeActs rd 20 "value" a b).isSome
  ((rd.descriptorFor candidate).any (fun d => d.selector == sel),
    translates candidate plain, translates plain candidate)

#guard [RunSelector.segment, .all, .page 4].all fun sel =>
  descriptorOperand sel false == (false, true, true)

#guard descriptorOperand .segment true == (true, false, false)
#guard descriptorOperand .all true == (true, false, false)
#guard descriptorOperand (.page 4) true == (true, false, false)

/-- The range can be held by p or selected by p^.all. In both cases
the final subscript selects one element. Check the actual read and
write paths, including the name of the offset evaluated once.
`second` puts the element on the other side of the same exchange. -/
private def rangeElement (allElements second : Bool) : Bool := Id.run do
  let base := (element "i").kids.dropLast
  let field := Tree.node "psuffix" [wordLeaf ".", wordLeaf "all"]
  let run := Tree.node "place" (base ++ if allElements then [field] else [])
  let some index := (element "i").kids.getLast? | return false
  let target := Tree.node "place" (run.kids ++ [index])
  let rd : ActReads (elements true) :=
    { names := [("p", "p"), ("i", "i"), ("j", "j")],
      place := fun _ => some { root := "xs", run := !allElements, elements := !allElements },
      litTy := fun _ => some unitTy, exprTy := fun _ => none,
      storage := fun t => if allElements && t.kids.length == base.length then
        some ⟨true, 0, ⟨true, false, fun _ _ i => i⟩⟩ else none }
  let plain := Tree.node "place" [.node "pbase" [wordLeaf "j"]]
  let expected := fun (offset : String) =>
    (if allElements then [SStep.field "all"] else []) ++ [.index offset]
  let ranged := (rd.descriptorFor run).isSome == allElements
  if second then
    let some ([.read ref "p" [], .read offset "i" [], .read x "j" [], .readThrough y r path,
        .write "j" [] (.value right) _, .through w dest (.value left) _, .lit "value" .unit _], "value") :=
      exchangeActs rd 20 "value" plain target | return false
    return ranged && ref == r && ref == w && path == expected offset && dest == expected offset &&
      x == "value operand 0" && y == "value operand 1" && right == y && left == x
  let some ([.read ref "p" [], .read offset "i" [], .readThrough x r path, .read y "j" [],
      .through w dest (.value right) _, .write "j" [] (.value left) _, .lit "value" .unit _], "value") :=
    exchangeActs rd 20 "value" target plain | return false
  return ranged && ref == r && ref == w && path == expected offset && dest == expected offset &&
    x == "value operand 0" && y == "value operand 1" && right == y && left == x

#guard [false, true].all fun second => rangeElement false second && rangeElement true second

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

-- At the store level an absent place can acquire a value. The
-- temporary proof must account for descendants of the first write.
private def filledBelow (q : Place) : Bool := Id.run do
  let s := (exchanging 0 2).2.1.store.beginActivation act0
  let p := pl "i"
  let some t := s.put p (some (.owned (.agg false 1 (.full (.int 64 false 7) .nil)))) | return false
  return (s.get? p).isSome && (s.get? q).isNone && (t.get? q).isSome

#guard filledBelow ((pl "i").below [0])
#guard !filledBelow ((pl "j").below [0])
#guard !filledBelow (pl "i")

/-! ## The type equations at the written exchange -/

def argument (x : String) (borrow : Bool) : Tree :=
  let p := Tree.node "place" [.node "pbase" [wordLeaf x]]
  .node "atom" [if borrow then .node "borrow_expr" [wordLeaf "&", p] else p]

def call (borrow : Bool) : Tree :=
  .node "call" [.node "callee" [wordLeaf "swap"],
    .node "fieldinit_list" [.node "fieldinit" [wordLeaf "first", wordLeaf ":", argument "a" borrow],
      .node "fieldinit" [wordLeaf "second", wordLeaf ":", argument "b" borrow]]]

/-- Vary only the type read for the second operand. For indexed places
the two operands differ in their offsets alone. -/
def passes (c : Tree) (left right : Option T) : Bool :=
  let f : SourceFn := { name := "test", params := [], results := [], body := [.node "expr_stmt" [c]] }
  let src : Source := { aliases := [], fns := [f] }
  let sp : SourceStateParams (OwnWrites.rows [] writes) := {
    entry := fun _ => none, declared := fun _ => none, litTy := fun _ => none
    exprTy := fun _ _ e =>
      let ty := if e.tokens.any (fun t => t.text == "b" || t.text == "j") then right else left
      if (borrowedOutright e).isSome || (c.tokens.all fun t => t.text != "&")
        then ty.map T.ref else ty
    refOf := fun t => some (T.ref t), stateOf := fun _ => none
    headerInvariants := fun _ _ => [], localInvariant := fun _ _ => none
    separation := fun _ _ => none, rowReading := fun _ _ _ => none }
  fixesB (σ := OwnWrites.rows [] writes) (passedEquations Fixture.params sp src f ++ exchangeEquations Fixture.params sp src f)

def examples : List Tree := [call true, call false] ++ expr.kids

#guard examples.all fun c => passes c (some u64) (some u64)
#guard examples.all fun c => !passes c (some u64) (some T.bool)
#guard examples.all fun c => !passes c none (some u64) && !passes c (some u64) none

end ExchangeWalks
