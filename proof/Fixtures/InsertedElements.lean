import Fixtures.Calls
import Fixtures.StatementInstances
import Fixtures.SuppliedCallConditions

/-!
# A reference to a payload of an element that `insert_at` moves

A table row gives a window at the operands of the state's version, and a version may
differ from the store at elements the state does not observe. `leadsBelow` (`StateCode.lean`)
asks that the window given still leads to each place a valid reference holds below it.
In the programs here the elements are `Option<u8>`, `p` is a reference to the payload of
one, and `insert_at` is called while `p` is in scope. Each program is linked with the
library's definition and run. The history, the two stores and the state are those of its
run at the call. What is read of each call:

- whether `e`, a reference to the element, and `p` are valid before and after it [REF-2];
- the tag of one slot in the state's version, in the store before and after the call, and
  in the window the row gives at the version;
- `rowAgrees`, and `leadsBelow` with the history after the call and with the one before
  it, by which a reference the call ended would still count as valid.

`insert_at` moves an element by writing its slot whole, which ends each reference below
the slot. A valid `p` is therefore below an element that has not moved.
-/

namespace InsertedElements

open Kernel Kernel.Prelude Fixture CallForms CallFormsTesting SuppliedCallStates SuppliedCallConditions
open StatementInstances (takeActs renewed atPoint)

private def u8 : Ty := .int 8 false
private def opt : Ty := optional u8
private def slots : Ty := Ty.prelude "Slots" [opt] [.lit 3]

/-! ## The programs -/

private def matched (index : String) (before : List String := []) : List String :=
  ["  match e^ {", "    Some(value: p) => {"] ++ before ++ [index, "      let k = 0_u8;", "    }", "    None() => {", "    }", "  }"]

private def insert (window index value : String) : String :=
  s!"      insert_at(window: {window}, index: {index}_u64, value: {value});"

/-- `let` of each element, in order, placed in the window `w`. -/
private def filled (elements : List String) : List String :=
  ["  let w = slots_new::<Option<u8>, 3>();"] ++ elements.zipIdx.flatMap fun (e, i) =>
    [s!"  let a{i} = {e};", s!"  place_back(window: &w, value: a{i});"]

private def some_ (n : Nat) : String := s!"Some<u8>(value: {n}_u8)"
private def none_ : String := "None<u8>()"

/-- A program over the elements `xs`. `shift` is a function that takes the window by
reference, and `body` is `main` after the window is filled. -/
private def program (what : String) (xs : List String) (shift body : List String) (written : List String := []) : Prog :=
  let owned := fun (names : List String) (t : Ty) => names.map (·, MT.owned t)
  let refs := fun (names : List String) (t : Ty) => names.map (·, MT.ref (.one t))
  let made : List Pick := ("slots_new", [opt], [.lit 3]) :: xs.map fun _ => ("place_back", [slots, opt], [])
  let inserted : Pick := ("insert_at", [slots, opt], [])
  { what, env := ends 0 3
    text := FirstCaseCorners.textOf (shift ++ mainOf (filled xs ++ body ++ [exits "3_u8"]))
    picks := if shift.isEmpty then made ++ [inserted] else inserted :: made
    tys := owned ["w"] slots ++ owned ["a0", "a1", "b", "v", "s"] opt ++ owned ["k"] u8 ++ refs ["x", "r"] slots ++
      refs ["e"] opt ++ refs ["p"] u8
    through := [("shift", written)]
    spelled := [("Slots<Option<u8>,3>", slots), ("Option<u8>", opt), ("Some<u8>", opt), ("None<u8>", opt)] }

private def function (params row : String) (needs body : List String) : List String :=
  [s!"fn shift({params}, v: Option<u8>) -> done: unit {row} contract \{"] ++ needs ++ ["} {"] ++ body ++ ["  return unit;", "}", ""]

private def window : String := "&Slots<Option<u8>, 3>"
private def room (n : Nat) (r : String) : List String := [s!"  requires {n}_u64 < {r}^.len;", s!"  requires {r}^.len < {r}^.cap;"]

/-- The element is the owner's, and moves to slot 1. -/
def owner : Prog := program "the owner's window" [some_ 5] []
  (["  let b = None<u8>();", "  let e = &w[0_u64];"] ++ matched (insert "&w" "0" "b"))

/-- The element stands before the slot the value is inserted at. -/
def ahead : Prog := program "an element that does not move" [some_ 5] []
  (["  let b = None<u8>();", "  let e = &w[0_u64];"] ++ matched (insert "&w" "1" "b"))

/-- The window is a parameter's. -/
def parameter : Prog := program "a parameter's window" [some_ 5]
  (function s!"r: {window}" "writes(r)" (room 0 "r") (["  let e = &r^[0_u64];"] ++ matched (insert "r" "0" "v")))
  ["  let b = None<u8>();", "  shift(r: &w, v: b);"] ["r"]

/-- Two parameters at one window. A write through `x` replaces the element `at_` while `p` is
in scope, and the version of `r^` keeps the one before: `None`, where the store has `Some`. The
insertion at `index` moves that element. The program is not one to accept, as `shifted` says. -/
private def behind (what : String) (xs : List String) (payload at_ index : String) : Prog := program what xs
  (function s!"x: {window}, r: {window}" "writes(x), writes(r)" (room 1 "x" ++ room 1 "r")
    ([s!"  let e = &r^[{payload}_u64];"] ++
      matched (insert "r" index "v") ["      let s = Some<u8>(value: 9_u8);", s!"      set x^[{at_}_u64] = s;"]))
  ["  let b = None<u8>();", "  shift(x: &w, r: &w, v: b);"] ["x", "r"]

/-- The element that differs moves to the slot `p` was formed below. -/
def behindMoved : Prog := behind "an older version, whose element moves to the slot of the payload" [none_, some_ 7] "1" "0" "0"
/-- The element that differs moves away from beside the one `p` is below. -/
def behindBeside : Prog := behind "an older version beside a payload that stays" [some_ 7, none_] "0" "1" "1"

#eval report "a payload of an element" [owner, ahead, parameter]

/-! ## What the call leaves -/

/-- The tag of a slot in the version, in the store before and after the call, and in the
window given at the version. -/
structure SlotTags where
  version : Option Nat
  before : Option Nat
  after : Option Nat
  given : Option Nat
  deriving BEq, Repr

/-- What is seen of a call of `insert_at`. -/
structure Seen where
  /-- Whether `e` is valid before and after the call, and `p`. -/
  element : Bool × Bool
  payload : Bool × Bool
  tags : SlotTags
  agrees : Bool
  leads : Bool
  /-- `leadsBelow` with the history before the call. -/
  leadsOld : Bool
  deriving BEq, Repr

instance (p : Prog) : DecidableEq p.setting.Ty := inferInstanceAs (DecidableEq MT)

/-- The call of `insert_at` in the run of a program, with the tags of one slot. -/
def seen (p : Prog) (slot : Nat) : Except String Seen := do
  let get := fun {α : Type} (why : String) (o : Option α) => (match o with
    | some x => pure x
    | none => throw s!"{p.what}: {why}" : Except String α)
  let l ← get "it does not link" p.linked
  let i := p.picks.findIdx (·.1 == "insert_at")
  let F := p.facts l (p.sym l)
  let ms := p.run l
  let ((entered, _, inside), _) ← get "the definition does not run" (definitionRuns l ms i).head?
  let ks := p.carried_ l (p.sym l) ms
  let (j, k, g) ← get "no call" <| ks.zipIdx.findSome? fun (k, j) => do
    let g ← atPoint k.prev
    match rowOf l k.prev [] g with
    | some (.ok _ _ (.call (.enter n) _ _ _)) => if n == i then some (j, k, g) else none
    | _ => none
  let (next, f) ← get "no return" <| (ks.drop (j + 1)).findSome? fun k' => do
    let f ← atPoint k'.prev
    if f.act == g.act then some (k', f) else none
  let read := fun (k : FactsCarry) (g : Frame SourcePt) =>
    arrivalRead p.setting F.hist F.referent (some k.records) [] g k.prev
  let valued := fun (k : FactsCarry) (g : Frame SourcePt) =>
    witnessValuation F.src (read k g) g.act g.point ((k.wits.lookup g.act).getD { last := g.point })
  let at_ := (List.range 6).foldl (fun q _ => match SymCode.into F.sym q with
    | .step r _ => if r.tag == "" then q else r
    | _ => q) (SPt.of f.point)
  let (before, info) ← get "no continuation" <| match SymCode.into F.sym at_ with
    | .continuation _ before info _ => some (before, info)
    | _ => none
  let st0 ← get "no state" (Kernel.stateAt F.sym F.derives (SPt.of g.point))
  let (a, v) ← get "the acts before the call are not taken" (takeActs (valued next f) st0 before (read k g) (valued k g))
  let st := st0.applyAll before
  let a' := read next f
  let params := enteredWith p l entered inside s!"insert_at#{i}"
  let memo := evalAll p.setting v st
  let call := tableCall st info "insert_at"
  let (given, _) ← get "no window at the version" (call.gives p.setting v memo st.tyOf)
  let (stored, _) ← get "no window at the store" (storeGives p.setting "insert_at" a.store params)
  let (_, t) ← get "no window" call.windows.head?
  let (place, q) ← get "no place" (t.place v memo)
  let out ← get "no window given" given.head?
  let new ← get "no window stored" stored.head?
  let old := (contentValue memo t.before).bind (·.at? q)
  let valid := fun (x : String) (b : ArrivalAt p.setting) => st.roots.any fun (r, _) =>
    r.startsWith (x ++ "@") && (b.place r).any fun y => p.setting.refValid b.history y.root
  let leads := fun (b : ArrivalAt p.setting) => leadsBelow p.setting st v b t.src.root place old (some new) (some out)
  let tag := fun (w : Option Owned) => (w.bind (·.at? [Layout.slots, slot])).bind Owned.tag?
  return {
    element := (valid "e" a, valid "e" a'), payload := (valid "p" a, valid "p" a')
    tags := { version := tag old, before := tag (ownedAt a.store place), after := tag (ownedAt a'.store place), given := tag (some out) }
    agrees := rowAgrees p.setting st info v a a' params
    leads := leads a', leadsOld := leads { a' with history := a.history } }

private def tagOf (n : String) : Option Nat := (Prelude.constructor? n).map (·.tag)
private def isSome : Option Nat := tagOf "Some"
private def isNone : Option Nat := tagOf "None"

private def expect (p : Prog) (slot : Nat) (want : Seen) : IO Unit := do
  match seen p slot with
  | .ok s => unless s == want do throw (IO.userError s!"{p.what}: {repr s}")
  | .error e => throw (IO.userError e)

-- The call ends `p` where its element moves, and keeps it where the element stays.
#eval expect owner 0
  { element := (true, true), payload := (true, false), tags := ⟨isSome, isSome, isNone, isNone⟩, agrees := true, leads := true, leadsOld := true }
#eval expect parameter 0
  { element := (true, true), payload := (true, false), tags := ⟨isSome, isSome, isNone, isNone⟩, agrees := true, leads := true, leadsOld := true }
#eval expect ahead 0
  { element := (true, true), payload := (true, true), tags := ⟨isSome, isSome, isSome, isSome⟩, agrees := true, leads := true, leadsOld := true }

-- The version's window and the store's after the call both have `Some` at slot 1, and the
-- window given has the moved `None`. The call has ended `p`, so nothing is asked there. Were
-- `p` still valid, `leadsBelow` would be false.
#eval expect behindMoved 1
  { element := (true, true), payload := (true, false), tags := ⟨isSome, isSome, isSome, isNone⟩, agrees := false, leads := true, leadsOld := false }
-- The element that differs is at slot 2 after the call, and `p` leads into slot 0.
#eval expect behindBeside 2
  { element := (true, true), payload := (true, true), tags := ⟨none, none, isSome, isNone⟩, agrees := false, leads := true, leadsOld := true }

/-! ## The call that would make a version fall behind

`shift` declares a write of both parameters, as its body needs. EFF-5 refuses a caller that
passes one window for both, and accepts two windows. -/

open Probe.Calls in
def shifted (other : String) : Bool :=
  (eff5Check (overlapAt []) (bnd [refP "x", refP "r"] [ent .writes "x" [], ent .writes "r" []])
    { callee := "shift", args := [.ref [loc "w"], .ref [loc other]] }).isNone

#guard !shifted "w"
#guard shifted "u"

end InsertedElements
