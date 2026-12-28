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

/-- What is seen of a call of a table row. -/
structure Seen where
  /-- Whether `e` is valid before and after the call, and `p`. -/
  element : Bool × Bool
  payload : Bool × Bool
  tags : SlotTags
  agrees : Bool
  leads : Bool
  /-- `leadsBelow` with the history before the call. -/
  leadsOld : Bool
  /-- Whether the version and the store before the call differ at the slot. -/
  behind : Bool := false
  deriving BEq, Repr

instance (p : Prog) : DecidableEq p.setting.Ty := inferInstanceAs (DecidableEq MT)

/-- The call of the row `op` in the run of a program, with the tags of one slot. The call is
the last the text has of the row, or the instance `instance_`. -/
def seen (p : Prog) (slot : Nat) (op : String := "insert_at") (instance_ : Option Nat := none) : Except String Seen := do
  let get := fun {α : Type} (why : String) (o : Option α) => (match o with
    | some x => pure x
    | none => throw s!"{p.what}: {why}" : Except String α)
  let l ← get "it does not link" p.linked
  let i := instance_.getD (p.picks.length - 1 - p.picks.reverse.findIdx (·.1 == op))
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
  let params := enteredWith p l entered inside s!"{op}#{i}"
  let memo := evalAll p.setting v st
  let call := tableCall st info op
  let (given, _) ← get "no window at the version" (call.gives p.setting v memo st.tyOf)
  let (stored, _) ← get "no window at the store" (storeGives p.setting op a.store params)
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
    leads := leads a', leadsOld := leads { a' with history := a.history }
    behind := (old.bind (·.at? [Layout.slots, slot])) != ((ownedAt a.store place).bind (·.at? [Layout.slots, slot])) }

private def tagOf (n : String) : Option Nat := (Prelude.constructor? n).map (·.tag)
private def isSome : Option Nat := tagOf "Some"
private def isNone : Option Nat := tagOf "None"

private def expect (p : Prog) (slot : Nat) (want : Seen) (op : String := "insert_at") (instance_ : Option Nat := none) :
    IO Unit := do
  match seen p slot op instance_ with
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

/-! ## The other rows [REF-2, WIN-2]

`remove_at`, `take_back`, `place_back` and `append` are called while `p` refers into the
payload of element 0. A take or removal ends every reference into the window, also one whose
element stays [OP-10]. The others keep it. -/

/-- `program` with these instances, in the order of the text, and more bindings. -/
private def calling (what : String) (xs : List String) (rows : List Pick) (body : List String) : Prog :=
  let p := program what xs [] body
  { p with picks := p.picks.dropLast ++ rows, tys := p.tys ++ [("o", .owned opt), ("z", .owned slots)] }

private def atFirst (what : String) (row : Pick) (call : String) : Prog :=
  calling what [some_ 5, some_ 6] [row] (["  let b = None<u8>();", "  let e = &w[0_u64];"] ++
    matched ("      " ++ call))

def removedBehind : Prog := atFirst "a removal behind the element" ("remove_at", [slots, opt], [])
  "let o = remove_at(window: &w, index: 1_u64);"
def removedItself : Prog := atFirst "a removal of the element" ("remove_at", [slots, opt], [])
  "let o = remove_at(window: &w, index: 0_u64);"
def takenLast : Prog := atFirst "the last element taken" ("take_back", [slots, opt], [])
  "let o = take_back(window: &w);"
def placedLast : Prog := atFirst "an element placed behind" ("place_back", [slots, opt], [])
  "place_back(window: &w, value: b);"
def appended : Prog := calling "another window appended" [some_ 5]
  [("slots_new", [opt], [.lit 3]), ("place_back", [slots, opt], []), ("append", [slots, slots], [])]
  (["  let z = slots_new::<Option<u8>, 3>();", "  let b = None<u8>();", "  place_back(window: &z, value: b);",
    "  let e = &w[0_u64];"] ++ matched "      append(destination: &w, source: &z);")

#eval report "a payload beside a row's call" [removedBehind, removedItself, takenLast, placedLast, appended]

private def stays : Seen :=
  { element := (true, true), payload := (true, true), tags := ⟨isSome, isSome, isSome, isSome⟩, agrees := true, leads := true
    leadsOld := true }

private def ended : Seen := { stays with element := (true, false), payload := (true, false) }

#eval expect removedBehind 0 ended "remove_at"
#eval expect takenLast 0 ended "take_back"
#eval expect placedLast 0 stays "place_back"
#eval expect appended 0 stays "append"

-- The removal ends `p`, though the element that comes to its slot has the same variant.
#eval show IO Unit from do
  match seen removedItself 0 "remove_at" with
  | .ok s => unless s.payload == (true, false) && s.agrees && s.leads do throw (IO.userError (reprStr s))
  | .error e => throw (IO.userError e)

/-! ## A version behind the store in a call EFF-5 accepts

`work` writes an element through `x` and places another behind it through `r`. Its row names
`x`, `r.next` and `r.len`, which are apart where `x` is given an element of the window `r` is
given. The version of `r^` keeps the element from before the write, which the state does not
observe, and `p` refers to a field of it. The call must meet `rowAgrees` all the same. -/

private def pair : Ty := ownTy "Pair"
private def pairSlots : Ty := Ty.prelude "Slots" [pair] [.lit 3]

def elementBehind : Prog :=
  { what := "an element another parameter wrote", env := ends 0 3
    text := FirstCaseCorners.textOf (["struct Pair {", "  low: u8;", "  high: u8;", "}", "",
      "fn work(x: &Pair, r: &Slots<Pair, 3>, v: Pair) -> done: unit writes(x), writes(r.next), writes(r.len) contract {",
      "  requires 0_u64 < r^.len;", "  requires r^.len < r^.cap;", "} {", "  let e = &r^[0_u64];", "  let p = &e^.high;",
      "  let s = Pair(low: 8_u8, high: 9_u8);", "  set x^ = s;", "  place_back(window: r, value: v);", "  let q = &e^.low;",
      "  return unit;", "}", ""] ++ mainOf ["  let w = slots_new::<Pair, 3>();", "  let a = Pair(low: 1_u8, high: 2_u8);",
      "  place_back(window: &w, value: a);", "  let b = Pair(low: 3_u8, high: 4_u8);", "  work(x: &w[0_u64], r: &w, v: b);",
      exits "3_u8"])
    picks := [("place_back", [pairSlots, pair], []), ("slots_new", [pair], [.lit 3]), ("place_back", [pairSlots, pair], [])]
    own := [("Pair", record [("low", u8), ("high", u8)])]
    tys := [("w", .owned pairSlots), ("r", .ref (.one pairSlots)), ("x", .ref (.one pair)), ("e", .ref (.one pair)),
      ("p", .ref (.one u8)), ("q", .ref (.one u8))] ++ ["a", "b", "s", "v"].map (·, .owned pair)
    regioned := [("work", [("x", { path := [] }), ("r", { path := [], selection := .window "next" }),
      ("r", { path := [], selection := .measure "len" })])]
    spelled := [("Slots<Pair,3>", pairSlots)] }

/-- Where a run stops, and why. -/
private def stops (p : Prog) : List String := match p.linked with
  | none => ["it does not link"]
  | some l => ((p.run l).getLast?.map fun m => m.strands.flatMap fun s => s.frames.map fun f =>
      s!"{f.point.fn} at {f.point.pos}, phase {f.point.phase}: " ++ match rowOf l m s.id f with
        | some (.stuck why) => why
        | some (.ok ..) => "the row runs"
        | none => "no strand").getD ["no machine"]

#eval IO.println (repr (stops elementBehind))
#eval IO.println (repr { elementBehind with regioned := [], through := [("work", ["x", "r"])] }.failures)

#eval report "a version behind the store" [elementBehind]
#eval expect elementBehind 0
  { element := (true, true), payload := (true, true), tags := ⟨some 0, some 0, some 0, some 0⟩, agrees := true, leads := true
    leadsOld := true, behind := true } "place_back" (some 0)

end InsertedElements
