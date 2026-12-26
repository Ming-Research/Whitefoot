import Fixtures.CallPremisesTesting
import Fixtures.DeclaredPlaces
import Whitefoot.SecondCaseState
import Whitefoot.Prelude.Boundary

/-!
# Calls that write a part of a window (STATE-3, STATE-5, OP-17, #1903)

`place_back` writes the next vacant slot and the length. `tests/programs/heap_run.wf`
calls it in a loop, so the loop's header lists the window's elements and its
length and keeps its capacity. The first part builds the symbolic code of such
programs with the prelude's own declarations. The second says what a header
version holds for contents the two sides do not share. The third takes each
storage row's changed places from the window the row leaves. The last reads the
headers of loops whose calls write through a run or through a reference formed
below another one.
-/

namespace PartialWrites

open Kernel

/-! ## Programs that fill a window

The types and the calls of `heap_run.wf` alone. -/

def u8 : Ty := .int 8 false
def u64 : Ty := .int 64 false
def slots : Ty := Ty.prelude "Slots" [u8]
def box : Ty := Ty.prelude "Box" [slots]

def isOwned (t : MT) (u : Ty) : Bool :=
  match t with
  | .owned v => v == u
  | _ => false

def rel : RelSetting :=
  { secondCaseRelSetting with
    field := fun t x => if isOwned t box && x == "inner" then some (0, MT.owned slots) else none
    element := fun t => if isOwned t slots then some (MT.owned u8) else none
    hasMeasure := fun t m => isOwned t slots && (m == "len" || m == "cap")
    measure := fun _ _ _ => none }

def spec (n : String) : Option Prelude.Specialization :=
  if n == "place_back" then Prelude.specializationOf n [slots, u8]
  else if n == "box_slots_new" then Prelude.specializationOf n [u8]
  else none

def setting : StateSetting :=
  { secondCaseStateSetting with
    toRelSetting := rel
    measureFacts := fun _ _ _ _ => []
    rowPaths := fun _ _ => []
    rowWrites := fun f => ((spec f).bind Prelude.Specialization.writes).getD []
    -- Element `k` is slot `k`, so finding it reads the length alone.
    lookupReads := fun _ k m => k.getD "len" == m
    theoryContra := ObligationProblem.contra rel
    theorySup := ObligationProblem.sup rel }

def derives : State setting → Obligation → Bool := ObligationProblem.derives

def prm : RowParams :=
  { secondCaseParams with
    callee := fun src path =>
      match src.expand path with
      | [n] => if n == "place_back" || n == "box_slots_new" then .operation n else secondCaseParams.callee src path
      | _ => secondCaseParams.callee src path
    step := fun _ s => match s.kids with
      | [.leaf _, .leaf f] => if f.text == "inner" then some 0 else none
      | _ => none }

def tys (fn : String) : List (String × MT) :=
  if fn == "total" then
    ("run", MT.owned box) :: ["a", "b", "c", "d", "ab", "cd", "all"].map (·, MT.owned u8)
  else [("built", .owned box), ("at", .owned u64), ("sum", .owned u8)]

def tyOf (fn : String) (x : String) : Option setting.Ty := (tys fn).lookup x

def placeTy (fn : String) (p : Tree) : Option MT :=
  (RelRead.place (RelRead.fuelOf p) p).bind (typeOf rel (tyOf fn))

def atomTy (fn : String) (a : Tree) : Option MT :=
  match a.kids with
  | [.leaf t] => match literalValue t with
    | .ok v => firstCaseLitTy v
    | .error _ => none
  | [.node "borrow_expr" [_, p]] => (placeTy fn p).bind fun
    | .owned t => some (MT.ref (.one t))
    | _ => none
  | [.leaf _, p] => placeTy fn p
  | [p] => placeTy fn p
  | _ => none

def contractOf (src : Source) (fn result : String) (resultTy : MT) : Option Contract := do
  let decl ← secondCaseDecl src fn
  let f := readFn decl
  let ty := fun x => if x == result then some resultTy else tyOf fn x
  match decl.kids.find? (·.prod == "contract_block") with
  | some n =>
    let c := (← RelRead.contractBlock n).contract f.params result
    return { c with requires := c.requires.map (·.measures rel ty),
                    ensures := c.ensures.map fun e => { e with body := e.body.measures rel ty } }
  | none => return { params := f.params, result, requires := [], ensures := [] }

def declared (src : Source) (n : String) : Option (DeclaredFn setting) :=
  if n == "std::process::exit_status" then
    some { params := ["code"], contract := { params := ["code"], result := "result", requires := [], ensures := [] },
           resultTy := MT.owned exitStatusTy,
           ctx := { params := [("code", MT.owned u8)], results := [("result", MT.owned exitStatusTy)] } }
  else if n == "total" then
    (contractOf src "total" "sum" (.owned u8)).map fun c =>
      { params := ["run"], contract := c, resultTy := MT.owned u8,
        ctx := { params := [("run", MT.owned box)], results := [("sum", MT.owned u8)] } }
  else (spec n).bind fun s => s.declared setting (fun t => (some t : Option MT))

def exprTy (src : Source) (fn : String) (e : Tree) : Option MT :=
  match e.kids with
  | [a, .node "infix_tail" [op, _]] => if op.prod == "compare_op" then some (MT.owned Ty.bool) else atomTy fn a
  | [.node "call" ck] =>
    match resolveCall prm src (.node "call" ck) with
    | .function g => (declared src g).map (·.resultTy)
    | .operation g => (declared src g).map (·.resultTy)
    | _ => none
  | [a] => atomTy fn a
  | _ => none

def headerInv (fn : String) : HeaderInvariant → HeaderInvariant
  | .rel n r => .rel n (r.measures rel (tyOf fn))
  | .range c => .range (c.measures rel (tyOf fn))

def sp (src : Source) : SourceStateParams setting where
  entry f := do
    let (ps, r, t) := if f.name == "total" then ([("run", MT.owned box, false)], "sum", MT.owned u8)
      else ([], "status", MT.owned exitStatusTy)
    let contract ← contractOf src f.name r t
    return { fn := f.name, params := ps, contract, ctx := {} }
  declared := declared src
  litTy := firstCaseLitTy
  exprTy := fun f _ e => exprTy src f.name e
  refOf := firstCaseRefOf
  stateOf := fun _ => none
  headerInvariants f q :=
    match stmtAt f.body q with
    | some s => ((s.stmt.kids.filter (·.prod == "header_invariant")).filterMap RelRead.headerInvariant).map (headerInv f.name)
    | none => []
  localInvariant f q :=
    match stmtAt f.body q with
    | some s => if s.stmt.prod == "invariant_stmt" then
        (RelRead.localInvariant s.stmt).map fun i => { i with rel := i.rel.measures rel (tyOf f.name) } else none
    | none => none
  rowReading st r args := (readOccurrence MT.ownedTy? st r args).map (.occurrence (Inventory.of []) [])

/-! ### Whether each call is usable, and what the headers list -/

def sourceOf (text : String) : Option Source :=
  match judgeRecord .source (bytesOf text) with
  | .derived t _ => some (readSource t)
  | _ => none

/-- The calls of `c` with no usable continuation. -/
def unusable (c : SrcCode setting) : List (SPos × String) :=
  (unformedCalls c (statesOf c derives)).map fun x => (x.1.pos, x.2)

/-- The code whose arrivals record nothing of what a call wrote. -/
def unrecorded (c : SrcCode setting) : SrcCode setting :=
  { c with arrivals := c.arrivals.map fun (key, es) => (key, es.map fun e => { e with writes := [] }) }

def headers (c : SrcCode setting) : List (List ChangedPlace) :=
  c.table.filterMap fun x => match x.2 with
    | .header _ _ h => some (h.writes.map (·.2))
    | _ => none

/-- What differs from: every call usable, `calls` unusable with no write
recorded, and the headers `lists`. -/
def failures (what text : String) (calls : List (SPos × String)) (lists : List (List ChangedPlace)) : List String :=
  match sourceOf text with
  | none => [s!"{what}: does not parse"]
  | some src =>
    let c := Kernel.srcCode prm (sp src) src
    (if unusable c == [] then [] else [s!"{what}: unusable {unusable c}"]) ++
    (if unusable (unrecorded c) == calls then [] else
      [s!"{what}: with no write recorded, unusable {unusable (unrecorded c)}"]) ++
    if headers c == lists then [] else [s!"{what}: the headers list {(headers c).map (·.map fun p => (reprStr p))}"]

def once : String :=
  "fn main() -> status: std::process::ExitStatus pure {\n  let built = box_slots_new::<u8>(capacity: 4_u64);\n" ++
    "  place_back(window: &built.inner, value: 3_u8);\n  return std::process::exit_status(code: 0_u8);\n}\n"

/-- The length and the elements of the window in `built`, in the order of
`place_back`'s effect row. -/
def filled : List ChangedPlace :=
  [{ path := [.field "inner"], word := some "len" }, { path := [.field "inner", .index "*"] }]

#eval show IO Unit from do
  let heapRun ← IO.FS.readFile "../tests/programs/heap_run.wf"
  let bad := failures "one place_back" once [([1], "place_back")] [] ++
    failures "heap_run" heapRun [([1, 0, 0], "place_back")] [filled]
  unless bad.isEmpty do throw (IO.userError ("calls that write a part:\n" ++ "\n".intercalate bad))

/-! ## What a header version holds

A pair of a boxed window (length, capacity, start, slots) and a mark. -/

def cells : StateSetting :=
  { setting with
    field := fun t x =>
      if isOwned t box then
        if x == "inner" then some (0, MT.owned slots) else if x == "mark" then some (1, MT.owned u64) else none
      else none
    measurePath := fun t _ m =>
      if isOwned t slots then
        match m with
        | "len" => some [Layout.len]
        | "cap" => some [Layout.cap]
        | _ => none
      else none
    slotsPath := fun _ => [Layout.slots] }

def n (k : Int) : Owned := .int 64 false k
def win (es : List Int) (cap : Nat) : Owned :=
  .agg false 0 (.full (n es.length) (.full (n cap) (.full .unit (.full
    (.agg false 0 (Parts.ofList (es.map (some ∘ n) ++ List.replicate (cap - es.length) none))) .nil))))
def two (w : Option Owned) (m : Int) : Owned := .agg false 0 (Parts.ofList [w, some (n m)])

def entering : State cells := stateAtEntry cells
  { fn := "f", params := [("x", MT.owned box, false)],
    contract := { params := ["x"], result := "result", requires := [], ensures := [] }, ctx := {} }

/-- The header version's content, where the entering version's is `before` and
the header's own value `own`. -/
def content (places : List ChangedPlace) (before own : Option Owned) : Option Owned :=
  contentValue (evalAll cells
    { base := fun x => if x == "entry x" then before else none
      own := fun x => if x == "L x" then own.map .owned else none, took := fun _ => none, place := fun _ => none }
    (header cells (fun _ _ => false) entering { name := "L", writes := places.map ("x", ·) })) "L x"

def inner (sel : SRowSelection) : List ChangedPlace :=
  (RowRegion.changed [.field "inner"] { path := [], selection := sel }).toList
def placed : List ChangedPlace := inner (.measure "len") ++ inner (.window "next")

def before : Owned := two (some (win [7, 8] 4)) 5
def wordOf (o : Option Owned) (q : Path) : Option Int :=
  match o.bind (·.at? q) with
  | some (.int _ _ z) => some z
  | _ => none

/-- Values of its own the valuation may give, each with its length and its
first element. -/
def owns : List (Owned × Int × Int) :=
  [(two (some (win [1, 2, 3] 9)) 6, 3, 1), (two (some (win [4] 4)) 6, 1, 4), (two (some (win [9, 8, 7, 6] 4)) 0, 4, 9)]

#guard placed == filled
-- After calls of `place_back` the capacity and the mark are the entering ones,
-- and the length and the elements the own value's.
#guard owns.all fun (own, len, first) =>
  let z := content placed (some before) (some own)
  wordOf z [0, Layout.cap] == some 4 && wordOf z [1] == some 5 &&
    wordOf z [0, Layout.len] == some len && wordOf z [0, Layout.slots, 0] == some first
-- An entering version with no content gives the header version none, unless the
-- loop changes the whole root.
#guard owns.all fun (own, _) => content placed none (some own) == none
#guard owns.all fun (own, _) => content [{ path := [] }] none (some own) == some own
-- An own value that is no content changes nothing.
#guard content placed (some before) none == some before
-- A window that one side lacks is no part to take anything from or to.
#guard owns.all fun (own, _) => content placed (some (two none 5)) (some own) == some (two none 5)
#guard content placed (some before) (some (two none 6)) == some before
-- With the capacity alone changed, the slots hold what they held on entering,
-- where the own value has fewer slots and where its further ones hold values.
#guard content (inner (.measure "cap")) (some before) (some (two (some (win [1] 1)) 6)) ==
  some (two (some (.agg false 0 (.full (n 2) (.full (n 1) (.full .unit (.full
    (.agg false 0 (Parts.ofList [some (n 7), some (n 8), none, none])) .nil)))))) 5)
#guard content (inner (.measure "cap")) (some before) (some (two (some (win [1, 2, 3, 4, 5] 6)) 6)) ==
  some (two (some (win [7, 8] 6)) 5)

/-! ## The storage rows [OP-17]

Each row's window after the call is the one before with the parts its changed
places name taken from it. Every window after a call is what the row's own
function gives (`CallValues.rowGives`), and every record's effect row is
PRE-1's (`CallPremisesTesting.recordRow`). -/

namespace Rows

open RelProbe StateProbe StateCounter
open HeaderChanges (window cell)
open CallValues (paramsOf rowGives)
open CallPremisesTesting (ops formals refsOf windowTy)

/-- A window of a capacity whose first slots hold the elements. -/
def holding (es : List Int) (cap : Nat) : Owned := CallValues.slots es cap

/-- For each row, windows before the call and the values it passes. -/
def samples : List (String × List Owned × List Int) := [
  ("place_back", [holding [7, 8] 4], [4]), ("place_back", [holding [7, 8] 3], [4]),
  ("take_back", [holding [7, 8, 9] 4], []), ("take_back", [holding [7] 4], []),
  ("insert_at", [holding [7, 8, 9] 5], [1, 4]), ("insert_at", [holding [7, 8, 9] 5], [3, 4]),
  ("remove_at", [holding [7, 8, 9] 5], [1]),
  ("append", [holding [7] 5, holding [8, 9] 3], []), ("append", [holding [7] 5, holding [] 3], []),
  ("split_off", [holding [7, 8, 9] 5, holding [4] 6], [1]), ("split_off", [holding [7, 8, 9] 5, holding [4] 6], [3]),
  ("grow", [cell [7, 8] 2], [5]), ("grow", [cell [7, 8] 2], [2]),
  ("grow_paged", [cell [7, 8] 2], [5]),
  ("place_front", [window [u 7] 3], [8]), ("place_front", [window [u 7, u 8] 4 3], [6]),
  ("take_front", [window [u 7, u 8] 3 2], []),
  ("clear", [holding [7, 8] 3], [])]

/-- A row's operands in its parameters' order. -/
def operands (op : String) (ws : List Owned) (vals : List Int) : List (T × Owned) :=
  let step := fun (acc : List (T × Owned) × List Owned × List Int) (p : String × Bool) =>
    match p.2, acc.2.1, acc.2.2 with
    | true, w :: ws, vals => (acc.1 ++ [(windowTy op, w)], ws, vals)
    | false, ws, z :: vals => (acc.1 ++ [(RelProbe.u64, u z)], ws, vals)
    | _, _, _ => acc
  ((paramsOf op).foldl step ([], ws, vals)).1

/-- Each window of a sample with its parameter, before and after the call. -/
def windows (op : String) (ws : List Owned) (vals : List Int) : List (String × Owned × Owned) :=
  match rowGives op (operands op ws vals) with
  | some (after, _) => (refsOf op).zip (ws.zip after)
  | none => []

/-- The places a call of the row changes below its parameter `x`. -/
def changes (op x : String) : List ChangedPlace :=
  ((formals.rowChanges op).filter (·.1 == x)).filterMap (·.2.changed [])

/-- What the parts at `places` make of the window before the call. -/
def taken (op : String) (places : List ChangedPlace) (w w' : Owned) : Owned :=
  headerOverlay formals false w w' (windowTy op) places

#eval show IO Unit from do
  let bad := ops.flatMap fun op =>
    let calls := (samples.filter (·.1 == op)).map fun (_, ws, vals) => (ws, vals, windows op ws vals)
    (if calls.isEmpty || calls.any (fun (ws, _, r) => r.length != ws.length) then [s!"{op}: no result"] else []) ++
    (calls.flatMap fun (_, vals, r) => r.filterMap fun (x, w, w') =>
      if taken op (changes op x) w w' == w' then none
      else some s!"{op} with {vals}: {x} is not what its changed places give") ++
    -- Without any one of its places, some call of the row leaves another window.
    (refsOf op).flatMap fun x => (changes op x).filterMap fun c =>
      let rest := (changes op x).filter (· != c)
      if calls.any fun (_, _, r) => r.any fun (y, w, w') => x == y && taken op rest w w' != w' then none
      else some s!"{op}: no call needs the place {reprStr c} of {x}"
  unless bad.isEmpty do throw (IO.userError ("storage rows:\n" ++ "\n".intercalate bad))

end Rows

/-! ## Loops whose calls write through a run or below a reference [REF-4, STATE-5] -/

namespace Loops

open Fixture DeclaredPlaces

private def ones := "  let v = array_filled::<u64, 3>(value: 1_u64);"
private def markDecl := "fn mark(part: &[u64]) -> made: u64 writes(part) {\n  set part^[0_u64] = 9_u64;\n  return 3_u64;\n}\n\n"
private def bumpDecl := "fn bump(slot: &u64) -> made: u64 writes(slot) {\n  set slot^ = 9_u64;\n  return 3_u64;\n}\n\n"
private def frameDecl := "struct Frame {\n  count: u64;\n  pair: Pair;\n}\n\n"

private def looping (body : String) : List String := ["  for (i in 0_u64..2_u64) {", "    " ++ body, "  }"]

/-- The one element place of the array `v`. -/
private def elements : List (String × List String) := [(binderName "v" [0], ["[*]"])]

private def formedInCall := program markDecl (ones :: looping "mark(part: &v[1_u64..3_u64]);")
private def boundBefore := program markDecl (ones :: "  let part = &v[1_u64..3_u64];" :: looping "mark(part: part);")
#guard headerWrites formedInCall [1] == some elements
#guard headerWrites boundBefore [2] == some elements

/-- A field of a pair, through a reference formed below one to a field. -/
private def belowReference := program (pairDecl ++ frameDecl ++ bumpDecl)
  (["  let p = Pair(left: 1_u64, right: 2_u64);", "  let f = Frame(count: 5_u64, pair: p);", "  let h = &f.pair;"] ++
    looping "bump(slot: &h^.left);")
#guard headerWrites belowReference [3] == some [(binderName "f" [1], [".pair", ".left"])]
/-- An element of a run. -/
private def belowRun := program bumpDecl (ones :: "  let part = &v[1_u64..3_u64];" :: looping "bump(slot: &part^[0_u64]);")
#guard headerWrites belowRun [2] == some elements

/-! The window such a loop leaves: its elements are the own value's, and its
length and capacity the entering ones. -/

private def run : List ChangedPlace :=
  (({ root := "x", path := [.field "inner"], run := true, elements := true } : ReferentPlace).changed { path := [] }).toList
#guard owns.all fun (own, _, first) =>
  let z := content run (some before) (some own)
  wordOf z [0, Layout.cap] == some 4 && wordOf z [0, Layout.len] == some 2 && wordOf z [0, Layout.slots, 0] == some first

end Loops

end PartialWrites
