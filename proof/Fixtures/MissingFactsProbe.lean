import Fixtures.StateJudgments
import Fixtures.SuppliedCallConditions
import Fixtures.JoinInputs
import Fixtures.JoinRootsTesting

/-!
# What the model refuses of programs the specification accepts (#2113)

The diagnostic groups separate formation, rejected obligations and missing
content. The take checks compare the result with the last and earlier elements.
-/

namespace MissingFactsProbe

open Kernel Kernel.Prelude Fixture DeclaredPlaces StateJudgmentsProbe

/-! ## Programs of the fragment -/

def judged (what text : String) : String :=
  match treeOf text with
  | none => s!"{what}: no tree"
  | some tree =>
    let src := readSource tree
    let d := typeDeclsOf tree
    let prm := paramsFor []
    let sp := sourceParams src (fnInfos tree src d) d
    let c := Kernel.srcCode prm sp src
    s!"{what}: {repr (refusalsOf sp src c srcDerives)} missing calls {(missingCalls prm sp src c).length} unfinished {
      unfinished what text prm} call requirements {(callRejections c srcDerives).map (·.site)}"

private def run (clauses body : List String) (row : String := "reads(q)") : String :=
  fnProgram ("outer(q: &[u64], i: u64) -> r: u64 " ++ row) clauses (body ++ ["return 3_u64;"])

private def inner := "fn inner(p: &[u64], i: u64) -> made: u64 reads(p) contract {\n" ++
    "  requires i < p^.len;\n} {\n  let e = p^[i];\n  return e;\n}\n\n"
private def forwarded (arg : String) : String :=
  fnProgram "outer(q: &[u64], i: u64) -> r: u64 reads(q)" ["requires i < q^.len"]
    [s!"let e = inner(p: {arg}, i: i);", "let s = &q^[i];", "return e;"] inner

/-- Two contract reads of elements, and the read `at_` of an invariant statement. -/
private def spelled (reqs body : List String) (at_ : String) (row : String := "pure") : String :=
  fnProgram ("at_two(v: &Array<u64, 8>, i: u64, k: u64, b: u64) -> r: u64 " ++ row)
    (["requires i <= 2_u64", "requires k <= 2_u64"] ++ reqs) (body ++ [s!"invariant small: v^[{at_}] <= 3_u64;", "return 3_u64;"])

private def chosen := ["let j = i;", "if b == 0_u64 {", "  set j = k;", "} else {", "  set j = i;", "}"]
private def sameValue := ["let x = 0_u64;", "if b == 0_u64 {", "  set x = i;", "} else {", "  set x = i;", "}"]

def fragment : List String := [
  judged "6 up to n" (run [] ["let n = q^.len;", "let t = &q^[0_u64..n];"]),
  judged "6 up to the length" (run [] ["let t = &q^[0_u64..q^.len];"]),
  judged "6 up to the length, pure" (run [] ["let t = &q^[0_u64..q^.len];"] "pure"),
  judged "6 past the length" (run ["requires i > q^.len"] ["let t = &q^[0_u64..i];"]),
  judged "6 passing the run" (forwarded "&q^[0_u64..q^.len]"),
  judged "6 passing q" (forwarded "q"),
  judged "7 same spelling" (spelled ["requires v^[i] <= 3_u64"] [] "i"),
  judged "7 a copy" (spelled ["requires v^[i] <= 3_u64"] ["let j = i;"] "j"),
  judged "7 a sum" (spelled ["requires k == i + 1_u64", "requires v^[k] <= 3_u64"] ["let j = i + 1_u64;"] "j"),
  judged "7 a sum, read" (spelled ["requires k == i + 1_u64", "requires v^[k] <= 3_u64"] ["let j = i + 1_u64;"] "j" "reads(v)"),
  judged "7 another" (spelled ["requires k == i + 1_u64", "requires v^[k] <= 3_u64"] ["let j = i + 2_u64;"] "j"),
  judged "7 chosen" (spelled ["requires v^[i] <= 3_u64", "requires v^[k] <= 3_u64"] chosen "j"),
  judged "7 chosen, read" (spelled ["requires v^[i] <= 3_u64", "requires v^[k] <= 3_u64"] chosen "j" "reads(v)"),
  judged "7 chosen, one known" (spelled ["requires v^[i] <= 3_u64"] chosen "j"),
  judged "10 the element" (spelled ["requires v^[i] <= 3_u64"] sameValue "x" "reads(v)"),
  judged "10 the element, clause only" (spelled ["requires v^[i] <= 3_u64"] sameValue "x"),
  judged "10 equal" (fnProgram "same(i: u64, b: u64) -> r: u64 pure" []
    (sameValue ++ ["invariant low: x <= i;", "invariant high: i <= x;", "return x;"])),
  judged "10 a bound known later" (fnProgram "same(i: u64, b: u64) -> r: u64 pure" []
    (sameValue ++ ["if i <= 3_u64 {", "  invariant low: x <= 3_u64;", "}", "return x;"]))]

/-! ## What `joinFormed` refuses -/

/-- Which comparisons of a join's inputs fail as they are, and with the conditions of
facts and of earlier joins left out. -/
def joinsOf (what text : String) : List String :=
  (treeOf text).toList.flatMap fun tree =>
    let c := symOf tree
    let states := Kernel.statesOf c srcDerives
    let get (p : SPt) : Option (State (sourceStateSettingOf (typeDeclsOf tree))) := states.lookup p
    c.table.filterMap fun (q, i) => match i with
      | .join j fork inputs =>
        let incoming := inputs.mapM fun (p, acts) => (get p).map fun st => State.applyAll st acts
        match get fork, incoming with
        | some f, some ss =>
          let bare := ss.map fun s =>
            { s with facts := s.facts.map fun x => { x with cond := [] }, joins := s.joins.map fun e => ([], e.2) }
          let pairs := fun (test : State (sourceStateSettingOf (typeDeclsOf tree)) → State (sourceStateSettingOf (typeDeclsOf tree)) → Bool) => ss.all fun s => ss.all fun t => test s t
          let facts := pairs fun s t => s.facts.all fun x => (t.facts.find? (·.id == x.id)).all (Fact.same x)
          let joins := pairs fun s t => s.joins.all fun e => (t.joins.find? (·.2.1 == e.2.1)).all (· == e)
          let forkBare := { f with facts := f.facts.map fun x => { x with cond := [] }, joins := f.joins.map fun e => ([], e.2) }
          if joinFormed j f ss then none
          else some s!"{what} at {repr q.pos} {q.phase} {q.tag}: facts {facts} joins {joins} formed without conditions {joinFormed j forkBare bare}"
        | _, _ => some s!"{what} at {repr q.pos}: no states"
      | _ => none

def joins : List String :=
  joinsOf "8 nestedBreaks" JoinInputs.nestedBreaks ++
    [true, false].flatMap fun b => (JoinRootsTesting.exits b).flatMap fun t => joinsOf s!"8 {b} {t.what}" t.text

/-! ## Windows through parameters -/

open CallForms CallFormsTesting SuppliedCallStates SuppliedCallConditions

private def u8 : Ty := .int 8 false
private def win : Ty := Ty.prelude "Slots" [u8] [.lit 2]

private def windowed (what : String) (picks : List String) (fns body : List String) (whole : List String := [])
    (parts : List (String × RowRegion) := []) (code : Int := 7) (more : List (String × MT) := []) : Prog :=
  { what, env := ends 0 code
    text := FirstCaseCorners.textOf (fns ++ mainOf (["  let w = slots_new::<u8, 2>();"] ++ body ++ [exits s!"{code}_u8"]))
    picks := picks.map fun n => if n == "slots_new" then (n, [u8], [.lit 2]) else (n, [win, u8], [])
    tys := [("w", .owned win), ("r", .ref (.one win)), ("p", .ref (.one win)), ("v", .owned u8), ("x", .owned u8), ("y", .owned u8),
      ("e", .ref (.one u8))] ++ more
    through := [("f", whole)], regioned := [("f", parts)], spelled := [("Slots<u8,2>", win)] }

private def len : RowRegion := { path := [], selection := .measure "len" }
private def part (n : String) : RowRegion := { path := [], selection := .window n }
private def takes (row : String) : List String := ["fn f(p: &Slots<u8, 2>) -> made: u8 " ++ row ++ " contract {",
  "  requires p^.len > 0_u64;", "  ensures p^.len + 1_u64 == entry(p)^.len;", "} {", "  let x = take_back(window: p);", "  return x;", "}", ""]
private def appends (row : String) (needs : Bool := true) : List String := ["fn f(p: &Slots<u8, 2>, v: u8) -> done: unit " ++ row ++
  " contract {"] ++ (if needs then ["  requires p^.len < p^.cap;"] else []) ++ ["  ensures p^.len == entry(p)^.len + 1_u64;", "} {",
  "  place_back(window: p, value: v);", "  return unit;", "}", ""]
private def refers (row : String) (needs : List String) (more : List String := []) : List String :=
  ["fn f(p: &Slots<u8, 2>, v: u8) -> done: unit " ++ row ++ " contract {"] ++ needs.map (s!"  requires {·};") ++ ["} {",
  "  let e = &p^[0_u64];"] ++ more ++ ["  return unit;", "}", ""]

def windows : List Prog := [
  windowed "9 taken, parts" ["take_back", "slots_new", "place_back"] (takes "writes(p.last), writes(p.len)")
    ["  place_back(window: &w, value: 7_u8);", "  let y = f(p: &w);"] [] [("p", part "last"), ("p", len)],
  windowed "9 taken, whole" ["take_back", "slots_new", "place_back"] (takes "writes(p)")
    ["  place_back(window: &w, value: 7_u8);", "  let y = f(p: &w);"] ["p"],
  windowed "11 appended, parts" ["place_back", "slots_new"] (appends "writes(p.len), writes(p.next)") ["  f(p: &w, v: 7_u8);"]
    [] [("p", len), ("p", part "next")],
  windowed "11 appended, parts, no room" ["place_back", "slots_new"] (appends "writes(p.len), writes(p.next)" false) ["  f(p: &w, v: 7_u8);"]
    [] [("p", len), ("p", part "next")],
  windowed "11 appended, whole" ["place_back", "slots_new"] (appends "writes(p)") ["  f(p: &w, v: 7_u8);"] ["p"],
  windowed "12 an element, parts" ["slots_new", "place_back"] (refers "writes(p.len), writes(p.next)" ["0_u64 < p^.len"])
    ["  place_back(window: &w, value: 7_u8);", "  f(p: &w, v: 7_u8);"] [] [("p", len), ("p", part "next")],
  windowed "12 an element, parts, no length" ["slots_new", "place_back"] (refers "writes(p.len), writes(p.next)" ["v <= 9_u8"])
    ["  place_back(window: &w, value: 7_u8);", "  f(p: &w, v: 7_u8);"] [] [("p", len), ("p", part "next")],
  windowed "12 an element and a place, parts" ["place_back", "slots_new", "place_back"]
    (refers "writes(p.len), writes(p.next)" ["0_u64 < p^.len", "p^.len < p^.cap"] ["  place_back(window: p, value: v);"])
    ["  place_back(window: &w, value: 7_u8);", "  f(p: &w, v: 7_u8);"] [] [("p", len), ("p", part "next")],
  windowed "12 an element and a place, whole" ["place_back", "slots_new", "place_back"]
    (refers "writes(p)" ["0_u64 < p^.len", "p^.len < p^.cap"] ["  place_back(window: p, value: v);"])
    ["  place_back(window: &w, value: 7_u8);", "  f(p: &w, v: 7_u8);"] ["p"]]

/-- What the caller's obligations at a call of an instance read. -/
def reading (p : Prog) : List String := Id.run do
  let some l := p.linked | return ["no link"]
  let c := p.sym l
  return c.owedCalls.filterMap fun (pt, before, info) => do
    guard (pt.fn == "f")
    let st := (← Kernel.stateAt c p.derives pt).applyAll before
    let r ← st.known.head?
    let (view, args) := callArgView st info
    let owed := (info.owed args).map fun o => (o.readUses.map ReadUse.root, p.derives view o)
    let (_, reads) := callReadMap p.setting st info
    return s!"{info.callee}: len {st.measureKnown r.1 [] "len"} cap {st.measureKnown r.1 [] "cap"} whole {st.versionRead r.1 []} owed {
      repr owed} after {repr (reads.inputs.map fun i => (i.root, i.atEntry))}"

private def handed (two : Bool) : Prog :=
  windowed "O7181" (["slots_new", "place_back"] ++ (if two then ["place_back"] else []) ++ ["take_back"]) []
    ((if two then ["  place_back(window: &w, value: 5_u8);"] else []) ++
      ["  place_back(window: &w, value: 7_u8);", "  let x = take_back(window: &w);"])

def taken : List String := [false, true].map fun two =>
  let pos := [if two then 4 else 3]
  s!"O7181 two {two}: seven {derivesAt (handed two) pos "x" 7} five {derivesAt (handed two) pos "x" 5} failures {(handed two).failures}"

#eval show IO Unit from do
  for two in [false, true] do
    let p := handed two
    let pos := [if two then 4 else 3]
    unless p.failures.isEmpty && derivesAt p pos "x" 7 && !derivesAt p pos "x" 5 do
      throw (IO.userError ("take_back must give the last element: " ++ reprStr taken))

end MissingFactsProbe
