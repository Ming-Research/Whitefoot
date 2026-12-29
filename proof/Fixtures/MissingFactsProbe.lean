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

private def guarded {σ : StateSetting} (j : String) (states : List (State σ)) : String := Id.run do
  let live := liveInputs σ states
  let some (_, first) := live.head? | return "none"
  let fc := fun (f : Fact) => live.all fun (_, s) => s.facts.any (Fact.same f)
  let jc := fun (e : Cond × String × List Nat) => live.all fun (_, s) => s.joins.contains e
  let fs := first.facts.filter fc ++ live.flatMap fun (i, s) =>
    (s.facts.filter (!fc ·)).map fun f => { f with cond := ⟨j, i⟩ :: f.cond }
  let js := first.joins.filter jc ++ live.flatMap fun (i, s) =>
    (s.joins.filter (!jc ·)).map fun e => ((⟨j, i⟩ : Took) :: e.1, e.2)
  let check := fun (fs : List Fact) (js : List (Cond × String × List Nat)) =>
    live.all fun (i, s) =>
      let atI := fun (c : Cond) => c.all fun k => k.join != j || k.input == i
      let trim := fun (c : Cond) => c.filter (·.join != j)
      let facts := (fs.filter fun f => atI f.cond).map fun f => { f with cond := trim f.cond }
      let joins := (js.filter fun e => atI e.1).map fun e => (trim e.1, e.2)
      facts.all (fun f => s.facts.any (Fact.same f)) && s.facts.all (fun f => facts.any (Fact.same f)) &&
        joins.all s.joins.contains && s.joins.all joins.contains
  let base := joinBase j first states (joinRemaining σ states) live first
  return s!"old {check base.facts base.joins.tail} stripped {check (fs.map fun f => {f with cond := []}) (js.map fun e => ([], e.2))} guarded {check fs js}"

/-! ## Programs of the fragment -/

def judged (what text : String) (prm : RowParams := paramsFor []) : String :=
  match treeOf text with
  | none => s!"{what}: no tree"
  | some tree =>
    let src := readSource tree
    let d := typeDeclsOf tree
    let d := { d with enums := ("Option", [("None", []), ("Some", [("value", .int .u64)])]) :: d.enums }
    let sp := sourceParams src (fnInfos tree src d) d
    let c := Kernel.srcCode prm sp src
    let acts := (c.transfers srcDerives).flatMap fun (_, opt, as) => opt.toList.flatMap fun st =>
      (st.walkActs as).filterMap fun (s, a) =>
        let bad := !a.formedIn s
        match a with
        | .lengthOf x _ => some s!"length {x} bad {bad}"
        | .read x _ _ => if bad then some s!"read {x}" else none
        | .readThrough x _ _ => if bad then some s!"through {x}" else none
        | .declare x _ _ _ => if bad then some s!"declare {x}" else none
        | .formRange x .. | .slice x .. => if bad then some s!"range {x}" else none
        | _ => if bad then some "other" else none
    let ss := statesOf c srcDerives
    let joins := c.table.filterMap fun (_, step) => match step with
      | .join j f ins => do
        let fork ← ss.lookup f
        let xs ← ins.mapM fun (p, acts) => (ss.lookup p).map (·.applyAll acts)
        let shape := xs.all fun s => xs.all fun t =>
          s.facts.all (fun fact => (t.facts.find? (·.id == fact.id)).all fun g => Fact.same fact { g with cond := fact.cond }) &&
          s.joins.all (fun e => (t.joins.find? (·.2.1 == e.2.1)).all (·.2 == e.2))
        let roots := xs.all fun s => s.knownRooted && s.hasRootsOf (Kernel.join _ j fork xs)
        let diff := xs.flatMap fun s => xs.flatMap fun t => s.facts.filterMap fun fact =>
          if (t.facts.find? (·.id == fact.id)).any fun g => !Fact.same fact { g with cond := fact.cond }
          then some fact.id else none
        let joined := Kernel.join _ j fork xs
        let eq := fun x => Rel.cmp .eq (.name "j") (.name x)
        let cover := fun r => (askRel srcDerives joined r).isEmpty
        return s!"formed {joinFormed j fork xs}, equal bodies {shape}, roots {roots}, live {(liveInputs _ xs).length}/{xs.length}, diff {diff.eraseDups}, cover {cover (eq "i")} {cover (eq "k")} {cover (.truth2 .bor (eq "i") (eq "k"))}, {guarded j xs}, reverse {guarded j xs.reverse}"
      | _ => none
    s!"{what}: {repr (refusalsOf sp src c srcDerives)} missing calls {(missingCalls prm sp src c).length} unfinished {
      codeProblems prm src c srcDerives} call requirements {(callRejections c srcDerives).map (·.site)} acts {acts} joins {joins}"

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
    let direct := (info.owed ((info.contract.params.zip args).map fun (formal, arg) =>
      if formal == "window" then .name "p" else arg)).map (p.derives view)
    return s!"{info.callee}: len {st.measureKnown r.1 [] "len"} cap {st.measureKnown r.1 [] "cap"} whole {st.versionRead r.1 []} owed {
      repr owed} direct {direct} after {repr (reads.inputs.map fun i => (i.root, i.atEntry))}"

private def handed (two : Bool) : Prog :=
  windowed "O7181" (["slots_new", "place_back"] ++ (if two then ["place_back"] else []) ++ ["take_back"]) []
    ((if two then ["  place_back(window: &w, value: 5_u8);"] else []) ++
      ["  place_back(window: &w, value: 7_u8);", "  let x = take_back(window: &w);"])

def taken : List String := [false, true].map fun two =>
  let pos := [if two then 4 else 3]
  s!"O7181 two {two}: seven {derivesAt (handed two) pos "x" 7} five {derivesAt (handed two) pos "x" 5} failures {(handed two).failures}"

def probes : List String :=
  let prm := { paramsFor [] with measure := Fixture.measuring.measure }
  let variants := fun (cs body : List String) =>
    fnProgram "at_two(v: &Array<Option<u64>, 8>, i: u64, k: u64, b: u64) -> r: u64 pure"
      (["requires i <= 2_u64", "requires k <= 2_u64"] ++ cs)
      (body ++ ["invariant present: v^[j] is Some;", "return 3_u64;"])
  let pick := ["let j = i;", "if b == 0_u64 {", "  set j = k;", "}"]
  let sum := ["requires k == i + 1_u64", "requires v^[k] is Some"]
  let both := ["requires v^[i] is Some", "requires v^[k] is Some"]
  let cursor := include_str "../../tests/conformance/cases/ref4-pos-loop-cursor-length-kept-across-a-field-write.wf"
  [judged "6 cursor, default" cursor,
   judged "6 cursor, measured" cursor prm,
   judged "6 cursor, fragment" cursor Fixture.measuring,
   judged "6 direct" (run [] ["let t = &q^[0_u64..q^.len];", "let m = t^.len;"]) prm,
   judged "6 n" (run [] ["let n = q^.len;", "let t = &q^[0_u64..n];"]) prm,
   judged "6 passed" (forwarded "&q^[0_u64..q^.len]") prm,
   judged "6 bad" (run ["requires i > q^.len"] ["let t = &q^[0_u64..i];"]) prm,
   judged "7 identity" (variants ["requires v^[i] is Some"] ["let j = i;"]),
   judged "7 joined later" (variants both (pick ++ ["let after = j;"])),
   judged "7 joined later covered" ((variants both (pick ++ ["let after = j;"])).replace "pure contract" "reads(v) contract"),
   judged "7 one joined later covered" ((variants ["requires v^[i] is Some"] (pick ++ ["let after = j;"])).replace "pure contract" "reads(v) contract"),
   judged "7 same" ((variants ["requires v^[i] is Some"] []).replace "v^[j]" "v^[i]"),
   judged "7 sum" (variants sum ["let j = i + 1_u64;"]),
   judged "7 sum covered" ((variants sum ["let j = i + 1_u64;"]).replace "pure contract" "reads(v) contract"),
   judged "7 another" (variants sum ["let j = i + 2_u64;"]),
   judged "7 both" (variants both pick),
   judged "7 both covered" ((variants both pick).replace "pure contract" "reads(v) contract"),
   judged "7 one" (variants ["requires v^[i] is Some"] pick),
   judged "7 ints" (spelled ["requires v^[i] <= 3_u64", "requires v^[k] <= 3_u64"] chosen "j" "reads(v)"),
   judged "8" JoinInputs.nestedBreaks,
   judged "10 equal" (fnProgram "same(i: u64, b: u64) -> r: u64 pure" []
    (sameValue ++ ["invariant low: x <= i;", "invariant high: i <= x;", "return x;"])),
   judged "10 joined later" (fnProgram "same(i: u64, b: u64) -> r: u64 pure" []
    (sameValue ++ ["let after = x;", "invariant low: x <= i;", "invariant high: i <= x;", "return x;"])),
   judged "10 different roots" (spelled ["requires v^[i] <= 3_u64"] sameValue "x" "reads(v)")] ++
    (JoinRootsTesting.exits false).map (fun t => judged t.what t.text DeclaredPlaces.params) ++
    windows.flatMap (fun p => (reading p).map (p.what ++ ·))

open ChapterSettingCases in
def trial (extra : Bool) : List Bool :=
  let setting : StateSetting := { ChapterSettingCases.σ with
    measureFacts := fun ty m x y =>
      if !extra then ChapterSettingCases.σ.measureFacts ty m x y
      else if m == "pages.len" then
        [.cmp .le y (.measure x "len"),
         .truth2 .bor (.cmp .ne (.measure x "len") (number 0)) (.cmp .eq y (number 0)),
         .truth2 .bor (.cmp .le (.measure x "len") (number 0)) (.cmp .lt (number 0) y)]
      else if (m == "len" || m == "head") && ChapterSettingCases.σ.hasMeasure ty "cap" then
        [.cmp .le y (.measure x "cap")]
      else ChapterSettingCases.σ.measureFacts ty m x y }
  let test := fun (ty : Ty) (r g : Rel) =>
    let st := stateAtEntry setting
      { fn := "f", params := [("w", .owned ty, false), ("i", .owned Ty.u64, false)], ctx := {},
        contract := { params := ["w", "i"], result := "result", requires := [.rel r], ensures := [] } }
    st.WellFormed && ObligationProblem.derives st (.holds .localInvariant 0 (.rel g) none)
  let less := fun m => Rel.cmp .lt (.name "i") (measureOf m)
  [test slotsT (less "len") (less "cap"), test slotsT (less "cap") (less "len"),
   test ringT (less "head") (less "cap"), test pagedT (less "len") (less "cap"),
   test pagedT (.cmp .le (number 1) (measureOf "len")) (.cmp .le (number 1) (measureOf "pages.len")),
   test pagedT (.cmp .eq (measureOf "len") (number 0)) (.cmp .eq (measureOf "pages.len") (number 0))]

#eval show IO Unit from do
  throw (IO.userError (s!"measures {trial false} -> {trial true}\n" ++ String.intercalate "\n" probes))

end MissingFactsProbe
