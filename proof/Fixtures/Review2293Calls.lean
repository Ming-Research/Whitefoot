import Fixtures.HeldSubscriptsTesting
import Fixtures.ProgramCalls
import Fixtures.ReadBodyRows

/-!
# Borrowed elements and runs beside moves, read from the source [GRAM-13, REF-4, EFF-5]

A field move consumes its owner [WIN-3]. The call compares all evaluated positions
against that owner, even when the selected borrow itself survives the move.
-/

namespace Review2293.Runs

open HeldSubscriptsTesting

private def both : String :=
  "fn both(at: &u64, run: &[u64], token: Token) -> made: u64 reads(at), reads(run) {\n" ++
    "  let n = run^.len +wrap token.number;\n  return at^ +wrap n;\n}\n\n"

private def withBoth (source : String) : String := source.replace "fn main" (both ++ "fn main")

private def kept : List (String × String) := [
  ("two runs of one array", withBoth (text "both(at: &v[s.lo..s.hi][s.k], run: &v[s.lo..s.hi][s.k..s.top], token: move s.token)")),
  ("two runs of one held run",
    withBoth (heldText "both(at: &r^[s.lo..s.hi][s.k], run: &r^[s.lo..s.hi][s.k..s.top], token: move s.token)")),
  ("a return", (parameterText false "look(at: &v^[s.lo..s.hi][s.k], token: move s.token)").replace
    "  let x = look(at: &v^[s.lo..s.hi][s.k], token: move s.token);\n  return x;"
    "  return look(at: &v^[s.lo..s.hi][s.k], token: move s.token);"),
  ("a discarded call", (text "look(at: &v[s.lo..s.hi][s.k], token: move s.token)").replace
    "  let x = look(at: &v[s.lo..s.hi][s.k], token: move s.token);\n  let y = x;"
    "  look(at: &v[s.lo..s.hi][s.k], token: move s.token);")]

#eval show IO Unit from do
  let wrong := kept.filterMap fun (what, source) =>
    if judged source == some (true, true, true, 0, 0, 0) then none else some s!"{what}: {repr (judged source)}"
  unless wrong.isEmpty do throw (IO.userError ("\n".intercalate wrong))

end Review2293.Runs

namespace Kernel.ReadProgram.Fixtures.Review2293

private def program (functions body : String) : SourceProgram := processBundle
  ("nocopy struct Token {\n  number: u64;\n}\n\n" ++
   "nocopy struct Slot {\n  lo: u64;\n  hi: u64;\n  k: u64;\n  token: Token;\n}\n\n" ++
   "fn look(at: &u64, token: Token) -> made: u64 reads(at) {\n  return at^ +wrap token.number;\n}\n\n" ++
   "fn both(a: &u64, b: &u64, token: Token) -> made: u64 reads(a), reads(b) {\n" ++
   "  let n = a^ +wrap b^;\n  return n +wrap token.number;\n}\n\n" ++ functions ++
   "fn run() -> result: u64 pure {\n  let v = array_filled::<u64, 3>(value: 1_u64);\n" ++
   "  let t = Token(number: 1_u64);\n  let s = Slot(lo: 0_u64, hi: 3_u64, k: 1_u64, token: move t);\n" ++
   "  let t2 = Token(number: 1_u64);\n  let s2 = Slot(lo: 0_u64, hi: 3_u64, k: 1_u64, token: move t2);\n" ++ body ++ "}\n\n" ++
   "fn main() -> status: std::process::ExitStatus pure {\n  let x = run();\n" ++
   "  return std::process::exit_status(code: 0_u8);\n}\n")

private def one (call : String) : SourceProgram := program "" s!"  let x = {call};\n  return x;\n"

private def pair (first second : String) : SourceProgram := program
  ("fn pair(v: &Array<u64, 3>, s: Slot, s2: Slot) -> (a: u64, b: u64) reads(v) contract {\n" ++
    "  requires s.k <= 2_u64;\n  requires s2.k <= 2_u64;\n  requires s.token.number <= 2_u64;\n" ++
    "  requires s2.token.number <= 2_u64;\n} {\n  return " ++ first ++ ", " ++ second ++ ";\n}\n\n")
  "  let (x, y) = pair(v: &v, s: move s, s2: move s2);\n  return x;\n"

private def firstSafe := "look(at: &v^[1_u64], token: move s.token)"
private def firstIndependent := "look(at: &v^[s2.k], token: move s.token)"
private def secondSafe := "look(at: &v^[1_u64], token: move s2.token)"
private def firstRead := "look(at: &v^[s.k], token: move s.token)"
private def firstTaken := "look(at: &v^[s.token.number], token: move s.token)"
private def secondRead := "look(at: &v^[s2.k], token: move s2.token)"
private def secondTaken := "look(at: &v^[s2.token.number], token: move s2.token)"

private def singleCases : List (String × SourceProgram × List String) := [
  ("two borrows", one "both(a: &v[s.k], b: &v[s.lo], token: move s.token)",
    ["EFF-5 both(a: &v[s.k], b: &v[s.lo], token: move s.token);"]),
  ("the first of two borrows", one "both(a: &v[s.token.number], b: &v[s.k], token: move s.token)",
    ["EFF-5 both(a: &v[s.token.number], b: &v[s.k], token: move s.token);"]),
  ("the second of two borrows", one "both(a: &v[s.k], b: &v[s.token.number], token: move s.token)",
    ["EFF-5 both(a: &v[s.k], b: &v[s.token.number], token: move s.token);"]),
  ("another record of the same type", one "look(at: &v[s2.token.number], token: move s.token)", []),
  ("an endpoint under the moved part", one "look(at: &v[s.lo..s.token.number][s.lo], token: move s.token)",
    ["EFF-5 look(at: &v[s.lo..s.token.number][s.lo], token: move s.token);"]),
  ("a run of a run", one "look(at: &v[s.lo..s.hi][s.lo..s.token.number][s.lo], token: move s.token)",
    ["EFF-5 look(at: &v[s.lo..s.hi][s.lo..s.token.number][s.lo], token: move s.token);"]),
  ("an assignment", program "" "  let x = 0_u64;\n  set x = look(at: &v[s.token.number], token: move s.token);\n  return x;\n",
    ["EFF-5 look(at: &v[s.token.number], token: move s.token);"]),
  ("a discarded call", program "" "  look(at: &v[s.token.number], token: move s.token);\n  return 0_u64;\n",
    ["EFF-5 look(at: &v[s.token.number], token: move s.token);"]),
  ("a return", program "" "  return look(at: &v[s.token.number], token: move s.token);\n",
    ["EFF-5 look(at: &v[s.token.number], token: move s.token);"]),
  ("a return of a sibling", program "" "  return look(at: &v[s.k], token: move s.token);\n",
    ["EFF-5 look(at: &v[s.k], token: move s.token);"]),
  ("only the upper endpoint", one "look(at: &v[0_u64..s.hi][1_u64], token: move s.token)",
    ["EFF-5 look(at: &v[0_u64..s.hi][1_u64], token: move s.token);"]),
  ("only the lower endpoint", one "look(at: &v[s.lo..3_u64][1_u64], token: move s.token)",
    ["EFF-5 look(at: &v[s.lo..3_u64][1_u64], token: move s.token);"]),
  ("a moved field through a reference", program ""
    "  let r = &s.token.number;\n  return look(at: &v[r^], token: move s.token);\n",
    ["EFF-5 look(at: &v[r^], token: move s.token);"]),
  ("an independent field through a reference", program ""
    "  let r = &s2.token.number;\n  return look(at: &v[r^], token: move s.token);\n", []),
  ("a saved field through a reference", program ""
    "  let r = &s.token.number;\n  let k = r^;\n  return look(at: &v[k], token: move s.token);\n", []),
  ("a previous capture", program "" "  let r = &v[s.k];\n  return look(at: r, token: move s.token);\n", [])]

-- Each call numbers its own held operands from zero.
private def pairCases : List (String × SourceProgram × List String) := [
  ("a list, neither", pair firstSafe secondSafe, []),
  ("a list, both siblings", pair firstRead secondRead, [s!"EFF-5 {firstRead}, {secondRead};"]),
  ("a list, the first", pair firstTaken secondRead, [s!"EFF-5 {firstTaken}, {secondRead};"]),
  ("a list, both conflict", pair firstRead secondTaken, [s!"EFF-5 {firstRead}, {secondTaken};"]),
  ("a list, independent then safe", pair firstIndependent secondSafe, []),
  ("a list, independent then sibling", pair firstIndependent secondRead, [s!"EFF-5 {secondRead};"]),
  ("a list, independent then taken", pair firstIndependent secondTaken, [s!"EFF-5 {secondTaken};"]),
  ("a list, the second sibling", pair firstSafe secondRead, [s!"EFF-5 {secondRead};"]),
  ("a list, the second", pair firstSafe secondTaken, [s!"EFF-5 {secondTaken};"])]

/-- Trace both calls independently of their verdict. A repeated field path
still has two source spans, two capture symbols and two evaluation rows. -/
private def pairOrigins (src : SourceProgram) : Option (List Bool) := do
  let b := builtOf given src
  let o := outerOf b
  let data ← readCalls b o []
  let prm := data.points.code.base.params
  let f ← b.source.fns.find? (·.params == ["v", "s", "s2"])
  let reading ← data.readings.lookup f.name
  let part ← (data.points.bodies.parts.lookup f.name).join
  let r ← recordBody b f
  let self ← b.boundary? r.caller
  let (i, stmt) ← r.statement [0]
  let [left, right] ← r.boundaryCalls i stmt | none
  let [(some 21, m), (some 23, n)] := heldRows prm b.source f [0] | none
  let [x] := rowExprs m.stmt | none
  let [y] := rowExprs n.stmt | none
  let recover := writtenCallAt prm b.source f [0]
  let point := fun phase => ({ fn := f.name, pos := [0], phase } : SourcePt)
  let (fn, j, _) ← data.points.callOccurrence (point 21)
  let (_, k, _) ← data.points.callOccurrence (point 23)
  let facts := (data.points.inputs b o (chapterInput b o prm) r part self fn).facts
  let check := fun (phase node : Nat) (call : Modules.CallW) (expr : Tree) => do
    let written ← recover phase expr
    let [child] := written.kids | none
    let span ← b.siteOf child
    let .call site _ ← reading.view.nodes[node]? | none
    let target ← callTarget b o r.caller.inst call
    let [(_, borrowed), _] ← (writtenArguments prm b.source f.name target written).map
      (fun args => callArgs args.1) | none
    let [.ref [path], _] := site.args | none
    let some (.path ⟨.refParam "v", [.index _ actual]⟩) := (data.nodeStates f.name node).resolve path | none
    let expected ← match borrowReads [borrowed] with
      | [] => pure []
      | [(0, offset)] => do
        let place ← b.siteOf offset
        let sym ← (facts node).captures.lookup place
        let original ← part.written.lookup sym
        guard (sym == actual && original.same offset)
        let (root, steps) ← match offset.tokens.map (·.text) with
          | [name, ".", "k"] => some (name, [RStep.field "k"])
          | [name, ".", "token", ".", "number"] => some (name, [RStep.field "token", .field "number"])
          | _ => none
        pure [(0, CodePath.mk (.binding root) steps)]
      | _ => none
    return (actual, [span == call.site, reading.sites.lookup node == some span,
      site.callee == target, site.borrowOffsets == expected])
  let (a, first) ← check 21 j left x
  let (d, second) ← check 23 k right y
  return [decide (j < k), decide (left.site.start < right.site.start), a != d,
    (recover 21 y).isNone, (recover 23 x).isNone,
    [0, 22, 17].all fun ph => (data.points.callOccurrence (point ph)).isNone &&
      (recover ph x).isNone && (recover ph y).isNone] ++ first ++ second

#eval Kernel.Modules.Fixtures.Forms.demand <| pairCases.flatMap fun (what, src, _) =>
  let got := pairOrigins src
  if got == some (List.replicate 14 true) then [] else [s!"{what}, return origins: {reprStr got}"]

#eval Kernel.Modules.Fixtures.Forms.demand <| (singleCases ++ pairCases).flatMap fun (what, src, want) =>
  let got := callVerdicts src
  let errors := typingRefusals src
  if errors.isEmpty && got == some want then []
  else
    let b := builtOf given src
    let why := if got.isSome then [] else
      match readCallsChecked b (outerOf b) [] with
      | .error failures => failures.map fun u => (u.form, u.site.map (lineAt src))
      | .ok _ => []
    [s!"{what}: typing {errors}, calls {reprStr got}, expected {want}, unread {reprStr why}"]

/-- The same texts as the formation checks. Only bindings evaluated before the call
remove the accesses to the consumed owner from the argument comparison. The model does not
read the length of a run yet, so the calls that take one have no verdict. #2090 adds the
reading and replaces that expectation: EFF-5 as written, accepted with the positions saved. -/
private def positionVerdict (source : String) (saved : Bool) : List String :=
  let src := processBundle source
  let errors := typingRefusals src
  let got := callVerdicts src
  let rest := (source.splitOn "  let x = ")[1]?.getD ""
  let line := (rest.splitOn "\n").headD ""
  let b := builtOf given src
  let why : List (ReadBodies.Unread × Option String) := match readCallsChecked b (outerOf b) [] with
    | .error failures => failures.map fun u => (u.form, u.site.map (lineAt src))
    | .ok _ => []
  let length := (line.splitOn "].len,").length == 2
  let good := if length then
      got.isNone && match why with
        | [(.runLength, some at_)] => at_ == "let x = " ++ line
        | _ => false
    else got == some (if saved then [] else ["EFF-5 " ++ line])
  if errors.isEmpty && good then []
  else [s!"{line}, saved {saved}: typing {errors}, calls {reprStr got}, unread {reprStr why}"]

#eval Kernel.Modules.Fixtures.Forms.demand <| HeldSubscriptsTesting.positionPrograms.flatMap fun (source, _) =>
  positionVerdict source false ++ positionVerdict (HeldSubscriptsTesting.savePositions source) true

#eval checkSiblingRange
#eval checkSiblingIndex

/-- The first result reads i without making a call. Only the second i belongs to
the supplied call, even when its parameter name is misspelled. -/
def popPair (label : String) : String :=
  "fn pop_at(part: &[Slots<u64, 4>], i: u64) -> (index: u64, value: u64) " ++
  "writes(part[i].last), writes(part[i].len) contract {\n" ++
  "  requires i < part^.len;\n  requires 0_u64 < part^[i].len;\n} {\n" ++
  "  return i, take_back(" ++ label ++ ": &part^[i]);\n}\n\n" ++
  "fn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n"

#guard (functionNamesAt [] (some [])).isNone
#guard (functionNamesAt [.node "callee" []] none).isNone

def badNames := ["a call does not name its callee's parameters in declared order"]

private def popReads (label : String) : Option (List Bool) := do
  let b := builtOf given (processBundle (popPair label))
  let data ← readCalls b (outerOf b) []
  let prm := data.points.code.base.params
  let f ← b.source.fns.find? (·.params == ["part", "i"])
  let s ← stmtAt f.body [0]
  let ([first, e], 1, false) ← listStage? prm b.source f.name s.stmt 22 | none
  let [a] := operandsOf first | none
  let [(0, index)] := borrowReads (operandsOf e) | none
  let [t] := index.tokens | none
  let [u] := a.tokens | none
  guard (u.text == "i" && t.text == "i" && u.start < t.start)
  let (target, _) ← instanceOf? prm b.source f.name none e
  let reading ← data.readings.lookup f.name
  let (_, j, _) ← data.points.callOccurrence { fn := f.name, pos := [0], phase := 22 }
  let .call site _ ← reading.view.nodes[j]? | none
  let p : CodePath := ⟨.binding "i", []⟩
  let paths : OffsetTargets := fun k arg x =>
    if k == 0 && arg == 0 && x.tokens.head?.map (·.start) == some t.start then some [p] else none
  let recover := fun phase name => sourceReads paths prm b.source f [0] phase e name
  let (kids, names) ← writtenArguments prm b.source f.name site.callee e
  let decl ← boundaryOf data.functions site.callee
  let actual ← functionNamesAt kids (some (decl.params.map (·.name)))
  let span ← b.siteOf index
  let origin ← b.siteOf a
  let call ← b.siteOf (.node "call" kids)
  let before := ((popPair label).splitOn "return i,").headD ""
  let start := before.toUTF8.size + 35
  let wrong : OffsetTargets := fun _ _ x => if x.same a then some [p] else none
  return [(reading.view.nodes.filterMap NodeView.callSite?).length == 1,
    reading.sites.lookup j == some call, site.callee == target.name,
    target.params == decl.params.map (fun param => (param.name, param.mode)),
    names == ["window"] && (callArgs kids).map Prod.fst == [some label],
    actual == (if label == "window" then [] else badNames),
    origin.start < span.start && span.start == start && span.stop == start + 1,
    site.borrowOffsets == [(0, p)], recover 22 site.callee == some [(0, p)],
    (recover 22 f.name).isNone && [0, 17, 21, 23].all (fun ph => (recover ph site.callee).isNone),
    (sourceReads wrong prm b.source f [0] 22 e site.callee).isNone,
    !({ site with borrowOffsets := [] } : CallSite).readsSource paths prm b.source f [0] 22 e,
    !({ site with borrowOffsets := [(1, p)] } : CallSite).readsSource paths prm b.source f [0] 22 e]

#eval Kernel.Modules.Fixtures.Forms.demand <| ["window", "buffer"].flatMap fun label =>
  let got := popReads label
  if got == some (List.replicate 13 true) then []
  else [s!"take_back {label}, occurrence, target, labels, spans, reads and mutations: {reprStr got}"]

end Kernel.ReadProgram.Fixtures.Review2293

namespace Review2293.Owners

open Kernel Kernel.ReadBodies Kernel.ReadBodies.Fixtures
open Kernel.Modules.Fixtures.Forms (headText mainText)

local instance : DecidableEq Ty := Ty.decEq

/-- The rules the ownership check refuses a body by. Every bound holds and no two offsets are
told apart. With `instance_` the function is read as an instance of a generic one. -/
private def rulesOf (body : String) (instance_ := false) : List String :=
  let text := "struct Token { number: Box<u64>; } " ++
    "struct Slot { k: u64; cells: Array<u64, 3>; token: Token; } " ++
    "fn look(at: &u64, token: Token) -> made: u64 reads(at) { return at^; } " ++
    "fn peek(run: &[u64], token: Token) -> made: u64 reads(run) { return run^.len; } " ++
    "fn f(v: Array<u64, 3>, s: Slot) -> result: unit pure { " ++ body ++ " return unit; }"
  match inputsFrom (headText ++ text ++ mainText) with
  | none => ["no program"]
  | some inp => match readBodies { inp with prm := { inp.prm with concrete := fun _ => instance_ } } with
    | .error us => [showUnread us]
    | .ok r =>
      let holds : Query Ty → Bool := fun q => match q with
        | .apart .. | .ne .. => false
        | _ => true
      ((checkOwnership inp.tc (fun _ _ => holds) r.prog).map (·.rule)).eraseDups

-- A move of a part ends the whole record [WIN-3], so a run of its own array has nothing left
-- to refer to [REF-2]. A borrow of another array passes the same move, whatever fields of the
-- record its offsets were read from: they are evaluated before the move [GRAM-13].
#eval show IO Unit from do
  let wrong := [("look(at: &v[1_u64]", true), ("look(at: &v[s.k]", true), ("look(at: &v[0_u64..3_u64][s.k]", true),
      ("peek(run: &v[0_u64..3_u64][0_u64..s.k]", true), ("look(at: &s.cells[0_u64..3_u64][1_u64]", false),
      ("look(at: &s.cells[0_u64..3_u64][s.k]", false), ("peek(run: &s.cells[0_u64..3_u64][1_u64..1_u64]", false)].filterMap
    fun (borrow, allowed) =>
      let text := s!"let x = {borrow}, token: move s.token);"
      let found := rulesOf text
      let good := if allowed then found == [] else found.any fun r => r == "REF-2" || r == "OWN-17"
      if good then none else some s!"{borrow}: {found}, and {rulesOf text true} in an instance of a generic function"
  unless wrong.isEmpty do throw (IO.userError ("\n".intercalate wrong))

end Review2293.Owners

namespace HeldSubscriptsTesting

open Kernel Fixture DeclaredPlaces Probe.Calls
open Kernel.ReadProgram (functionNamesAt)
open Kernel.ReadProgram.Fixtures.Review2293 (badNames)

/-- Hold the same arguments in all three calls. The legacy projection checks
the zipped names, which can conceal an omitted label. Offset attribution must
remain available independently of that check. -/
def labelledLook (labels : Bool) (name : String) : String :=
  let args := if labels then name ++ ": &v[s.k], token: move s.token" else "&v[s.k], move s.token"
  text ("look(" ++ args ++ ")")

private def restoredLabels (labels : Bool) (name : String) : Option (List (Option String) × Bool × Bool) := do
  let tree ← treeOf (labelledLook labels name)
  let src := readSource tree
  let f ← src.fn? "main"
  let [m] := heldMoves DeclaredPlaces.params src f [3] afterPartMove | none
  let [e] := rowExprs m.stmt | none
  let w ← writtenCallAt DeclaredPlaces.params src f [3] afterPartMove e
  let [.node "call" ck] := w.kids | none
  let p := loc "s" [.field "k"]
  let paths : OffsetTargets := fun k i a =>
    if k == 0 && i == 0 && a.tokens.map (·.text) == ["s", ".", "k"] then some [p] else none
  let (kids, names) ← writtenArguments DeclaredPlaces.params src f.name "look" w
  guard (names == ["at", "token"] && (callArgs kids).map Prod.fst == (callArgs ck).map Prod.fst)
  guard (functionNamesAt kids (some names) == some (if labels && name == "at" then [] else badNames))
  let got := sourceReads paths DeclaredPlaces.params src f [3] afterPartMove e "look"
  return ((callArgs ck).map Prod.fst, (suppliedOperands DeclaredPlaces.params src "look" w).isSome,
    got == some [(0, p)])

#eval show IO Unit from do
  let mut errors := []
  for (labels, name) in [(true, "at"), (true, "to"), (false, "")] do
    let got := restoredLabels labels name
    let want := if labels then [some name, some "token"] else [none, none]
    unless got == some (want, name != "to", true) do
      errors := errors ++ [s!"look {name}, labels / legacy projection / source reads: {reprStr got}"]
  unless errors.isEmpty do throw (IO.userError ("\n".intercalate errors))

end HeldSubscriptsTesting
