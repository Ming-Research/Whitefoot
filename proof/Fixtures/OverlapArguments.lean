import Fixtures.ConcurrencyPremises
import Fixtures.FragmentRelations
import Whitefoot.OverlapCase
import Whitefoot.OverlapStall
import Whitefoot.Walk

/-! # Argument evaluation in members of a source site

Both calls in the forwarding cases read the binding of `p` and pass
its target `x`. The members must account for both places in the store
before their call. A looping first member distinguishes an argument
evaluated at launch from one evaluated when the second member runs.
-/

namespace OverlapArguments

open Kernel Probe.ConcurrencyPremises

def source : Source :=
  readSource (.node "program" (judgedItems (linesBytes [
    "fn stay(actual_slot: &u64) -> result: unit pure {",
    "  return unit;",
    "}",
    "",
    "fn main() -> status: std::process::ExitStatus pure {",
    "  let x = 0_u64;",
    "  let p = &x;",
    "  stay(actual_slot: p);",
    "  stay(actual_slot: p);",
    "  return std::process::exit_status(code: 0_u8);",
    "}"
  ])))

def code : SiteCode := siteCodeOf { source, params := overlapCaseParams }

#guard code.sites == [{ fn := "main", first := [2], count := 2 }]

def target := Place.binding ([], 0) (binderName "x" [0])
def operand := Place.binding ([], 0) (binderName "p" [1])

-- Check the callee bindings, independently of its unused parameter.
def forwards {P : Type} (m : Machine P) : Bool :=
  let targets := m.trace.toList.filterMap fun e =>
    match e.kind with
    | .refBind (.binding _ "actual_slot") ts _ => some ts
    | _ => none
  m.ended == some [(.owned (exitStatusValue 0))] && targets == [[target], [target]]

def reads {P : Type} (binding : Place) (m : Machine P) : List StrandId :=
  m.trace.toList.filterMap fun e =>
    match e.kind with
    | .access a => if a.kind == .read && a.place == binding then some e.origin else none
    | _ => none

def checkCalls {C P : Type} [Code C P] (c : C) (env : Env) (binding : Place)
    (origins : List StrandId → Bool) : Bool :=
  walk c env.unordered (fun m => rowsStayLocalAt c env.unordered m && soloRowsAt c env.solo m)
    (fun _ _ => ()) (fun _ m => forwards m && origins (reads binding m)) 20 () (Machine.start c)

-- The launch first reads the reference variables its members name, in the
-- strand that launches them (`readRefs`); each call then reads its operand.
def inOrder (ids : List StrandId) : Bool := ids == [[], [0], [1]]
def eitherOrder (ids : List StrandId) : Bool := inOrder ids || ids == [[], [1], [0]]

-- Check delivery and locality separately so a missing call can be
-- distinguished from a read attributed to the wrong origin.
#guard checkCalls code.base {} operand (· == [[], []])
#guard checkCalls code {} operand (fun _ => true)
#guard checkCalls code overlapTaken operand (fun _ => true)
#guard checkCalls code {} operand inOrder
#guard checkCalls code overlapTaken operand eitherOrder

-- The site is in a second activation. Its parameter selects a place in
-- the first activation that no name in the second one's scope denotes.
def nested : SiteCode := {
  sites := [{ fn := "relay", first := [0], count := 2 }]
  base.params := overlapCaseParams
  base.source := readSource (.node "program" (judgedItems (linesBytes [
    "fn stay(actual_slot: &u64) -> result: unit pure {",
    "  return unit;",
    "}",
    "fn relay(p: &u64) -> result: unit pure {",
    "  stay(actual_slot: p);",
    "  stay(actual_slot: p);",
    "  return unit;",
    "}",
    "fn main() -> status: std::process::ExitStatus pure {",
    "  let x = 0_u64;",
    "  relay(p: &x);",
    "  return std::process::exit_status(code: 0_u8);",
    "}"
  ]))) }

def parameter := Place.binding ([], 1) "p"

#guard nested.sites.all (sitePermitted overlapCaseParams nested.base.source)
#guard checkCalls nested.base {} parameter (· == [[], []])
#guard checkCalls nested {} parameter (fun _ => true)
#guard checkCalls nested overlapTaken parameter (fun _ => true)
#guard checkCalls nested {} parameter inOrder
#guard checkCalls nested overlapTaken parameter eitherOrder

-- At launch the repeated operand refers only to the inner binding.
-- The second statement's literals need no binding at all.
def repeated : SiteCode := {
  sites := [{ fn := "main", first := [1, 0, 1], count := 2 }]
  base.params := overlapCaseParams
  base.source := readSource (.node "program" (judgedItems (linesBytes [
    "fn pair(a: u64, b: u64) -> result: unit pure { return unit; }",
    "fn main() -> status: std::process::ExitStatus pure {",
    "  let x = 0_u64;",
    "  if true {",
    "    let x = 1_u64;",
    "    pair(a: x, b: x);",
    "    pair(a: 2_u64, b: 3_u64);",
    "  }",
    "  return std::process::exit_status(code: 0_u8);",
    "}"
  ]))) }

#guard repeated.sites.all (sitePermitted overlapCaseParams repeated.base.source)
#guard
  let pt : SourcePt := { fn := "main", pos := [1, 0, 1] }
  let act : ActId := ([3], 2)
  match Code.rowAt repeated pt act with
  | .finish (.overlap [(_, [(_, .ref p _)]), (_, [])] [] _) =>
    p == Place.binding act (binderName "x" [1, 0, 0])
  | _ => false

-- The later call reads an independent binding. Its absence in the trace
-- is meaningful even when the first member never returns.
def delayed : SiteCode := {
  sites := [{ fn := "main", first := [3], count := 2 }]
  base.params := overlapCaseParams
  base.source := readSource (.node "program" (judgedItems (linesBytes (overlapStallLines.flatMap fun l =>
    if l == "  let right = 0_u64;" then [l, "  let value = 5_u64;"]
    else if l == "  store(slot: &right, value: 5_u64);" then ["  store(slot: &right, value: value);"]
    else [l])))) }

def later := Place.binding ([], 0) (binderName "value" [2])

def whileSpinning {C P : Type} [Code C P] (c : C) (env : Env) (schedule : List StrandId)
    (expected : List StrandId) : Bool :=
  (stepsAlong c env.unordered schedule (Machine.start c)).any fun m =>
    m.store.get? overlapCaseLeft == some (.owned (.int 64 false 3)) &&
    m.store.get? later == some (.owned (.int 64 false 5)) && reads later m == expected

#guard delayed.sites.all (sitePermitted overlapCaseParams delayed.base.source)
#guard whileSpinning delayed.base {} (List.replicate 8 []) []
#guard whileSpinning delayed {} (List.replicate 8 []) []
#guard whileSpinning delayed overlapTaken [[], [], [], [], [0], [0], [0]] []
#guard whileSpinning delayed overlapTaken [[], [], [], [], [0], [0], [0], [1]] [[1]]

-- The stand-in for the boundary judgment does not read structs. Force
-- the site to exercise a consumption of a type that lacks copy [OWN-16].
def movingBase : SourceCodeK := {
  params := Fixture.params
  source := readSource (.node "program" (judgedItems (linesBytes [
    "nocopy struct Token { number: u8; }",
    "fn spin() -> result: unit pure { loop {} }",
    "fn take(item: Token) -> result: unit pure { return unit; }",
    "fn main() -> status: std::process::ExitStatus pure {",
    "  let token = Token(number: 7_u8);",
    "  spin();",
    "  take(item: move token);",
    "  return std::process::exit_status(code: 0_u8);",
    "}"
  ]))) }

def moving : SiteCode := ⟨movingBase, [{ fn := "main", first := [1], count := 2 }]⟩

def consumption {C P : Type} [Code C P] (c : C) (e : Env) (ss : List StrandId)
    (origins : List StrandId) : Bool :=
  (stepsAlong c e.unordered ss (Machine.start c)).any fun m =>
    let token := Place.binding ([], 0) (binderName "token" [0])
    let events := m.trace.toList.filterMap fun ev =>
      match ev.kind with
      | .access a => if a.kind == .consume && a.place == token then some ev.origin else none
      | _ => none
    let value := Held.owned (.agg false 0 (.full (.int 8 false 7) .nil))
    events == origins &&
      if origins.isEmpty then m.store.get? token == some value
      else (m.store.get? token).isNone &&
        m.store.get? (Place.binding ([1], 1) "item") == some value

#guard !moving.sites.any (sitePermitted movingBase.params movingBase.source)
#guard consumption movingBase {} [[], [], [], []] []
#guard consumption moving {} [[], [], [], []] []
#guard consumption moving overlapTaken [[], []] []
#guard consumption moving overlapTaken [[], [], [1]] [[1]]

-- A member received just the address of relay's parameter. The target,
-- its owner and the binding supplying it are distinct from that frame.
def child : Frame Unit := { point := (), act := ([0], 0), origin := [0] }
def strand : Strand Unit := { id := [0], frames := [child], member := true }

def before (h : Held) : Machine Unit :=
  let s := bindArgs {} ([], 0) [("x", .owned .unit)]
  let s := bindArgs s ([], 1) [("p", h), ("other", h)]
  { store := bindArgs s child.act [("%arg.p", .ref parameter)], strands := [strand],
    members := [([0], { origin := [], site := 0, index := 0, taken := true })] }

def read (p : Place) : RowEvent := .access { kind := .read, place := p } none

def allowed (s : Machine Unit) (es : List RowEvent) (h : Held) : Bool :=
  rowSourcesB {} s strand child es (.call () [("actual_slot", h)] [] ())

def original := Held.ref (Place.binding ([], 0) "x")
def unrelated := Held.ref (Place.binding ([], 0) "y")
def incoming := before original

#guard allowed incoming [read parameter] original
#guard !allowed incoming [] original
#guard !allowed incoming [read parameter] unrelated
#guard !allowed incoming [read (Place.binding ([], 1) "other")] original
#guard !allowed incoming [.access { kind := .write, place := parameter } none, read parameter] original
#guard !allowed incoming [.access { kind := .consume, place := parameter } none, read parameter] original
#guard !allowed incoming [.access { kind := .read, place := parameter, updateTarget := true } none] original
#guard !allowed incoming (RowEvent.ofWrite { kind := .write, place := parameter } parameter unrelated ++
    [read parameter]) unrelated

-- A reference written to the member's own binding cannot justify itself.
def own := Place.binding child.act "local"
#guard !allowed incoming (RowEvent.ofWrite { kind := .write, place := own } own unrelated ++
    [read own]) unrelated
#guard !allowed { incoming with members := [] } [read parameter] original
#guard !rowSourcesB {} incoming strand child [read parameter]
    (.overlap [((), [("x", original)])] [] ())
#guard !rowSourcesB {} incoming strand child [read parameter]
    (.start () [("x", original)] none ())
#guard !allowed incoming [read parameter, read (Place.binding ([], 0) "x")] original

/-- A member that has a copy of the parameter writes it back as `h`. -/
def handedBack (h : Held) : Bool :=
  let copy := Place.binding child.act "p"
  let s := { incoming with store := bindArgs incoming.store child.act [("p", h), ("%arg.p", .ref parameter)] }
  rowSourcesB {} s strand child
    (read copy :: RowEvent.ofWrite { kind := .write, place := parameter } parameter h) (.ret [])

-- The parameter's activation can name `x`; it can name no binding of the
-- member, nor one it holds no reference to.
#guard handedBack original
#guard !handedBack (.ref (Place.binding child.act "local"))
#guard !handedBack unrelated
#guard !handedBack (.ref (Place.binding ([], 0) "x") [own])
#guard !handedBack (.range own.run [])

-- The base and first element alone cannot authorize the second element.
def visibleBase := Place.binding ([], 0) "x"
#guard handedBack (.range visibleBase.run [visibleBase])
#guard !handedBack (.range visibleBase.run [visibleBase, own])

def base := Place.binding ([], 0) "array"
def first : Place := { base with path := [0] }
def second : Place := { base with path := [1] }
def rangeStore := before (.range base.run [first, second])

#guard allowed rangeStore [read parameter] (.range base.run [first, second])
#guard !allowed rangeStore [read parameter] (.range base.run [second, first])
#guard !allowed rangeStore [read parameter] (.range first.run [first, second])
#guard !allowed rangeStore [read parameter] (.ref first)

end OverlapArguments
