import Fixtures.ConcurrencyPremises
import Fixtures.Provisional
import Whitefoot.OverlapCase
import Whitefoot.OverlapStall
import Whitefoot.Walk

/-! # A permitted pair forwarding the same reference

Both calls read the binding of `p` and pass its target `x`. The members
must be able to account for both places in the store before their call.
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
  m.ended == some (.owned (exitStatusValue 0)) && targets == [[target], [target]]

def reads {P : Type} (binding : Place) (m : Machine P) : List StrandId :=
  m.trace.toList.filterMap fun e =>
    match e.kind with
    | .access a => if a.kind == .read && a.place == binding then some e.origin else none
    | _ => none

def checkCalls {C P : Type} [Code C P] (c : C) (env : Env) (binding : Place)
    (origins : List StrandId → Bool) : Bool :=
  walk c env.unordered (fun m => rowsStayLocalAt c env.unordered m && soloRowsAt c env.solo m)
    (fun _ _ => ()) (fun _ m => forwards m && origins (reads binding m)) 20 () (Machine.start c)

def eitherOrder (ids : List StrandId) : Bool := ids == [[0], [1]] || ids == [[1], [0]]

#guard checkCalls code.base {} operand (· == [[], []])
#guard checkCalls code {} operand (fun _ => true)
#guard checkCalls code overlapTaken operand (fun _ => true)
#guard checkCalls code {} operand (· == [[0], [1]])
#guard checkCalls code overlapTaken operand eitherOrder

-- The site is in a second activation. Its parameter selects a place in
-- the first activation that no name in the second one's scope denotes.
def nested : SiteCode := siteCodeOf {
  params := overlapCaseParams
  source := readSource (.node "program" (judgedItems (linesBytes [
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

#guard nested.sites == [{ fn := "relay", first := [0], count := 2 }]
#guard checkCalls nested.base {} parameter (· == [[], []])
#guard checkCalls nested {} parameter (fun _ => true)
#guard checkCalls nested overlapTaken parameter (fun _ => true)
#guard checkCalls nested {} parameter (· == [[0], [1]])
#guard checkCalls nested overlapTaken parameter eitherOrder

/-! ## Entry with the caller's binding addresses

Run the source's call row in each member. The machine still supplies its
own fresh activation, origin, current store and reach. -/

structure Trial where
  program : SiteCode

abbrev Point := SourcePt × Option ActId

def plain (p : SourcePt) (_ : List Passed) : Point := (p, none)

def memberEntry (f : SourceFn) (caller : ActId) (pos : SPos) :
    Option (Point × List (String × Held)) := do
  let pi ← posInfo f pos
  let names := pi.stmt.subtrees.filterMap fun
    | .node "pbase" [.leaf x] => List.lookup x.text pi.scope
    | _ => none
  let args := names.eraseDups.map fun n => ("%arg." ++ n, Held.ref (Place.binding caller n))
  return (({ fn := f.name, pos }, some caller), args)

def launch (src : Source) (s : Site) (act : ActId) : Option (Control Point) := do
  let f ← src.fn? s.fn
  let entries ← s.positions.mapM (memberEntry f act)
  let last ← s.positions.getLast?
  let pi ← posInfo f last
  let ((pos, phase), _) ← pi.next
  return .overlap entries [] ({ fn := s.fn, pos, phase }, none)

def lookup (p : SourcePt) (f : SourceFn) (pos : SPos) : Option PosInfo := do
  let i ← posInfo f pos
  if p.fn == f.name && p.pos == pos then
    return { i with next := i.next.map fun _ => ((pos, 10), []) }
  return i

instance : Code Trial Point where
  entry t := (t.program.base.source.entryPt, none)
  rowAt t pt act :=
    let c := t.program
    let src := c.base.source
    match pt with
    | (p, some caller) => sourceRowWith plain c.base.params src (lookup p) p caller
    | (p, none) =>
      if p.phase == 10 then .finish (.ret none)
      else match c.siteAt p with
      | some s =>
        match launch src s act with
        | some ctl => .finish ctl
        | none => .outside "missing member or continuation"
      | none => sourceRowWith plain c.base.params src posInfo p act

-- Compare the trace with the checks on and off, so a missing call cannot
-- be mistaken for a locality failure.
def memberTrace (t : Trial) (env : Env) (p : Place) (origins : List StrandId → Bool) : Bool :=
  walk t env.unordered (fun _ => true) (fun _ _ => ())
    (fun _ m => forwards m && origins (reads p m)) 20 () (Machine.start t)

#guard memberTrace ⟨code⟩ {} operand (· == [[0], [1]])
#guard memberTrace ⟨code⟩ overlapTaken operand eitherOrder
#guard memberTrace ⟨nested⟩ {} parameter (· == [[0], [1]])
#guard memberTrace ⟨nested⟩ overlapTaken parameter eitherOrder
#guard checkCalls (Trial.mk code) {} operand (· == [[0], [1]])
#guard checkCalls (Trial.mk code) overlapTaken operand eitherOrder
#guard checkCalls (Trial.mk nested) {} parameter (· == [[0], [1]])
#guard checkCalls (Trial.mk nested) overlapTaken parameter eitherOrder

def premises (c : SiteCode) (e : Env) : Bool :=
  let t := Trial.mk c
  let s : SitesOf SitePlace := { view := c.views, place := sitePlace? }
  walk t e.unordered (premisesAt t c.judges s e ([], 0)) (fun _ _ => ())
    (fun _ m => m.ended == some (.owned (exitStatusValue 0))) 20 () (Machine.start t)

#guard premises code {}
#guard premises code overlapTaken
#guard premises overlapCaseCode {}
#guard premises overlapCaseCode overlapTaken

-- The kernel must follow the enlarged walk with the original per-machine tests.
example : premises overlapCaseCode overlapTaken = true := by decide +kernel

def conflictSite : Trial :=
  ⟨⟨{ params := overlapCaseParams, source := operandReadSource }, overlapCaseSites⟩⟩

def leftIs (n : Int) (m : Machine Point) : Bool :=
  m.ended.isSome && m.store.get? overlapCaseLeft == some (.owned (.int 64 false n))

#guard walk conflictSite ({} : Env).unordered (fun _ => true) (fun _ _ => ())
    (fun _ m => leftIs 1 m) 20 () (Machine.start conflictSite)
#guard walk conflictSite overlapTaken.unordered (fun _ => true) (fun _ _ => ())
    (fun _ m => m.ended.isSome && races m.trace) 20 () (Machine.start conflictSite)
#guard anyWithin conflictSite overlapTaken.unordered (leftIs 0) 20 (Machine.start conflictSite)
#guard anyWithin conflictSite overlapTaken.unordered (leftIs 1) 20 (Machine.start conflictSite)

def stallSize (env : Env) : Option Nat :=
  match closureOf (Trial.mk overlapStallCode) env.unordered (fun _ => true) 80 with
  | .closed ms => some ms.length
  | _ => none

#guard stallSize {} == some 7
/-- info: some 52 -/
#guard_msgs in
#eval stallSize overlapTaken

example : closes (Trial.mk overlapStallCode) overlapTaken.unordered
    (fun m => checkedAt (Trial.mk overlapStallCode) overlapTaken ([], 0) m &&
      m.ended.isNone && !(nextMachines (Trial.mk overlapStallCode) overlapTaken.unordered m).isEmpty)
    52 = true := by decide +kernel

-- A four-step member call, body, callee return and member return.
#guard (stepsAlong (Trial.mk overlapStallCode) overlapTaken.unordered
    [[], [], [], [0], [0], [0], [1], [1], [1], [1]]
    (Machine.start (Trial.mk overlapStallCode))).any fun m =>
  (m.strand? [1]).any (·.completed) &&
  m.store.get? overlapCaseRight == some (.owned (.int 64 false 5))

-- The later call reads an independent binding. Its absence in the trace
-- is meaningful even when the first member never returns.
def delayed : SiteCode := siteCodeOf {
  params := overlapCaseParams
  source := readSource (.node "program" (judgedItems (linesBytes (overlapStallLines.flatMap fun l =>
    if l == "  let right = 0_u64;" then [l, "  let value = 5_u64;"]
    else if l == "  store(slot: &right, value: 5_u64);" then ["  store(slot: &right, value: value);"]
    else [l])))) }

def later := Place.binding ([], 0) (binderName "value" [2])

def whileSpinning {C P : Type} [Code C P] (c : C) (env : Env) (schedule : List StrandId)
    (expected : List StrandId) : Bool :=
  (stepsAlong c env.unordered schedule (Machine.start c)).any fun m =>
    m.store.get? overlapCaseLeft == some (.owned (.int 64 false 3)) &&
    m.store.get? later == some (.owned (.int 64 false 5)) && reads later m == expected

#guard delayed.sites == [{ fn := "main", first := [3], count := 2 }]
#guard whileSpinning delayed.base {} (List.replicate 8 []) []
#guard whileSpinning delayed {} (List.replicate 8 []) []
#guard whileSpinning delayed overlapTaken [[], [], [], [], [0], [0], [0]] []
#guard whileSpinning delayed overlapTaken [[], [], [], [], [0], [0], [0], [1]] [[1]]
#guard whileSpinning (Trial.mk delayed) {} (List.replicate 8 []) []
#guard whileSpinning (Trial.mk delayed) overlapTaken [[], [], [], [], [0], [0], [0]] []
#guard whileSpinning (Trial.mk delayed) overlapTaken [[], [], [], [], [0], [0], [0], [1]] [[1]]

-- The stand-in for the boundary judgment knows only scalar types. Force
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

#guard (siteCodeOf movingBase).sites.isEmpty
#guard consumption movingBase {} [[], [], [], []] []
#guard consumption moving {} [[], [], [], []] []
#guard consumption moving overlapTaken [[], []] []
#guard consumption moving overlapTaken [[], [], [1]] [[1]]
#guard consumption (Trial.mk moving) {} [[], [], [], []] []
#guard consumption (Trial.mk moving) overlapTaken [[], []] []
#guard consumption (Trial.mk moving) overlapTaken [[], [], [1]] [[1]]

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
  rowSourcesB {} s strand child es (.call () [("actual_slot", h)] none ())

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

def base := Place.binding ([], 0) "array"
def first : Place := { base with path := [0] }
def second : Place := { base with path := [1] }
def rangeStore := before (.range base [first, second])

#guard allowed rangeStore [read parameter] (.range base [first, second])
#guard !allowed rangeStore [read parameter] (.range base [second, first])
#guard !allowed rangeStore [read parameter] (.range first [first, second])
#guard !allowed rangeStore [read parameter] (.ref first)

end OverlapArguments
