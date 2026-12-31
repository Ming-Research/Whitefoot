import Fixtures.EntryArguments
import Fixtures.HostReading
import Fixtures.Review2401Again
namespace Probe.Review2401Programs
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures
local instance : DecidableEq Ty := Ty.decEq

def generic := modules
  "fn apply<T>(x: T, y: T) -> result: unit pure {
  let a = pkg::a::probe::<T>(p: move x);
  let b = pkg::a::probe::<T>(p: move y);
  return unit;
}
fn run() -> result: unit pure {
  let c = apply::<u64>(x: 1_u64, y: 2_u64);
  return unit;
}
" "public fn probe<T>(p: T) -> result: unit pure doc \"Asks.\";\n" "" "" ""

def updates := modules
  "fn run() -> result: unit pure {
  let x = 1_u64;
  let y = 2_u64;
  set x = pkg::a::probe(old: x, p: &y);
  let spare = 42_u64;
  return unit;
}
" "public fn probe(old: u64, p: &u64) -> result: u64 writes(p) doc \"Asks.\";\n" "" "" ""

def ranges (hi : String) := Kernel.Modules.Fixtures.Forms.inputOf (.graph []) [[], ["a"]]
  [(([], "modules.wfg"), "pkg::a: [];\npkg: [pkg::a];\n\nentry main = pkg::run;\n"),
   (([], "module.wfm"), "public fn run(xs: &Array<u64, 4>) -> result: unit writes(xs) doc \"Runs.\";\n"),
   (([], "main.wf"), "fn run(xs: &Array<u64, 4>) -> result: unit writes(xs) {
  let a = pkg::a::probe(p: &xs^[1_u64.." ++ hi ++ "]);
  let b = 0_u64;
  return unit;
}
"),
   ((["a"], "module.wfm"), "public fn probe(p: &[u64]) -> result: u64 writes(p) doc \"Asks.\";\n"),
   ((["a"], "a.wf"), "")]

def lent := Place.binding ([],0) "lent"
def start : EntryStart := { args := [("xs", .ref lent), (entryName "xs", .ref lent)]
                            caller := [("lent",.fullArray [.int 64 false 3,.int 64 false 4,.int 64 false 5,.int 64 false 6])] }
theorem startOk : start.Formed := OwnFixture.EntryArguments.formed_of_check (by decide +kernel)

def pair := modules
  "fn run() -> result: unit pure {
  let x = 1_u64;
  let y = 2_u64;
  let a = pkg::a::probe(p: &x);
  let b = pkg::a::probe(p: &y);
  return unit;
}
" "public fn probe(p: &u64) -> result: u64 writes(p) doc \"Asks.\";\n" "" "" ""
def scalar := modules
  "fn run() -> result: unit pure {
  let a = pkg::a::probe();
  let b = pkg::a::probe();
  return unit;
}
" "public fn probe() -> result: u64 pure doc \"Asks.\";\n" "" "" ""

def hostLinks (r : ReadProgram.Parallel) : List (String × LinkedDecl) :=
  let _ := r.built.typeSys
  r.outer.calls.filterMap fun c => do
    let t ← r.code.base.params.target c.caller c.offset
    let f ← r.calls.functions.fn? t.name
    let d ← Prelude.linkedDecl f ⟨f.boundary.params.map (·.name),"result",[],[]⟩ none
    return (t.name,d)

def linkedCode (r : ReadProgram.Parallel) : SiteCode :=
  siteCodeOf {r.code.base with source := {r.code.base.source with linked := hostLinks r}}

-- Compare the unchanged parallel reading with the same functions and
-- parameters after adding their clause-free declarations via linkedDecl.
-- This tests the reader and machine. It does not build Reader.Accepts.
def inspect (src : SourceProgram) (raw : List SPos) (first : Nat) (expected : List Nat)
    (arr := false) (update := false) (copied := false) : IO Unit := do
  let .ok r := readParallel given src | throw (IO.userError "read failed")
  let decls := hostLinks r
  let linked := linkedCode r
  unless (typingRefusals src).isEmpty && r.unread.isEmpty && r.code.base.source.linked.isEmpty &&
      !decls.isEmpty && decls.length == r.outer.calls.length &&
      r.code.sites.map (·.first) == raw && linked.sites.map (·.first) == raw ++ [[first]] do
    throw (IO.userError "unexpected typing, reading, or overlap sites")
  let code : Started SiteCode := if arr then ⟨linked, start, startOk⟩ else ⟨linked, {}, EntryStart.formed_empty⟩
  let mut m := Machine.start code
  let mut seen := []
  let mut permitted := false
  for _ in [:20] do
    for st in m.strands do
      let some f := st.frames.head? | continue
      if let some s := linked.siteAt f.point then
        if s.first == [first] then
          let v := linked.launchView f.point
          permitted := v.permits linked.judges && (linked.judges.obligations (v.member 0) matches .proved)
      if !st.member || st.steps != 0 then continue
      let .ok t evs (.host fn args false d ps _) := execRow st.reach
        (Code.rowAt code f.point f.act) m.store [] | continue
      let some (_,j) := r.code.nodeOf r.calls.points.bodies f.point | throw (IO.userError "no node")
      let some body := r.calls.readings.lookup f.point.fn | throw (IO.userError "no body")
      let some site := (body.view.node j).callSite? | throw (IO.userError "no site")
      unless fn == site.callee && (f.point.caller matches some (.member _)) &&
          ps.all (fun z => (m.store.get? (st.reached z)).isSome) do
        throw (IO.userError "wrong callee or storage")
      if arr then
        unless ps == (List.range ps.length).map (fun i => lent.below (Layout.slotPath (i+1))) do
          throw (IO.userError "wrong range order")
      if update then
        unless (args matches [.int 64 false 1]) && d == Place.binding ([],0) (binderName "x" [0]) &&
            ps == [Place.binding ([],0) (binderName "y" [1])] && (t.get? (st.reached d)).isSome &&
            (site.args matches [.byValue false (some _) _ _, .ref _]) do
          throw (IO.userError "wrong update")
      if copied then
        unless (site.args matches [.byValue false (some _) _ _]) &&
            ((RowEvent.accesses evs).map (·.kind) == [.consume]) do
          throw (IO.userError "generic copy discrepancy changed")
      seen := ps.length :: seen
    if !seen.isEmpty then break
    let some n := (nextMachines code {overlap := fun _ _ => true} m).head? | break
    m := n
  unless permitted && seen == expected do
    throw (IO.userError s!"member permission {permitted}, host target lengths {repr seen}")

#eval inspect (ranges "3_u64") [] 0 [2] (arr := true)
#eval inspect (ranges "1_u64") [] 0 [0] (arr := true)
#eval inspect scalar [] 0 [0,0]
#eval inspect pair [[0]] 2 [1,1]
#eval inspect updates [[0]] 2 [1] (update := true)
-- See #2300 and noCopyConsume.
#eval inspect generic [] 0 [0,0] (copied := true)
open MemberEntry

/-- The same pair of linked calls exercised above. The remaining
acceptance and history hypotheses concern the linked reader throughout. -/
theorem pairHost {R : Reader} {r : ReadProgram.Parallel}
    (read : readParallel given pair = .ok r) (linked : R.code pair = linkedCode r)
    {entry : EntryStart} {received : entry.Formed} {env : Env} {m b : Machine SourcePt}
    {y : StrandId} {k : MemberKey}
    (w : Witness R) (accepted : R.Accepts pair)
    (checks : WaitPoints.Checks (R.code pair) (R.typing pair)) (tells : ViewsTellWaits (R.code pair) (R.views pair))
    (names : ReaderNames (R.code pair).base.params (R.code pair).base.source)
    (past : PrefixInduction.Before (R.started pair entry received) env (fun v => ¬ Race v.trace ∧ Prior v) m)
    (launch : LaunchPreparation w pair entry received env m b y k)
    (typed : ∀ a u, R.ownType pair a = some u → ∀ v, (R.setting pair).typed v a = fitsTy (R.cells pair) u v)
    (history : HostHistory w pair entry received env m b y k) :
    HostAtFinish w pair entry received env m b y k := by
  refine sourceHostOperandsOfSingleLet w accepted checks tells names past ?_ launch typed history
  change SingleLet (R.code pair).base.source
  rw [linked]
  let raw : Reader := { R with
    source := fun _ => r.code.base.source
    params := fun _ => r.code.base.params
    sites := fun _ => r.code.sites }
  exact Review2401Again.withLinks (R := raw) read rfl (hostLinks r)

#print axioms pairHost
end Probe.Review2401Programs
