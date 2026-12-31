import Whitefoot.ReadProgram.Parallel.Defs
import Whitefoot.ViewsStatements
import Whitefoot.QueryAnswers
import Fixtures.ProgramSource

namespace ParallelLaws
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures
local instance : DecidableEq Ty := Ty.decEq

def pair := bundle "fn main() -> result: unit pure {\n  let x = 1_u64;\n  let y = 2_u64;\n  return unit;\n}\n"
def times := bundle "fn main() -> result: unit pure {\n  for (\n    i in 2_u64..4_u64\n  ) {\n    let x = i * i;\n    let y = i;\n  }\n  return unit;\n}\n"
def echo := bundle "fn echo(x: u64) -> result: u64 pure {\n  return x;\n}\n\nfn main() -> result: unit pure {\n  let a = 1_u64;\n  let b = echo(x: a);\n  let c = echo(x: a);\n  return unit;\n}\n"

def testViews (r : Parallel) : List Bool :=
  let ps := r.calls.points
  let bs := ps.bodies.prog
  let vm : ViewMap := ⟨fun k => (ps.bodies.parts[k]?.map Prod.fst).getD "", fun _ j => j⟩
  let fs := r.calls.functions
  let st := r.calls.nodeStates
  let tc := r.calls.cells
  letI := r.built.typeSys
  let pr := fun k j q => (fs.fn? (vm.name k)).any fun f => ((st (vm.name k) j).withRow f.boundary).pr q
  [functionsAgree bs fs vm, signaturesAgree bs fs vm, bodiesAgree bs fs st vm, rowsAgree bs fs st vm, nodesAgree bs fs vm, accessesAgree tc pr bs fs st vm, argumentsAgree tc pr bs fs st vm, writesFromRows bs, formationsAgree tc pr bs fs st vm, coarseCallsOk fs st, otherEventsTyped tc bs,
   writtenStructural tc pr bs, constantsUnwritten tc pr bs, accepted tc pr bs,
   fs.all fun f => (fnCheck fs (st f.name) f).isNone]

-- Compare the actual lookup used by Points.inputs with StateReading's source code.
def points (r : Parallel) (pt : SourcePt) := do
  let ps := r.calls.points
  let (i,j) ← r.code.nodeOf ps.bodies pt
  let back ← ps.sourcePoint i j
  let states := statesOf r.symbolic ObligationProblem.derives
  return (j, (SPt.of pt).phase, back.phase, (states.lookup (SPt.of pt)).isSome,
    (states.lookup (SPt.of back)).isSome)

-- Freeze only the old occurrence equation to test its incompatibility.
theorem badOccurrence {r : Parallel} {st : State r.input.chapterSetting} {args : List String}
    {op : String} {inv : Inventory} {bs : List Bound} {o : Occurrence}
    (row : r.params.rowReading st op args = some (.occurrence inv bs o))
    (different : o.ctx.itvs ≠ o.consts.map constItv) :
    ¬ ∃ ownTy : MT → Option Ty, ∀ s name xs inv' bs' occ,
        r.params.rowReading s name xs = some (.occurrence inv' bs' occ) →
        readOccurrence ownTy s name xs = some occ := by
  rintro ⟨_,raw⟩
  exact different (readOccurrence_spec (raw st op args inv bs o row)).2.2.2.2.2.2

def enriched (r : Parallel) : Bool := Id.run do
  let code := r.symbolic
  let states := statesOf code ObligationProblem.derives
  for (_, i) in code.table do
    for (p, acts) in i.edges do
      if let some st := states.lookup p then
        for (a, k) in acts.zipIdx do
          if let .row _ op args _ := a then
            let before := st.applyAll (acts.take k)
            if let some (.occurrence _ _ occ) := r.params.rowReading before op args then
              if occ.op == .mul && occ.ctx.itvs.all Option.isSome && occ.consts.all Option.isNone && args.length == 2 then
                return true
  return false


-- Only the equality of the structural and executable entries fails.
def expectedViews (checks : List Bool) : Bool :=
  checks == [true,true,false,true,true,true,true,true,true,true,true,true,true,true,true]

def entriesRelated (r : Parallel) := r.calls.readings.all fun (_,b) =>
  firstExecution b.view b.view.vertices b.view.entry == some 0


def outsideEntry (c : CallReading) : Bool :=
  (c.readings.lookup "main").any fun f =>
    !f.view.nodes.isEmpty && f.view.entry >= f.view.nodes.length

#guard [pair,echo,times].all fun src => (readParallel given src).toOption.any fun r =>
  r.unread.isEmpty && expectedViews (testViews r) && entriesRelated r &&
    outsideEntry r.calls && (readCalls r.built r.outer []).any fun c => outsideEntry c

#guard (readParallel given pair).toOption.any fun r =>
  points r {fn := "main", pos := [0]} == some (0,0,0,true,true) &&
  points r {fn := "main", pos := [1]} == some (2,0,0,true,true) && !enriched r

def launch : SourcePt := {fn := "main", pos := [0], phase := loopLaunchPhase, caller := some (.launch (some (2,4)) [] none)}
def resume := {launch with caller := none}
def update := {resume with phase := 3}
-- ReaderSites.same quantifies over all points. Node 7 cannot have both states.
#guard (readParallel given times).toOption.any fun r =>
  enriched r && points r launch == some (2,2,2,true,true) &&
  points r resume == some (7,19,19,false,false) && (points r update).isNone &&
  r.code.nodeOf r.calls.points.bodies resume != r.code.nodeOf r.calls.points.bodies update

theorem noCommonState {R : Reader} {p : SourceProgram} {node : SourcePt → Option (Nat × Nat)} {states heads}
    {i j : Nat} (a : node resume = some (i,j)) (b : node update = some (i,j))
    (x : (R.stateAt p (SPt.of resume)).isSome = false)
    (y : (R.stateAt p (SPt.of update)).isSome = true) :
    ArrivalValues.ReaderSites R p node states heads → False := by
  intro law
  rw [← law.same resume i j a, law.same update i j b, y] at x
  contradiction

-- Evaluate the launch row at the saved range and inspect both resulting
-- member points, including the one for k = 1.
#guard (readParallel given times).toOption.any fun r => Id.run do
  let some s := r.code.siteAt launch | return false
  let .finish (.overlap es _ q) := siteRow r.code.base.params r.code.base.source s launch ([],0) | return false
  let v := r.views launch
  let tab := MemberEntry.table r.code
  return q == resume && es.length == 2 && v.permits r.judges && es.zipIdx.all fun ((pt,xs),k) =>
    let last := {pt with phase := memberReturnPhase}
    (xs.head?.any fun (root,a) => root == binderName "i" [0,0] && root != "i" &&
       match a with
       | .owned (.int 64 false n) => n == 2 + (k : Int)
       | _ => false) &&
    r.inMember pt == some "main" && r.memberEnd pt == none &&
    r.inMember last == none && r.memberEnd last == some "main" &&
    tab.contains (v.member k,true) && MemberEntry.slot s k == 0

-- The old equation quantified over every state, even for pair and echo.
def alternateState (r : Parallel) : Bool :=
  let s := ({} : State r.input.chapterSetting).addNode "x" (.val .own) (.owned Ty.u64)
  match r.params.rowReading s "*" ["x","x"] with
  | some (.occurrence _ _ o) =>
    s.WellFormed && o.consts == [none,none] && o.ctx.itvs.length == 2 && o.ctx.itvs.all Option.isSome
  | _ => false
#guard [pair,echo,times].all fun src => (readParallel given src).toOption.any alternateState

-- For a one-body program the function assignment is forced by functionsAgree.
def impossibleEntry (r : Parallel) : Bool := Id.run do
  let [b] := r.calls.points.bodies.prog | return false
  let [f] := r.calls.functions | return false
  let some v := f.body | return false
  return f.name == "main" && !b.nodes.isEmpty && v.entry >= v.nodes.length
#guard [pair,times].all fun src => (readParallel given src).toOption.any fun r => impossibleEntry r

def emptyBody := bundle "fn main() -> result: unit pure {\n}\n"
def firstInvariant := bundle "fn main() -> result: unit pure {\n  invariant first: 0_u64 <= 1_u64;\n  return unit;\n}\n"
def entryCase (src : SourceProgram) := (readParallel given src).toOption.map fun r =>
  (testViews r, r.calls.readings.map fun (_,b) =>
    (b.view.entry,b.view.nodes.length,(fn11Check b.view).isSome))
-- A body with no executable point remains unread. A leading invariant
-- must remain reachable before the return node.
#guard (entryCase emptyBody).isNone
#guard (entryCase firstInvariant).any fun (checks, entries) =>
  expectedViews checks && entries == [(2,1,false)]

def firstStep := bundle "fn main() -> result: unit pure {\n  invariant first: 0_u64 <= 1_u64;\n  let x = 0_u64;\n  return unit;\n}\n"

#guard (readParallel given firstStep).toOption.any fun r =>
  (r.calls.readings.lookup "main").any fun b =>
    b.view.entry == 4 && (fn11Check b.view).isNone && (b.view.succ 0).contains 1
def loneReturn := bundle "fn main() -> result: unit pure {\n  return unit;\n}\n"
#guard (readParallel given loneReturn).toOption.any fun r =>
  impossibleEntry r && entriesRelated r && expectedViews (testViews r)

theorem entryConflict {b : BodyView Ty} {j : Nat} (outside : b.nodes.length ≤ b.entry)
    (atEntry : j = b.entry) (numbered : j < b.nodes.length) : False := by omega
end ParallelLaws
