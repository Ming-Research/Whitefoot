import Whitefoot.SafetyProof.FirstHomes
import Whitefoot.CalleeDescendants
import Whitefoot.CalleeInterval
import Fixtures.LaunchHomes
import Lean

namespace Probe.Review2400
open Kernel Kernel.CalleeRows Kernel.DescribeProof.MemberStacks Kernel.MemberEntry

private def root : ActId := ([], 0)
private def parent : Frame SourcePt :=
  { point := { fn := "main", pos := [0] }, act := root, origin := [] }
private def table (a : ActId) : MemberAt :=
  ⟨"main", [0], root, [], [], [("x", a)], []⟩
private def frame (a : ActId) : Frame SourcePt :=
  { point := { fn := "main", pos := [0], phase := memberReturnPhase,
               caller := some (.member (table a)) }, act := ([0], 0), origin := [0] }
private def gone : ActId := ([], 1)
private def code (b : SourceCodeK) : Started SiteCode :=
  ⟨⟨b, [{ fn := "main", first := [0], count := 2 }]⟩, {}, EntryStart.formed_empty⟩
private def ledger : CalleeRows.Ledger := [([0], ⟨[], 0, 0, true⟩)]

-- Both points pass the old role and position tests, but only one table
-- could have been installed by this starter.
private theorem good (b : SourceCodeK) (a : ActId) : (code b).code.Good (frame a).point :=
  ⟨rfl, fun h => (h rfl).elim⟩

private theorem saved : SavedAt parent (frame root).point := by
  intro w h
  change some (table root) = some w at h
  cases h
  exact ⟨["x"], rfl⟩

example : (frame gone).point.memberOf = (frame root).point.memberOf ∧
    ¬ SameRole (frame gone).point (frame root).point ∧ ¬ SavedAt parent (frame gone).point := by
  refine ⟨rfl, fun eq => ?_, fun h => ?_⟩
  · have bad : some (table gone) = some (table root) := eq.2
    cases bad
  · have bad : root = gone := h.fromStarter (w := table gone) rfl (name := "x") List.mem_cons_self
    cases bad

example (b : SourceCodeK) :
    Stack ledger (code b) (some parent) [frame root] ∧
    (code b).code.Good (frame gone).point ∧
    Wraps parent.readAct (frame gone).point ∧
    ¬ Stack ledger (code b) (some parent) [frame gone] := by
  refine ⟨Stack.child (good b root) ⟨"main", [0], rfl⟩ saved (List.prefix_append [] [0])
    ⟨rfl, _, List.mem_cons_self⟩, good b gone, ⟨"main", [0], rfl⟩, ?_⟩
  intro st
  rcases st.homes.1 (table gone) rfl "x" gone List.mem_cons_self with
    ⟨_, impossible, _⟩ | ⟨_, eq, bad⟩
  · cases impossible
  · cases eq
    cases bad

-- During the launch pre-read, testing only the .member caller loses the table.
private def prepared : SourcePt :=
  { fn := "main", pos := [0,0], caller := some (.launch none [] (some (table gone))) }

example : LaunchNames parent prepared ∧ ¬ SavedAt parent prepared := by
  refine ⟨(fun _ h => by cases h), fun h => ?_⟩
  have bad : root = gone := h.fromStarter (w := table gone) rfl (name := "x") List.mem_cons_self
  cases bad

-- A context cannot use a fictitious waiting starter to justify a stale table.
example (m : Machine SourcePt) :
    ¬ ∃ p, Waiting m { id := [0], frames := [frame root] } p ∧ Homes p [frame root] := by
  rintro ⟨p, wait, homes⟩
  rcases homes.1 (table root) rfl "x" root List.mem_cons_self with
    ⟨_, impossible, _⟩ | ⟨_, eq, _⟩
  · cases impossible
  · cases (wait.1 rfl).symm.trans eq

-- The visible home is live in both stores. Removing the intermediate
-- copy invalidates the inherited target only. A fresh copy hides it.
private def cell : Cell := { cell := Place.binding root "x", family := .mark .unit }
private def outer := Launch.childStrand [] [] [cell] {} 0 ((frame root).point, [])
private def inner (cs : List Cell) :=
  Launch.childStrand [0] [0] cs outer.reach 0 ((frame root).point, [])
private def missing : Store := { acts := [root, ([0,0], 0)] }

example : (table root).home ([0],0) "x" ∈ missing.acts ∧
    (inner []).reached cell.cell = copyPlace ([0],0) 0 ∧
    (inner [cell]).reached cell.cell = copyPlace ([0,0],0) 0 ∧
    ¬ ExternalLive missing (inner []) cell.cell ∧ ExternalLive missing (inner [cell]) cell.cell := by
  refine ⟨by decide, rfl, rfl, fun h => ?_, ?_⟩
  · exact (by decide : ([0],0) ∉ missing.acts) (h ([0],0) (copyName 0) rfl (by decide))
  · intro a name hit other
    have eq : Root.binding ([0,0],0) (copyName 0) = .binding a name := congrArg Place.root hit
    exact (other (Root.binding.inj eq).1.symm).elim

-- Even a prefix ending exactly at this state suffices. No launch,
-- success of a subsequent step, or facts about other schedules are needed.
theorem atCut {c : Started SiteCode} {ty : SourceTyping} {env : Env}
    {ms : Nat → Machine SourcePt} {j : Nat} {x : Strand SourcePt} {g : Frame SourcePt}
    {fs : Frames} (i : Inputs c ty) (r : RunTo c env ms j)
    (look : (ms j).strand? x.id = some x) (active : x.completed = false)
    (top : x.frames = g :: fs) (name : String) :
    homeIn g.point.inside g.act name ∈ (ms j).store.acts :=
  (i.alignedAt r (Nat.le_refl _)).homeLive (r.started (Nat.le_refl _)) name x g fs look active top

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey}

-- Recover the layers and launch together. The only reader conditions
-- needed beyond the birth argument are site formation, texts and once.
set_option maxHeartbeats 1000000 in
theorem atBirth {permits : HostPermits} (w : Witness R) (ok : R.Accepts src)
    (base : R.TrustedBase permits src env start)
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (past : PrefixInduction.Before (R.started src start received) env (fun u => ¬ Race u.trace ∧ Prior u) m)
    (birth : MemberStart (R.started src start received) env m y k b)
    (formed : SitesFormed (R.code src))
    (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (once : (R.typing src).SettlesAsRows (R.code src).base.params (R.code src).base.source) :
    ∃ ms p j, RunTo (R.started src start received) env ms p ∧ ms p = m ∧ ms (j+1) = b ∧
      MemberEntry.Layers (R.started src start received) env (R.judges src) (R.views src) ms p j y ∧
      ∃ st g es cs q, CallProof.MemberLaunch (R.started src start received) env ms p j st g es cs q y k ∧
        ∀ outer, g.point.inside = some outer → ∀ name, outer.home g.act name ∈ (ms j).store.acts := by
  obtain ⟨contexts, facts⟩ := sourceBirth w ok base names past birth
  obtain ⟨u, s, edge⟩ := facts.launch
  obtain ⟨ms, p, j, run, last, lt, pre, post⟩ := edge.history
  obtain ⟨layers, st, g, es, cs, q, _, L, _⟩ := edge.indexed ms p j run last lt pre post
  have i : Inputs (R.started src start received) (R.typing src) := ⟨contexts, formed, texts, once⟩
  exact ⟨ms, p, j, run, last, post, layers, st, g, es, cs, q, L, launchHomes i run L⟩

example (w : Witness R) (ok : R.Accepts src) (rows : Kernel.RowPremises w src env start received)
    (formed : SitesFormed (R.code src))
    (decls : DeclarationsAgree R src) (agree : HostArgumentsAgree R src env start)
    (prep : LaunchPreparation w src start received env m b y k)
    (evals : PrefixEvaluation w src start received env m b y k)
    (host : HostAtFinish w src start received env m b y k) :
    FirstInputs w src start received env m b y k :=
  firstInputsOfCuts w decls agree prep evals (enclosingHomes w ok rows formed) host

example (w : Witness R) (ok : R.Accepts src) (rows : Kernel.RowPremises w src env start received)
    (formed : SitesFormed (R.code src)) {fn args dest ps q}
    (cut : HostCut w src start received env m b y k fn args dest ps q) :
    ∀ outer, cut.g.point.inside = some outer → ∀ name,
      outer.home cut.g.act name ∈ (cut.ms cut.j).store.acts :=
  launchHomes (CalleeRows.inputs rows ok.contexts formed) cut.run cut.launch

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for mod in [`Whitefoot.CalleeStack, `Whitefoot.CalleeRoles, `Whitefoot.CalleeInstall,
      `Whitefoot.CalleeControl, `Whitefoot.CalleeSteps, `Whitefoot.CalleeInterval,
      `Whitefoot.CalleeDescendants, `Whitefoot.DescribeProof.MemberFrames,
      `Whitefoot.SafetyProof.LaunchHomes, `Whitefoot.SafetyProof.FirstHomes, `Fixtures.LaunchHomes] do
    let some i := env.header.moduleNames.findIdx? (· == mod) | throwError m!"missing {mod}"
    for n in env.header.moduleData[i]!.constNames do
      for a in (← liftCoreM <| collectAxioms n) do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
          throwError m!"{n} uses {a}"

end Probe.Review2400
