import Whitefoot.CallProof.RowNodes
import Whitefoot.DescribeStatements.Premises
import Whitefoot.SafetyPremises.Calls

/-! The origin of a supplied activation, before any entry-value proof.
None of the lemmas assumes that launches are absent. -/

namespace Kernel.SuppliedOrigin

open CallProof

theorem basis {R : Reader} {w : Witness R} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {permits : HostPermits}
    (accepts : R.Accepts src) (calls : CallPremises w src env start received)
    (base : R.TrustedBase permits src env start)
    (free : RaceFreeRuns (R.started src start received) env) :
    letI := R.bodyTypes src
    Laid (R.functions src) (R.started src start received) (w.realization src) :=
  letI := R.bodyTypes src
  ⟨accepts.calls, (calls.realizes free).1, calls.structural, calls.members, base.supplied⟩

/-- Use the present frame itself as the occurrence required by SuppliedRun. -/
theorem current {R : Reader} {w : Witness R} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {ms : Nat → Machine SourcePt}
    {p : Nat} {y : Strand SourcePt} {f : Frame SourcePt}
    (run : RunTo (R.started src start received) env ms p)
    (laid : letI := R.bodyTypes src; Laid (R.functions src) (R.started src start received) (w.realization src))
    (paths : letI := R.bodyTypes src; PathsResolveByStep (R.functions src) (w.realization src))
    (placed : PointsPlaced w src) (hy : y ∈ (ms p).strands) (hf : f ∈ y.frames)
    (outside : ¬ R.InSource src f.point) : SuppliedRun (w.realization src) ms p f.act := by
  letI := R.bodyTypes src
  obtain ⟨fn, point, _⟩ := (laid.frames_known paths.selfTail run p (Nat.le_refl _) y hy).1 f hf
  cases point with
  | node _ _ site _ =>
    have site : (R.layout src).site f.point = some (fn, _) := site
    exact absurd (placed.source _ (.inl (by rw [site]; rfl))) outside
  | ended last =>
    have last : w.memberEnd f.point = some fn := last
    exact absurd (placed.source _ (.inr (by rw [last]; rfl))) outside
  | supplied _ _ _ marked => exact ⟨p, Nat.le_refl _, y, hy, f, hf, rfl, fn, marked⟩

variable {T K C P : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P]
  {prog : Prog T K} {c : C} {r : Realization T P} {env : Env}
  {ms : Nat → Machine P} {p : Nat} {act : ActId}

/-- Locate the issuing turn, its caller and its callee on this history.
The call node alone does not give the machine's control or the arguments. -/
theorem origin (run : RunTo c env ms p) (laid : Laid prog c r)
    (paths : PathsResolveByStep prog r) (seen : SuppliedRun r ms p act) :
    ∃ (j : Nat) (s : StrandId) (st : Strand P) (g : Frame P) (gn : String)
      (k : Nat) (gf : Fn T K) (gb : BodyView T) (site : CallSite) (fd : Fn T K),
      j < p ∧ BeginsAt c env (ms j) s st g (ms (j + 1)) act ∧
      AtNode prog r g.point gn k gf gb ∧ k ∈ reachableVertices gb ∧
      (gb.node k).callSite? = some site ∧ prog.fn? site.callee = some fd ∧ fd.body = none ∧
      ∀ i y z h, i < p → BeginsAt c env (ms i) y z h (ms (i + 1)) act →
        j = i ∧ s = y ∧ g = h := by
  obtain ⟨t, le, fn, fd, began, lookup, body⟩ := supplied_of run laid paths seen
  rcases began.how with first | ⟨j, s, st, g, gn, k, gf, gb, site, edge, node, reach, call, lt, eq⟩ |
      ⟨_, _, _, _, _, _, _, edge, node, _, absent, lt⟩
  · obtain ⟨_, _, start⟩ := began.entry run first le
    obtain rfl := Option.some.inj (lookup.symm.trans start.fn)
    exact absurd (start.body.symm.trans body) (Option.some_ne_none _)
  · have before := Nat.lt_of_lt_of_le lt le
    rw [eq] at lookup
    exact ⟨j, s, st, g, gn, k, gf, gb, site, fd, before, edge, node, reach, call, lookup, body,
      fun _ _ _ _ earlier other => begins_once run edge before other earlier⟩
  · obtain ⟨_, call⟩ := supplied_call run laid paths edge (Nat.lt_of_lt_of_le lt le) seen node
    exact absurd (call.symm.trans absent) (Option.some_ne_none _)

/-- A self-tail transfer would name the caller, which has a body.
When the endpoint is the new frame's first attempt, use that frame directly. -/
theorem first (run : RunTo c env ms p) (laid : Laid prog c r) (paths : PathsResolveByStep prog r)
    {y : StrandId} {z : Strand P} {f : Frame P} (now : RunningFrame c env (ms p) y z f)
    (seen : SuppliedRun r ms p f.act) :
    ∃ j s st g, j < p ∧ BeginsAt c env (ms j) s st g (ms (j + 1)) f.act ∧
      FirstRuns c env ms j f.act (j + 1) := by
  obtain ⟨j, s, st, g, gn, k, gf, gb, site, fd, lt, edge, node, reach, call, lookup, body, _⟩ :=
    origin run laid paths seen
  refine ⟨j, s, st, g, lt, edge, ?_⟩
  rcases Nat.lt_or_eq_of_le (show j + 1 ≤ p from lt) with later | last
  · have stays : ∀ target facts, gb.node k ≠ .tail target facts := by
      intro target facts tail
      have direct : facts.directSelf = true := by
        have ok := (laid.node node.fn node.body reach).2
        rw [tail] at ok
        cases d : facts.directSelf with
        | true => rfl
        | false =>
          exfalso
          simp [nodeCheck, fn10Check, d] at ok
      rw [tail] at call
      change some target = some site at call
      obtain rfl : target = site := Option.some.inj call
      rw [paths.selfTail gn gf gb k _ facts node.fn node.body tail direct] at lookup
      obtain rfl := Option.some.inj (lookup.symm.trans node.fn)
      exact absurd (node.body.symm.trans body) (Option.some_ne_none _)
    obtain ⟨_, _, look, owes, mode, _, frames⟩ := edge.running
    obtain ⟨store, evs, ctl, _, _, ran, _⟩ := ReplaySteps.rowNext edge.step look owes mode frames
    have row : RowAt c env (ms j) s st g ctl := ⟨edge.running, store, evs, ran⟩
    obtain ⟨noTail, noSite⟩ := call_control laid row node reach call stays
    exact first_run run later edge row noTail noSite
  · rw [last]
    exact ⟨lt, ⟨y, z, f, now, rfl⟩, fun _ _ _ _ _ _ => by omega⟩

#print axioms basis
#print axioms current
#print axioms origin
#print axioms first

end Kernel.SuppliedOrigin
