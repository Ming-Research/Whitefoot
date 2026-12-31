module

public import Whitefoot.ConcurrencyProof.ForeignNames
public import Whitefoot.ConcurrencyProof.FrameRepeated
public import Whitefoot.ConcurrencyProof.GuardPoints
public import Whitefoot.ConcurrencyProof.SerialAbove
public import Whitefoot.WalkChoice

/-!
# A step after another strand's step (#779)

A strand that steps at a machine, and waits there at no atomic statement,
steps too after a step of another strand there: its record is the same, each
strand it joins has completed, its host call has its outcome, and no strand is
stuck in code whose executions are safe (`strandAfter`). After the point of
another strand's statement every step is taken as it was, with alike events
(`afterPoint`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel.StepAfter

open StepSquare

variable {C P : Type} [Code C P] {c : C} {env : Env} {m p w u' : Machine P} {a b : StepSource} {s t : StrandId}
  {y : Strand P} {o : ObjId} {reads : List Access}

/-- The record of a strand the other step does not concern. -/
theorem sameRecord (reach : Reaches c env (Machine.start c) m) (one : stepAt c env m a = some p)
    (look : m.strand? t = some y) (ne : t ≠ a.concerns) : p.strand? t = some y := by
  have same : p.strand? t = m.strand? t := Classical.byContradiction fun d => by
    have := ((frameRecords C P c env m p a reach one).1 t ne d).1
    rw [look] at this
    cases this
  exact same.trans look

theorem strandAfter (safe : SafeRuns c env) (calm : env.inputs.termination = none)
    (reach : Reaches c env.unordered (Machine.start c) m) (one : stepAt c env.unordered m a = some p)
    (two : stepAt c env.unordered m (.strand t) = some w) (ne : t ≠ a.concerns) (plain : ¬ GuardPoints.Waits m t)
    (still : p.ended = none) : ∃ q, stepAt c env.unordered p (.strand t) = some q := by
  have record := (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record
  obtain ⟨n, es, raw⟩ := stepBy_next (two : stepBy c env.unordered m t = some w)
  obtain ⟨hend, ⟨y, look, active⟩, room⟩ := stepStrand_next_shape raw
  have there := sameRecord reach one look ne
  obtain ⟨n', es', raw'⟩ := SerialAbove.goes (env := env.unordered) still there active exhausted_unordered
    ((safe p (reach.tail one)).1 t)
    (fun ids cells next mode owes => by
      refine List.find?_eq_none.mpr fun i hi => ?_
      have joins : y.mode.joins i = true := by
        rw [mode]
        exact List.contains_iff_mem.mpr hi
      obtain ⟨z, hz⟩ := (StrandOrigins.everyone reach _ y look).kids i
        (List.mem_append_right _ (IndependentReads.joins_mem joins))
      have done := (StrandTrace.joinsFirst record two (by intro h; cases h) look owes joins).1 z hz
      obtain ⟨z', hz', done'⟩ := (completedStays C P c env.unordered m p a i one).1 ⟨z, hz, done⟩
      rw [hz']
      simp [done'])
    (fun k dest ws next owes mode => by
      simp only [stepStrand, hend, look, active, room, owes, mode, Bool.false_eq_true, ↓reduceIte] at raw
      cases raw)
    (fun o hd seen next r _ mode => absurd ⟨y, o, hd, seen, next, look, mode⟩ plain)
  refine ⟨commit n' es', ?_⟩
  show stepBy c env.unordered p t = some _
  unfold stepBy
  rw [raw']
  dsimp only
  rw [stepInTurn_free calm]
  rfl

/-- A step after the point of another strand's statement. -/
theorem afterPoint (guards : GuardsNameNoWord c) (calm : env.inputs.termination = none)
    (reach : Reaches c env.unordered (Machine.start c) m) (one : stepAt c env.unordered m (.strand s) = some p)
    (waits : GuardPoints.Waits m s) (two : stepAt c env.unordered m b = some w) (live : b ≠ .terminate)
    (ne : b.concerns ≠ s) (plain : ¬ GuardPoints.Waits m b.concerns) :
    ∃ q, Side SameStrand c env b m w p q := by
  obtain ⟨x, o, hd, seen, next, look, mode⟩ := waits
  obtain ⟨reads, G⟩ := GuardPoints.point guards reach one look mode
  have active : ∀ z, m.strand? s = some z → z.completed = false := by
    intro z hz
    obtain ⟨_, _, raw⟩ := stepBy_next (one : stepBy c env.unordered m s = some p)
    obtain ⟨_, ⟨z', look', active⟩, _⟩ := stepStrand_next_shape raw
    obtain rfl := Option.some.inj (hz.symm.trans look')
    exact active
  exact side frameRepeats reach (reach.tail one) two (G.agrees reach one active two live ne plain fun i => by
    show terminatesBy env i = false
    unfold terminatesBy
    rw [calm])

end Kernel.StepAfter
