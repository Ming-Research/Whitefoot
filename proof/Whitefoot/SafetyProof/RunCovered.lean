module

public import Whitefoot.SafetyProof.ReaderPath

/-! # Every arrival of a recorded run is covered

A run of a program keeps, at a loop's header and at a local invariant, that
the state there covers the arrival (`Reader.Run`). The other transfers state no
relation of a value they have not typed, so the source and its acceptance
carry the coverage over them. `CodeRules.seen` follows the run, and
`runsCovered` states it of an accepted source. -/

@[expose] public section


namespace Kernel.StateProof
open Extend DescribeProof ReferentVersions

variable {σ : StateSetting} {c : SrcCode σ} {derive : State σ → Obligation → Bool}
  {good : SPt → ArrivalAt σ → (SValuation → Prop) → Prop} {p : SPt} {a : ArrivalAt σ} {inputs : SValuation → Prop}

/-- One valuation covers each arrival of a run and types what the state there
measures, where the run keeps as much of its headers and its invariants. -/
theorem CodeRules.seen (rules : CodeRules c derive)
    (stated : ∀ p a inputs, SymRun σ c derive good p a inputs → ∃ s, stateAt c derive p = some s)
    (kept : ∀ p a inputs, good p a inputs → ∃ s v, stateAt c derive p = some s ∧ Measured s a inputs v)
    (run : SymRun σ c derive good p a inputs) :
    ∃ s v, stateAt c derive p = some s ∧ Measured s a inputs v := by
  have here := stated _ _ _ run
  induction run with
  | entry p sig a into arr =>
    obtain ⟨t, atP⟩ := here
    obtain ⟨lookup, point⟩ := rules.finish atP (by rw [into]; rfl) (Measured.entry rules.laws arr)
    exact ⟨_, _, lookup, point⟩
  | step p q acts s a b prior out into atP before taken ih =>
    obtain ⟨t, atQ⟩ := here
    obtain ⟨s', v, lookup, m⟩ := ih ⟨_, atP⟩
    obtain rfl := Option.some.inj (lookup.symm.trans atP)
    have ok := rules.intoFormed atQ
    have shape := rules.shape q
    rw [into] at ok shape
    simp only [Into.formedIn, atP, Option.map_some, Option.getD_some] at ok
    obtain ⟨w, m, _⟩ := m.afterActs rules.laws rules.cells taken ok shape
    obtain ⟨lookup, point⟩ := rules.finish atQ (by simp only [into, transferRule, atP, Option.map_some]) m
    exact ⟨_, w, lookup, point⟩
  | join q j fork ins i p acts s a b prior out into input atP before taken ih =>
    obtain ⟨t, atQ⟩ := here
    obtain ⟨s', v, lookup, m⟩ := ih ⟨_, atP⟩
    obtain rfl := Option.some.inj (lookup.symm.trans atP)
    obtain ⟨w, point, _⟩ := rules.join m into input atP atQ taken
    exact ⟨_, w, atQ, point⟩
  | headerEnter q p acts h st a b prior out _ _ _ _ _ _ _ _ _ _ _ has => exact kept _ _ _ has
  | headerNext q p e acts eacts h st est prev a b last prior out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ has =>
    exact kept _ _ _ has
  | invariant q p acts inv site st a b prior out _ _ _ _ _ _ _ has => exact kept _ _ _ has
  | continuation q p a a1 a2 b prior args out _ back ih =>
    cases back with
    | mk _ _ before after info s _ _ _ _ _ _ _ params result view edge atP first call res posts invs last =>
      obtain ⟨t, atQ⟩ := here
      obtain ⟨s', v, lookup, m⟩ := ih ⟨_, atP⟩
      obtain rfl := Option.some.inj (lookup.symm.trans atP)
      have ok := rules.intoFormed atQ
      have shape := rules.shape q
      rw [edge] at ok shape
      simp only [Into.formedIn, atP, Option.map_some, Option.getD_some, Bool.and_eq_true] at ok
      obtain ⟨u, arg, _⟩ := m.afterActs rules.laws rules.cells first ok.1.1
        (fun act mem => shape act (List.mem_append_left _ mem))
      obtain ⟨done, passed⟩ := call u arg.input arg.covered
      obtain ⟨z, _, ret, _⟩ := arg.returned_to rules.laws ok.1.2 a2 view done passed res posts invs
      obtain ⟨w, raw, _⟩ := ret.afterActs rules.laws rules.cells last ok.2
        (fun act mem => shape act (List.mem_append_right _ mem))
      obtain ⟨lookup, point⟩ := rules.finish atQ (by simp only [edge, transferRule, atP, Option.map_some]) raw
      exact ⟨_, w, lookup, point⟩
  | others p a b inputs _ start place took away ih =>
    obtain ⟨s, v, lookup, m⟩ := ih here
    exact ⟨s, v, lookup, m.others rules.laws start place took (away s lookup v m.input m.covered)⟩

/-- Each arrival of a run of an accepted program is seen, those the run passes
on the way included, since each of them ends a run of its own. -/
theorem run_seen {R : Reader} {src : SourceProgram} (rules : MeasureRules R src)
    (sound : DerivesSound (R.setting src) (R.derives src)) {p : SPt} {a : ArrivalAt (R.setting src)}
    {inputs : SValuation → Prop} (run : R.Run src p a inputs) : R.Seen src p a inputs :=
  (rules.code sound).seen (fun p a inputs run => by
    obtain ⟨s, lookup, _⟩ := (acceptedTransfersFormed R src rules.accepts rules.reads rules.laws).state p a inputs run
    exact ⟨s, lookup⟩) (fun _ _ _ has => has) run

end Kernel.StateProof

namespace Kernel

theorem runsCovered : RunsCovered := by
  intro R src accepts reads laws sound p a inputs run
  obtain ⟨st, v, lookup, m⟩ := StateProof.run_seen ⟨accepts, reads, laws⟩ sound run
  exact ⟨st, v, lookup, m.input, m.covered, m.holds⟩

#print axioms runsCovered

end Kernel
