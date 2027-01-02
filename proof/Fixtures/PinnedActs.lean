import Fixtures.ActChecks
import Whitefoot.StateProof.Pinned

/-!
# Acts taken under one valuation, taken under every one the path admits

`pinActs` checks a list of acts from an arrival under the one valuation of an
execution. `pinActs_sound` gives `ActsTaken`, which speaks of each valuation the
path admits, where the valuation pins the state's values before the acts, and
that it pins them after the acts too. So a check of one execution gives an edge
of a state path, and says nothing of whether a state covers the arrival.
-/

namespace StatementInstances

open Kernel StateProof

variable {σ : StateSetting}

/-- The conditions of `ActPins` on the versions an act reads. -/
def versionsKnown (st : State σ) : Act σ → Bool
  | .read _ root path => st.versionRead root path
  | .form _ root path _ extent => extent.isNone || st.versionRead root path
  | .measureAt _ root path m => st.versionRead root path || st.measureKnown root path m
  | _ => true

def pinsB (st : State σ) (act : Act σ) (batch : List (String × Option Held)) : Bool :=
  (st.nodes.all fun n => (batch.lookup n.name).isNone) &&
    (((st.perform act).nodes.all fun n => st.has n.name || (batch.lookup n.name).isSome) &&
      (Act.readsNodes act && versionsKnown st act))

theorem pinsB_sound {st : State σ} {act : Act σ} {batch : List (String × Option Held)}
    (h : pinsB st act batch = true) : ActPins st act batch := by
  simp only [pinsB, Bool.and_eq_true] at h
  obtain ⟨fresh, all, reads, known⟩ := h
  refine ⟨fun n mem => Option.isNone_iff_eq_none.1 (List.all_eq_true.1 fresh n mem), fun n mem new => ?_, reads, ?_, ?_⟩
  · have one := List.all_eq_true.1 all n mem
    rw [new, Bool.false_or] at one
    exact one
  · rintro name root path (rfl | ⟨ty, e, rfl⟩)
    · exact known
    · simpa only [versionsKnown, Option.isNone_some, Bool.false_or] using known
  · rintro name root path m rfl
    exact known

variable [DecidableEq σ.Ty]

/-- The arrival after one act and the valuation that pins the state there. -/
def pinAct (history : HistoryOf σ) (later : SValuation) (st : State σ) (act : Act σ) (a : ArrivalAt σ)
    (c : SValuation) : Option (ArrivalAt σ × SValuation) :=
  let batch := supplied st act later
  if pinsB st act batch && State.makesPinned st act then
    (takeAct history later st (c.supply batch) a act).bind fun b =>
      if keepsB (st.perform act) (c.supply batch) (placed (c.supply batch) b) then some (b, placed (c.supply batch) b)
      else none
  else none

def pinActs (history : HistoryOf σ) (later : SValuation) :
    State σ → List (Act σ) → ArrivalAt σ → SValuation → Option (ArrivalAt σ × SValuation)
  | _, [], a, c => some (a, c)
  | st, act :: acts, a, c =>
    (pinAct history later st act a c).bind fun x => pinActs history later (st.perform act) acts x.1 x.2

theorem pinAct_sound (constants : ∀ x, σ.constant x = none) (laws : StateLaws σ) {history : HistoryOf σ}
    {later : SValuation} {st : State σ} {act : Act σ} {a b : ArrivalAt σ} {prior : SValuation → Prop}
    {c d : SValuation} (wf : st.WellFormed = true) (formed : act.formedIn st = true) (pinned : Pinned st a prior c)
    (h : pinAct history later st act a c = some (b, d)) :
    (∀ v, prior v → CoversUnder σ st a v → ∃ batch : List (String × Option Held),
      (∀ n ∈ st.nodes, batch.lookup n.name = none) ∧ ActTaken σ st (v.supply batch) a b act) ∧
      Pinned (st.perform act) b (FromAct st act a b prior) d := by
  unfold pinAct at h
  dsimp only at h
  split at h
  case isFalse => cases h
  case isTrue ok =>
    obtain ⟨pins, makes⟩ := Bool.and_eq_true_iff.1 ok
    obtain ⟨x, took, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    case isFalse => cases h
    case isTrue keeps =>
      cases h
      have taken := takeAct_sound constants took
      obtain ⟨sub, wfT⟩ := Identities.perform_ok laws wf formed
      exact pinned.act laws wf formed (pinsB_sound pins)
        (fun u alike one => made_of alike wf wfT sub makes one taken) (keepsB_sound keeps) taken

/-- A checked act is an ordinary one under every valuation the path admits. -/
theorem pinAct_ordinary {history : HistoryOf σ} {later : SValuation} {st : State σ} {act : Act σ} {a b : ArrivalAt σ}
    {prior : SValuation → Prop} {c d : SValuation} (wf : st.WellFormed = true) (pinned : Pinned st a prior c)
    (h : pinAct history later st act a c = some (b, d)) : ExchangeOrigin.Ordinary st a prior act := by
  cases act with
  | through ref place w ver =>
    unfold pinAct at h
    dsimp only at h
    split at h
    case isFalse => cases h
    case isTrue ok =>
      obtain ⟨_, took, _⟩ := Option.bind_eq_some_iff.1 h
      intro v holds cover
      have alike := (pinned.alike wf holds cover).trans
        (Alike.supply (st := st) c (pinsB_sound (Bool.and_eq_true_iff.1 ok).1).fresh).symm
      rw [alike.reference]
      exact ⟨takeAct_valid took, alike.symm.resolves (takeAct_resolves took)⟩
  | _ => trivial

/-- **A checked list of acts is taken from the arrival under every valuation the
path admits**, and the valuation it ends with pins the state after them. -/
theorem pinActs_sound (constants : ∀ x, σ.constant x = none) (laws : StateLaws σ) {history : HistoryOf σ}
    {later : SValuation} : ∀ {acts : List (Act σ)} {st : State σ} {a b : ArrivalAt σ} {prior : SValuation → Prop}
      {c d : SValuation}, st.WellFormed = true → st.actsFormed acts = true → Pinned st a prior c →
      pinActs history later st acts a c = some (b, d) →
      ∃ out, ActsTaken σ st acts a b prior out ∧ Pinned (st.applyAll acts) b out d
  | [], st, a, b, prior, c, d, _, _, pinned, h => by
    cases h
    exact ⟨prior, .nil st a prior, pinned⟩
  | act :: acts, st, a, b, prior, c, d, wf, formed, pinned, h => by
    obtain ⟨⟨m, e⟩, one, rest⟩ := Option.bind_eq_some_iff.1 h
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨taken, next⟩ := pinAct_sound constants laws wf formed.1 pinned one
    obtain ⟨out, tail, last⟩ := pinActs_sound constants laws (Identities.perform_ok laws wf formed.1).2 formed.2
      next rest
    exact ⟨out, .cons st act acts a m b prior out (permit := .ordinary (pinAct_ordinary wf pinned one)) taken tail, last⟩

end StatementInstances
