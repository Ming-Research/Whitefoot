module

public import Whitefoot.RowTransfers
public import Whitefoot.SafetyProof.MemberJudgments
public import Whitefoot.StateProof.Selections

/-!
# The families a judgment's view reads [OP-17, DER-3]

A subscript is judged in a view of a state: a binding of the length of its base
and one of its offset (`State.lengthAt`, `State.bindOperand`). No such binding
records an operation (`RowsFrom.bindOperand`, `RowsFrom.lengthAt`), so the
quotient families of the view are the state's. Where those are as their rows
publish them, a derivation that only selects instances of them is sound
(`asked_soundly`).
-/

@[expose] public section


namespace Kernel.QuotientProof

open StateProof

variable {σ : StateSetting} {s t : State σ}

namespace RowsFrom

theorem declare (s : State σ) (x root v ver : String) : RowsFrom s (s.declare x root v ver) :=
  perform s (.declare x root v ver) fun _ _ _ _ eq => by cases eq

theorem bindOperand (s : State σ) (root ver x : String) : RowsFrom s (s.bindOperand root ver x).1 := by
  unfold State.bindOperand
  split
  · exact declare _ _ _ _ _
  · exact refl s

theorem bindMeasured {p : ActPath} {m : String} {view : State σ} {t : Term} {ty : σ.Ty}
    (bound : s.bindMeasured p m = some (view, t, ty)) : RowsFrom s view := by
  obtain ⟨base, path⟩ := p
  unfold State.bindMeasured at bound
  cases base with
  | root r =>
    dsimp only at bound
    obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 bound
    cases eq
    exact (measured _ _ _ _ _).trans (bindOperand _ _ _ _)
  | through ref =>
    dsimp only at bound
    obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 bound
    cases eq
    exact (measuredThrough _ _ _ _ _).trans (bindOperand _ _ _ _)

theorem lengthAt {p : ActPath} {r : State σ × Term} (length : s.lengthAt p = some r) : RowsFrom s r.1 := by
  have whole : ((s.bindMeasured p "len").bind fun (view, t, ty) =>
      match fixedLen σ ty t with
      | some n => some (view, n)
      | none => if σ.hasMeasure ty "len" then some (view, .measure t "len") else none) = some r →
      RowsFrom s r.1 := by
    intro h
    obtain ⟨⟨view, t, ty⟩, bound, h⟩ := Option.bind_eq_some_iff.1 h
    have rows := bindMeasured bound
    dsimp only at h
    split at h
    · cases h
      exact rows
    · split at h
      · cases h
        exact rows
      · cases h
  have captured : ∀ ref, (s.lengthNode ref).1.bindOperand "the length" "the length's version" (s.lengthNode ref).2 = r →
      RowsFrom s r.1 := by
    intro ref eq
    rw [← eq]
    exact (same (lengthNode_facts s ref)).trans (bindOperand _ _ _ _)
  unfold State.lengthAt at length
  dsimp only at length
  repeat' split at length
  all_goals first
    | (cases length; done)
    | exact captured _ (Option.some.inj length)
    | exact whole length
    | (rename_i made
       have here := Option.some.inj length
       have first_ := congrArg Prod.fst made
       dsimp only at first_
       rw [← here, ← first_]
       exact (same (lengthNode_facts s _)).trans (bindOperand _ _ _ _))

theorem bindPlace {p : ActPath} {view : State σ} {t : Term} {ty : σ.Ty}
    (bound : s.bindPlace p = some (view, t, ty)) : RowsFrom s view := by
  obtain ⟨base, path⟩ := p
  unfold State.bindPlace at bound
  cases base with
  | root r =>
    dsimp only at bound
    obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 bound
    cases eq
    exact (perform s (.read _ r path) fun _ _ _ _ eq => by cases eq).trans (bindOperand _ _ _ _)
  | through ref =>
    dsimp only at bound
    obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 bound
    cases eq
    exact (perform s (.readThrough _ ref path) fun _ _ _ _ eq => by cases eq).trans (bindOperand _ _ _ _)

end RowsFrom

/-- A state whose families are as their rows publish them has each instance the derivation
selects. -/
theorem _root_.Kernel.SoloMember.Instances.ofPublished (published : Published s.facts) :
    SoloMember.Instances s := by
  intro o t picked _ fr v model
  obtain ⟨_, _, _, _, _, _, valid⟩ := model
  exact selected_hold picked published valid

/-- What a site derives in such a state a sound derivation derives. -/
theorem asked_soundly (laws : StateLaws σ) (published : Published s.facts) {r : Rel}
    (asked : askRel rowDerives s r = []) : ∃ d, DerivesSound σ d ∧ askRel d s r = [] := by
  obtain ⟨d, sound, same⟩ := SoloMember.atViews laws
  refine ⟨d, sound, ?_⟩
  unfold askRel at asked ⊢
  rw [same s (.ofPublished published)]
  exact asked

#print axioms RowsFrom.lengthAt
#print axioms asked_soundly

end Kernel.QuotientProof
