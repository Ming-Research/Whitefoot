import Whitefoot.FormedRows.Plain

/-! # Information carried through a launch or a member's continuation -/

namespace Kernel.FormedRows

def SameFunction (name : String) (inside : Option MemberAt) :=
  ∀ w, inside = some w → w.fn = name

def Valid (c : SiteCode) (pt : SourcePt) : Prop :=
  match pt.caller with
  | none => (pt.fn = suppliedFn ∧ c.base.source.fn? pt.fn = none) ∨
      ∃ f, c.base.source.fn? pt.fn = some f ∧ Phase c.base.params c.base.source f pt.pos pt.phase
  | some (.member w) => w.fn = pt.fn ∧ w.region <+: pt.pos ∧
      ∃ f, c.base.source.fn? pt.fn = some f ∧ Phase c.base.params c.base.source f pt.pos pt.phase
  | some (.launch _ _ inside) => SameFunction pt.fn inside
  | some (.call _) => True

variable {c : SiteCode} {pt : SourcePt} {f : SourceFn} {w : MemberAt} {p : SPos} {ph : Nat}

theorem Valid.inside (h : Valid c pt) : SameFunction pt.fn pt.inside := by
  unfold Valid at h
  unfold SourcePt.inside
  split
  · rename_i role
   
    rw [role] at h
    intro v eq
    cases eq
    exact h.1
  · rename_i role
    rw [role] at h
    exact h
  · intro _ eq; cases eq

theorem Valid.plain (fn : c.base.source.fn? pt.fn = some f) (plain : pt.caller = none)
    (phase : Phase c.base.params c.base.source f pt.pos pt.phase) : Valid c pt := by
  simp only [Valid, plain]
  exact .inr ⟨f, fn, phase⟩

theorem Valid.next (fn : c.base.source.fn? pt.fn = some f) (named : w.fn = pt.fn)
    (plain : pt.caller = none) (phase : Phase c.base.params c.base.source f pt.pos pt.phase) :
    Valid c (w.next pt) := by
  have lookup : c.base.source.fn? w.fn = some f := by rw [named]; exact fn
  unfold MemberAt.next
  split
  · next within =>
    simp only [plain, Valid]
    exact ⟨rfl, List.isPrefixOf_iff_prefix.mp within, f, lookup, phase⟩
  · exact ⟨rfl, List.prefix_refl _, f, lookup, Phase.low⟩

theorem Valid.back {inside : Option MemberAt} (fn : c.base.source.fn? pt.fn = some f)
    (same : SameFunction pt.fn inside) (plain : pt.caller = none)
    (phase : Phase c.base.params c.base.source f pt.pos pt.phase) :
    Valid c (backTo inside pt) := by
  cases inside with
  | none => exact Valid.plain fn plain phase
  | some m => exact Valid.next fn (same m rfl) plain phase

theorem Valid.launch {range : Option (Int × Int)} {refs : List (String × Held)}
    {inside : Option MemberAt} (same : SameFunction pt.fn inside) :
    Valid c {pt with caller := some (.launch range refs inside)} := same

theorem Valid.launch_next (fn : c.base.source.fn? w.fn = some f)
    (range : Option (Int × Int)) (refs : List (String × Held)) :
    Valid c (w.next {fn := w.fn, pos := p, phase := ph, caller := some (.launch range refs none)}) := by
  unfold MemberAt.next
  split
  · intro m eq
    cases eq
    rfl
  · exact ⟨rfl, List.prefix_refl _, f, fn, Phase.low⟩

end Kernel.FormedRows
