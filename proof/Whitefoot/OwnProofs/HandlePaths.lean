module

public import Whitefoot.OwnProofs.Joins
public import Whitefoot.OwnProofs.ReachRoots

/-!
# Part L4, block D. The handle part of a location at a join and a loop head [REF-1, SHARE-1]

A location that enters a frozen value names the handle it crosses first
(`Loc.handlePart`). A join can shorten the location to a cover, and a loop head
gives its offsets identities of its own. The handle part of the result is the
handle part of the location so treated, or the cover that stands for every
place under a prefix of it.
-/

@[expose] public section


namespace Kernel
namespace Joins

variable {Ty : Type}

private theorem before_step {a : StepR Ty} (hc : a ≠ .content) (xs : List (StepR Ty)) :
    beforeContent (a :: xs) = (beforeContent xs).map (a :: ·) := by
  cases a <;> first | rfl | exact absurd rfl hc

theorem before_prefix : ∀ {ps ss : List (StepR Ty)}, ps <+: ss →
    (∀ bs, beforeContent ps = some bs → beforeContent ss = some bs) ∧
      (beforeContent ps = none → ∀ bs, beforeContent ss = some bs → ps <+: bs)
  | [], _, _ => ⟨fun _ h => (by cases h), fun _ _ _ => List.nil_prefix⟩
  | a :: ps, _, ⟨tail, rfl⟩ => by
    obtain ⟨keep, inside⟩ := before_prefix (List.prefix_append ps tail)
    by_cases hc : a = .content
    · subst hc
      exact ⟨fun _ e => e, fun e => (by cases e)⟩
    · constructor
      · intro bs e
        rw [before_step hc] at e
        obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp e
        rw [List.cons_append, before_step hc, keep xs hx]
        rfl
      · intro e bs e'
        rw [before_step hc] at e
        rw [List.cons_append, before_step hc] at e'
        obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp e'
        exact List.cons_prefix_cons.mpr ⟨rfl, inside (Option.map_eq_none_iff.mp e) xs hx⟩

theorem before_front : ∀ {ss bs : List (StepR Ty)}, beforeContent ss = some bs → bs <+: ss
  | [], _, h => by cases h
  | a :: ss, bs, h => by
    by_cases hc : a = .content
    · subst hc
      cases h
      exact List.nil_prefix
    · rw [before_step hc] at h
      obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp h
      exact List.cons_prefix_cons.mpr ⟨rfl, before_front hx⟩

theorem before_any {ss bs : List (StepR Ty)} (h : beforeContent ss = some bs) :
    ss.any StepR.isContent = true := by
  cases e : ss.any StepR.isContent with
  | true => rfl
  | false =>
    have no : .content ∉ ss := fun m => absurd rfl (List.any_eq_false.mp e _ m)
    rw [beforeContent_none no] at h
    cases h

/-- A location with a handle part may name a place in a frozen value. -/
theorem handle_content {l m : Loc Ty} (h : l.handlePart = some m) : l.throughContent = true := by
  cases l with
  | path p =>
    obtain ⟨_, cut, _⟩ := Option.map_eq_some_iff.mp (show (beforeContent p.steps).map _ = some m from h)
    exact before_any cut
  | cover a t suf crossed =>
    show (crossed.content || (a.steps ++ suf).any StepR.isContent) = true
    rw [List.any_append]
    cases cut : beforeContent a.steps with
    | some bs =>
      rw [before_any cut]
      simp
    | none =>
      cases hc : crossed.content with
      | true => rfl
      | false =>
        simp only [Loc.handlePart, cut, hc, Bool.false_eq_true, ite_false] at h
        obtain ⟨_, hf, _⟩ := Option.map_eq_some_iff.mp h
        rw [before_any hf]
        simp

/-- A handle part names no symbol its location does not. -/
theorem handle_syms {l m : Loc Ty} (h : l.handlePart = some m) : ∀ i ∈ m.syms, i ∈ l.syms := by
  have front {ss bs : List (StepR Ty)} (cut : beforeContent ss = some bs) :
      ∀ i ∈ bs.flatMap StepR.syms, i ∈ ss.flatMap StepR.syms := by
    intro i hi
    obtain ⟨s, hs, mem⟩ := List.mem_flatMap.mp hi
    exact List.mem_flatMap.mpr ⟨s, (before_front cut).subset hs, mem⟩
  intro i hi
  cases l with
  | path p =>
    obtain ⟨_, cut, rfl⟩ := Option.map_eq_some_iff.mp (show (beforeContent p.steps).map _ = some m from h)
    exact front cut i hi
  | cover a t suf crossed =>
    cases cut : beforeContent a.steps with
    | some bs =>
      simp only [Loc.handlePart, cut] at h
      cases h
      exact List.mem_append.mpr (.inl (front cut i hi))
    | none =>
      simp only [Loc.handlePart, cut] at h
      split at h
      · cases h
        rcases List.mem_append.mp hi with hi | hi
        · exact List.mem_append.mpr (.inl hi)
        · cases hi
      · obtain ⟨_, cut', rfl⟩ := Option.map_eq_some_iff.mp h
        exact List.mem_append.mpr ((List.mem_append.mp hi).imp_right (front cut' i))

/-- The handle part of a location a join shortens is the location's own, or a
cover of a prefix of it. -/
theorem handle_short {l m : Loc Ty} {p : RPlace Ty} {t : Nat × String} {crossed : PathCrossings}
    (h : l.handlePart = some m) (hr : p.root = l.known.root) (hp : p.steps <+: l.known.steps)
    (hc : l.crossed.Within crossed) :
    ∃ m', (Loc.cover p t [] crossed).handlePart = some m' ∧
      (m' = m ∨ m' = .cover p (t.1, "$handle" ++ t.2) [] {} ∧ p.root = m.known.root ∧
        p.steps <+: m.known.steps) := by
  have entered : crossed.content = true := hc.content (handle_content h)
  obtain ⟨keep, inside⟩ := before_prefix hp
  cases cut : beforeContent p.steps with
  | some bs =>
    have whole := keep bs cut
    refine ⟨.path ⟨p.root, bs⟩, by simp only [Loc.handlePart, cut], .inl ?_⟩
    rw [hr]
    cases l with
    | path u =>
      have e : (beforeContent u.steps).map (fun s => Loc.path ⟨u.root, s⟩) = some m := h
      rw [show beforeContent u.steps = some bs from whole] at e
      exact Option.some.inj e
    | cover a t' suf c =>
      simp only [Loc.handlePart, show beforeContent a.steps = some bs from whole] at h
      exact Option.some.inj h
  | none =>
    refine ⟨.cover p (t.1, "$handle" ++ t.2) [] {}, by simp only [Loc.handlePart, cut, entered, ite_true],
      .inr ⟨rfl, ?_⟩⟩
    cases l with
    | path u =>
      have e : (beforeContent u.steps).map (fun s => Loc.path ⟨u.root, s⟩) = some m := h
      obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp e
      exact ⟨hr, inside cut bs hb⟩
    | cover a t' suf c =>
      cases cut' : beforeContent a.steps with
      | some bs =>
        simp only [Loc.handlePart, cut'] at h
        cases h
        exact ⟨hr, inside cut bs cut'⟩
      | none =>
        simp only [Loc.handlePart, cut'] at h
        split at h
        · cases h
          exact ⟨hr, hp⟩
        · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
          exact ⟨hr, hp⟩

/-! ## The conversion at a loop head -/

theorem before_header (h : Nat) (g : String) (r : SRoot) : ∀ (pre : List StepTag) (ss : List (StepR Ty)),
    beforeContent (headerSteps h g r pre ss) = (beforeContent ss).map (headerSteps h g r pre)
  | _, [] => rfl
  | pre, s :: ss => by
    by_cases hc : s = .content
    · subst hc
      rfl
    · have hc' : s.atHeader h g r pre ≠ .content := by
        intro e
        cases s <;> first | exact hc rfl | cases e
      show beforeContent (s.atHeader h g r pre :: headerSteps h g r (pre ++ [s.tag]) ss) = _
      rw [before_step hc', before_header h g r (pre ++ [s.tag]) ss, before_step hc]
      cases beforeContent ss <;> rfl

theorem agree_prefix {w v : Valuation} {h : Nat} {g : String} {r : SRoot} :
    ∀ {pre : List StepTag} {bs ss : List (StepR Ty)}, bs <+: ss → HeaderAgree w v h g r pre ss →
      HeaderAgree w v h g r pre bs
  | _, [], _, _, _ => by simp only [HeaderAgree]
  | _, _ :: bs, _, ⟨tail, rfl⟩, a => by
    simp only [List.cons_append, HeaderAgree] at a ⊢
    exact ⟨a.1, agree_prefix (List.prefix_append bs tail) a.2⟩

/-- Two valuations that give a head's identities the values of the steps they
stand for agree on them. -/
theorem agree_syms {w w' v : Valuation} {h : Nat} {g : String} {r : SRoot} :
    ∀ {pre : List StepTag} {ss : List (StepR Ty)}, HeaderAgree w v h g r pre ss → HeaderAgree w' v h g r pre ss →
      ∀ i ∈ (headerSteps h g r pre ss).flatMap StepR.syms, w i = w' i
  | _, [], _, _, i, hi => by simp [headerSteps] at hi
  | pre, s :: ss, a, b, i, hi => by
    simp only [HeaderAgree] at a b
    simp only [headerSteps, List.flatMap_cons] at hi
    rcases List.mem_append.mp hi with hi | hi
    · cases s with
      | key j | keys j | index _ j | segment _ j | page _ j =>
        simp only [StepR.atHeader, StepR.syms, List.mem_singleton] at hi
        rw [hi]
        exact (a.1 0 j rfl).trans (b.1 0 j rfl).symm
      | range _ lo hh =>
        simp only [StepR.atHeader, StepR.syms, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with hi | hi <;> rw [hi]
        · exact (a.1 0 lo rfl).trans (b.1 0 lo rfl).symm
        · exact (a.1 1 hh rfl).trans (b.1 1 hh rfl).symm
      | _ => simp [StepR.atHeader, StepR.syms] at hi
    · exact agree_syms a.2 b.2 i hi

end Joins
end Kernel
