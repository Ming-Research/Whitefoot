import Whitefoot.SafetyProof.LaunchPositions
import Whitefoot.OwnProofs.Joins

/-! # The selection behind a saved launch argument [REF-2, OP-10] -/

namespace Kernel.MemberEntry

/-- Read the holder at the actual home and through the redirects in
force at preparation. The entire value, including a possibly empty
selection and its keys, is retained. -/
theorem prepared {r : StrandReach} {s t : Store} {before after : List RowEvent}
    {home : String → ActId} {names : List String} {seen : List (String × Held)}
    {next : List (String × Held) → SourcePt} {dest : SourcePt}
    (ran : execRow r (readRefs home names seen fun refs => .finish (.goto (next refs))) s before =
      .ok t after (.goto dest)) :
    ∃ more, dest = next (seen ++ more) ∧ more.map Prod.fst = names ∧
      ∀ x v, (x,v) ∈ more →
        s.get? ((Place.binding (home x) x).redirectBy r.redirect) = some v := by
  induction names generalizing seen before with
  | nil =>
    simp only [readRefs, execRow] at ran
    cases ran
    exact ⟨[], by simp, rfl, by simp⟩
  | cons n names ih =>
    simp only [readRefs, execRow] at ran
    split at ran
    · rename_i h _ got
      obtain ⟨more, out, eq, reads⟩ := ih (seen := seen ++ [(n,h)]) ran
      refine ⟨(n,h) :: more, by simpa using out, by simp [eq], ?_⟩
      intro x v mem
      rcases List.mem_cons.mp mem with same | rest
      · cases same
        exact got
      exact reads _ _ rest
    · cases ran

variable {Ty : Type} [DecidableEq Ty]

theorem postBounds {c : Ctx Ty} {a : AState Ty} {x : RPlace Ty} {w : Ty}
    {xl t : Loc Ty} {h : Holder Ty} {change : WindowChange}
    (ok : h.invalid = none) (mem : h ∈ (endWindowRefs c a x w (callKeeps c a change)).holders)
    (window : xl ∈ resolve a x) (target : t ∈ h.targets) (inside : intoWindow c w xl t = true) :
    windowBounds a xl t ≠ [] ∧ ∀ q ∈ windowBounds a xl t, c.after q = true := by
  have keep := (windowSurvival c a x w _ h ok mem).2 xl window t target inside
  simp [callKeeps] at keep
  exact ⟨keep.1.2, keep.2⟩

/-- The physical part of a single action. For an action of the holder's
strand the correspondence maps a destructive event back to a failed
ownership test. An intervening strand must rule out that event by its
own access evidence. Scope and atomic completion are checked separately. -/
def ActionMatches (c : Ctx Ty) (h : Holder Ty) (tests : List (InvEv (Loc Ty) String))
    (root : Root) (ts : List Place) (support : RefSupport) (e : Event) : Prop :=
  (∀ q ps b, e.kind = .refBind q ps b → q ≠ root) ∧
  completesState root ts support e = false ∧
  ∀ ev, invEvOf (fun _ => none) e = some ev →
    (match ev with | .scopeEnd rs => rs.contains root | _ => false) = false ∧
    (ts.any (invalidates machineRel ev) = true ∨ support.endedBy ev = true →
      ∃ test ∈ tests, (∃ l ∈ h.targets, invalidates (staticRel c) test l = true) ∨
        ∃ k ∈ h.dependencies, invalidates (RowEditAccess.keyRel c) test k.selector = true)

structure Selected (root : Root) (ts : List Place) (support : RefSupport)
    (i : Nat) (t : History) : Prop where
  recorded : lastBind t root = some (i, ts, support)
  valid : refValid t root = true

theorem formed (t : History) (e : Event) {root : Root} {ts : List Place} {support : RefSupport}
    (bind : e.kind = .refBind root ts support) :
    Selected root ts support t.size (t.push e) := by
  have last : lastBind (t.push e) root = some (t.size, ts, support) := by
    simp [Creation.last_push, bind]
  refine ⟨last, ?_⟩
  simp only [refValid, refValidWith, last, Array.size_push, List.all_eq_true]
  intro k mem
  obtain ⟨below, above⟩ := List.mem_filter.mp mem
  have lt := List.mem_range.mp below
  have gt := of_decide_eq_true above
  omega

theorem Selected.advance {root : Root} {ts : List Place} {support : RefSupport} {i : Nat}
    {t : History} {e : Event} {c : Ctx Ty} {a b : AState Ty} {tests} {h : Holder Ty}
    (prev : Selected root ts support i t) (steps : RowEditEvents.Steps c a b tests)
    (ok : h.invalid = none) (mem : h ∈ b.holders)
    (action : ActionMatches c h tests root ts support e) :
    h ∈ a.holders ∧ Selected root ts support i (t.push e) := by
  obtain ⟨prior, spared⟩ := steps.survive ok mem
  obtain ⟨apart, calm, interpret⟩ := action
  have same : lastBind (t.push e) root = lastBind t root := by
    rw [Creation.last_push]
    split
    · rename_i q ps base kind
      simp [apart q ps base kind]
    · rfl
  refine ⟨prior, same.trans prev.recorded, Creation.valid_push prev.recorded prev.valid e same ?_ calm⟩
  intro ev kind
  obtain ⟨scope, matchTest⟩ := interpret ev kind
  have no : ¬ (ts.any (invalidates machineRel ev) = true ∨ support.endedBy ev = true) := by
    intro hit
    obtain ⟨test, testMem, fail⟩ := matchTest hit
    rcases fail with ⟨l, hl, bad⟩ | ⟨k, hk, bad⟩
    · rw [spared test testMem l hl] at bad
      contradiction
    · rw [steps.survive_keys ok mem test testMem k hk] at bad
      contradiction
  exact ⟨Bool.eq_false_iff.mpr (fun hit => no (.inl hit)),
    Bool.eq_false_iff.mpr (fun hit => no (.inr hit)), scope⟩

/-- One original binding, up to the use. Rebinding starts a new trail.
A copied value does not replace the root or restart its history. -/
inductive Trail (root : Root) (ts : List Place) (support : RefSupport)
    (i : Nat) : Holder Ty → History → AState Ty → Prop where
  | start {h : Holder Ty} {t : History} {e : Event} {a : AState Ty} (atIndex : i = t.size)
      (bind : e.kind = .refBind root ts support) : Trail root ts support i h (t.push e) a
  | step {h : Holder Ty} {t : History} {e : Event} {a b : AState Ty} {c : Ctx Ty} {tests}
      (prev : Trail root ts support i h t a) (steps : RowEditEvents.Steps c a b tests)
      (action : ActionMatches c h tests root ts support e) :
      Trail root ts support i h (t.push e) b
  | incoming {h : Holder Ty} {t : History} {a b : AState Ty} {node : Nat}
      (edge : Joins.Carries node a.holders b.holders)
      (previous : ∀ old ∈ a.holders, old.name = h.name → Joins.Retains node old h →
        Trail root ts support i old t a) : Trail root ts support i h t b
  | window {h : Holder Ty} {t : History} {a : AState Ty} (c : Ctx Ty) (x : RPlace Ty) (w : Ty)
      (change : WindowChange) (prev : Trail root ts support i h t a) :
      Trail root ts support i h t (endWindowRefs c a x w (callKeeps c a change))

theorem Trail.selection {h : Holder Ty} {root : Root} {ts : List Place} {support : RefSupport}
    {i : Nat} {t : History} {a : AState Ty} (path : Trail root ts support i h t a)
    (ok : h.invalid = none) (mem : h ∈ a.holders) : Selected root ts support i t := by
  induction path with
  | start atIndex bind => rw [atIndex]; exact formed _ _ bind
  | step _ steps action ih =>
    exact ((ih ok (steps.survive ok mem).1).advance steps ok mem action).2
  | incoming edge _ ih =>
    obtain ⟨old, atEdge, name, valid, retains⟩ := edge _ mem ok
    exact ih old atEdge name retains valid atEdge
  | window c x w _ _ ih =>
    exact ih ok (windowSurvival c _ x w _ _ ok mem).1

#print axioms prepared
#print axioms postBounds
#print axioms formed
#print axioms Selected.advance
#print axioms Trail.selection

end Kernel.MemberEntry
