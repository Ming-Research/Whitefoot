module

public import Whitefoot.DescribeProof.MemberCopies
public import Whitefoot.DescribeProof.LoopHeader

/-!
# Ordered loop preparation and the lifetime of sibling copies
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open MemberInputs

theorem backSaved {s : Store} {a : ActId} {inside : Option MemberAt}
    {refs : List (String × Held)} {bounds : Option (Int × Int)}
    (h : SavedRefs s (homeIn inside a) refs) (q : SourcePt) :
    let p := backTo inside {q with caller := some (.launch bounds refs none)}
    SavedRefs s (homeIn p.inside a) p.refs := by
  cases inside with
  | none => exact h.launch q bounds none
  | some w =>
    simp only [backTo, MemberAt.next]
    split
    · exact h.launch q bounds (some w)
    · intro v hv
      cases hv

/-- Even repeated occurrences of the name in the hand-back list cannot
change a sibling's private slot. -/
theorem siblingCopy {s t : Store} {w : MemberAt} {a sibling : ActId} {names : List String}
    (handed : Loop.Handed w a names s t) {n : String} (apart : sibling ≠ w.owner a n) :
    t.root? (.binding sibling n) = s.root? (.binding sibling n) := by
  apply handed.keeps
  intro k _ eq
  obtain ⟨same, rfl⟩ := Root.binding.inj eq
  exact apart same

theorem handedValue {s t : Store} {w : MemberAt} {a sibling : ActId} {names : List String}
    {v old : Held} {n : String} (handed : Loop.Handed w a (n :: names) s t)
    (read : s.root? (.binding a n) = some v) (passes : Loop.departing a v = false)
    (owner : w.owner a n ≠ a) (apart : sibling ≠ w.owner a n)
    (copy : s.root? (.binding sibling n) = some old) :
    t.root? (.binding (w.owner a n) n) = some v ∧ t.root? (.binding sibling n) = some old := by
  refine ⟨?_, (siblingCopy handed apart).trans copy⟩
  suffices ∀ {ns : List String} {u : Store}, Loop.Handed w a ns u t →
      u.root? (.binding a n) = some v → u.root? (.binding (w.owner a n) n) = some v →
      t.root? (.binding (w.owner a n) n) = some v by
    cases handed with
    | skip get dep _ =>
      cases read.symm.trans get
      rw [passes] at dep
      cases dep
    | put get _ rest =>
      cases read.symm.trans get
      exact this rest ((Store.root?_setRoot_other _ _ (by simp [Ne.symm owner])).trans read)
        (Store.root?_setRoot_self _ _ _)
  clear handed
  intro ns u path
  induction path with
  | done => exact fun _ h => h
  | skip _ _ _ ih => exact ih
  | @put k _ u _ z get _ _ ih =>
    intro original dest
    by_cases same : n = k
    · subst k
      cases original.symm.trans get
      exact ih ((Store.root?_setRoot_other _ _ (by simp [Ne.symm owner])).trans original)
        (Store.root?_setRoot_self _ _ _)
    · exact ih ((Store.root?_setRoot_other _ _ (by simp [same])).trans original)
        ((Store.root?_setRoot_other _ _ (by simp [same])).trans dest)

#print axioms handedValue

end Kernel.DescribeProof.MemberStacks
