import Whitefoot.CallProof.Walks
import Whitefoot.MemberSteps
import Whitefoot.MemberRowsProof
import Whitefoot.RowStops

/-!
# A call's reference bindings during an in-order run

Keep the names at the call for both stores. An exchange can put the
source binding in a waiting member, so test the activation after naming
the root, but look up the binding in the original stores.
-/

namespace Kernel.CallProof

private theorem referenceNamed {g : Root → Root} (inj : ∀ a b, g a = g b → a = b)
    (s : Store) (r : Root) : (s.renamed g).holdsReference (g r) = s.holdsReference r := by
  unfold Store.holdsReference
  rw [Store.root?_renamed inj]
  cases s.root? r with
  | none => rfl
  | some h => cases h <;> rfl

/-- Read a source binding through its physical name at the call. This
includes ranges with no elements and references carrying selectors. -/
theorem recallBinding (m : Machine SourcePt) (now : Store) (act : ActId) (r : Root) (x : String)
    (named : viewNames m.running r = .binding act x) :
    ((m.store.renamed (viewNames m.running)).recall (now.renamed (viewNames m.running)) act).root?
      (.binding act x) =
    (if m.store.holdsReference r || now.holdsReference r then m.store.root? r else now.root? r).map
      (Held.renamed (viewNames m.running)) := by
  have inj := viewNames_injective m.running
  rw [recall_root, Store.recalls, beq_self_eq_true, Bool.true_and, ← named,
    referenceNamed inj, referenceNamed inj, Store.root?_renamed inj, Store.root?_renamed inj]
  split <;> rfl

/-- Roots outside the calling activation keep their current contents. -/
theorem recallCurrent (m : Machine SourcePt) (now : Store) (act : ActId) (r : Root)
    (other : ∀ x, viewNames m.running r ≠ .binding act x) :
    ((m.store.renamed (viewNames m.running)).recall (now.renamed (viewNames m.running)) act).root?
      (viewNames m.running r) = (now.root? r).map (Held.renamed (viewNames m.running)) := by
  rw [recall_root, if_neg, Store.root?_renamed (viewNames_injective m.running)]
  cases h : viewNames m.running r with
  | binding a x =>
    have ne : a ≠ act := fun e => other x (by rw [h, e])
    simp [Store.recalls, ne]
  | _ => simp [Store.recalls]

#print axioms recallBinding
#print axioms recallCurrent

theorem callerFixed (xs : List (ActId × MemberAt)) (a : ActId) (x : String)
    (away : ∀ y ∈ xs, a ≠ y.2.base ∧ a ≠ y.2.home y.1 x) :
    viewNames xs (.binding a x) = .binding a x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨base, other⟩ := away y List.mem_cons_self
    have same : y.2.exchange y.1 (.binding a x) = .binding a x := by
      simp [MemberAt.exchange, swapOwner, base, other]
    change viewNames ys (y.2.exchange y.1 _) = _
    rw [same]
    exact ih fun z hz => away z (List.mem_cons_of_mem _ hz)

#print axioms callerFixed

theorem handBackStop (w : MemberAt) (a : ActId) {reach : StrandReach} {s : Store}
    {es : List RowEvent} {why : String} (stop : execRow reach (w.handBack a) s es = .stuck why) :
    stuckOwner why = some .ownership := by
  have ends : RowEnds (fun ctl => ctl = .ret []) (fun _ => False) (w.handBack a) :=
    w.handBack_ends a rfl
  exact (ends.stuck stop).resolve_left id

#print axioms handBackStop

end Kernel.CallProof
