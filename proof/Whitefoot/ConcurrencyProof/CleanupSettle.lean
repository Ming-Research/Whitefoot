module

public import Whitefoot.ConcurrencyProof.CleanupOrder
public import Whitefoot.ConcurrencyProof.CleanupReached
public import Whitefoot.ConcurrencyProof.CleanupSteps

/-!
# Cleanups settle

`cleanupsSettle` proves `CleanupsSettle`: the order of cleanups among
themselves (`machinesSettle`), that every machine an execution reaches is one
they can be done of (`cleanable_of_reaches`), and that the strands a predicate
names come to the end of the cleanups they owe next. Each step of a cleanup
lowers a measure of the objects there are (`CleanupOrder.View.total`), and no
cleanup makes an object. `cleanupFinishes` follows.
-/

@[expose] public section


namespace Kernel

open CleanupOrder

variable {C P : Type}

namespace CleanupSettle

theorem step_object {n : Machine P} (g : n.Cleanable) {o : ObjId} {w : CleanupOrder.View} (h : (view n).step o = some w) :
    ((view n).obj o).isSome = true := by
  rcases (goodView g).cases h with ⟨ob, _, a, _⟩ | ⟨ob, _, _, a, _⟩
  · rw [a.obj]
    rfl
  · rw [a.obj]
    rfl

theorem finish [Code C P] {c : C} {env : Env} (premises : CleanupPremises c env) (who : StrandId → Prop)
    (I : List ObjId) : ∀ (k : Nat) (m : Machine P), Reaches c env.unordered (Machine.start c) m → m.ended = none →
      (∀ o, ((view m).obj o).isSome = true → o ∈ I) → (view m).total I ≤ k →
      ∃ m₁, CleanupReaches c env who m m₁ ∧ ∀ s, who s → m₁.cleansNext s = false := by
  intro k
  induction k with
  | zero =>
    intro m reached live listed bound
    refine ⟨m, .refl m, fun s hs => ?_⟩
    cases cleans : m.cleansNext s with
    | false => rfl
    | true =>
      have g := cleanable_of_reaches premises reached
      obtain ⟨m', step⟩ := premises.defined reached live cleans
      obtain ⟨_, _, n, clean, _⟩ := cleanupStep_cleanAt cleans step
      obtain ⟨_, _, _, _, _, o, _, _, _, done⟩ := cleaned_at g clean
      obtain ⟨light, lighter, _⟩ := (goodView g).lighter done.view
      have fewer := CleanupOrder.View.total_lt light lighter (listed o (step_object g done.view))
      omega
  | succ k ih =>
    intro m reached live listed bound
    by_cases more : ∃ s, who s ∧ m.cleansNext s = true
    · obtain ⟨s, hs, cleans⟩ := more
      have g := cleanable_of_reaches premises reached
      obtain ⟨m', step⟩ := premises.defined reached live cleans
      obtain ⟨ended, _, n, clean, alike⟩ := cleanupStep_cleanAt cleans step
      have reached' := reached.tail step
      have g' := cleanable_of_reaches premises reached'
      obtain ⟨_, _, _, _, _, o, _, _, _, done⟩ := cleaned_at g clean
      have same : view n = view m' := view_of g' (owners_of_alike done.good g' alike)
      have taken := done.view
      rw [same] at taken
      obtain ⟨light, lighter, objects⟩ := (goodView g).lighter taken
      have fewer := CleanupOrder.View.total_lt light lighter (listed o (step_object g taken))
      obtain ⟨m₁, path, own⟩ := ih m' reached' (ended.trans live) (fun x hx => listed x (by rw [← objects]; exact hx))
        (by omega)
      exact ⟨m₁, .step m m' m₁ s hs cleans step path, own⟩
    · refine ⟨m, .refl m, fun s hs => ?_⟩
      cases cleans : m.cleansNext s with
      | false => rfl
      | true => exact absurd ⟨s, hs, cleans⟩ more

end CleanupSettle

theorem cleanupsSettle : CleanupsSettle := by
  refine ⟨machinesSettle, fun C P _ c env m premises reached live =>
    ⟨cleanable_of_reaches premises reached, fun who => ?_⟩⟩
  refine CleanupSettle.finish premises who (m.objects.map (·.1)) _ m reached live (fun o some' => ?_) (Nat.le_refl _)
  obtain ⟨ob, found⟩ := Option.isSome_iff_exists.mp some'
  obtain ⟨y, hy, _⟩ := Option.map_eq_some_iff.mp found
  have id : y.1 = o := by simpa using List.find?_some hy
  exact List.mem_map.mpr ⟨y, List.mem_of_find?_eq_some hy, id⟩

theorem cleanupFinishes : CleanupFinishes := CleanupParts.finishes cleanupsSettle

end Kernel
