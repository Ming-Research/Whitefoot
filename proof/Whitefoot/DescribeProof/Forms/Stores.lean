import Whitefoot.OwnProofs.StrandLocal

/-!
# Stores that hold the same (part L8, #2000)

A row that moves out of a place it then takes apart consumes first and binds
the parts after, while its edge binds first and consumes last; and a guard is
tested in a store the row has written already what the acts write again. The
two stores hold the same at every root (`Alike`), though not as one list.
Two writes to different roots come out alike in either order (`put_comm`), a
write keeps stores alike (`Alike.put`), and a guard's test answers alike in
both (`Alike.evalTest`).
-/

namespace Kernel

namespace FormsProof

open StrandLocal

/-- Two stores hold the same at every root and have the same activations. -/
abbrev Alike (s t : Store) : Prop := SameOn (fun _ => True) s t

/-- What a write leaves of a root that held `h`, where it can be made. -/
def leftAt (h : Option Held) (path : Path) (w : Option Held) : Option (Option Held) :=
  match path with
  | [] => some w
  | path =>
    match h, w with
    | some (.owned v), none => (v.setAt path none).map fun v' => some (.owned v')
    | some (.owned v), some (.owned x) => (v.setAt path (some x)).map fun v' => some (.owned v')
    | _, _ => none

theorem put_eq (s : Store) (p : Place) (w : Option Held) :
    s.put p w = (leftAt (s.root? p.root) p.path w).map (s.setRoot p.root) := by
  obtain ⟨r, path⟩ := p
  cases path with
  | nil => rfl
  | cons i rest =>
    unfold Store.put leftAt
    dsimp only
    generalize s.root? r = held
    rcases held with _ | h
    · rfl
    · cases h with
      | owned v =>
        rcases w with _ | x
        · dsimp only
          rw [Option.map_map]
          rfl
        · cases x with
          | owned x =>
            dsimp only
            rw [Option.map_map]
            rfl
          | _ => rfl
      | _ => rfl

theorem alike_setRoot {s t : Store} (h : Alike s t) (r : Root) (w : Option Held) :
    Alike (s.setRoot r w) (t.setRoot r w) := by
  refine ⟨fun r' _ => ?_, fun a n _ => ?_⟩
  · by_cases e : r' = r
    · rw [e, Store.root?_setRoot_self, Store.root?_setRoot_self]
    · rw [Store.root?_setRoot_other _ _ e, Store.root?_setRoot_other _ _ e]
      exact h.root r' trivial
  · have acts : ∀ u : Store, (u.setRoot r w).acts = u.acts := fun u => by cases w <;> rfl
    rw [acts, acts]
    exact h.act a n trivial

theorem alike_put {s t s' : Store} (h : Alike s t) {p : Place} {w : Option Held} (made : s.put p w = some s') :
    ∃ t', t.put p w = some t' ∧ Alike s' t' := by
  rw [put_eq] at made ⊢
  rw [h.root p.root trivial]
  cases left : leftAt (s.root? p.root) p.path w with
  | none =>
    rw [left] at made
    cases made
  | some x =>
    rw [left] at made
    cases made
    exact ⟨_, rfl, alike_setRoot h p.root x⟩

/-- Two writes below different roots can be made in either order. -/
theorem put_comm {s s1 s2 : Store} {p q : Place} (apart : p.root ≠ q.root) {w x : Option Held}
    (first : s.put p w = some s1) (second : s1.put q x = some s2) :
    ∃ t1 t2, s.put q x = some t1 ∧ t1.put p w = some t2 ∧ Alike s2 t2 := by
  rw [put_eq] at first second
  cases left : leftAt (s.root? p.root) p.path w with
  | none =>
    rw [left] at first
    cases first
  | some h =>
    rw [left] at first
    cases first
    rw [Store.root?_setRoot_other _ _ (Ne.symm apart)] at second
    cases left' : leftAt (s.root? q.root) q.path x with
    | none =>
      rw [left'] at second
      cases second
    | some h' =>
      rw [left'] at second
      cases second
      refine ⟨s.setRoot q.root h', (s.setRoot q.root h').setRoot p.root h, ?_, ?_, ⟨fun r _ => ?_, fun a n _ => ?_⟩⟩
      · rw [put_eq, left']
        rfl
      · rw [put_eq, Store.root?_setRoot_other _ _ apart, left]
        rfl
      · by_cases atP : r = p.root
        · subst atP
          rw [Store.root?_setRoot_self, Store.root?_setRoot_other _ _ apart, Store.root?_setRoot_self]
        · rw [Store.root?_setRoot_other _ _ atP]
          by_cases atQ : r = q.root
          · subst atQ
            rw [Store.root?_setRoot_self, Store.root?_setRoot_self]
          · rw [Store.root?_setRoot_other _ _ atQ, Store.root?_setRoot_other _ _ atQ,
              Store.root?_setRoot_other _ _ atP]
      · have acts : ∀ (u : Store) (r : Root) (y : Option Held), (u.setRoot r y).acts = u.acts :=
          fun u r y => by cases y <;> rfl
        rw [acts, acts, acts, acts]

/-- A guard's test reads what the stores hold, so it answers alike in both. -/
theorem alike_evalTest {s t : Store} (h : Alike s t) (holding : List ObjId) (test : Test) :
    ∀ acc, evalTest holding test t acc = evalTest holding test s acc := by
  induction test with
  | read p k ih =>
    intro acc
    have content : t.get? p = s.get? p := h.get? p.path trivial
    have defined : ∀ a : Access, a.place = p → a.defined t holding = a.defined s holding := by
      intro a e
      have exists_ : t.placeExists p = s.placeExists p := h.placeExists p.path trivial
      have holds : t.holds p = s.holds p := h.holds p.path trivial
      unfold Access.defined
      rw [e, exists_, holds]
    unfold evalTest
    dsimp only
    rw [content, defined _ rfl]
    simp only [ih]
  | result b =>
    intro acc
    rfl
  | outside why =>
    intro acc
    rfl

end FormsProof

end Kernel
