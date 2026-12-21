import Whitefoot.OwnProofs.ExitRootKept
import Whitefoot.OwnProofs.RowNext
import Whitefoot.OwnProofs.Strands

/-!
# What the steps outside a row leave of a reference-valued root (#1584)

A root that holds a reference changes only when it is written whole or its
activation ends or begins. A write of a place under it fails (`Store.put`). So a
lifecycle write, a release, a return's writes and a join's writes keep such a
root when none of them is at the root itself, and the end or beginning of an
activation keeps it when it is another activation.
-/

namespace Kernel
namespace StoreSame

open RootKept

variable {P : Type}

/-- A write keeps a root that holds a reference, unless it is a write of the
root itself. -/
theorem put_spare {s t : Store} {p : Place} {w : Option Held} {r : Root} {q : Place}
    (h : s.put p w = some t) (hr : s.root? r = some (.ref q)) (hne : p.path = [] → p.root ≠ r) :
    Same r s t := by
  by_cases e : p.root = r
  · subst e
    cases hp : p.path with
    | nil => exact absurd rfl (hne hp)
    | cons i is =>
      simp only [Store.put, hp, hr] at h
      cases w with
      | none => simp at h
      | some w' => cases w' <;> simp at h
  · exact put_same h e

/-- The machine a lifecycle write leaves: its store is the first store with the
write, whatever store the machine had before the write. -/
theorem lw_trans {m m0 m' : Machine P} {s : StrandId} {holding : List ObjId} {dest : Place} {v : Held}
    {r : Root} {q : Place} (hs : Same r m.store m0.store)
    (h : lifecycleWrite m0 s holding dest v = .ok m') (hr : m.store.root? r = some (.ref q))
    (hne : dest.path = [] → dest.root ≠ r) : Same r m.store m'.store := by
  have hr0 : m0.store.root? r = some (.ref q) := Eq.trans (show m0.store.root? r = m.store.root? r from hs) hr
  simp only [lifecycleWrite] at h
  split at h
  · rename_i t hd hp
    cases h
    have s1 : Same r m0.store t := put_spare hp hr0 hne
    rw [Machine.emit_store]
    exact hs.trans s1
  · cases h

theorem lifecycleWrite_same {m m' : Machine P} {s : StrandId} {holding : List ObjId} {dest : Place}
    {v : Held} {r : Root} {q : Place} (h : lifecycleWrite m s holding dest v = .ok m')
    (hr : m.store.root? r = some (.ref q)) (hne : dest.path = [] → dest.root ≠ r) :
    Same r m.store m'.store :=
  lw_trans (Same.refl _ _) h hr hne

theorem writePairs_same {s : StrandId} {holding : List ObjId} {r : Root} {q : Place} :
    ∀ (pairs : List (Place × Held)) (m u : Machine P), writePairs m s holding pairs = .ok u →
      m.store.root? r = some (.ref q) → (∀ pv ∈ pairs, pv.1.path = [] → pv.1.root ≠ r) →
      Same r m.store u.store
  | [], m, u, h, _, _ => by
    simp only [writePairs] at h
    cases h
    exact Same.refl _ _
  | (p, v) :: rest, m, u, h, hr, hne => by
    cases h1 : lifecycleWrite m s holding p v with
    | error e => simp [writePairs, h1] at h
    | ok m1 =>
      simp only [writePairs, h1] at h
      have s1 : Same r m.store m1.store := lifecycleWrite_same h1 hr (hne (p, v) List.mem_cons_self)
      have hr1 : m1.store.root? r = some (.ref q) :=
        Eq.trans (show m1.store.root? r = m.store.root? r from s1) hr
      exact s1.trans (writePairs_same rest m1 u h hr1
        (fun pv hpv => hne pv (List.mem_cons_of_mem _ hpv)))

theorem create_same {m m' : Machine P} {s : StrandId} {holding : List ObjId} {o : ObjId} {kind : ObjKind}
    {walk : Owned → List ObjId} {value : Owned} {dest : Place} {r : Root} {q : Place}
    (h : create m s holding o kind walk value dest = .ok m') (hr : m.store.root? r = some (.ref q))
    (hb : ∃ a x, r = Root.binding a x) (hne : dest.path = [] → dest.root ≠ r) :
    Same r m.store m'.store := by
  simp only [create] at h
  refine lw_trans ?_ h hr hne
  rw [Machine.emit_store]
  obtain ⟨a, x, rfl⟩ := hb
  refine setRoot_same _ _ ?_
  cases kind <;> simp [ObjKind.root]

theorem share_same {m u : Machine P} {s : StrandId} {holding : List ObjId} {o : ObjId} {dest : Place}
    {r : Root} {q : Place} (h : Kernel.share m s holding o dest = .ok u)
    (hr : m.store.root? r = some (.ref q)) (hne : dest.path = [] → dest.root ≠ r) :
    Same r m.store u.store := by
  simp only [Kernel.share] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | exact lw_trans (by rw [Machine.emit_store]; exact Same.refl _ _) h hr hne

/-- A release writes only the place it releases. -/
theorem release_same {walk : Owned → List ObjId} {m u : Machine P} {pend : List Pending} {p : Place}
    {sid : StrandId} {r : Root} {q : Place} (h : Kernel.release walk m sid p = .ok (u, pend))
    (hr : m.store.root? r = some (.ref q)) (hne : p.path = [] → p.root ≠ r) :
    Same r m.store u.store := by
  unfold Kernel.release at h
  split at h
  · rename_i v t hg hp
    have ht : Same r m.store t := put_spare hp hr hne
    repeat' split at h
    all_goals first
      | (rw [RootsExist.handles h]; simp only [Machine.emit_store]; exact ht)
      | (cases h; rw [Machine.emit_store]; exact ht)
  · cases h

/-- An end of life that gives its state to no receiver keeps the store. -/
theorem endOfLife_none_store {m u : Machine P} {pend : List Pending} {sid : StrandId} {o : ObjId}
    (h : endOfLife m sid o none = .ok (u, pend)) : u.store = m.store := by
  simp only [endOfLife] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact Machine.emit_store _ _ _)

/-- A join writes each joined strand's result to the place it names, and the
joined strands' first activations end. -/
theorem joinResults_same {s : StrandId} {sr : StrandReach} {r : Root} {q : Place} :
    ∀ (ids : List StrandId) (m u : Machine P), joinResults m s sr ids = .ok u →
      m.store.root? r = some (.ref q) →
      (∀ i ∈ ids, ∀ x ∈ m.strands, x.id = i → ∀ d, x.resultTo = some d →
        (d.redirectBy sr.redirect).path = [] → (d.redirectBy sr.redirect).root ≠ r) →
      Same r m.store u.store
  | [], m, u, h, _, _ => by
    simp only [joinResults] at h
    cases h
    exact Same.refl _ _
  | i :: ids, m, u, h, hr, hne => by
    simp only [joinResults] at h
    have rest : ∀ (m1 : Machine P), Same r m.store m1.store → m1.strands = m.strands →
        joinResults m1 s sr ids = .ok u → Same r m.store u.store := by
      intro m1 s1 hst hj
      have hr1 : m1.store.root? r = some (.ref q) :=
        Eq.trans (show m1.store.root? r = m.store.root? r from s1) hr
      refine s1.trans (joinResults_same ids m1 u hj hr1 ?_)
      intro j hj' x hx hxj d hd
      rw [hst] at hx
      exact hne j (List.mem_cons_of_mem _ hj') x hx hxj d hd
    cases hx : m.strand? i with
    | none =>
      simp only [hx] at h
      exact rest m (Same.refl _ _) rfl h
    | some x =>
      simp only [hx] at h
      have xm : x ∈ m.strands := List.mem_of_find?_eq_some hx
      have xi : x.id = i := by simpa using List.find?_some hx
      cases hd : x.resultTo with
      | none =>
        simp only [hd] at h
        exact rest m (Same.refl _ _) rfl h
      | some d =>
        cases hv : x.result with
        | none => (simp only [hd, hv] at h) <;> cases h
        | some v =>
          simp only [hd, hv] at h
          cases h3 : lifecycleWrite m s sr.writeHolding (d.redirectBy sr.redirect) v with
          | error err => (simp only [h3] at h) <;> cases h
          | ok m3 =>
            simp only [h3] at h
            exact rest m3 (lifecycleWrite_same h3 hr
              (hne i List.mem_cons_self x xm xi d hd)) (lifecycleWrite_strands h3) h

theorem foldDrop_same {r : Root} : ∀ (acts : List ActId) (s : Store),
    (∀ a ∈ acts, ∀ y, r ≠ Root.binding a y) → Same r s (acts.foldl Store.dropActivation s)
  | [], _s, _ => Same.refl _ _
  | a :: acts, s, h =>
    (dropActivation_same s a (h a List.mem_cons_self)).trans
      (foldDrop_same acts (s.dropActivation a) (fun b hb => h b (List.mem_cons_of_mem _ hb)))

/-- Ending activations other than the root's keeps it. -/
theorem dropActivations_same (m : Machine P) (acts : List ActId) {r : Root}
    (hr : ∀ a ∈ acts, ∀ y, r ≠ Root.binding a y) : Same r m.store (m.dropActivations acts).store :=
  foldDrop_same acts m.store hr

end StoreSame
end Kernel
