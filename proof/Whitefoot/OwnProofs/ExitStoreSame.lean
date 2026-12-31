module

public import Whitefoot.OwnProofs.ExitRootKept
public import Whitefoot.OwnProofs.RowNext
public import Whitefoot.OwnProofs.Strands

/-!
# What the steps outside a row leave of a root (#1584)

A write leaves a root what it holds when it is at another root, or when the root
holds a reference and the write is of a place under it, which fails (`Store.put`):
the written place spares the root (`Spares`). So a lifecycle write, a release, a
return's writes and a join's writes keep a root every place they write spares, and
the end or beginning of an activation keeps it when it is no binding of that
activation.
-/

@[expose] public section


namespace Kernel
namespace StoreSame

open RootKept

variable {P : Type}

/-- A write of place `p` leaves root `r` what it holds in store `s`: the place is
at another root, or it is under `r` and `r` holds a reference. -/
def Spares (s : Store) (r : Root) (p : Place) : Prop :=
  p.root = r → p.path ≠ [] ∧ ∃ q, s.root? r = some (.ref q)

/-- A place at another root. -/
theorem Spares.other {s : Store} {r : Root} {p : Place} (h : p.root ≠ r) : Spares s r p :=
  fun e => absurd e h

/-- A place that is not the whole of a root that holds a reference. -/
theorem Spares.under {s : Store} {r : Root} {p q : Place} (hr : s.root? r = some (.ref q))
    (hne : p.path = [] → p.root ≠ r) : Spares s r p :=
  fun e => ⟨fun whole => hne whole e, q, hr⟩

theorem Spares.keep {s t : Store} {r : Root} {p : Place} (h : Spares s r p) (same : Same r s t) :
    Spares t r p := fun e => by
  obtain ⟨part, q, hr⟩ := h e
  exact ⟨part, q, Eq.trans (show t.root? r = s.root? r from same) hr⟩

theorem put_spare {s t : Store} {p : Place} {w : Option Held} {r : Root}
    (h : s.put p w = some t) (hp : Spares s r p) : Same r s t := by
  by_cases e : p.root = r
  · obtain ⟨part, q, hr⟩ := hp e
    subst e
    cases path : p.path with
    | nil => exact absurd path part
    | cons i is =>
      simp only [Store.put, path, hr] at h
      cases w with
      | none => simp at h
      | some w' => cases w' <;> simp at h
  · exact put_same h e

/-- The store a lifecycle write leaves is the machine's store with the write. -/
theorem lifecycleWrite_put {m m' : Machine P} {s : StrandId} {holding : List ObjId} {dest : Place}
    {v : Held} (h : lifecycleWrite m s holding dest v = .ok m') :
    m.store.put dest (some v) = some m'.store := by
  simp only [lifecycleWrite] at h
  split at h
  · rename_i t hd hp
    cases h
    rw [Machine.emit_store]
    exact hp
  · cases h

theorem lifecycleWrite_same {m m' : Machine P} {s : StrandId} {holding : List ObjId} {dest : Place}
    {v : Held} {r : Root} (h : lifecycleWrite m s holding dest v = .ok m')
    (hp : Spares m.store r dest) : Same r m.store m'.store :=
  put_spare (lifecycleWrite_put h) hp

/-- A lifecycle write after a step that keeps the root. -/
theorem lw_trans {m m0 m' : Machine P} {s : StrandId} {holding : List ObjId} {dest : Place} {v : Held}
    {r : Root} (hs : Same r m.store m0.store) (h : lifecycleWrite m0 s holding dest v = .ok m')
    (hp : Spares m.store r dest) : Same r m.store m'.store :=
  hs.trans (lifecycleWrite_same h (hp.keep hs))

theorem writePairs_same {s : StrandId} {holding : List ObjId} {r : Root} :
    ∀ (pairs : List (Place × Held)) (m u : Machine P), writePairs m s holding pairs = .ok u →
      (∀ pv ∈ pairs, Spares m.store r pv.1) → Same r m.store u.store
  | [], m, u, h, _ => by
    simp only [writePairs] at h
    cases h
    exact Same.refl _ _
  | (p, v) :: rest, m, u, h, hp => by
    cases h1 : lifecycleWrite m s holding p v with
    | error e => simp [writePairs, h1] at h
    | ok m1 =>
      simp only [writePairs, h1] at h
      have s1 : Same r m.store m1.store := lifecycleWrite_same h1 (hp (p, v) List.mem_cons_self)
      exact s1.trans (writePairs_same rest m1 u h
        (fun pv hpv => (hp pv (List.mem_cons_of_mem _ hpv)).keep s1))

/-- A creation writes the new object's root and the destination. -/
theorem create_same {m m' : Machine P} {s : StrandId} {holding : List ObjId} {o : ObjId} {kind : ObjKind}
    {walk : Owned → List ObjId} {value : Owned} {dest : Place} {r : Root}
    (h : create m s holding o kind walk value dest = .ok m') (new : r ≠ kind.root o)
    (hp : Spares m.store r dest) : Same r m.store m'.store := by
  simp only [create] at h
  refine lw_trans ?_ h hp
  rw [Machine.emit_store]
  exact setRoot_same _ _ new

theorem share_same {m u : Machine P} {s : StrandId} {holding : List ObjId} {o : ObjId} {dest : Place}
    {r : Root} (h : Kernel.share m s holding o dest = .ok u) (hp : Spares m.store r dest) :
    Same r m.store u.store := by
  simp only [Kernel.share] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | exact lw_trans (by rw [Machine.emit_store]; exact Same.refl _ _) h hp

/-- A release writes only the place it releases. -/
theorem release_same {walk : Owned → List ObjId} {m u : Machine P} {pend : List Pending} {p : Place}
    {sid : StrandId} {r : Root} (h : Kernel.release walk m sid p = .ok (u, pend))
    (hs : Spares m.store r p) : Same r m.store u.store := by
  unfold Kernel.release at h
  split at h
  · rename_i v t hg hp
    have ht : Same r m.store t := put_spare hp hs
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

/-- A close writes only the place of its handle. -/
theorem close_same {m u : Machine P} {pend : List Pending} {sid : StrandId} {holding : List ObjId} {p d : Place}
    {r : Root} (h : Kernel.close m sid holding p d = .ok (u, pend)) (hs : Spares m.store r p) :
    Same r m.store u.store := by
  obtain ⟨_, _, put⟩ := close_put h
  exact put_spare put hs

/-- An end of life writes only its object's root and the place it delivers to. -/
theorem endOfLife_same {m u : Machine P} {pend : List Pending} {sid : StrandId} {o : ObjId} {recv : Option Place}
    {r : Root} (h : endOfLife m sid o recv = .ok (u, pend))
    (hr : ∀ d, recv = some d → r ≠ .state o ∧ r ≠ .frozen o ∧ r ≠ .word o ∧ r ≠ d.root) :
    Same r m.store u.store := by
  cases recv with
  | none => exact .of_eq (endOfLife_none_store h)
  | some d =>
    obtain ⟨state, froz, word, dest⟩ := hr d rfl
    obtain ⟨ob, _, _, _, _, _, put, _⟩ := life_put h
    have own : r ≠ ob.kind.root o := by cases ob.kind <;> assumption
    exact (setRoot_same _ _ own).trans (put_same put (Ne.symm dest))

/-- An end of life begins and ends no activation. -/
theorem endOfLife_acts {m u : Machine P} {pend : List Pending} {sid : StrandId} {o : ObjId} {recv : Option Place}
    (h : endOfLife m sid o recv = .ok (u, pend)) : u.store.acts = m.store.acts := by
  cases recv with
  | none => rw [endOfLife_none_store h]
  | some d =>
    obtain ⟨ob, _, _, _, _, _, put, _⟩ := life_put h
    rw [FrameStep.put_acts put, FrameStep.setRoot_acts]

/-- An end of life leaves every binding but the one it delivers to. -/
theorem endOfLife_binding {m u : Machine P} {pend : List Pending} {sid : StrandId} {o : ObjId}
    {recv : Option Place} {a : ActId} {x : String} (h : endOfLife m sid o recv = .ok (u, pend))
    (hr : ∀ d, recv = some d → d.root ≠ .binding a x) : Same (.binding a x) m.store u.store :=
  endOfLife_same h fun d e => ⟨by simp, by simp, by simp, (hr d e).symm⟩

/-- A join writes each joined strand's result to the place it names, and the
joined strands' first activations end. -/
theorem joinResults_same {s : StrandId} {sr : StrandReach} {r : Root} :
    ∀ (ids : List StrandId) (m u : Machine P), joinResults m s sr ids = .ok u →
      (∀ i ∈ ids, ∀ x ∈ m.strands, x.id = i → ∀ d, x.resultTo = some d →
        Spares m.store r (d.redirectBy sr.redirect)) →
      Same r m.store u.store
  | [], m, u, h, _ => by
    simp only [joinResults] at h
    cases h
    exact Same.refl _ _
  | i :: ids, m, u, h, hp => by
    simp only [joinResults] at h
    have rest : ∀ (m1 : Machine P), Same r m.store m1.store → m1.strands = m.strands →
        joinResults m1 s sr ids = .ok u → Same r m.store u.store := by
      intro m1 s1 hst hj
      refine s1.trans (joinResults_same ids m1 u hj ?_)
      intro j hj' x hx hxj d hd
      rw [hst] at hx
      exact (hp j (List.mem_cons_of_mem _ hj') x hx hxj d hd).keep s1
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
            exact rest m3 (lifecycleWrite_same h3
              (hp i List.mem_cons_self x xm xi d hd)) (lifecycleWrite_strands h3) h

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
