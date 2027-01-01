module

public import Whitefoot.ThirdCaseProof.Rows

/-! Keep the caller's object table, counters and activation numbers in
the calculation. Restore its roots and initial events at each boundary. -/

@[expose] public section

namespace Kernel.HeapCase

variable {start : EntryStart} {m n : M} {a : ActId}

def initialEvents (start : EntryStart) : Array Event :=
  ((startEvents start).map fun k => ({ strand := [], kind := k, origin := [] } : Event)).toArray

def extend (start : EntryStart) (m : M) : M :=
  { m with store := retain start m.store, trace := initialEvents start ++ m.trace }

def baseMachine (l : Linked) (start : EntryStart) : M :=
  let m := startWith l.code start
  { m with store := { m.store with roots := [] }, trace := #[] }

theorem extend_base (l : Linked) (start : EntryStart) :
    extend start (baseMachine l start) = startWith l.code start := by
  have h : (startWith l.code start).store.roots = start.roots := by
    change start.roots ++ [] = _
    exact List.append_nil _
  simp only [extend, baseMachine, retain, List.nil_append, Array.append_empty]
  rw [← h]
  rfl

theorem extend_store (start : EntryStart) (m : M) (s : Store) :
    { extend start m with store := retain start s } = extend start { m with store := s } := rfl

theorem extend_emit (start : EntryStart) (m : M) (id : StrandId) (es : List EvKind) :
    (extend start m).emit id es = extend start (m.emit id es) := by
  unfold Machine.emit
  rw [show (extend start m).record = m.record from rfl]
  split
  · simp only [extend, Array.append_assoc]
    rfl
  · rfl

theorem extend_commit (start : EntryStart) (m : M) (es : List Effect) :
    commit (extend start m) es = extend start (commit m es) := rfl

theorem Apart.bind (apart : Apart start a) (s : Store) (xs : List (String × Held)) :
    bindArgs (retain start s) a xs = retain start (bindArgs s a xs) := by
  suffices ∀ t : Store, xs.foldl (fun u (x,v) => u.setRoot (.binding a x) (some v))
      (retain start t) = retain start (xs.foldl (fun u (x,v) =>
        u.setRoot (.binding a x) (some v)) t) from this (s.beginActivation a)
  induction xs with
  | nil => intro t; rfl
  | cons p ps ih =>
    obtain ⟨x,v⟩ := p
    intro t
    simp only [List.foldl_cons, apart.write, ih]

theorem Apart.scope (apart : Apart start a) (m : M) :
    activationEnd (extend start m) a = activationEnd m a := by
  simp only [activationEnd, extend, apart.bindings]

theorem Apart.remove (apart : Apart start a) (m : M) :
    (extend start m).dropActivation a = extend start (m.dropActivation a) := by
  simp only [Machine.dropActivation, Machine.dropActivations, List.foldl_cons,
    List.foldl_nil, extend, apart.drop]

theorem extend_write (args : start.args = []) {p : Place}
    (valid : localRoot start.act.2 p.root = true) {id : StrandId} {hs : List ObjId} {v : Held}
    (w : lifecycleWrite m id hs p v = .ok n) :
    lifecycleWrite (extend start m) id hs p v = .ok (extend start n) := by
  simp only [lifecycleWrite] at w ⊢
  split at w
  · rename_i t defn put
    cases w
    have defn' := (local_defined args (a := { kind := .write, place := p }) valid m.store hs).trans defn
    have put' := local_put args valid put
    simp only [show (extend start m).store = retain start m.store from rfl,
      defn', put', extend_store, extend_emit]
  · cases w

theorem extend_pairs (args : start.args = []) {xs : List (Place × Held)}
    (valid : xs.all (fun x => localRoot start.act.2 x.1.root) = true)
    {id : StrandId} {hs : List ObjId} (w : writePairs m id hs xs = .ok n) :
    writePairs (extend start m) id hs xs = .ok (extend start n) := by
  induction xs generalizing m with
  | nil => cases w; rfl
  | cons x xs ih =>
    obtain ⟨p,v⟩ := x
    rw [List.all_cons, Bool.and_eq_true] at valid
    rw [writePairs] at w ⊢
    split at w
    · rename_i m' written
      rw [extend_write args valid.1 written]
      exact ih valid.2 w
    · cases w

theorem extend_release (args : start.args = []) {p : Place}
    (valid : localRoot start.act.2 p.root = true) {id : StrandId}
    {walk : Owned → List ObjId} {v : Owned} {s : Store}
    (get : m.store.get? p = some (.owned v)) (put : m.store.put p none = some s)
    (empty : walk v = []) {ps : List Pending} (done : release walk m id p = .ok (n, ps)) :
    release walk (extend start m) id p = .ok (extend start n, ps) := by
  simp only [release, get, put, empty, endHandles] at done
  simp only [release, show (extend start m).store = retain start m.store from rfl,
    local_get args valid, get, local_put args valid put, empty, endHandles,
    extend_store, extend_emit]
  cases h : v.allocations == 0 <;>
    simp only [h, Bool.false_eq_true, ↓reduceIte] at done ⊢ <;> cases done <;> rfl

/-- The events of a caller passing no arguments record its objects and
handles. In particular they contain no host reply or allocation release. -/
theorem initial_filter {α : Type} (args : start.args = []) (f : Event → Option α)
    (create : ∀ i, f { strand := [], kind := .create ([], i), origin := [] } = none)
    (share : ∀ i, f { strand := [], kind := .share ([], i), origin := [] } = none) :
    (initialEvents start).toList.filterMap f = [] := by
  simp only [initialEvents, List.toList_toArray]
  apply List.filterMap_eq_nil_iff.mpr
  intro e mem
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mem
  simp only [startEvents, args, bindEvents, List.filterMap_nil, List.append_nil] at hk
  obtain ⟨x, _, hk⟩ := List.mem_flatMap.mp hk
  rcases List.mem_cons.mp hk with rfl | h
  · exact create _
  · rw [List.eq_of_mem_replicate h]
    exact share _

private theorem empty_left {α : Type} {xs ys : List α} (h : xs = []) : xs ++ ys = ys := by
  rw [h, List.nil_append]

theorem extend_replies (args : start.args = []) (m : M) :
    replies (extend start m) = replies m := by
  simp only [replies, extend, Array.toList_append, List.filterMap_append]
  apply empty_left
  apply initial_filter args <;> intro i <;> rfl

theorem extend_frees (args : start.args = []) (m : M) :
    frees (extend start m) = frees m := by
  simp only [frees, extend, Array.toList_append, List.filterMap_append]
  apply empty_left
  apply initial_filter args <;> intro i <;> rfl

end Kernel.HeapCase
