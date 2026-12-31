module

public import Whitefoot.HandlePremises
public import Whitefoot.ConcurrencyProof.HeldLive
public import Whitefoot.ConcurrencyProof.MemberHandles
public import Whitefoot.ConcurrencyProof.ObjectRoots
public import Whitefoot.OwnProofs.ExitStoreSame
public import Whitefoot.OwnProofs.StackOrder
public import Whitefoot.Reachability

/-! # Where a held handle comes from

A step gives a handle only by a creation, a share or the beginning of an
atomic statement (`HandlesNotMade`). `Standing K` says that every handle a
machine's store or a result still to be joined holds satisfies `K`, and that
no outcome the host has delivered holds one. `Standing.step` carries it over
one step, for any `K` that holds of the objects with a handle before the step
and of the objects alive after it: a row leaves only handles the store held,
and what the machine's own part of the step moves, a return's results and a
join's among them, was held before. Both proofs of `CleanupOwned.lean` read
it.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's premises on handles.
-/

@[expose] public section


namespace Kernel
namespace HandleSources

open HandleCount (Unique heldCount put_count set_count unique_set put_root_value bind_unique drop_unique
  Ends many_ends)
open HeldLive (Counted Alive)
open Strands (setL)

variable {C P : Type} {K : ObjId → Prop} {s t : Store} {m n M : Machine P}

/-! ## Stores -/

/-- Each handle the store holds satisfies `K`. -/
structure Only (K : ObjId → Prop) (s : Store) : Prop where
  unique : Unique s
  held : ∀ o ∈ storeHandles s, K o

/-- A value whose handles satisfy `K`. -/
abbrev Fine (K : ObjId → Prop) (h : Held) : Prop := ∀ o ∈ h.handleList, K o

theorem Fine.none_ {h : Held} (e : h.handleList = []) : Fine K h := fun o mem => by
  rw [e] at mem
  cases mem

theorem stored_of_get {p : Place} {h : Held} (get : s.get? p = some h) {o : ObjId}
    (has : o ∈ h.handleList) : o ∈ storeHandles s := by
  obtain ⟨w, mem, inside⟩ := Store.handleAtRoot get has
  exact List.mem_flatMap.mpr ⟨_, mem, inside⟩

theorem Only.get (h : Only K s) {p : Place} {v : Held} (get : s.get? p = some v) : Fine K v :=
  fun o has => h.held o (stored_of_get get has)

theorem heldCount_zero {o : ObjId} {w : Option Held} (h : ∀ v, w = some v → o ∉ v.handleList) :
    heldCount o w = 0 := by
  cases w with
  | none => rfl
  | some v => exact List.count_eq_zero.mpr (h v rfl)

theorem Only.of_count (h : Only K s) (unique : Unique t) {w : Option Held}
    (count : ∀ o, (storeHandles t).count o ≤ (storeHandles s).count o + heldCount o w)
    (fine : ∀ v, w = some v → Fine K v) : Only K t := by
  refine ⟨unique, fun o mem => ?_⟩
  by_cases old : o ∈ storeHandles s
  · exact h.held o old
  · have zero : (storeHandles s).count o = 0 := List.count_eq_zero.mpr old
    have pos : 0 < (storeHandles t).count o := List.count_pos_iff.mpr mem
    have le := count o
    cases w with
    | none =>
      have : heldCount o none = 0 := rfl
      omega
    | some v =>
      have some_ : 0 < v.handleList.count o := by
        have : heldCount o (some v) = v.handleList.count o := rfl
        omega
      exact fine v rfl o (List.count_pos_iff.mp some_)

theorem Only.set (h : Only K s) (r : Root) {w : Option Held} (fine : ∀ v, w = some v → Fine K v) :
    Only K (s.setRoot r w) :=
  h.of_count (unique_set h.unique r w) (fun o => by
    have := set_count h.unique r w o
    omega) fine

theorem Only.put (h : Only K s) {p : Place} {w : Option Held} (put : s.put p w = some t)
    (fine : ∀ v, w = some v → Fine K v) : Only K t := by
  refine h.of_count ?_ (fun o => ?_) fine
  · obtain ⟨v, eq, _⟩ := put_root_value put
    rw [eq]
    exact unique_set h.unique _ _
  · have := put_count h.unique put o
    omega

theorem Only.drop (h : Only K s) (a : ActId) : Only K (s.dropActivation a) := by
  refine ⟨drop_unique h.unique a, fun o mem => ?_⟩
  obtain ⟨x, hx, has⟩ := List.mem_flatMap.mp mem
  exact h.held o (List.mem_flatMap.mpr ⟨x, (List.mem_filter.mp hx).1, has⟩)

theorem Only.drops : ∀ (as : List ActId) {s : Store}, Only K s → Only K (as.foldl Store.dropActivation s)
  | [], _, h => h
  | a :: as, _, h => Only.drops as (h.drop a)

theorem Only.bind (h : Only K s) (a : ActId) {args : List (String × Held)}
    (fine : ∀ x ∈ args, Fine K x.2) : Only K (bindArgs s a args) := by
  have base : Only K (s.beginActivation a) := ⟨h.unique, h.held⟩
  unfold bindArgs
  generalize s.beginActivation a = t at base ⊢
  induction args generalizing t with
  | nil => exact base
  | cons x rest ih =>
    exact ih (fun y hy => fine y (List.mem_cons_of_mem _ hy)) _
      (base.set (.binding a x.1) (w := some x.2) fun v e => by
        cases e
        exact fine x List.mem_cons_self)

/-! ## The operations a step composes -/

theorem Only.emit (h : Only K m.store) (y : StrandId) (ks : List EvKind) : Only K (m.emit y ks).store := by
  rw [Machine.emit_store]
  exact h

theorem Only.last (h : Only K m.store) (y : StrandId) (a : ActId) : Only K (m.lastReturn y a).store := by
  rw [Machine.lastReturn_store]
  split
  · exact h
  · exact h.drop a

theorem Only.begun {y : StrandId} {o : ObjId} (h : Only K m.store) (ok : beginStatement m y o = .ok n) :
    Only K n.store := by
  rw [StackOrder.begin_store ok]
  exact h

theorem Only.begins {y : StrandId} {os : List ObjId} (h : Only K m.store) (ok : beginStatements m y os = .ok n) :
    Only K n.store :=
  beginStatements_keeps (R := fun u => Only K u.store) (fun _ kept one => kept.begun one) h ok

theorem write_obj {y : StrandId} {hs : List ObjId} {p : Place} {v : Held}
    (ok : lifecycleWrite m y hs p v = .ok n) (o : ObjId) : n.obj? o = m.obj? o := by
  simp only [lifecycleWrite] at ok
  split at ok
  · cases ok
    exact HeldLive.obj?_emit _ _ _ _
  · cases ok

theorem Only.write {y : StrandId} {hs : List ObjId} {p : Place} {v : Held} (h : Only K m.store)
    (ok : lifecycleWrite m y hs p v = .ok n) (fine : Fine K v) : Only K n.store :=
  h.put (StoreSame.lifecycleWrite_put ok) fun w e => by
    cases e
    exact fine

theorem Only.pairs {y : StrandId} {hs : List ObjId} :
    ∀ {ws : List (Place × Held)} {m n : Machine P}, Only K m.store → writePairs m y hs ws = .ok n →
      (∀ x ∈ ws, Fine K x.2) → Only K n.store
  | [], _, _, h, ok, _ => by
    cases ok
    exact h
  | (p, v) :: rest, m, n, h, ok, fine => by
    simp only [writePairs] at ok
    split at ok
    · rename_i m₁ first
      exact Only.pairs (h.write first (fine (p, v) List.mem_cons_self)) ok
        fun x hx => fine x (List.mem_cons_of_mem _ hx)
    · cases ok

theorem close_end_store {y : StrandId} {o : ObjId} {r : Option Place} {ps : List Pending}
    (ok : endHandle m y o r = .ok (n, ps)) : n.store = m.store := by
  simp only [endHandle] at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok
    · split at ok <;> (cases ok; exact Machine.emit_store _ _ _)

theorem Only.release {y : StrandId} {p : Place} {walk : Owned → List ObjId} {ps : List Pending}
    (h : Only K m.store) (ok : release walk m y p = .ok (n, ps)) : Only K n.store := by
  simp only [Kernel.release] at ok
  split at ok
  · rename_i v t _ put
    have next : Only K t := h.put put fun _ e => by cases e
    split at ok
    · cases ok
      rw [Machine.emit_store]
      exact next
    · cases ok
      rw [Machine.emit_store]
      exact next
    · rw [(many_ends ok).store]
      split <;> simp only [Machine.emit_store] <;> exact next
  · cases ok

theorem Only.life {y : StrandId} {o : ObjId} {r : Option Place} {ps : List Pending}
    (h : Only K m.store) (ok : endOfLife m y o r = .ok (n, ps)) : Only K n.store := by
  simp only [endOfLife] at ok
  split at ok
  · cases ok
  · rename_i ob _
    split at ok
    · cases ok
    · split at ok
      · split at ok
        · cases ok
          rw [Machine.emit_store]
          exact h
        · cases ok
      · split at ok
        · cases ok
        · split at ok
          · cases ok
          · rename_i state get
            rw [Machine.emit_store] at get
            have get : m.store.get? ⟨ob.kind.root o, []⟩ = some state := get
            split at ok
            · cases ok
            · rename_i t put
              rw [Machine.emit_store] at put
              cases ok
              rw [Machine.emit_store]
              refine Only.put (h.set (ob.kind.root o) (w := none) fun _ e => by cases e) put fun v e => ?_
              cases e
              intro z has
              rw [Held.received_handleList] at has
              exact h.get get z has

theorem Only.close {y : StrandId} {hs : List ObjId} {p d : Place} {ps : List Pending}
    (h : Only K m.store) (ok : close m y hs p d = .ok (n, ps)) : Only K n.store := by
  simp only [Kernel.close] at ok
  split at ok
  · rename_i put
    rw [close_end_store ok, Machine.emit_store]
    exact h.put put fun _ e => by cases e
  · cases ok
  · cases ok

theorem share_counted {y : StrandId} {hs : List ObjId} {o : ObjId} {d : Place}
    (ok : share m y hs o d = .ok n) : Counted m o := by
  simp only [Kernel.share] at ok
  split at ok
  · rename_i ob look
    split at ok
    · rename_i some_
      exact ⟨ob, look, by simpa using some_⟩
    · cases ok
  · cases ok

theorem Only.share {y : StrandId} {hs : List ObjId} {o : ObjId} {d : Place}
    (h : Only K m.store) (ok : share m y hs o d = .ok n) (fine : K o) : Only K n.store := by
  simp only [Kernel.share] at ok
  split at ok
  · split at ok
    · refine Only.write ?_ ok fun q mem => ?_
      · rw [Machine.emit_store]
        exact h
      · cases List.mem_singleton.mp mem
        exact fine
    · cases ok
  · cases ok

/-- A creation's object is alive, where no object had its identity. -/
theorem create_alive {y : StrandId} {hs : List ObjId} {o : ObjId} {kind : ObjKind}
    {walk : Owned → List ObjId} {v : Owned} {d : Place} (fresh : m.obj? o = none)
    (ok : create m y hs o kind walk v d = .ok n) : Alive n o := by
  simp only [Kernel.create] at ok
  refine ⟨{ kind, handles := 1 }, ?_, rfl⟩
  rw [write_obj ok, HeldLive.obj?_emit]
  have none_ : m.objects.find? (·.1 == o) = none := by
    unfold Machine.obj? at fresh
    simpa using fresh
  show ((m.objects ++ [(o, ({ kind, handles := 1 } : Obj))]).find? (·.1 == o)).map (·.2) = _
  rw [FrameStep.find?_append_none none_]
  simp

theorem Only.create {y : StrandId} {hs : List ObjId} {o : ObjId} {kind : ObjKind}
    {walk : Owned → List ObjId} {v : Owned} {d : Place} (h : Only K m.store)
    (ok : create m y hs o kind walk v d = .ok n) (fine : Fine K (.owned v)) (made : K o) :
    Only K n.store := by
  simp only [Kernel.create] at ok
  refine Only.write ?_ ok fun q mem => ?_
  · rw [Machine.emit_store]
    exact h.set (kind.root o) (w := some (.owned v)) fun w e => by
      cases e
      exact fine
  · cases List.mem_singleton.mp mem
    exact made

theorem Only.complete {y : StrandId} : ∀ {os : List ObjId} {m n : Machine P} {ps : List Pending},
    Only K m.store → completeStatement m y os = .ok (n, ps) → Only K n.store := by
  intro os m n ps h ok
  rw [StackOrder.complete_store os ok]
  exact h

/-! ## Members and joins -/

theorem Only.launch {y o : StrandId} {site : Nat} {cells : List Cell} {r : StrandReach}
    (clean : ∀ cl ∈ cells, cl.family.MakesNoHandle) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (k : Nat),
      (∀ en ∈ entries, ∀ a ∈ en.2, Fine K a.2) → Only K m.store →
      Only K (startMembers m y o site cells r k entries).1.store
  | [], _, _, _, h => h
  | (entry, args) :: rest, m, k, fine, h => by
    rw [startMembers_cons]
    refine Only.launch clean rest _ _ (fun en hen => fine en (List.mem_cons_of_mem _ hen)) ?_
    unfold startNext
    rw [Machine.emit_store]
    refine h.bind (o ++ [(m.counts o).started], 0) fun a ha => ?_
    rcases List.mem_append.mp ha with arg | copy
    · exact fine (entry, args) List.mem_cons_self a arg
    · obtain ⟨⟨i, cl⟩, mem, eq⟩ := List.mem_filterMap.mp copy
      have lawful := clean cl (List.of_mem_zip mem).2
      obtain ⟨h₀, first, rfl⟩ := Option.map_eq_some_iff.mp eq
      rcases Cell.initial_cases first with own | ⟨w, rfl⟩
      · cases hf : cl.family with
        | op identity combine =>
          rw [hf] at lawful own
          cases own
          exact Fine.none_ lawful.1
        | mark constant =>
          rw [hf] at own
          cases own
      · exact Fine.none_ rfl

theorem Only.inOrder {o : StrandId} {site : Nat} :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (k : Nat),
      (∀ en ∈ entries, ∀ a ∈ en.2, Fine K a.2) → Only K m.store →
      Only K (inOrderMembers m o site k entries).1.store
  | [], _, _, _, h => h
  | (entry, args) :: rest, m, k, fine, h => by
    rw [inOrderMembers_cons]
    exact Only.inOrder rest _ _ (fun en hen => fine en (List.mem_cons_of_mem _ hen))
      (h.bind (o ++ [(m.counts o).started], 0) (fine (entry, args) List.mem_cons_self))

theorem folded {combine : Owned → Owned → Owned}
    (clean : ∀ v w, ∀ o ∈ (combine v w).handles, o ∈ v.handles ∨ o ∈ w.handles) :
    ∀ (vs : List Owned) (v : Owned), Fine K (.owned v) → (∀ w ∈ vs, Fine K (.owned w)) →
      Fine K (.owned (vs.foldl combine v))
  | [], _, h, _ => h
  | w :: vs, v, h, hs => folded clean vs (combine v w)
      (fun o mem => Or.elim (clean v w o mem) (h o) (hs w List.mem_cons_self o))
      fun x hx => hs x (List.mem_cons_of_mem _ hx)

theorem Only.reduce {y : StrandId} {r : StrandReach} {acts : List ActId} {cl : CellPart}
    (clean : cl.family.MakesNoHandle) (h : Only K m.store) (ok : reduceCell m y r acts cl = .ok n) :
    Only K n.store := by
  simp only [reduceCell] at ok
  cases hf : cl.family with
  | op identity combine =>
    rw [hf] at clean
    simp only [hf] at ok
    split at ok
    · rename_i v0 get
      split at ok
      · cases ok
      · refine Only.write (by rw [Machine.emit_store]; exact h) ok (folded clean.2 _ _ (h.get get) ?_)
        intro w hw
        obtain ⟨a, _, eq⟩ := List.mem_filterMap.mp hw
        split at eq
        · rename_i w' copy
          cases eq
          exact h.get copy
        · cases eq
    · cases ok
  | mark constant =>
    rw [hf] at clean
    simp only [hf] at ok
    split at ok
    · exact Only.write (by rw [Machine.emit_store]; exact h) ok (Fine.none_ clean)
    · cases ok
      rw [Machine.emit_store]
      exact h

theorem Only.reduces {y : StrandId} {r : StrandReach} {acts : List ActId}
    (cells : List Cell) {m n : Machine P} {i : Nat} (clean : ∀ cl ∈ cells, cl.family.MakesNoHandle)
    (h : Only K m.store) (ok : reduceCells m y r acts i cells = .ok n) : Only K n.store := by
  refine reduceCells_keeps (R := fun n => Only K n.store) ok
    (fun _ _ => by rw [Machine.emit_store]; exact h) fun _ _ x part g first => ?_
  obtain ⟨j, c, at_, of_⟩ := part
  exact g.reduce (by rw [of_.2.1]; exact clean c (List.mem_of_getElem? at_)) first

/-- The handles a strand's result holds. -/
def left_ (t : Strand P) : List ObjId := t.result.toList.flatMap Held.handleList

theorem Only.join {y : StrandId} {r : StrandReach} :
    ∀ (ids : List StrandId) {m n : Machine P},
      (∀ i ∈ ids, ∀ x, m.strand? i = some x → ∀ o ∈ left_ x, K o) →
      Only K m.store → joinResults m y r ids = .ok n → Only K n.store
  | [], _, _, _, h, ok => by
    cases ok
    exact h
  | i :: is, m, n, fine, h, ok => by
    have rest : ∀ j ∈ is, ∀ x, m.strand? j = some x → ∀ o ∈ left_ x, K o :=
      fun j hj => fine j (List.mem_cons_of_mem _ hj)
    simp only [joinResults] at ok
    split at ok
    · rename_i x look
      split at ok
      · rename_i d v _ res
        split at ok
        · rename_i m₁ first
          refine Only.join is (fun j hj x hx => rest j hj x ?_) (h.write first fun o mem => ?_) ok
          · unfold Machine.strand? at hx ⊢
            rw [← lifecycleWrite_strands first]
            exact hx
          · refine fine i List.mem_cons_self x look o ?_
            unfold left_
            rw [res]
            simpa using mem
        · cases ok
      · cases ok
      · exact Only.join is rest h ok
    · exact Only.join is rest h ok

/-! ## Strands -/

/-- The strand has still to join strand `i`. -/
def Awaits (t : Strand P) (i : StrandId) : Prop :=
  t.mode.joins i = true ∨ ∃ g ∈ t.frames, i ∈ g.children

theorem joinsLater_iff {i : StrandId} : m.joinsLater i = true ↔ ∃ t ∈ m.strands, Awaits t i := by
  simp only [Machine.joinsLater, Awaits, List.any_eq_true, Bool.or_eq_true, List.contains_iff_mem]

/-- The handles of an outcome the host has delivered to a waiting strand. -/
def delivered : Mode P → List ObjId
  | .host _ _ _ _ (some v) => v.handleList
  | _ => []

/-- Each handle the store or a result still to be joined holds satisfies `K`,
and no delivered outcome holds one. -/
structure Standing (K : ObjId → Prop) (m : Machine P) : Prop where
  store : Only K m.store
  results : ∀ t ∈ m.strands, m.joinsLater t.id = true → ∀ o ∈ left_ t, K o
  outcomes : ∀ t ∈ m.strands, delivered t.mode = []

/-- What the record `X` a step sets has of the record `x` it had at `u`. -/
structure Carries (K : ObjId → Prop) (u : Machine P) (x X : Strand P) : Prop where
  id : X.id = x.id
  awaits : ∀ i, Awaits X i → Awaits x i ∨ ∀ t ∈ u.strands, t.id ≠ i
  result : ∀ o ∈ left_ X, o ∈ left_ x ∨ K o
  outcome : delivered X.mode = [] ∨ X.mode = x.mode

/-- A strand a step adds: it has no result and joins none. -/
structure New (t : Strand P) : Prop where
  mode : t.mode = .run
  result : t.result = none
  frames : ∀ g ∈ t.frames, g.children = []

theorem New.awaits {t : Strand P} (h : New t) {i : StrandId} (w : Awaits t i) : False := by
  rcases w with j | ⟨g, hg, mem⟩
  · rw [h.mode] at j
    cases j
  · rw [h.frames g hg] at mem
    cases mem

theorem Standing.grown {u v : Machine P} {x X : Strand P} {L : List (Strand P)} (h : Standing K u)
    (store : Only K v.store) (mem : x ∈ u.strands) (hs : v.strands = setL L X)
    (hL : ∀ y ∈ L, y ∈ u.strands ∨ New y) (car : Carries K u x X) : Standing K v := by
  have split_ : ∀ t ∈ v.strands, t = X ∨ t ∈ u.strands ∨ New t := by
    intro t ht
    rw [hs] at ht
    obtain ⟨z, hz, eq⟩ := List.mem_map.mp ht
    split at eq
    · exact .inl eq.symm
    · subst eq
      exact .inr (hL z hz)
  have later : ∀ t ∈ u.strands, v.joinsLater t.id = true → u.joinsLater t.id = true := by
    intro t ht joins
    obtain ⟨y, hy, w⟩ := joinsLater_iff.mp joins
    rcases split_ y hy with rfl | old | new
    · rcases car.awaits _ w with w | fresh
      · exact joinsLater_iff.mpr ⟨x, mem, w⟩
      · exact absurd rfl (fresh t ht)
    · exact joinsLater_iff.mpr ⟨y, old, w⟩
    · exact (new.awaits w).elim
  refine ⟨store, fun t ht joins o mem_ => ?_, fun t ht => ?_⟩
  · rcases split_ t ht with rfl | old | new
    · rcases car.result o mem_ with was | fine
      · exact h.results x mem (later x mem (by rw [← car.id]; exact joins)) o was
      · exact fine
    · exact h.results t old (later t old joins) o mem_
    · unfold left_ at mem_
      rw [new.result] at mem_
      cases mem_
  · rcases split_ t ht with rfl | old | new
    · rcases car.outcome with none_ | same
      · exact none_
      · rw [same]
        exact h.outcomes x mem
    · exact h.outcomes t old
    · rw [new.mode]
      rfl

theorem Standing.set {u v : Machine P} {x X : Strand P} {L : List (Strand P)} (h : Standing K u)
    (store : Only K v.store) (mem : x ∈ u.strands) (hs : v.strands = setL L X) (hL : L = u.strands)
    (car : Carries K u x X) : Standing K v :=
  h.grown store mem hs (fun _ hy => .inl (hL ▸ hy)) car

theorem Standing.stay {u v : Machine P} (h : Standing K u) (store : Only K v.store)
    (hs : v.strands = u.strands) : Standing K v := by
  have joins : ∀ i, v.joinsLater i = u.joinsLater i := fun i => by simp only [Machine.joinsLater, hs]
  exact ⟨store, fun t ht j => h.results t (hs ▸ ht) (by rw [← joins]; exact j),
    fun t ht => h.outcomes t (hs ▸ ht)⟩

variable {u : Machine P} {x X : Strand P} {f : Frame P} {callers : List (Frame P)}

/-- A record that waits for the same strands with the same result. -/
theorem Carries.same (id : X.id = x.id) (mode : X.mode = x.mode) (frames : X.frames = x.frames)
    (result : X.result = x.result) : Carries K u x X :=
  ⟨id, fun i w => .inl (by unfold Awaits at w ⊢; rw [← mode, ← frames]; exact w),
    fun o mem => .inl (by unfold left_ at mem ⊢; rw [← result]; exact mem), .inr mode⟩

/-- A record in a mode with no delivered outcome that names the strands to
join its frames named, or in its mode. -/
theorem Carries.of (id : X.id = x.id) (result : X.result = x.result) (outcome : delivered X.mode = [])
    (awaits : ∀ i, Awaits X i → Awaits x i ∨ ∀ t ∈ u.strands, t.id ≠ i) : Carries K u x X :=
  ⟨id, awaits, fun o mem => .inl (by unfold left_ at mem ⊢; rw [← result]; exact mem), .inl outcome⟩

theorem awaits_goto {t : Strand P} {next : P} {i : StrandId} (w : Awaits (t.goto next) i) : Awaits t i := by
  unfold Strand.goto at w
  split at w
  · rename_i g rest eq
    rcases w with j | ⟨g', hg, mem⟩
    · exact .inl j
    · refine .inr ?_
      rw [eq]
      rcases List.mem_cons.mp hg with rfl | old
      · exact ⟨g, List.mem_cons_self, mem⟩
      · exact ⟨g', List.mem_cons_of_mem _ old, mem⟩
  · exact w

/-- A strand's result and mode where it resumes at another point. -/
theorem Carries.resume {t : Strand P} {next : P} (id : t.id = x.id) (result : t.result = x.result)
    (mode : t.mode = .run) (frames : t.frames = x.frames) : Carries K u x (t.goto next) := by
  have parts : (t.goto next).id = t.id ∧ (t.goto next).result = t.result ∧ (t.goto next).mode = t.mode := by
    unfold Strand.goto
    split <;> exact ⟨rfl, rfl, rfl⟩
  refine .of (parts.1.trans id) (parts.2.1.trans result) (by rw [parts.2.2, mode]; rfl) fun i w => .inl ?_
  rcases awaits_goto w with j | kept
  · rw [mode] at j
    cases j
  · exact .inr (frames ▸ kept)

/-- The strands named by a frame at another point. -/
theorem children_moved {next : P} {i : StrandId} (h : ∃ g ∈ ({ f with point := next } : Frame P) :: callers, i ∈ g.children) :
    ∃ g ∈ f :: callers, i ∈ g.children := by
  obtain ⟨g, hg, mem⟩ := h
  rcases List.mem_cons.mp hg with rfl | old
  · exact ⟨f, List.mem_cons_self, mem⟩
  · exact ⟨g, List.mem_cons_of_mem _ old, mem⟩

/-- A record a row's control sets that joins no strand yet, whose frames name
only strands the old frames named. -/
theorem Carries.row (frames : x.frames = f :: callers) (mode : x.mode = .run) (id : X.id = x.id)
    (same : X.mode = x.mode) (result : X.result = x.result)
    (kept : ∀ i, (∃ g ∈ X.frames, i ∈ g.children) → ∃ g ∈ f :: callers, i ∈ g.children) :
    Carries K u x X := by
  refine .of id result (by rw [same, mode]; rfl) fun i w => .inl ?_
  rcases w with j | named
  · rw [same, mode] at j
    cases j
  · exact .inr (frames ▸ kept i named)

/-! ## Strands a site adds -/

theorem inOrder_named (o : StrandId) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (k : Nat),
      ∀ g ∈ (inOrderMembers m o site k entries).2, g.children = []
  | [], _, _, g, hg => by cases hg
  | (entry, args) :: rest, m, k, g, hg => by
    rw [inOrderMembers_cons] at hg
    rcases List.mem_cons.mp hg with rfl | old
    · rfl
    · exact inOrder_named o site rest _ _ g old

theorem launch_new (y o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (k : Nat),
      ∀ t ∈ (startMembers m y o site cells r k entries).1.strands, t ∈ m.strands ∨ New t
  | [], _, _, _, h => .inl h
  | (entry, args) :: rest, m, k, t, h => by
    rw [startMembers_cons] at h
    rcases launch_new y o site cells r rest _ _ t h with old | new
    · unfold startNext at old
      rw [Machine.emit_strands] at old
      rcases List.mem_append.mp old with was | added
      · exact .inl was
      · cases List.mem_singleton.mp added
        exact .inr ⟨rfl, rfl, fun g hg => by cases List.mem_singleton.mp hg; rfl⟩
    · exact .inr new

theorem launch_ids (y o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (k : Nat),
      ∀ i ∈ (startMembers m y o site cells r k entries).2, ∃ j, i = o ++ [(m.counts o).started + j]
  | [], _, _, _, h => by cases h
  | (entry, args) :: rest, m, k, i, h => by
    have ids : (startMembers m y o site cells r k ((entry, args) :: rest)).2 =
        (o ++ [(m.counts o).started]) ::
          (startMembers (startNext m y o site cells r k entry args) y o site cells r (k + 1) rest).2 := rfl
    rw [ids] at h
    rcases List.mem_cons.mp h with rfl | old
    · exact ⟨0, rfl⟩
    · obtain ⟨j, eq⟩ := launch_ids y o site cells r rest _ _ i old
      have count : ((startNext m y o site cells r k entry args).counts o).started = (m.counts o).started + 1 := by
        unfold startNext
        rw [StepWalk.counts_emit]
        unfold startBase
        rw [StepWalk.counts_setCounts]
      rw [count] at eq
      exact ⟨1 + j, by rw [eq, Nat.add_assoc]⟩

/-- A strand an origin has still to start has the identity of no strand. -/
theorem unstarted (inv : FrameStep.Inv u) {o : StrandId} {j : Nat} :
    ∀ t ∈ u.strands, t.id ≠ o ++ [(u.counts o).started + j] := by
  intro t ht eq
  have lt := inv.ids t ht o ((u.counts o).started + j) (by rw [eq]; exact List.prefix_refl _)
  omega

/-! ## A row's control -/

theorem Control.argument {ctl : Control P} {h : Held} (carried : ∀ o ∈ ctl.handles, K o)
    (mem : h ∈ ctl.passes) : Fine K h := fun o has =>
  carried o (List.mem_append_left _ (List.mem_flatMap.mpr ⟨h, mem, has⟩))

theorem packed {vs : List Owned} (fine : ∀ v ∈ vs, Fine K (.owned v)) : Fine K (.owned (packResults vs)) := by
  have parts : ∀ ws : List Owned, (∀ v ∈ ws, Fine K (.owned v)) →
      ∀ o ∈ (Parts.ofList (ws.map some)).handles, K o := by
    intro ws
    induction ws with
    | nil =>
      intro _ o mem
      simp [Parts.ofList, Parts.handles] at mem
    | cons v ws ih =>
      intro fine o mem
      simp only [List.map_cons, Parts.ofList, Parts.handles, List.mem_append] at mem
      rcases mem with here | later
      · exact fine v List.mem_cons_self o here
      · exact ih (fun w hw => fine w (List.mem_cons_of_mem _ hw)) o later
  unfold packResults
  split
  · exact fine _ List.mem_cons_self
  · intro o mem
    have mem : o ∈ (Owned.agg false 0 (Parts.ofList (vs.map some))).handles := mem
    rw [Owned.handles] at mem
    exact parts vs fine o mem

theorem zipped {α β γ : Type} {g : α → γ} {xs : List α} {ys : List β} {x : γ × β}
    (h : x ∈ (xs.map g).zip ys) : ∃ p, (p, x.2) ∈ xs.zip ys := by
  rw [List.zip_map_left] at h
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
  exact ⟨y.1, hy⟩

/-- What a control the step carries out needs of the code and the inputs. -/
structure Supplied (K : ObjId → Prop) (env : Env) (M : Machine P) (f : Frame P) (ctl : Control P) : Prop where
  carried : ∀ o ∈ ctl.handles, K o
  delivers : ctl.deliversNoHandle env M f.origin
  clean : ∀ cl ∈ ctl.cells, cl.family.MakesNoHandle
  fresh : M.obj? (f.origin, (M.counts f.origin).creations) = none

variable {env : Env} {st : Strand P} {accs : List Access} {eff e : List Effect} {ctl : Control P}

/-- The store a control leaves holds only handles that satisfy `K`. -/
theorem Only.control (h : Only K M.store) (sup : Supplied K env M f ctl)
    (counted : ∀ o, Counted M o → K o) (born : ∀ o, Alive n o → K o)
    (ok : applyControl env M st f callers ctl accs eff = .next n e) : Only K n.store := by
  have carried := sup.carried
  cases ctl with
  | goto next =>
    simp only [applyControl] at ok
    cases ok
    exact h
  | call entry args dests resume =>
    simp only [applyControl] at ok
    cases ok
    show Only K ((Machine.emit _ _ _).store)
    rw [Machine.emit_store]
    exact h.bind _ fun a ha => Control.argument carried (List.mem_map.mpr ⟨a, ha, rfl⟩)
  | ret results =>
    have result : ∀ v ∈ results, Fine K (.owned v) := fun v hv =>
      Control.argument carried (List.mem_map.mpr ⟨v, hv, rfl⟩)
    have pairs : ∀ {ds : List Place}, ∀ x ∈ ds.zip (results.map Held.owned), Fine K x.2 := by
      intro ds x hx
      obtain ⟨v, hv, eq⟩ := List.mem_map.mp (List.of_mem_zip hx).2
      rw [← eq]
      exact result v hv
    cases callers with
    | nil =>
      simp only [applyControl] at ok
      repeat' split at ok
      all_goals first
        | (cases ok; done)
        | (cases ok; rw [Machine.emit_store]; exact h)
        | (rename_i write; cases ok; have next := h.write write (packed result); exact next)
        | (cases ok; have next := h.last st.id f.act; exact next)
    | cons g rest =>
      simp only [applyControl] at ok
      repeat' split at ok
      all_goals first
        | (cases ok; done)
        | (cases ok; rw [Machine.emit_store]; exact h)
        | (rename_i write
           cases ok
           have next := Only.pairs (K := K)
             (by rw [Machine.dropActivation_store, Machine.emit_store]; exact h.drop _) write
             (fun x hx => by
               first
                 | exact pairs x hx
                 | (cases hx; done)
                 | (split at hx <;> first | exact pairs x hx | cases hx))
           exact next)
  | tail entry args rel =>
    simp only [applyControl] at ok
    split at ok
    · cases ok
    split at ok
    · cases ok
    cases ok
    show Only K ((Machine.emit _ _ _).store)
    rw [Machine.emit_store]
    exact h.bind _ fun a ha => Control.argument carried (List.mem_map.mpr ⟨a, ha, rfl⟩)
  | start entry args dest next walk =>
    simp only [applyControl] at ok
    cases ok
    show Only K ((Machine.emit _ _ _).store)
    rw [Machine.emit_store]
    exact h.bind _ fun a ha => Control.argument carried (List.mem_map.mpr ⟨a, ha, rfl⟩)
  | join next =>
    simp only [applyControl] at ok
    cases ok
    exact h
  | joinOne dest next =>
    simp only [applyControl] at ok
    split at ok
    · cases ok
      exact h
    · cases ok
  | overlap members cells next =>
    have given : ∀ en ∈ members, ∀ a ∈ en.2, Fine K a.2 := fun en hen a ha =>
      Control.argument carried (List.mem_flatMap.mpr ⟨en, hen, List.mem_map.mpr ⟨a, ha, rfl⟩⟩)
    simp only [applyControl] at ok
    split at ok
    · cases ok
      exact Only.launch sup.clean members _ _ given h
    · cases ok
      show Only K ((Machine.emit _ _ _).store)
      rw [Machine.emit_store]
      exact Only.inOrder members _ _ given h
  | create kind walk v dest next =>
    simp only [applyControl] at ok
    split at ok
    · rename_i made
      cases ok
      have alive := create_alive sup.fresh made
      have next := h.create made (fun o has => carried o (List.mem_append_right _ has)) (born _ alive)
      exact next
    · cases ok
  | share o dest next =>
    simp only [applyControl] at ok
    split at ok
    · rename_i given
      cases ok
      have next := h.share given (counted o (share_counted given))
      exact next
    · cases ok
  | close handle dest next =>
    simp only [applyControl] at ok
    split at ok
    · rename_i closed
      cases ok
      have next := h.close closed
      exact next
    · cases ok
  | scopeExit ends rel next =>
    simp only [applyControl] at ok
    split at ok
    · cases ok
      show Only K (Machine.store (ite _ _ _))
      split
      · exact h
      · rw [Machine.emit_store]
        exact h
    · cases ok
  | atomicBegin o hd next =>
    simp only [applyControl] at ok
    split at ok
    · cases ok
    · split at ok
      · rename_i begun
        cases ok
        have next := h.begins begun
        exact next
      · cases ok
  | atomicEnd next =>
    simp only [applyControl] at ok
    split at ok
    · rename_i done
      cases ok
      have next := h.complete done
      exact next
    · cases ok
  | host fn args waits dest writes next =>
    cases waits with
    | true =>
      simp only [applyControl, ↓reduceIte] at ok
      split at ok
      · cases ok
      · cases ok
        show Only K ((Machine.emit _ _ _).store)
        rw [Machine.emit_store]
        exact h
    | false =>
      obtain ⟨outcome, written⟩ := sup.delivers
      simp only [applyControl, Bool.false_eq_true, ↓reduceIte] at ok
      split at ok
      · cases ok
      · rename_i first
        split at ok
        · rename_i second
          cases ok
          have base : Only K (Machine.emit (M.setCounts f.origin { M.counts f.origin with
              hostCalls := (M.counts f.origin).hostCalls + 1 }) st.id [.hostNow fn args (M.counts f.origin).hostCalls
              (env.inputs.hostOutcome f.origin (M.counts f.origin).hostCalls)
              (((writes.map st.reached).zip (env.inputs.hostWrites f.origin
                (M.counts f.origin).hostCalls)).map Prod.snd) accs]).store := by
            rw [Machine.emit_store]
            exact h
          have next := Only.write (K := K) (Only.pairs base first fun x hx => by
            obtain ⟨p, mem⟩ := zipped hx
            exact Fine.none_ (written (p, x.2) mem)) second (Fine.none_ outcome)
          exact next
        · cases ok
  | input dest next =>
    simp only [applyControl] at ok
    split at ok
    · rename_i write
      cases ok
      have next := h.write write (Fine.none_ sup.delivers)
      exact next
    · cases ok
  | endExecution fn args status dest =>
    simp only [applyControl] at ok
    split at ok
    · cases ok
    · cases ok
      show Only K ((Machine.emit _ _ _).store)
      rw [Machine.emit_store]
      exact h

/-- A control of a row leaves `Standing` as it was. -/
theorem Standing.control (windows : List (ActId × List WindowExtent)) (h : Standing K u) (inv : FrameStep.Inv u) (mem : x ∈ u.strands)
    (frames : x.frames = f :: callers) (mode : x.mode = .run) (base : Only K M.store)
    (strands : M.strands = u.strands) (counts : ∀ o, M.counts o = u.counts o) (sup : Supplied K env M f ctl)
    (counted : ∀ o, Counted M o → K o) (born : ∀ o, Alive n o → K o)
    (ok : applyControl env M { x with steps := x.steps + 1, windows } f callers ctl accs eff = .next n e) :
    Standing K n := by
  have store := base.control sup counted born ok
  have plain : ∀ {X : Strand P}, n.strands = setL M.strands X → Carries K u x X → Standing K n :=
    fun hs car => h.set store mem hs strands car
  cases ctl with
  | goto next =>
    exact plain (Strands.goto_strands ok) (.row frames mode rfl rfl rfl fun _ => children_moved)
  | call entry args dests resume =>
    refine plain (Strands.call_strands ok) (.row frames mode rfl rfl rfl fun i named => ?_)
    obtain ⟨g, hg, has⟩ := named
    rcases List.mem_cons.mp hg with rfl | old
    · cases has
    · exact children_moved ⟨g, old, has⟩
  | ret results =>
    rcases Strands.ret_strands ok with same | ⟨_, res, given, hs⟩ | ⟨_, _, _, hs⟩ | ⟨g, rest, eq, hs⟩
    · exact h.stay store (same.trans strands)
    · refine plain hs ⟨rfl, fun i w => .inl ?_, fun o has => .inr ?_, .inr rfl⟩
      · rcases w with j | ⟨g, hg, _⟩
        · exact .inl j
        · cases hg
      · cases res with
        | none => cases has
        | some hv =>
          obtain ⟨v, rfl, head⟩ := given hv rfl
          have has : o ∈ (Held.owned v).handleList := by simpa [left_] using has
          exact Control.argument sup.carried
            (List.mem_map.mpr ⟨v, List.mem_of_mem_head? head, rfl⟩) o has
    · refine plain hs (.row frames mode rfl rfl rfl fun i named => ?_)
      obtain ⟨g, hg, _⟩ := named
      cases hg
    · refine plain hs (.row frames mode rfl rfl rfl fun i named => ?_)
      obtain ⟨g', hg, has⟩ := named
      exact ⟨g', List.mem_cons_of_mem _ (eq ▸ hg), has⟩
  | tail entry args rel =>
    refine plain (Strands.tail_strands ok) (.row frames mode rfl rfl rfl fun i named => ?_)
    obtain ⟨g, hg, has⟩ := named
    rcases List.mem_cons.mp hg with rfl | old
    · cases has
    · exact ⟨g, List.mem_cons_of_mem _ old, has⟩
  | start entry args dest next walk =>
    obtain ⟨S, hs, id, fr, _, run, _, res, _⟩ := Strands.start_strands ok
    refine h.grown store mem hs (fun y hy => ?_) (.of rfl rfl (by rw [show Strand.mode _ = x.mode from rfl, mode]; rfl) fun i w => ?_)
    · rcases List.mem_append.mp hy with old | new
      · exact .inl (strands ▸ old)
      · cases List.mem_singleton.mp new
        refine .inr ⟨run, res, fun g hg => ?_⟩
        rw [fr] at hg
        cases List.mem_singleton.mp hg
        rfl
    · rcases w with j | ⟨g, hg, has⟩
      · exact .inl (.inl j)
      · rcases List.mem_cons.mp hg with rfl | old
        · rcases List.mem_append.mp has with was | new
          · exact .inl (.inr ⟨f, by rw [frames]; exact List.mem_cons_self, was⟩)
          · rw [List.mem_singleton.mp new, id, counts]
            exact .inr (unstarted (j := 0) inv)
        · exact .inl (.inr ⟨g, by rw [frames]; exact List.mem_cons_of_mem _ old, has⟩)
  | join next =>
    refine plain (Strands.join_strands ok) (.of rfl rfl rfl fun i w => .inl (.inr ?_))
    rw [frames]
    rcases w with j | ⟨g, hg, has⟩
    · exact ⟨f, List.mem_cons_self, List.contains_iff_mem.mp j⟩
    · rcases List.mem_cons.mp hg with rfl | old
      · cases has
      · exact ⟨g, List.mem_cons_of_mem _ old, has⟩
  | joinOne dest next =>
    obtain ⟨i₀, _, child, _, _, hs⟩ := Strands.joinOne_strands ok
    refine plain hs (.of rfl rfl rfl fun i w => .inl (.inr ?_))
    rw [frames]
    rcases w with j | ⟨g, hg, has⟩
    · have eq := List.mem_singleton.mp (List.contains_iff_mem.mp j)
      exact ⟨f, List.mem_cons_self, eq ▸ child⟩
    · rcases List.mem_cons.mp hg with rfl | old
      · exact ⟨f, List.mem_cons_self, (List.mem_filter.mp has).1⟩
      · exact ⟨g, List.mem_cons_of_mem _ old, has⟩
  | overlap members cells next =>
    by_cases ord : env.overlap f.origin (M.counts f.origin).sites = true
    · simp only [applyControl] at ok
      split at ok
      · cases ok
        refine h.grown store mem (Strands.setStrand_strands _ _) (fun y hy => ?_) (.of rfl rfl rfl fun i w => ?_)
        · rcases launch_new _ _ _ _ _ _ _ _ y hy with old | new
          · exact .inl (strands ▸ old)
          · exact .inr new
        · rcases w with j | named
          · refine .inr ?_
            obtain ⟨j, eq⟩ := launch_ids _ _ _ _ _ _ _ _ i (List.contains_iff_mem.mp j)
            rw [StepWalk.counts_setCounts, counts] at eq
            rw [eq]
            exact unstarted inv
          · exact .inl (.inr named)
      · contradiction
    · refine plain (ReplaySteps.inOrder_strands (Bool.eq_false_iff.mpr ord) ok)
        (.row frames mode rfl rfl rfl fun i named => ?_)
      obtain ⟨g, hg, has⟩ := named
      rcases List.mem_append.mp hg with new | old
      · rw [inOrder_named _ _ _ _ _ g new] at has
        cases has
      · exact children_moved ⟨g, old, has⟩
  | create kind walk v dest next =>
    exact plain (Strands.ctlCreate_strands ok) (.row frames mode rfl rfl rfl fun _ => children_moved)
  | share o dest next =>
    exact plain (Strands.ctlShare_strands ok) (.row frames mode rfl rfl rfl fun _ => children_moved)
  | close handle dest next =>
    obtain ⟨_, _, _, hs⟩ := ReplaySteps.close_strands ok
    exact plain hs (.row frames mode rfl rfl rfl fun _ => children_moved)
  | scopeExit ends rel next =>
    exact plain (ReplaySteps.scopeExit_exact ok) (.row frames mode rfl rfl rfl fun _ => children_moved)
  | atomicBegin o hd next =>
    obtain ⟨_, hs⟩ := Strands.ctlAtomicBegin_strands ok
    refine plain hs (.of rfl rfl rfl fun i w => .inl ?_)
    rcases w with j | named
    · cases j
    · exact .inr named
  | atomicEnd next =>
    obtain ⟨_, _, _, hs⟩ := ReplaySteps.atomicEnd_pend ok
    exact plain hs (.row frames mode rfl rfl rfl fun _ => children_moved)
  | host fn args waits dest writes next =>
    cases hw : waits
    · exact plain (ReplaySteps.hostNow_strands hw ok) (.row frames mode rfl rfl rfl fun _ => children_moved)
    · subst hw
      simp only [applyControl, ↓reduceIte] at ok
      split at ok
      · cases ok
      · cases ok
        refine h.set (X := { x with
            steps := x.steps + 1
            windows := windows
            frames := { f with point := next } :: callers
            mode := .host (M.counts f.origin).hostCalls dest writes next none })
          store mem ?_ strands (.of rfl rfl rfl fun i w => .inl ?_)
        · (rw [Strands.setStrand_strands, Machine.emit_strands, Strands.setCounts_strands]) <;> rfl
        rcases w with j | named
        · cases j
        · refine .inr ?_
          rw [frames]
          exact children_moved named
  | input dest next =>
    exact plain (ReplaySteps.input_strands ok) (.row frames mode rfl rfl rfl fun _ => children_moved)
  | endExecution fn args status dest =>
    simp only [applyControl] at ok
    split at ok
    · cases ok
    · cases ok
      refine h.stay store ?_
      rw [Strands.setCounts_strands, Machine.emit_strands]
      exact strands

theorem delivers_counts {a b : Machine P} {o : StrandId} (counts : a.counts o = b.counts o)
    (h : ctl.deliversNoHandle env a o) : ctl.deliversNoHandle env b o := by
  cases ctl with
  | input dest next =>
    unfold Control.deliversNoHandle at h ⊢
    rw [← counts]
    exact h
  | host fn args waits dest writes next =>
    cases waits
    · unfold Control.deliversNoHandle at h ⊢
      rw [← counts]
      exact h
    · trivial
  | _ => trivial

/-- An atomic statement's step changes no store and waits for no strand. -/
theorem atomic_store {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P}
    (ok : atomicStep m st o hd seen next = .next n e) : n.store = m.store := by
  simp only [atomicStep] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (cases ok; exact Machine.emit_store _ _ _)
    | (cases ok; rfl)

theorem atomic_carries {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P}
    (ok : atomicStep u { x with steps := x.steps + 1 } o hd seen next = .next n e) :
    ∃ X : Strand P, n.strands = setL u.strands X ∧ Carries K u x X := by
  have waits : ∀ {seen' : List (Held × Nat)},
      Carries K u x { x with steps := x.steps + 1, mode := .atomic o hd seen' next } := by
    intro seen'
    refine .of rfl rfl rfl fun i w => .inl ?_
    rcases w with j | named
    · cases j
    · exact .inr named
  simp only [atomicStep] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (cases ok; exact Strands.pick (Machine.emit_strands _ _ _) waits)
    | (cases ok; exact Strands.pick rfl waits)
    | (cases ok; exact Strands.pick (Machine.emit_strands _ _ _) (.resume rfl rfl rfl rfl))

/-! ## One step -/

/-- Each object the machine has is numbered below its origin's count. -/
abbrev Numbered (u : Machine P) : Prop := ∀ o, u.obj? (o, (u.counts o).creations) = none

variable [Code C P] {c : C} {v : Machine P}

theorem numbered (reach : Reaches c env (Machine.start c) u) : Numbered u := by
  intro o
  have valid := (ObjectPlaces.reachedRes (ObjectPlaces.stepLaw c) (o := (o, (u.counts o).creations)) reach).2.1
  refine (ObjectPlaces.life_none u _).mp (Classical.byContradiction fun present => ?_)
  exact Nat.lt_irrefl _ (valid.bound present)

/-- A strand's step keeps `Standing`. -/
theorem Standing.own (made : HandlesNotMade c env m) (reach : Reaches c env (Machine.start c) u)
    {s₀ : StrandId} (step : stepBy c env u s₀ = some v) (after : Reaches c env v m) (h : Standing K u)
    (counted : ∀ o, Counted u o → K o) (born : ∀ o, Alive v o → K o) : Standing K v := by
  obtain ⟨n, e, raw⟩ := stepBy_next step
  rw [ReplaySteps.commitOf step raw] at born ⊢
  replace born : ∀ o, Alive n o → K o := born
  suffices next : Standing K n from ⟨next.store, next.results, next.outcomes⟩
  obtain ⟨live, ⟨x, look, active⟩, room⟩ := stepStrand_next_shape raw
  obtain ⟨mem, id⟩ := Strands.strandAt_some look
  have taken : StepTaken c env m u x.id := ⟨reach, v, by rw [id]; exact step, after⟩
  cases hp : x.pending with
  | cons p rest =>
    rw [stepStrand_pending live look active room hp] at raw
    have store : Only K n.store := by
      cases p with
      | release q walk =>
        simp only [pendingStep] at raw
        split at raw
        · rename_i ok
          cases raw
          have next := h.store.release ok
          exact next
        · cases raw
      | endOfLife o r =>
        simp only [pendingStep] at raw
        split at raw
        · rename_i ok
          cases raw
          have next := h.store.life ok
          exact next
        · cases raw
      | drop a =>
        simp only [pendingStep] at raw
        split at raw
        · cases raw
        · cases raw
          show Only K (Machine.dropActivation _ _).store
          rw [Machine.dropActivation_store, Machine.emit_store]
          exact h.store.drop a
    rcases ReplaySteps.pending_strands raw with ⟨pend, _, _, hs⟩ | ⟨act, _, hs⟩
    · exact h.set store mem hs rfl (.same rfl rfl rfl rfl)
    · exact h.set store mem hs rfl (.same rfl rfl rfl rfl)
  | nil =>
    cases hm : x.mode with
    | joining ids cells next =>
      have hs := ReplaySteps.joining_strands live look active room hp hm raw
      have clean := made.joined u x ids cells next taken mem hm
      have results : ∀ i ∈ ids, ∀ y, u.strand? i = some y → ∀ o ∈ left_ y, K o := by
        intro i hi y found
        obtain ⟨hy, eq⟩ := Strands.strandAt_some found
        refine h.results y hy (joinsLater_iff.mpr ⟨x, mem, .inl ?_⟩)
        rw [hm, eq]
        exact List.contains_iff_mem.mpr hi
      have store : Only K n.store := by
        simp only [stepStrand, live, look, active, room, hp, hm, Bool.false_eq_true, ↓reduceIte] at raw
        split at raw
        · cases raw
        split at raw
        · rename_i m₁ first
          split at raw
          · rename_i m₂ second
            cases raw
            show Only K (List.foldl Store.dropActivation (Machine.emit _ _ _).store _)
            rw [Machine.emit_store]
            refine Only.drops _ (Only.join ids (fun i hi y found => results i hi y ?_)
              (Only.reduces cells clean (by rw [Machine.emit_store]; exact h.store) first) second)
            unfold Machine.strand? at found ⊢
            rw [Strands.reduceCells_strands _ _ _ _ first, Machine.emit_strands] at found
            exact found
          · cases raw
        · cases raw
      exact h.set store mem hs rfl (.resume rfl rfl rfl rfl)
    | host k dest writes next produced =>
      have hs := ReplaySteps.resume_strands live look active room hp hm raw
      have store : Only K n.store := by
        simp only [stepStrand, live, look, active, room, hp, hm, Bool.false_eq_true, ↓reduceIte] at raw
        split at raw
        · cases raw
        · split at raw
          · rename_i write
            cases raw
            have none_ := h.outcomes x mem
            rw [hm] at none_
            have next := Only.write (h.store.emit _ _) write (Fine.none_ none_)
            exact next
          · cases raw
      exact h.set store mem hs rfl (.resume rfl rfl rfl rfl)
    | atomic o hd seen next =>
      simp only [stepStrand, live, look, active, room, hp, hm, Bool.false_eq_true, ↓reduceIte] at raw
      have raw : atomicStep u { x with steps := x.steps + 1 } o hd seen next = .next n e := by
        simpa only [hp, hm, active] using raw
      obtain ⟨X, hs, car⟩ := atomic_carries (K := K) raw
      exact h.set (by rw [atomic_store raw]; exact h.store) mem hs rfl car
    | run =>
      rw [stepStrand_row live look active room hp hm] at raw
      unfold rowStep at raw
      split at raw
      · cases raw
      · rename_i f fs frames
        have frames : x.frames = f :: fs := frames
        split at raw
        · cases raw
        · rename_i store evs ctl row
          obtain ⟨count, delivers, clean⟩ := made.rows u x f fs store evs ctl taken mem hm hp frames row
          have kept : ∀ o, o ∈ storeHandles store ∨ o ∈ ctl.handles → K o := by
            intro o has
            refine h.store.held o (List.count_pos_iff.mp ?_)
            have := count o
            have pos : 0 < (storeHandles store ++ ctl.handles).count o :=
              List.count_pos_iff.mpr (List.mem_append.mpr has)
            omega
          let stamp := rowStamp c u store x f fs ctl
          let running := windowStrand { x with steps := x.steps + 1 } fs ctl stamp.localBoundary
          have raw : applyControl env (u.afterStampedRow x.id store evs stamp) running f fs ctl
              (RowEvent.accesses evs) (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) =
              .next n e := by
            rw [Machine.afterStampedRow_eq]
            exact raw
          have counts := ReplaySteps.stamped_counts u x.id store evs stamp
          have objs : ∀ o, ((u.afterStampedRow x.id store evs stamp).obj? o).map Obj.handles =
              (u.obj? o).map Obj.handles := fun o => by
            rw [Machine.afterStampedRow_eq]
            rw [HeldLive.handles_noteClaims, HeldLive.obj?_emit]
            rfl
          have unique : Unique store := (Reachability.Clean.row _ (Reachability.reached reach).1 row).1
          refine Standing.control (M := u.afterStampedRow x.id store evs stamp) running.windows h
            (FrameStep.inv_reaches reach (FrameStep.inv_start c)) mem frames hm ?_
            (ReplaySteps.stamped_strands u x.id store evs stamp) counts ⟨fun o has => kept o (.inr has), ?_, clean, ?_⟩
            (fun o some_ => counted o (HeldLive.counted_of_handles (objs o) some_)) born raw
          · rw [ReplaySteps.stamped_store]
            exact ⟨unique, fun o has => kept o (.inl has)⟩
          · exact delivers_counts (counts f.origin).symm delivers
          · rw [counts]
            have none_ := objs (f.origin, (u.counts f.origin).creations)
            rw [numbered reach f.origin] at none_
            simpa using none_

/-- A step keeps `Standing`, whatever its source. -/
theorem Standing.step {src : StepSource} (made : HandlesNotMade c env m)
    (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some v)
    (after : Reaches c env v m) (h : Standing K u) (counted : ∀ o, Counted u o → K o)
    (born : ∀ o, Alive v o → K o) : Standing K v := by
  cases src with
  | strand y => exact Standing.own made reach step after h counted born
  | terminate =>
    obtain ⟨_, _, _, strands, _, _, store, _⟩ := stepAt_terminate step
    exact h.stay (by rw [store]; exact h.store) strands
  | host y =>
    have whole := step
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold produceStep at step
    split at step <;> try contradiction
    rename_i a found
    split at step <;> try contradiction
    rename_i k dest writes pt mode
    split at step <;> try contradiction
    obtain ⟨mem, id⟩ := Strands.strandAt_some found
    subst id
    obtain ⟨outcome, written⟩ := made.produced u v a k dest writes pt reach whole after found mode
    dsimp only at step
    split at step <;> try contradiction
    rename_i b made
    unfold produce at made
    generalize hpairs : writePairs _ _ _ _ = result at made
    cases result with
    | error => contradiction
    | ok w =>
      change (Except.ok (w.markHost u.trace.size) : Except String (Machine P)) = .ok b at made
      cases made
      cases step
      have store : Only K w.store := by
        refine Only.pairs (by rw [Machine.emit_store]; exact h.store) hpairs fun x hx => ?_
        obtain ⟨p, mem⟩ := zipped hx
        exact Fine.none_ (written (p, x.2) mem)
      have strands : w.strands = u.strands := by
        rw [writePairs_strands hpairs, Machine.emit_strands]
      refine h.set (X := { a with mode := .host k dest writes pt (some (env.inputs.hostOutcome a.origin k)) })
        store mem ?_ rfl (.of rfl rfl outcome fun i w => .inl ?_)
      · show setL w.strands _ = _
        rw [strands]
      · rcases w with j | named
        · cases j
        · exact .inr named

/-- At the start only the named constants' roots hold a value, and no
constant holds a handle [CONST-2]. -/
theorem Standing.start (c : C) (held : ∀ o ∈ (Code.entryStart (P := P) c).handles, K o) :
    Standing K (Machine.start c : Machine P) := by
  refine ⟨⟨Machine.start_roots_nodup c, fun o mem => ?_⟩, fun t ht joins o has => ?_, fun t ht => ?_⟩
  · obtain ⟨⟨r, h⟩, root, has⟩ := List.mem_flatMap.mp mem
    rcases Machine.start_root_mem root with here | ⟨x, v, const, _, rfl⟩
    · exact held o (here.handles_mem has)
    · have static := List.all_eq_true.mp (Code.consts_static (P := P) c) (x, v) const
      have none_ : v.handles = [] := HandleCount.no_handles (by simpa using static)
      have has : o ∈ v.handles := has
      rw [none_] at has
      cases has
  · cases List.mem_singleton.mp ht
    cases has
  · cases List.mem_singleton.mp ht
    rfl

end HandleSources
end Kernel
