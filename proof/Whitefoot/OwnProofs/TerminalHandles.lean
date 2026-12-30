import Whitefoot.OwnProofs.HandleCount
import Whitefoot.OwnProofs.Owed
import Whitefoot.OwnProofs.ExitStoreSame
import Whitefoot.OwnProofs.CountHost
import Whitefoot.OwnProofs.WordsKept

/-!
# The states of a sequential program hold older objects (#1039)

A sequential program forms no further handle, so a state is given its handles
before its object has one of its own: at every machine of a run each state
holds handles of objects with a smaller number only (`statesOlder`), where the
states of the objects that exist before the entry starts do. No object then
leads back to itself through the states, which `HandlesAtEnd.lean` uses to say
which handles are left when the entry returns.
-/

namespace Kernel

/-- The state of every object holds handles only of objects with a smaller
number. -/
def OlderAt (s : Store) (k : ObjKind) : Prop :=
  ∀ q v, (k.root q, v) ∈ s.roots → ∀ o ∈ v.handleList, o.2 < q.2

def StatesOlder (s : Store) : Prop := ∀ k, OlderAt s k

namespace Terminal

variable {P : Type}

/-! ## Bounds through a store update

An update can keep old handles or install handles from the new value.
This includes filling a vacant part and consuming a proper subplace. -/

private def Below (n : Nat) (xs : List ObjId) : Prop := ∀ o ∈ xs, o.2 < n

private theorem below_append {n : Nat} {xs ys : List ObjId} :
    Below n (xs ++ ys) ↔ Below n xs ∧ Below n ys := by
  simp [Below, List.mem_append, or_imp, forall_and]

private theorem parts_get {n : Nat} {v : Owned} (ps : Parts) (i : Nat)
    (hb : Below n ps.handles) (h : ps.get? i = some (some v)) : Below n v.handles := by
  induction i generalizing ps with
  | zero =>
    cases ps <;> simp [Parts.get?] at h
    subst v
    exact (below_append.mp hb).1
  | succ i ih =>
    cases ps with
    | nil => cases h
    | vacant r => exact ih r hb h
    | full _ r => exact ih r (below_append.mp hb).2 h

private theorem parts_set {n : Nat} {w : Option Owned} (ps : Parts) (i : Nat) {ps' : Parts}
    (hb : Below n ps.handles) (hw : ∀ v, w = some v → Below n v.handles)
    (h : ps.set? i w = some ps') : Below n ps'.handles := by
  induction i generalizing ps ps' with
  | zero =>
    cases ps <;> cases w <;> simp [Parts.set?] at h
    all_goals subst ps'
    all_goals simp only [Parts.handles, below_append] at hb ⊢
    all_goals first | exact hb | exact hb.2 | exact ⟨hw _ rfl, hb⟩ | exact ⟨hw _ rfl, hb.2⟩
  | succ i ih =>
    cases ps with
    | nil => cases h
    | vacant r =>
      simp only [Parts.set?, Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      exact ih r (ps' := t) hb ht
    | full v r =>
      simp only [Parts.set?, Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      exact below_append.mpr ⟨(below_append.mp hb).1, ih r (below_append.mp hb).2 ht⟩

private theorem sparse_set {n i : Nat} {w : Option Owned} {s : Sparse} {v : Owned}
    (hb : Below n s.handles) (hw : ∀ x, w = some x → Below n x.handles)
    (h : s.set? i w = some v) : Below n v.handles := by
  intro o ho
  rcases Sparse.set_mem h ho with old | ⟨x, hx, new⟩
  · exact hb o old
  · exact hw x hx o new

private theorem set_at {n : Nat} {w : Option Owned} (path : Path) {v v' : Owned}
    (hb : Below n v.handles) (hw : ∀ x, w = some x → Below n x.handles)
    (h : v.setAt path w = some v') : Below n v'.handles := by
  induction path generalizing v v' with
  | nil => cases v <;> simp [Owned.setAt] at h
  | cons i path ih =>
    cases v <;> simp only [Owned.setAt] at h <;> try contradiction
    case keyed s =>
      split at h
      · exact sparse_set hb hw h
      · split at h <;> try contradiction
        rename_i c hc
        split at h <;> try contradiction
        rename_i c' hc'
        have lower : Below n c.handles := fun o ho => hb o (Sparse.get_mem s i hc ho)
        exact sparse_set (s := s) (w := some c') hb
          (fun _ he => by cases he; exact ih lower hc') h
    rename_i heap tag ps
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      exact parts_set ps i hb hw ht
    · split at h
      · rename_i c hc
        split at h
        · rename_i c' hc'
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨t, ht, rfl⟩ := h
          have hb' := ih (parts_get ps i hb hc) hc'
          exact parts_set ps i hb (fun _ he => by cases he; exact hb') ht
        · cases h
      · cases h

/-! ## What a write keeps -/

variable {fs : List (Frame P)} {s s' : Store} {n : Nat}

private theorem root_mem {r : Root} {v : Held} (h : s.root? r = some v) : (r, v) ∈ s.roots := by
  unfold Store.root? at h
  obtain ⟨⟨r', v'⟩, he, hv⟩ := Option.map_eq_some_iff.mp h
  have hr : r' = r := by simpa using List.find?_some he
  subst r'
  cases hv
  exact List.mem_of_find?_eq_some he

private theorem keep_root {r : Root} {v : Held} {w : Option Held}
    (h : (r, v) ∈ (s.setRoot r w).roots) : w = some v := by
  cases w <;> simp [Store.setRoot] at h
  simp [h]

private theorem old_root {p r : Root} {v : Held} {w : Option Held}
    (hne : r ≠ p) (h : (r, v) ∈ (s.setRoot p w).roots) : (r, v) ∈ s.roots := by
  cases w <;> simp [Store.setRoot, hne] at h <;> exact h

private theorem below_entry (hb : Below n (storeHandles s)) {r : Root} {v : Held}
    (h : (r, v) ∈ s.roots) : Below n v.handleList :=
  fun o ho => hb o (List.mem_flatMap.mpr ⟨(r, v), h, ho⟩)

private theorem below_set (hb : Below n (storeHandles s)) (r : Root) (w : Option Held)
    (hw : ∀ v, w = some v → Below n v.handleList) : Below n (storeHandles (s.setRoot r w)) := by
  intro o ho
  obtain ⟨⟨p,v⟩, hp, hv⟩ := List.mem_flatMap.mp ho
  by_cases he : p = r
  · subst p; exact hw v (keep_root hp) o hv
  · exact below_entry hb (old_root he hp) o hv

private theorem below_put {d : Place} {w : Option Held} (hb : Below n (storeHandles s))
    (hw : ∀ v, w = some v → Below n v.handleList)
    (h : s.put d w = some s') : Below n (storeHandles s') := by
  cases path : d.path with
  | nil =>
    simp only [Store.put, path, Option.some.injEq] at h
    subst s'; exact below_set hb _ _ hw
  | cons i tail =>
    cases hv : s.root? d.root with
    | none => simp [Store.put, path, hv] at h
    | some v =>
      have hb' := below_entry hb (root_mem hv)
      cases v <;> try solve | simp [Store.put, path, hv] at h
      cases w with
      | none =>
        simp only [Store.put, path, hv, Option.map_eq_some_iff] at h
        obtain ⟨u, hu, rfl⟩ := h
        apply below_set hb
        intro x hx
        cases hx
        exact set_at _ hb' (by simp) hu
      | some x =>
        cases x <;> try solve | simp [Store.put, path, hv] at h
        simp only [Store.put, path, hv, Option.map_eq_some_iff] at h
        obtain ⟨u, hu, rfl⟩ := h
        apply below_set hb
        intro y hy
        cases hy
        exact set_at _ hb' (fun z hz => by cases hz; exact hw _ rfl) hu

private theorem older_set {k : ObjKind} {r : Root} {w : Option Held} (hs : OlderAt s k)
    (hw : ∀ q v, r = k.root q → w = some v → Below q.2 v.handleList) : OlderAt (s.setRoot r w) k := by
  intro q v h
  by_cases he : k.root q = r
  · subst r
    exact hw q v rfl (keep_root h)
  · exact hs q v (old_root he h)

/-- A write outside every state keeps the order, and so does a consume. -/
private theorem older_put {k : ObjKind} {d : Place} {w : Option Held} (hs : OlderAt s k)
    (hd : w = none ∨ ∀ q, d.root ≠ k.root q) (hp : s.put d w = some s') : OlderAt s' k := by
  rcases hd with rfl | away
  · cases path : d.path with
    | nil =>
      simp only [Store.put, path, Option.some.injEq] at hp
      subst s'
      exact older_set hs fun _ _ _ none_ => by cases none_
    | cons i tail =>
      cases hv : s.root? d.root with
      | none => simp [Store.put, path, hv] at hp
      | some v =>
        cases v <;> try solve | simp [Store.put, path, hv] at hp
        simp only [Store.put, path, hv, Option.map_eq_some_iff] at hp
        obtain ⟨u, hu, rfl⟩ := hp
        refine older_set hs fun q x root some_ => ?_
        cases some_
        rw [root] at hv
        exact set_at _ (hs q _ (root_mem hv)) (by simp) hu
  · obtain ⟨z, rfl, _⟩ := HandleCount.put_root_value hp
    exact older_set hs fun q _ root _ => (away q root).elim

private theorem no_state {a : Access} (hd : a.defined s [] = true) (q : ObjId) :
    a.place.root ≠ .state q := by
  intro h
  simp only [Access.defined, Bool.and_eq_true] at hd
  have ha := hd.2
  simp [Access.admitted, h] at ha

private theorem older_row (r : StrandReach) (hr : r.writeHolding = []) (row : Row P)
    {acc evs : List RowEvent} {ctl : Control P} (hs : OlderAt s .shared)
    (h : execRow r row s acc = .ok s' evs ctl) : OlderAt s' .shared := by
  induction row generalizing s acc with
  | read p k ih =>
    simp only [execRow] at h
    split at h
    · exact ih _ hs h
    · cases h
  | consume p k mark ih =>
    simp only [execRow, hr] at h
    split at h
    · rename_i _ _ _ _ hp
      exact ih _ (older_put hs (.inl rfl) hp) h
    · cases h
  | write p v next ih =>
    simp only [execRow, hr] at h
    split at h
    · rename_i _ hd hp
      exact ih (older_put hs (.inr (no_state hd)) hp) h
    · cases h
  | claim p u k ih =>
    simp only [execRow, hr] at h
    split at h
    · rename_i old hd hg
      split at h
      · exact ih _ hs h
      · split at h
        · rename_i _ hp
          exact ih _ (older_put hs (.inr (no_state hd)) hp) h
        · cases h
    · cases h
  | outside => cases h
  | finish => cases h; exact hs

/-! ## The invariant at a step

The frame list is explicit because a control installs its new strand only
after acting on the store. During creation, the fresh object has already been
appended when the counter is still to be advanced. -/

private structure Clean (st : Strand P) : Prop where
  id : st.id = []
  mode : st.mode = .run ∨ st.atHost
  holding : st.holding = []
  within : st.within = []

private structure Safe (m : Machine P) (fs : List (Frame P)) (extra : Nat := 0) : Prop where
  one : ∃ st, m.strands = [st] ∧ Clean st
  origins : ∀ f ∈ fs, f.origin = []
  older : StatesOlder m.store
  below : Below ((m.counts []).creations + extra) (storeHandles m.store)

variable {m m' : Machine P} {extra : Nat}

private theorem Clean.writes {st : Strand P} (h : Clean st) : st.writes = [] := by
  simp [Strand.writes, Strand.reach, StrandReach.writeHolding, h.holding, h.within]

private theorem emit_counts (m : Machine P) (y : StrandId) (ks : List EvKind) :
    (m.emit y ks).counts [] = m.counts [] := by
  unfold Machine.emit
  split <;> rfl

private theorem Safe.same (h : Safe m fs extra) (strands : m'.strands = m.strands) (store : m'.store = m.store)
    (counts : m'.counts [] = m.counts []) : Safe m' fs extra :=
  ⟨by rw [strands]; exact h.one, h.origins, by rw [store]; exact h.older, by rw [counts, store]; exact h.below⟩

private theorem Safe.emit (h : Safe m fs extra) (ks : List EvKind) : Safe (m.emit [] ks) fs extra :=
  h.same (Machine.emit_strands _ _ _) (Machine.emit_store _ _ _) (emit_counts _ _ _)

private theorem Safe.write (h : Safe m fs extra) {d : Place} {v : Held}
    (hv : Below ((m.counts []).creations + extra) v.handleList)
    (hw : lifecycleWrite m [] [] d v = .ok m') : Safe m' fs extra := by
  simp only [lifecycleWrite] at hw
  split at hw
  · rename_i store hd hp
    cases hw
    apply Safe.emit
    exact ⟨h.one, h.origins, fun k => older_put (h.older k) (.inr (by
      intro q eq
      have allowed := (Bool.and_eq_true_iff.mp hd).2
      cases k <;> simp [Access.admitted, eq, ObjKind.root] at allowed)) hp,
      below_put h.below (fun _ he => by cases he; exact hv) hp⟩
  · cases hw

private theorem Safe.mark (h : Safe m fs extra) (n : Nat) : Safe (m.markHost n) fs extra :=
  h.same rfl rfl rfl

private theorem below_bare {n : Nat} {v : Held} (h : v.handleList = []) : Below n v.handleList := by
  intro o ho
  rw [h] at ho
  cases ho

private theorem write_counts {s : StrandId} {hs : List ObjId} {d : Place} {v : Held}
    (h : lifecycleWrite m s hs d v = .ok m') (o : StrandId) : m'.counts o = m.counts o := by
  simp only [lifecycleWrite] at h
  split at h
  · cases h
    unfold Machine.emit
    split <;> rfl
  · cases h

/-- Writes of values without a handle keep the bounds. -/
private theorem Safe.writes : ∀ (ws : List (Place × Held)) {m m' : Machine P}, Safe m fs extra →
    (∀ w ∈ ws, w.2.handleList = []) → writePairs m [] [] ws = .ok m' → Safe m' fs extra
  | [], _, _, h, _, wrote => by
    simp only [writePairs] at wrote
    cases wrote
    exact h
  | (d, v) :: ws, _, _, h, bare, wrote => by
    simp only [writePairs] at wrote
    split at wrote
    · rename_i written
      exact Safe.writes ws (h.write (below_bare (bare _ List.mem_cons_self)) written)
        (fun w hw => bare w (List.mem_cons_of_mem _ hw)) wrote
    · cases wrote

private theorem Safe.set_counts (h : Safe m fs extra) (c : Counts)
    (he : c.creations = (m.counts []).creations + extra) : Safe (m.setCounts [] c) fs := by
  have hc : (m.setCounts [] c).counts [] = c := by simp [Machine.setCounts, Machine.counts]
  exact ⟨h.one, h.origins, h.older, by rw [hc, he, Nat.add_zero]; exact h.below⟩

private theorem Safe.create {k : ObjKind} (h : Safe m fs) (v : Owned) (walk : Owned → List ObjId) (d : Place)
    (hv : Below (m.counts []).creations v.handles)
    (hc : create m [] [] ([], (m.counts []).creations) k walk v d = .ok m') :
    Safe (m'.setCounts [] {m.counts [] with creations := (m.counts []).creations + 1}) fs := by
  let o : ObjId := ([], (m.counts []).creations)
  let ob : Obj := {kind := k, handles := 1}
  let x : Machine P := {m with
    store := m.store.setRoot (k.root o) (some (.owned v))
    objects := m.objects ++ [(o, ob)]
    walks := m.walks ++ [(o, walk)]}
  have hx : Safe x fs 1 := by
    refine ⟨h.one, h.origins, fun j => older_set (h.older j) fun q u root some_ => ?_, ?_⟩
    · have id : o = q := by cases k <;> cases j <;> cases root <;> rfl
      subst q
      obtain rfl := Option.some.inj some_
      exact hv
    · refine below_set (s := m.store) ?_ (k.root o) (some (.owned v)) ?_
      · intro a ha; exact Nat.lt_succ_of_lt (h.below a ha)
      · intro u hu; cases hu
        exact fun a ha => Nat.lt_succ_of_lt (hv a ha)
  let ks : List EvKind := [.create o, .access {kind := .write, place := ⟨k.root o, []⟩}]
  have hcount : ∀ z : Machine P, ∀ es, ((z.emit [] es).counts []) = z.counts [] := by
    intro z es; unfold Machine.emit; split <;> rfl
  have hb : Below (((x.emit [] ks).counts []).creations + 1) (Held.owned (.handle o)).handleList := by
    rw [hcount]
    intro q hq
    cases List.mem_singleton.mp hq
    exact Nat.lt_succ_self _
  change lifecycleWrite (x.emit [] ks) [] [] d (.owned (.handle o)) = .ok m' at hc
  have hw := (hx.emit ks).write hb hc
  apply hw.set_counts
  simp only [lifecycleWrite] at hc
  split at hc
  · cases hc; rw [hcount]; change _ = ((x.emit [] ks).counts []).creations + 1
    rw [hcount]; rfl
  · cases hc


/-! ## Pending steps -/

private theorem end_counts {o : ObjId} {pend : List Pending} {y : StrandId}
    (h : endHandle m y o none = .ok (m', pend)) : m'.counts [] = m.counts [] := by
  simp only [endHandle] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; rw [emit_counts]; rfl)

private theorem ends_counts {y : StrandId} {os : List ObjId} {m m' : Machine P} {pend : List Pending}
    (h : endHandles m y os = .ok (m', pend)) : m'.counts [] = m.counts [] := by
  induction os generalizing m m' pend with
  | nil => cases h; rfl
  | cons o os ih =>
    cases h1 : endHandle m y o none with
    | error err => simp [endHandles, h1] at h
    | ok r1 =>
      obtain ⟨m1, p⟩ := r1
      cases h2 : endHandles m1 y os with
      | error err => simp [endHandles, h1, h2] at h
      | ok r2 =>
        obtain ⟨m2, q⟩ := r2
        simp only [endHandles, h1, h2] at h
        cases h
        exact (ih h2).trans (end_counts h1)

private theorem Safe.ends (h : Safe m fs) {os : List ObjId} {more : List Pending}
    (he : endHandles m [] os = .ok (m', more)) : Safe m' fs :=
  h.same (endHandles_strands he) (HandleCount.many_ends he).store (ends_counts he)

private theorem Safe.life (h : Safe m fs) {o : ObjId} {more : List Pending} {r : Option Place}
    (dest : ∀ d, r = some d → ∃ a x, d = Place.binding a x)
    (he : endOfLife m [] o r = .ok (m', more)) : Safe m' fs := by
  have counts : m'.counts [] = m.counts [] := by
    cases r <;> simp only [endOfLife] at he
    all_goals repeat' split at he
    all_goals first
      | (cases he; done)
      | (cases he; rw [emit_counts]; first | rfl | (unfold Machine.emit; split <;> rfl))
  cases r with
  | none => exact h.same (endOfLife_strands he) (StoreSame.endOfLife_none_store he) counts
  | some d =>
    obtain ⟨a, x, rfl⟩ := dest d rfl
    obtain ⟨ob, v, _, _, _, get, put, _⟩ := life_put he
    have root : m.store.root? (ob.kind.root o) = some v := get
    refine ⟨by rw [endOfLife_strands he]; exact h.one, h.origins, fun k => ?_, ?_⟩
    · exact older_put (older_set (h.older k) (by simp))
        (.inr fun q => by cases k <;> intro eq <;> cases eq) put
    · rw [counts]
      refine below_put (below_set h.below _ none (by simp)) ?_ put
      intro w eq
      cases eq
      rw [Held.received_handleList]
      exact below_entry h.below (root_mem root)

private theorem Safe.release {p : Place} {walk : Owned → List ObjId} {more : List Pending}
    (h : Safe m fs) (he : release walk m [] p = .ok (m', more)) : Safe m' fs := by
  simp only [Kernel.release] at he
  split at he
  · rename_i v store _ hp
    have hc : Safe ({m with store := store} : Machine P) fs :=
      ⟨h.one, h.origins, fun k => older_put (h.older k) (.inl rfl) hp, below_put h.below (by simp) hp⟩
    have hc := hc.emit [.access {kind := .consume, place := p}]
    repeat' split at he
    all_goals first
      | (cases he; exact hc)
      | exact (hc.emit _).ends he
      | exact hc.ends he
  · cases he

private theorem Safe.pendingDrop (h : Safe m fs) (a : ActId) : Safe (m.dropActivation a) fs := by
  refine ⟨h.one, h.origins, fun k q v hv => h.older k q v (List.mem_filter.mp hv).1, ?_⟩
  intro o ho
  obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp ho
  exact h.below o (List.mem_flatMap.mpr ⟨x, (List.mem_filter.mp hx).1, hm⟩)

/-- The states hold older objects, and while the execution runs its one
strand is as a control expects it. -/
private def Inv (m : Machine P) : Prop :=
  StatesOlder m.store ∧ (m.ended = none → ∃ st, m.strands = [st] ∧ Clean st ∧ Safe m st.frames)

private theorem Safe.install {st : Strand P} (h : Safe m st.frames) (hc : Clean st) : Inv (m.setStrand st) := by
  obtain ⟨x, hx, cx⟩ := h.one
  have hs : (m.setStrand st).strands = [st] := by
    simp [Machine.setStrand, hx, cx.id, hc.id]
  exact ⟨h.older, fun _ => ⟨st, hs, hc, ⟨st, hs, hc⟩, h.origins, h.older, h.below⟩⟩

private theorem pending {st : Strand P} {p : Pending} {eff : List Effect} (hc : Clean st)
    (h : Safe m st.frames) (dest : ∀ o d, p = .endOfLife o (some d) → ∃ a x, d = Place.binding a x)
    (he : pendingStep m st p = .next m' eff) : Inv m' := by
  cases p with
  | drop act =>
    simp only [pendingStep, hc.id] at he
    split at he
    · cases he
    · cases he
      exact Safe.install ((h.emit (activationEnd m act)).pendingDrop act) ⟨rfl, hc.mode, hc.holding, hc.within⟩
  | release q w =>
    cases hr : Kernel.release w m st.id q with
    | error err => simp [pendingStep, hr] at he
    | ok res =>
      obtain ⟨m₂, pend⟩ := res
      simp only [pendingStep, hr] at he
      cases he
      rw [hc.id] at hr
      exact Safe.install (st := {st with pending := pend ++ st.pending}) (h.release hr)
        ⟨hc.id, hc.mode, hc.holding, hc.within⟩
  | endOfLife o r =>
    cases hr : endOfLife m st.id o r with
    | error err => simp [pendingStep, hr] at he
    | ok res =>
      obtain ⟨m₂, pend⟩ := res
      simp only [pendingStep, hr] at he
      cases he
      rw [hc.id] at hr
      exact Safe.install (st := {st with pending := pend ++ st.pending}) (h.life (fun d eq => dest o d (by rw [eq])) hr)
        ⟨hc.id, hc.mode, hc.holding, hc.within⟩

/-! ## Controls and rows -/

private theorem Safe.frames {gs : List (Frame P)} (h : Safe m fs) (origins : ∀ g ∈ gs, g.origin = []) : Safe m gs :=
  ⟨h.one, origins, h.older, h.below⟩

private theorem Safe.advance {f : Frame P} (h : Safe m (f :: fs)) (next : P) :
    Safe m ({f with point := next} :: fs) := by
  refine h.frames fun g hg => ?_
  rcases List.mem_cons.mp hg with rfl | hg
  · exact h.origins f List.mem_cons_self
  · exact h.origins g (List.mem_cons_of_mem _ hg)

private theorem bind_ok (args : List (String × Held)) (a : ActId) (hs : StatesOlder s)
    (hb : Below n (storeHandles s)) (hw : Below n (args.flatMap fun x => x.2.handleList)) :
    let t := args.foldl (fun t (x,v) => t.setRoot (.binding a x) (some v)) s
    StatesOlder t ∧ Below n (storeHandles t) := by
  induction args generalizing s with
  | nil => exact ⟨hs, hb⟩
  | cons x args ih =>
    obtain ⟨x,v⟩ := x
    simp only [List.flatMap_cons, below_append] at hw
    refine ih (s := s.setRoot (.binding a x) (some v)) (fun k => older_set (hs k) fun _ _ root _ => by cases k <;> cases root) ?_ hw.2
    exact below_set hb _ _ (fun _ he => by cases he; exact hw.1)

private theorem Safe.call (h : Safe m fs) (g : Frame P) (hg : g.origin = [])
    (args : List (String × Held)) (hw : Below (m.counts []).creations (args.flatMap fun x => x.2.handleList)) :
    Safe {m with store := bindArgs m.store g.act args} (g :: fs) := by
  have hargs := bind_ok (s := m.store.beginActivation g.act) args g.act h.older h.below hw
  refine ⟨h.one, ?_, hargs.1, hargs.2⟩
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact hg
  · exact h.origins _ hf

private theorem Safe.writeResults (h : Safe m fs) (ds : List Place) (vs : List Owned)
    (hb : Below (m.counts []).creations (vs.flatMap Owned.handles))
    (he : writePairs m [] [] (ds.zip (vs.map Held.owned)) = .ok m') : Safe m' fs := by
  induction vs generalizing m ds with
  | nil => cases ds <;> cases he <;> exact h
  | cons v vs ih =>
    cases ds with
    | nil => cases he; exact h
    | cons d ds =>
      rw [List.flatMap_cons, below_append] at hb
      change writePairs m [] [] ((d, .owned v) :: ds.zip (vs.map Held.owned)) = .ok m' at he
      cases hw : lifecycleWrite m [] [] d (.owned v) with
      | error _ => simp [writePairs, hw] at he
      | ok z =>
        simp only [writePairs, hw] at he
        have hc : z.counts [] = m.counts [] := by
          simp only [lifecycleWrite] at hw
          split at hw
          · cases hw; exact emit_counts _ _ _
          · cases hw
        exact ih (m := z) (ds := ds) (h.write (v := .owned v) hb.1 hw)
          (by rw [hc]; exact hb.2) he

private theorem control {env : Env} {st : Strand P} {f : Frame P} {ctl : Control P}
    {accs : List Access} {eff e : List Effect}
    (h : Safe m (f :: fs)) (hc : Clean st)
    (hr : ctl.realizable = true) (hb : Below (m.counts []).creations ctl.carriedHandles)
    (bare : ctl.hostHandles env [] (m.counts []) m.store = [])
    (he : applyControl env m st f fs ctl accs eff = .next m' e) : Inv m' := by
  have origin := h.origins f List.mem_cons_self
  cases ctl
  case goto next =>
    simp only [applyControl] at he
    cases he
    exact Safe.install (h.advance next) ⟨hc.id, hc.mode, hc.holding, hc.within⟩
  case scopeExit ends rel next =>
    simp only [applyControl] at he
    split at he
    · cases he
      apply Safe.install
      · split
        · exact h.advance next
        · rw [hc.id]; exact (h.emit _).advance next
      · exact ⟨hc.id, hc.mode, hc.holding, hc.within⟩
    · cases he
  case call entry args dests resume =>
    rw [Control.carried_call] at hb
    simp only [applyControl, hc.id, origin] at he
    cases he
    let c := m.counts []
    let g : Frame P := {point := entry, act := ([], c.acts), dests, origin := []}
    have h1 := (h.advance resume).call g rfl args hb
    have h2 := h1.emit (bindEvents g.act args)
    apply Safe.install
    · have h3 := h2.set_counts {c with acts := c.acts + 1} (by rw [emit_counts]; rfl)
      simp only [origin] at h3
      exact h3
    · exact ⟨rfl, hc.mode, hc.holding, hc.within⟩
  case tail entry args rel =>
    rw [Control.carried_tail] at hb
    simp only [applyControl, hc.id, origin] at he
    split at he
    · cases he
    split at he
    · cases he
    cases he
    let c := m.counts []
    let g : Frame P := {point := entry, act := ([], c.acts), dests := f.dests, origin := [], windows := f.windows}
    have h2 := ((h.call g rfl args hb).emit (bindEvents g.act args)).frames (gs := g :: fs) fun k hk => by
      rcases List.mem_cons.mp hk with rfl | hk
      · rfl
      · exact h.origins k (List.mem_cons_of_mem _ hk)
    apply Safe.install
    · have h3 := h2.set_counts {c with acts := c.acts + 1} (by rw [emit_counts]; rfl)
      exact h3
    · exact ⟨rfl, hc.mode, hc.holding, hc.within⟩
  case create k w v d next =>
    simp [Control.carriedHandles, Control.handles, Control.passes] at hb
    simp only [applyControl, hc.id, hc.writes, origin] at he
    split at he
    · rename_i z hz
      cases he
      apply Safe.install
      · have h1 := (h.advance next).create v w _ hb hz
        simp only [origin] at h1
        exact h1
      · exact ⟨rfl, hc.mode, hc.holding, hc.within⟩
    · cases he
  case ret result =>
    rw [Control.carried_ret] at hb
    cases fs with
    | nil =>
      simp only [applyControl, hc.id, List.isEmpty_nil, Bool.true_and, ↓reduceIte] at he
      split at he
      · cases he
      · cases he
        refine ⟨by rw [Machine.emit_store]; exact h.older, fun live => ?_⟩
        unfold Machine.emit at live
        split at live <;> cases live
    | cons g rest =>
      have hd := ((h.emit (activationEnd m f.act)).pendingDrop f.act).frames
        fun k hk => h.origins k (List.mem_cons_of_mem _ hk)
      have pairs : (if !f.dests.isEmpty then (f.dests.map st.reached).zip (result.map Held.owned)
                    else []) = (f.dests.map st.reached).zip (result.map Held.owned) := by
        cases f.dests <;> rfl
      simp only [applyControl, hc.id, hc.writes, List.isEmpty_cons, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, pairs] at he
      split at he
      · cases he
      split at he
      · cases he
      split at he
      · cases he
      split at he
      · cases he
      split at he
      · rename_i z hz
        cases he
        apply Safe.install
        · apply hd.writeResults (f.dests.map st.reached) result _ hz
          unfold Machine.emit; split <;> exact hb
        · exact ⟨rfl, hc.mode, hc.holding, hc.within⟩
      · cases he
  case input dest next =>
    simp only [applyControl, hc.id, hc.writes, origin] at he
    split at he
    · rename_i z hz
      cases he
      have h1 := (h.advance next).write (below_bare bare) hz
      apply Safe.install
      · have h2 := h1.set_counts { m.counts [] with inputs := (m.counts []).inputs + 1 }
          (congrArg Counts.creations (write_counts hz [])).symm
        simp only [origin] at h2
        exact h2
      · exact ⟨rfl, hc.mode, hc.holding, hc.within⟩
    · cases he
  case host name args waits dest writes next =>
    obtain ⟨_, outcome, written, _⟩ := CountHost.host_bare bare
    have h1 : ∀ (c : Counts) (ks : List EvKind), c.creations = (m.counts []).creations →
        Safe ((m.setCounts [] c).emit [] ks) ({f with point := next} :: fs) :=
      fun c ks eq => ((h.advance next).set_counts c eq).emit ks
    simp only [applyControl, hc.id, hc.writes, origin] at he
    cases waits with
    | true =>
      simp only [↓reduceIte] at he
      split at he
      · cases he
      · cases he
        apply Safe.install
        · have h2 := h1 { m.counts [] with hostCalls := (m.counts []).hostCalls + 1 }
            [.hostCall name args (m.counts []).hostCalls] rfl
          simp only [origin] at h2
          exact h2
        · exact ⟨rfl, .inr ⟨_, _, _, _, _, rfl⟩, hc.holding, hc.within⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at he
      split at he
      · cases he
      · rename_i z hz
        split at he
        · rename_i z' hz'
          cases he
          have h2 := Safe.writes _ (h1 _ _ (by rfl))
            (fun w hw => written _ (List.of_mem_zip (a := w.1) (b := w.2) hw).2) hz
          have h3 := h2.write (below_bare outcome) hz'
          apply Safe.install
          · simp only [origin] at h3
            exact h3
          · exact ⟨rfl, hc.mode, hc.holding, hc.within⟩
        · cases he
  case endExecution name args status dest =>
    refine ⟨by rw [StackOrder.end_store he]; exact h.older, ?_⟩
    simp only [applyControl] at he
    split at he
    · cases he
    · cases he
      intro live
      change (Machine.emit _ _ _).ended = none at live
      unfold Machine.emit at live
      split at live <;> contradiction
  all_goals cases hr

private theorem row {C Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}
    (hseq : R.prog.sequential = true) (hr : R.RowsKeepHandles) (bare : R.HostValuesHoldNoHandle)
    (reach : R.Reached m) {s : StrandId}
    {st : Strand P} {f : Frame P} (hc : Clean st) (hf : st.frames = f :: fs)
    (run : R.Running m s st f) (h : Safe m (f :: fs))
    {e : List Effect} (he : rowStep R.code R.env m {st with steps := st.steps + 1} = .next m' e) :
    Inv m' := by
  obtain ⟨fn, j, node, hrz⟩ := realizes_at reach.1 run
  have same : ({st with steps := st.steps + 1} : Strand P).reach = st.reach := rfl
  unfold rowStep at he
  rw [same] at he
  cases hx : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
  | stuck why => simp [hf, hx] at he
  | ok store evs ctl =>
    rw [hx] at hrz
    simp only [hf, hx] at he
    have perm := (hr m s st f fn j store evs ctl run node hx).1
    have hb : Below (m.counts []).creations (storeHandles store ++ ctl.carriedHandles) :=
      fun o ho => h.below o (perm.mem_iff.mp ho)
    obtain ⟨hb₁, hb₂⟩ := below_append.mp hb
    let x : Machine P := {m with store}
    have older : StatesOlder store := by
      intro k
      by_cases shared : k = .shared
      · subst k
        exact older_row st.reach hc.writes _ (h.older .shared) hx
      intro q v mem
      obtain ⟨_, _, _, _, rf⟩ := Hold.row_facts reach run hx
      have wf := reach.2.2.1.wellFormed
      have root := Store.root?_of_mem
        (Reachability.Clean.row _ ⟨wf.2.1, reach.2.2.1.activationIds_nodup⟩ hx).1 mem
      cases k with
      | shared => contradiction
      | word =>
        rcases WordsKept.row_words reach run hx rf.point rf.body rf.hn q with same | ⟨_, z, now, bare⟩
        · exact h.older .word q v (root_mem (Eq.trans (Eq.symm same) root))
        · have eq : v = .owned z := Option.some.inj (root.symm.trans now)
          subst v
          exact below_bare (v := .owned z) bare
      | frozen =>
        have kept := BinderSet.row_keeps reach run hx rf.point rf.body rf.hn (r := .frozen q)
          (fun _ => rfl) (fun _ eq => nomatch eq) (fun _ eq => nomatch eq) fun _ eq => nomatch eq
        exact h.older .frozen q v (root_mem (kept.symm.trans root))
    have hx' : Safe x (f :: fs) := ⟨h.one, h.origins, older, hb₁⟩
    let ks := evs.map RowEvent.toEvKind
    let y := (x.emit [] ks).noteClaims (RowEvent.accesses evs)
    have counts : y.counts [] = (x.emit [] ks).counts [] := Strands.noteClaims_counts _ _ _
    have hy : Safe y (f :: fs) :=
      (hx'.emit ks).same (Machine.noteClaims_strands _ _) (Machine.noteClaims_store _ _) counts
    have cc : Clean ({st with id := [], frames := f :: fs, steps := st.steps + 1} : Strand P) :=
      ⟨rfl, hc.mode, hc.holding, hc.within⟩
    simp only [hc.id] at he
    have none_ := bare m s st f store evs ctl run hx
    rw [h.origins f List.mem_cons_self] at none_
    have left : y.store = store := (Machine.noteClaims_store _ _).trans (Machine.emit_store _ _ _)
    exact control hy cc (stepRealizes_realizable hseq hrz)
      (by rw [counts, emit_counts]; exact hb₂) (by rw [counts, emit_counts, left]; exact none_) he

private theorem Inv.commit_ok {eff : List Effect} (h : Inv m) : Inv (commit m eff) :=
  ⟨h.1, fun live => by
    obtain ⟨st, hs, hc, h⟩ := h.2 live
    exact ⟨st, hs, hc, h.one, h.origins, h.older, h.below⟩⟩

private theorem goto_frames {st : Strand P} {g : Frame P} {rest : List (Frame P)} (h : st.frames = g :: rest) (n : P) :
    st.goto n = { st with frames := { g with point := n } :: rest } := by
  cases st
  dsimp only at h
  subst h
  rfl

/-- At every machine a realized run of a sequential program reaches, each
state holds handles only of objects with a smaller number, where the states
its entry's call brings do. -/
theorem statesOlder {C Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} (busy : ∀ pt, R.idle pt = false)
    (hseq : R.prog.sequential = true) (agreed : ∀ x, R.Reached x → R.AgreedRun x)
    (hr : R.RowsKeepHandles) (bare : R.HostValuesHoldNoHandle)
    (given : ∀ (i : Nat) (x : StartObject), (Code.entryStart (P := P) R.code).objects[i]? = some x → ∀ o ∈ x.value.handles, o.2 < i)
    (reach : R.Reached m) : StatesOlder m.store := by
  refine (reach.invariant Inv ?_ ?_).1
  · have older : StatesOlder (Machine.start R.code : Machine P).store := by
      intro k q v mem o ho
      rcases Machine.start_root_mem mem with held | ⟨_, _, _, eq, _⟩
      · obtain ⟨i, x, rfl, get, _, rfl⟩ := held.objectRoot (k := k) rfl
        exact given i x get o ho
      · cases k <;> cases eq
    let st : Strand P := { id := [], frames := [StartState.frame R.code] }
    have hc : Clean st := ⟨rfl, .inl rfl, rfl, rfl⟩
    refine ⟨older, fun _ => ⟨st, rfl, hc, ⟨st, rfl, hc⟩, ?_, older, ?_⟩⟩
    · intro f hf
      rw [List.mem_singleton.mp (show f ∈ [_] from hf)]
    · intro o ho
      have some_ := List.count_pos_iff.mpr ho
      rw [Machine.start_handles] at some_
      obtain ⟨i, rfl, lt⟩ := (Code.entryStart_formed (P := P) R.code).known o (List.count_pos_iff.mp some_)
      rw [Machine.start_counts, ite_eq_left rfl]
      exact lt
  · intro x y src here _ inv goes
    have pathx := here.2.2.1
    have step : stepAt R.code R.env x src = some y := by
      cases pathx.steps goes with
      | honest step => exact step
      | shift sh => exact (Bool.false_ne_true ((busy sh.f.point).symm.trans sh.waits)).elim
    cases src
    case host s =>
      obtain ⟨t, k, dest, writes, next, live, _, mem, sid, _, mode, _⟩ := HostCalls.produced_strands step
      obtain ⟨t', ht, hc, h⟩ := inv.2 live
      have eq : t = t' := by
        rw [ht] at mem
        exact List.mem_singleton.mp mem
      subst eq sid
      have reach : R.Reached x := here
      obtain ⟨ks, u, wrote, rfl⟩ := OtherRoots.produced_writes reach mem mode step
      obtain ⟨_, written, _⟩ := CountHost.waiting_bare (fun u _ => bare u) reach (agreed x reach) mem mode
      rw [hc.id, hc.writes] at wrote
      have done := Safe.writes _ (h.emit ks)
        (fun w hw => written _ (List.of_mem_zip (a := w.1) (b := w.2) hw).2) wrote
      apply Inv.commit_ok
      apply Safe.install
      · exact done.mark _
      · exact ⟨hc.id, .inr ⟨_, _, _, _, _, rfl⟩, hc.holding, hc.within⟩
    case terminate =>
      obtain ⟨status, he, _, _, _, _, store, _⟩ := stepAt_terminate step
      exact ⟨by rw [store]; exact inv.1, fun live => by rw [he] at live; cases live⟩
    rename_i s
    change stepBy R.code R.env x s = some y at step
    obtain ⟨z, eff, hs⟩ := stepBy_next step
    have eq : y = commit z eff := by
      unfold stepBy at step
      simp only [hs] at step
      split at step
      · exact (Option.some.inj step).symm
      · cases step
    subst y
    apply Inv.commit_ok
    obtain ⟨hend, ⟨st, hst, comp⟩, exh⟩ := stepStrand_next_shape hs
    obtain ⟨t, ht, hc, h⟩ := inv.2 hend
    obtain rfl := RunShape.strand_eq ht hst
    cases hp : st.pending with
    | cons p rest =>
      rw [stepStrand_pending hend hst comp exh hp] at hs
      refine pending (st := {st with steps := st.steps + 1, pending := rest})
        ⟨hc.id, hc.mode, hc.holding, hc.within⟩ h ?_ hs
      rintro o d rfl
      have due : ExitFacts.lifeReceiver R st.frames (some d) rest :=
        pendingHeadOrigin C P Ty R x s st _ rest here hend hst hp
      rcases due with no | ⟨f, _, _, same, _, _, y, _, _, _, _, _, place, _⟩
      · cases no
      exact ⟨f.act, y, (Option.some.inj same).trans place⟩
    | nil =>
      rcases hc.mode with mode | ⟨k, dest, writes, next, produced, mode⟩
      · rw [stepStrand_row hend hst comp exh hp mode] at hs
        cases hf : st.frames with
        | nil => simp [rowStep, hf] at hs
        | cons f fs =>
          rw [hf] at h
          exact row hseq hr bare here hc hf ⟨⟨pathx, busy f.point, pathx.calm exh⟩, hend, hst, hp, mode, fs, hf⟩ h hs
      · have mem : st ∈ x.strands := List.mem_of_find?_eq_some hst
        have reach : R.Reached x := here
        obtain ⟨g, rest, frames, _⟩ := StackOrder.waitingPlaces reach mem mode
        obtain ⟨outcome, _, _⟩ := CountHost.waiting_bare (fun u _ => bare u) reach (agreed x reach) mem mode
        obtain ⟨v, m₁, given, wrote, rfl⟩ := HostCalls.resume_step hend hst comp exh hp mode hs
        have none_ : v.handleList = [] := by
          rcases (HostCalls.supplied_waiting reach.1 pathx mem mode).2 with none' | some'
          · cases none'.symm.trans given
          · rw [Option.some.inj (given.symm.trans some')]
            exact outcome
        obtain rfl : st.id = s := ExitOthers.strand_id hst
        rw [hc.id, hc.writes] at wrote
        have done := (h.emit [.hostResume k]).write (below_bare none_) wrote
        rw [frames] at done
        refine (congrArg (fun x => Inv (m₁.setStrand x)) (goto_frames (g := g) (rest := rest) ?_ next)).mpr ?_
        · exact frames
        change Inv _
        apply Safe.install
        · exact done.advance next
        · exact ⟨hc.id, .inl rfl, hc.holding, hc.within⟩

end Terminal
end Kernel
