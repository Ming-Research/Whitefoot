import Whitefoot.OwnProofs.HandleCount
import Whitefoot.OwnProofs.Owed
import Whitefoot.OwnProofs.ExitStoreSame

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
def StatesOlder (s : Store) : Prop :=
  ∀ q v, (Root.state q, v) ∈ s.roots → ∀ o ∈ v.handleList, o.2 < q.2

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

private theorem older_set {r : Root} {w : Option Held} (hs : StatesOlder s)
    (hw : ∀ q v, r = .state q → w = some v → Below q.2 v.handleList) : StatesOlder (s.setRoot r w) := by
  intro q v h
  by_cases he : Root.state q = r
  · subst r
    exact hw q v rfl (keep_root h)
  · exact hs q v (old_root he h)

/-- A write outside every state keeps the order, and so does a consume. -/
private theorem older_put {d : Place} {w : Option Held} (hs : StatesOlder s)
    (hd : w = none ∨ ∀ q, d.root ≠ .state q) (hp : s.put d w = some s') : StatesOlder s' := by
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

private theorem no_state {a : Access} (hd : a.defined s [] = true) (hk : a.kind ≠ .read) (q : ObjId) :
    a.place.root ≠ .state q := by
  intro h
  simp only [Access.defined, Bool.and_eq_true] at hd
  have ha := hd.2
  simp [Access.admitted, h, hk] at ha

private theorem older_row (r : StrandReach) (hr : r.writeHolding = []) (row : Row P)
    {acc evs : List RowEvent} {ctl : Control P} (hs : StatesOlder s)
    (h : execRow r row s acc = .ok s' evs ctl) : StatesOlder s' := by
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
      exact ih (older_put hs (.inr (no_state hd (by simp))) hp) h
    · cases h
  | claim p u k ih =>
    simp only [execRow, hr] at h
    split at h
    · rename_i old hd hg
      split at h
      · exact ih _ hs h
      · split at h
        · rename_i _ hp
          exact ih _ (older_put hs (.inr (no_state hd (by simp))) hp) h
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
  mode : st.mode = .run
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
    exact ⟨h.one, h.origins, older_put h.older (.inr (no_state hd (by simp))) hp,
      below_put h.below (fun _ he => by cases he; exact hv) hp⟩
  · cases hw

private theorem Safe.set_counts (h : Safe m fs extra) (c : Counts)
    (he : c.creations = (m.counts []).creations + extra) : Safe (m.setCounts [] c) fs := by
  have hc : (m.setCounts [] c).counts [] = c := by simp [Machine.setCounts, Machine.counts]
  exact ⟨h.one, h.origins, h.older, by rw [hc, he, Nat.add_zero]; exact h.below⟩

private theorem Safe.create (h : Safe m fs) (v : Owned) (walk : Owned → List ObjId) (d : Place)
    (hv : Below (m.counts []).creations v.handles)
    (hc : create m [] [] ([], (m.counts []).creations) .shared walk v d = .ok m') :
    Safe (m'.setCounts [] {m.counts [] with creations := (m.counts []).creations + 1}) fs := by
  let o : ObjId := ([], (m.counts []).creations)
  let ob : Obj := {kind := .shared, handles := 1}
  let x : Machine P := {m with
    store := m.store.setRoot (.state o) (some (.owned v))
    objects := m.objects ++ [(o, ob)]
    walks := m.walks ++ [(o, walk)]}
  have hx : Safe x fs 1 := by
    refine ⟨h.one, h.origins, older_set h.older fun q u root some_ => ?_, ?_⟩
    · obtain rfl := Root.state.inj root
      obtain rfl := Option.some.inj some_
      exact hv
    · refine below_set (s := m.store) ?_ (.state o) (some (.owned v)) ?_
      · intro a ha; exact Nat.lt_succ_of_lt (h.below a ha)
      · intro u hu; cases hu
        exact fun a ha => Nat.lt_succ_of_lt (hv a ha)
  let ks : List EvKind := [.create o, .access {kind := .write, place := ⟨.state o, []⟩}]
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

private theorem Safe.life (h : Safe m fs) {o : ObjId} {more : List Pending}
    (he : endOfLife m [] o none = .ok (m', more)) : Safe m' fs := by
  refine h.same (endOfLife_strands he) (StoreSame.endOfLife_none_store he) ?_
  simp only [endOfLife] at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (cases he; rw [emit_counts]; rfl)

private theorem Safe.release {p : Place} {walk : Owned → List ObjId} {more : List Pending}
    (h : Safe m fs) (he : release walk m [] p = .ok (m', more)) : Safe m' fs := by
  simp only [Kernel.release] at he
  split at he
  · rename_i v store _ hp
    have hc : Safe ({m with store := store} : Machine P) fs :=
      ⟨h.one, h.origins, older_put h.older (.inl rfl) hp, below_put h.below (by simp) hp⟩
    have hc := hc.emit [.access {kind := .consume, place := p}]
    repeat' split at he
    all_goals first
      | (cases he; exact hc)
      | exact (hc.emit _).ends he
      | exact hc.ends he
  · cases he

private theorem Safe.pendingDrop (h : Safe m fs) (a : ActId) : Safe (m.dropActivation a) fs := by
  refine ⟨h.one, h.origins, fun q v hv => h.older q v (List.mem_filter.mp hv).1, ?_⟩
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
    (h : Safe m st.frames) (unreceived : ∀ o r, p = .endOfLife o r → r = none)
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
    obtain rfl := unreceived o r rfl
    cases hr : endOfLife m st.id o none with
    | error err => simp [pendingStep, hr] at he
    | ok res =>
      obtain ⟨m₂, pend⟩ := res
      simp only [pendingStep, hr] at he
      cases he
      rw [hc.id] at hr
      exact Safe.install (st := {st with pending := pend ++ st.pending}) (h.life hr)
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
    refine ih (s := s.setRoot (.binding a x) (some v)) (older_set hs fun _ _ root _ => by cases root) ?_ hw.2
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
  case create k w v d next =>
    cases k <;> try cases hr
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
  all_goals cases hr

private theorem row {C Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
    (hseq : R.prog.sequential = true) (hr : RowsKeepHandles R) (reach : R.Reached m) {s : StrandId}
    {st : Strand P} {f : Frame P} (hc : Clean st) (hf : st.frames = f :: fs)
    (run : RunningFrame R.code R.env m s st f) (h : Safe m (f :: fs))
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
    have hx' : Safe x (f :: fs) := ⟨h.one, h.origins, older_row st.reach hc.writes _ h.older hx, hb₁⟩
    let ks := evs.map RowEvent.toEvKind
    let y := (x.emit [] ks).noteClaims (RowEvent.accesses evs)
    have counts : y.counts [] = (x.emit [] ks).counts [] := Strands.noteClaims_counts _ _ _
    have hy : Safe y (f :: fs) :=
      (hx'.emit ks).same (Machine.noteClaims_strands _ _) (Machine.noteClaims_store _ _) counts
    have cc : Clean ({st with id := [], frames := f :: fs, steps := st.steps + 1} : Strand P) :=
      ⟨rfl, hc.mode, hc.holding, hc.within⟩
    simp only [hc.id] at he
    exact control hy cc (stepRealizes_realizable hseq hrz)
      (by rw [counts, emit_counts]; exact hb₂) he

private theorem Inv.commit_ok {eff : List Effect} (h : Inv m) : Inv (commit m eff) :=
  ⟨h.1, fun live => by
    obtain ⟨st, hs, hc, h⟩ := h.2 live
    exact ⟨st, hs, hc, h.one, h.origins, h.older, h.below⟩⟩

/-- At every machine a realized run of a sequential program reaches, each
state holds handles only of objects with a smaller number, where the states
its entry's call brings do. -/
theorem statesOlder {C Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
    (hseq : R.prog.sequential = true) (hr : RowsKeepHandles R)
    (given : ∀ (i : Nat) (x : StartObject), (Code.entryStart (P := P) R.code).objects[i]? = some x → ∀ o ∈ x.value.handles, o.2 < i)
    (reach : R.Reached m) : StatesOlder m.store := by
  refine (reaches_invariant Inv ?_ ?_ reach.2.2.1).1
  · have older : StatesOlder (Machine.start R.code : Machine P).store := by
      intro q v mem o ho
      rcases Machine.start_root_mem mem with held | ⟨_, _, _, eq, _⟩
      · obtain ⟨i, x, rfl, get, _, rfl⟩ := held.objectRoot (k := .shared) rfl
        exact given i x get o ho
      · cases eq
    let st : Strand P := { id := [], frames := [StartState.frame R.code] }
    have hc : Clean st := ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨older, fun _ => ⟨st, rfl, hc, ⟨st, rfl, hc⟩, ?_, older, ?_⟩⟩
    · intro f hf
      rw [List.mem_singleton.mp (show f ∈ [_] from hf)]
    · intro o ho
      have some_ := List.count_pos_iff.mpr ho
      rw [Machine.start_handles] at some_
      obtain ⟨i, rfl, lt⟩ := (Code.entryStart_formed (P := P) R.code).known o (List.count_pos_iff.mp some_)
      rw [Machine.start_counts, ite_eq_left rfl]
      exact lt
  · intro x y src pathx inv step
    have here : R.Reached x := ⟨reach.1, reach.2.1, pathx, reach.2.2.2⟩
    cases src
    case host s =>
      obtain ⟨t, ht, mode, _⟩ := reached_shape hseq reach.1 pathx
      exact (RunShape.no_production ht mode step).elim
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
      rintro o r rfl
      exact pendingHeadOrigin C P Ty R x s st _ rest here hend hst hp
    | nil =>
      rw [stepStrand_row hend hst comp exh hp hc.mode] at hs
      cases hf : st.frames with
      | nil => simp [rowStep, hf] at hs
      | cons f fs =>
        rw [hf] at h
        exact row hseq hr here hc hf ⟨pathx, hend, hst, hp, hc.mode, fs, hf⟩ h hs

end Terminal
end Kernel
