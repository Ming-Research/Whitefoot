import Whitefoot.OwnProofs.CountHost
import Whitefoot.Sparse

/-!
# Handles at the end of a sequential program (#1039)

`allHandlesEnded` uses the return-row conclusion and the count at the last
machine of a run ending by entry return. A sequential program forms no
further handle, so a state is given its handles before it has one of its
own: each handle still held at the end would be in the state of a newer
object with a positive count. The next creation number bounds that chain.
The trace balance then gives equality even for dead objects. What is left at
the end of any other program is in `HandlesAtEnd.lean`.
-/

namespace Kernel

/-- Once the outstanding count vanishes, every issued handle has ended. -/
theorem ReleaseTrace.ended_eq {P : Type} {m : Machine P} (h : ReleaseTrace m) (o : ObjId)
    (hz : m.outstanding o = 0) : handlesEnded m.trace o = handlesGiven m.trace o := by
  simpa only [hz, Nat.add_zero] using h.2.1 o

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

/-! ## Roots and work still owed

All frames run at the root origin. An object's state or value can hold
handles of smaller numbers only, and a named constant holds none
(`Code.consts_static`). Its own handle count can reach zero while its end of
life or the ensuing release of the entire state or value is still in the
queue. -/

private def Owed (ps : List Pending) (k : ObjKind) (o : ObjId) : Prop :=
  .endOfLife o none ∈ ps ∨ ∃ w, Pending.release ⟨k.root o, []⟩ w ∈ ps

private def Unreceived (ps : List Pending) : Prop :=
  ∀ o r, Pending.endOfLife o r ∈ ps → r = none

private def AtRoot (live : ObjKind → ObjId → Prop) (fs : List (Frame P)) (r : Root) (v : Held) : Prop :=
  match r with
  | .binding a _ => a ∈ fs.map Frame.act
  | .state q => live .shared q ∧ Below q.2 v.handleList
  | .frozen q => live .frozen q ∧ Below q.2 v.handleList
  | .word q => live .word q ∧ Below q.2 v.handleList
  | .constant _ => Below 0 v.handleList

private theorem at_object {live : ObjKind → ObjId → Prop} {fs : List (Frame P)} {k : ObjKind} {q : ObjId} {v : Held}
    (h : live k q ∧ Below q.2 v.handleList) : AtRoot live fs (k.root q) v := by
  cases k <;> exact h

private structure Roots (live : ObjKind → ObjId → Prop) (fs : List (Frame P)) (s : Store) : Prop where
  acts : ∀ a ∈ s.acts, a ∈ fs.map Frame.act
  entries : ∀ r v, (r, v) ∈ s.roots → AtRoot live fs r v

variable {fs : List (Frame P)} {s s' : Store} {live live' : ObjKind → ObjId → Prop} {n : Nat}

private theorem root_mem {r : Root} {v : Held} (h : s.root? r = some v) : (r, v) ∈ s.roots := by
  unfold Store.root? at h
  obtain ⟨⟨r', v'⟩, he, hv⟩ := Option.map_eq_some_iff.mp h
  have hr : r' = r := by simpa using List.find?_some he
  subst r'
  cases hv
  exact List.mem_of_find?_eq_some he

private theorem Roots.mono {gs : List (Frame P)} (hs : Roots live fs s)
    (hl : ∀ k q, live k q → live' k q) (ha : ∀ a ∈ fs.map Frame.act, a ∈ gs.map Frame.act) :
    Roots live' gs s := by
  refine ⟨fun a h => ha a (hs.acts a h), ?_⟩
  intro r v h
  have hr := hs.entries r v h
  cases r <;> simp only [AtRoot] at hr ⊢
  all_goals first
    | exact ha _ hr
    | exact ⟨hl _ _ hr.1, hr.2⟩
    | exact hr

private theorem keep_root {r : Root} {v : Held} {w : Option Held}
    (h : (r, v) ∈ (s.setRoot r w).roots) : w = some v := by
  cases w <;> simp [Store.setRoot] at h
  simp [h]

private theorem old_root {p r : Root} {v : Held} {w : Option Held}
    (hne : r ≠ p) (h : (r, v) ∈ (s.setRoot p w).roots) : (r, v) ∈ s.roots := by
  cases w <;> simp [Store.setRoot, hne] at h <;> exact h

private theorem Roots.set {r : Root} {w : Option Held} (hs : Roots live fs s)
    (hw : ∀ v, w = some v → AtRoot live fs r v) : Roots live fs (s.setRoot r w) := by
  constructor
  · cases w <;> exact hs.acts
  · intro p v h
    by_cases he : p = r
    · subst p; exact hw v (keep_root h)
    · exact hs.entries p v (old_root he h)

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

private theorem Roots.put_binding {d : Place} {w : Option Held} (hs : Roots live fs s)
    (hd : ∃ a x, d.root = .binding a x ∧ a ∈ fs.map Frame.act)
    (hp : s.put d w = some s') : Roots live fs s' := by
  obtain ⟨a, x, hd, ha⟩ := hd
  have ok : ∀ w, Roots live fs (s.setRoot d.root w) :=
    fun w => hs.set (fun v _ => by rw [hd]; exact ha)
  simp only [Store.put] at hp
  split at hp
  · cases hp; exact ok _
  · split at hp
    · obtain ⟨u, _, rfl⟩ := Option.map_eq_some_iff.mp hp; exact ok _
    · obtain ⟨u, _, rfl⟩ := Option.map_eq_some_iff.mp hp; exact ok _
    · cases hp

/-- What a row of a strand that holds no object writes: a frame's binding, or
an object's word where it claims it. -/
private theorem root_of_access {a : Access} (acts : ∀ b ∈ s.acts, b ∈ fs.map Frame.act)
    (hd : a.defined s [] = true) (hk : a.kind ≠ .read) :
    (∃ b x, a.place.root = .binding b x ∧ b ∈ fs.map Frame.act) ∨ ∃ o, a.place.root = .word o := by
  simp only [Access.defined, Store.placeExists, Bool.and_eq_true] at hd
  have ha := hd.2
  have hr := hd.1.1.1.1
  cases h : a.place.root with
  | binding b x =>
    simp [Store.rootExists, h] at hr
    exact .inl ⟨b, x, rfl, acts b hr⟩
  | word o => exact .inr ⟨o, rfl⟩
  | _ => simp [Access.admitted, h, hk] at ha

private theorem binding_of_write {d : Place} (hs : Roots live fs s)
    (hd : ({kind := .write, place := d} : Access).defined s [] = true) :
    ∃ b x, d.root = .binding b x ∧ b ∈ fs.map Frame.act := by
  refine (root_of_access hs.acts hd (by simp)).resolve_right ?_
  rintro ⟨o, word⟩
  have admitted := (Bool.and_eq_true_iff.mp hd).2
  have word : d.root = .word o := word
  simp [Access.admitted, word] at admitted

/-- What a row keeps of the roots at each of its instructions: all but the
words, which it may claim. -/
private structure RowRoots (live : ObjKind → ObjId → Prop) (fs : List (Frame P)) (s : Store) : Prop where
  acts : ∀ a ∈ s.acts, a ∈ fs.map Frame.act
  entries : ∀ r v, (r, v) ∈ s.roots → (∀ o, r ≠ .word o) → AtRoot live fs r v

private theorem RowRoots.put {a : Access} {w : Option Held} (hs : RowRoots live fs s)
    (hd : a.defined s [] = true) (hk : a.kind ≠ .read) (hp : s.put a.place w = some s') : RowRoots live fs s' := by
  obtain ⟨u, rfl, _⟩ := HandleCount.put_root_value hp
  refine ⟨?_, fun r v h off => ?_⟩
  · cases u <;> exact hs.acts
  · by_cases eq : r = a.place.root
    · rcases root_of_access hs.acts hd hk with ⟨b, x, root, mem⟩ | ⟨o, root⟩
      · rw [eq, root]
        exact mem
      · exact (off o (eq.trans root)).elim
    · exact hs.entries r v (old_root eq h) off

private theorem row_roots (r : StrandReach) (hr : r.writeHolding = []) (row : Row P)
    {acc evs : List RowEvent} {ctl : Control P} (hs : RowRoots live fs s)
    (h : execRow r row s acc = .ok s' evs ctl) : RowRoots live fs s' := by
  induction row generalizing s acc with
  | read p k ih =>
    simp only [execRow] at h
    split at h
    · exact ih _ hs h
    · cases h
  | consume p k mark ih =>
    simp only [execRow, hr] at h
    split at h
    · rename_i _ _ hd _ hp
      exact ih _ (hs.put hd (by simp) hp) h
    · cases h
  | write p v next ih =>
    simp only [execRow, hr] at h
    split at h
    · rename_i _ hd hp
      exact ih (hs.put hd (by simp) hp) h
    · cases h
  | claim p u k ih =>
    simp only [execRow, hr] at h
    split at h
    · rename_i old hd hg
      split at h
      · exact ih _ hs h
      · split at h
        · rename_i _ hp
          exact ih _ (hs.put hd (by simp) hp) h
        · cases h
    · cases h
  | outside => cases h
  | finish => cases h; exact hs

/-- A row that leaves of each object's word what was there, or a claim's value,
which holds no handle, keeps the roots. -/
private theorem roots_row (r : StrandReach) (hr : r.writeHolding = []) (row : Row P)
    {acc evs : List RowEvent} {ctl : Control P} (hs : Roots live fs s)
    (h : execRow r row s acc = .ok s' evs ctl) (unique : HandleCount.Unique s')
    (words : ∀ o, WordsKept.Kept o s s') : Roots live fs s' := by
  have all := row_roots r hr row ⟨hs.acts, fun r v mem _ => hs.entries r v mem⟩ h
  refine ⟨all.acts, fun q v mem => ?_⟩
  by_cases word : ∃ o, q = .word o
  · obtain ⟨o, rfl⟩ := word
    have here := Store.root?_of_mem unique mem
    rcases words o with same | ⟨was, u, now, bare⟩
    · exact hs.entries _ _ (root_mem (Eq.trans (Eq.symm same) here))
    · obtain ⟨z, old⟩ := Option.isSome_iff_exists.mp was
      obtain rfl := Option.some.inj (here.symm.trans now)
      have entry : live .word o ∧ Below o.2 z.handleList := hs.entries _ _ (root_mem old)
      have none_ : Below o.2 (Held.owned u).handleList := by
        intro q mem
        rw [show (Held.owned u).handleList = [] from bare] at mem
        cases mem
      exact ⟨entry.1, none_⟩
  · exact all.entries q v mem fun o eq => word ⟨o, eq⟩


/-! ## The invariant at a step

The frame list and queue are explicit because a control installs its new
strand only after acting on the store. During creation, the fresh object
has already been appended when the counter is still to be advanced. -/

private structure Clean (st : Strand P) : Prop where
  id : st.id = []
  mode : st.mode = .run ∨ st.atHost
  holding : st.holding = []
  within : st.within = []
  result : st.result = none

private def Retained (m : Machine P) (ps : List Pending) (k : ObjKind) (q : ObjId) : Prop :=
  (∃ ob, m.obj? q = some ob ∧ ob.kind = k) ∧ (0 < m.outstanding q ∨ Owed ps k q)

private def SoundObj (ob : Obj) : Prop := 0 < ob.handles → ob.live = true

private structure Safe (m : Machine P) (fs : List (Frame P)) (ps : List Pending)
    (extra : Nat := 0) : Prop where
  running : m.ended = none
  one : ∃ st, m.strands = [st] ∧ Clean st
  solo : ∀ e ∈ m.trace.toList, e.strand = []
  origins : ∀ f ∈ fs, f.origin = []
  jobs : Unreceived ps
  table : ∀ q ob, m.obj? q = some ob → SoundObj ob
  older : ∀ q ob, (q, ob) ∈ m.objects → q.2 < (m.counts []).creations + extra
  roots : Roots (Retained m ps) fs m.store
  below : Below ((m.counts []).creations + extra) (storeHandles m.store)

variable {m m' : Machine P} {ps more : List Pending} {extra : Nat}

private theorem Clean.writes {st : Strand P} (h : Clean st) : st.writes = [] := by
  simp [Strand.writes, Strand.reach, StrandReach.writeHolding, h.holding, h.within]

private theorem Clean.begun {st : Strand P} (h : Clean st) (o : ObjId) : st.mode.begun o = false := by
  rcases h.mode with mode | ⟨_, _, _, _, _, mode⟩
  all_goals
    rw [mode]
    rfl

private theorem Safe.mark (h : Safe m fs ps extra) (n : Nat) : Safe (m.markHost n) fs ps extra := by
  refine ⟨h.running, h.one, fun e he => ?_, h.origins, h.jobs, h.table, h.older, h.roots, h.below⟩
  have mem : e.strand ∈ (m.markHost n).trace.toList.map Event.strand := List.mem_map_of_mem he
  rw [HostCalls.mark_map Event.strand (fun _ => rfl)] at mem
  obtain ⟨e', he', eq⟩ := List.mem_map.mp mem
  exact eq.symm.trans (h.solo e' he')

private theorem Safe.emit (h : Safe m fs ps extra) (ks : List EvKind) :
    Safe (m.emit [] ks) fs ps extra := by
  unfold Machine.emit
  split
  · refine ⟨h.running, h.one, ?_, h.origins, h.jobs, h.table, h.older, h.roots, h.below⟩
    intro e he
    simp only [Array.toList_append, List.mem_append, List.mem_map] at he
    rcases he with he | ⟨k, _, rfl⟩
    · exact h.solo e he
    · rfl
  · exact ⟨h.running, h.one, h.solo, h.origins, h.jobs, h.table, h.older, h.roots, h.below⟩

private theorem Safe.replace {o : ObjId} {ob : Obj} (h : Safe m fs ps extra)
    (_ho : m.obj? o = some ob) (v : Obj) (hv : SoundObj v) (hs : Unreceived more)
    (hk : ∀ k q, Retained m ps k q → Retained (m.setObj o v) more k q) :
    Safe (m.setObj o v) fs more extra := by
  refine ⟨h.running, h.one, h.solo, h.origins, hs, ?_, ?_,
    h.roots.mono hk (fun _ ha => ha), h.below⟩
  · intro q z hz
    have he : (m.setObj o v).obj? q =
        (m.obj? q).map (fun x => if q = o then v else x) := ReleaseTrace.lookup_set _ _ _ _
    rw [he] at hz
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hz
    split
    · exact hv
    · exact h.table q x hx
  · intro q z hz
    obtain ⟨⟨i,x⟩, hi, he⟩ := List.mem_map.mp hz
    change (if i == o then (i, v) else (i, x)) = (q, z) at he
    split at he <;> cases he <;> exact h.older _ _ hi

private theorem count_set {o : ObjId} {ob : Obj} (ho : m.obj? o = some ob) (v : Obj) (q : ObjId) :
    (m.setObj o v).outstanding q = if q = o then v.handles else m.outstanding q := by
  have he : (m.setObj o v).obj? q =
      (m.obj? q).map (fun x => if q = o then v else x) := ReleaseTrace.lookup_set _ _ _ _
  unfold Machine.outstanding
  rw [he]
  by_cases hq : q = o
  · subst q; simp [ho]
  · simp [hq]

private theorem kind_set {o q : ObjId} {ob v : Obj} {k : ObjKind} (ho : m.obj? o = some ob) (same : v.kind = ob.kind)
    (h : ∃ x, m.obj? q = some x ∧ x.kind = k) : ∃ x, (m.setObj o v).obj? q = some x ∧ x.kind = k := by
  obtain ⟨x, hx, kind⟩ := h
  have he : (m.setObj o v).obj? q =
      (m.obj? q).map (fun x => if q = o then v else x) := ReleaseTrace.lookup_set _ _ _ _
  rw [he, hx]
  by_cases eq : q = o
  · rw [eq, ho] at hx
    obtain rfl := Option.some.inj hx
    exact ⟨v, by simp [eq], same.trans kind⟩
  · exact ⟨x, by simp [eq], kind⟩

private theorem Safe.claims (h : Safe m fs ps) (as : List Access) :
    Safe (m.noteClaims as) fs ps := by
  induction as generalizing m with
  | nil => exact h
  | cons a as ih =>
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons]
    apply ih
    split <;> (try split) <;> try exact h
    rename_i ob ho
    apply h.replace ho {ob with claims := ob.claims + 1} (h.table _ ob ho) h.jobs
    intro k q ⟨kinds, hq⟩
    refine ⟨kind_set ho rfl kinds, ?_⟩
    rw [count_set ho]
    split
    · rename_i eq
      subst q
      simpa [Machine.outstanding, ho] using hq
    · exact hq

private theorem Safe.write (h : Safe m fs ps extra) {d : Place} {v : Held}
    (hv : Below ((m.counts []).creations + extra) v.handleList)
    (hw : lifecycleWrite m [] [] d v = .ok m') : Safe m' fs ps extra := by
  simp only [lifecycleWrite] at hw
  split at hw
  · rename_i store hd hp
    cases hw
    apply Safe.emit
    exact ⟨h.running, h.one, h.solo, h.origins, h.jobs, h.table, h.older,
      h.roots.put_binding (binding_of_write h.roots hd) hp,
      below_put h.below (fun _ he => by cases he; exact hv) hp⟩
  · cases hw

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
private theorem Safe.writes : ∀ (ws : List (Place × Held)) {m m' : Machine P}, Safe m fs ps extra →
    (∀ w ∈ ws, w.2.handleList = []) → writePairs m [] [] ws = .ok m' → Safe m' fs ps extra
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

private theorem Safe.set_counts (h : Safe m fs ps extra) (c : Counts)
    (he : c.creations = (m.counts []).creations + extra) : Safe (m.setCounts [] c) fs ps := by
  have hc : (m.setCounts [] c).counts [] = c := by simp [Machine.setCounts, Machine.counts]
  refine ⟨h.running, h.one, h.solo, h.origins, h.jobs, h.table, ?_, h.roots, ?_⟩
  · rw [hc, he, Nat.add_zero]; exact h.older
  · rw [hc, he, Nat.add_zero]; exact h.below

private theorem Safe.create (h : Safe m fs []) {k : ObjKind} (v : Owned) (walk : Owned → List ObjId) (d : Place)
    (hv : Below (m.counts []).creations v.handles)
    (hc : create m [] [] ([], (m.counts []).creations) k walk v d = .ok m') :
    Safe (m'.setCounts [] {m.counts [] with creations := (m.counts []).creations + 1}) fs [] := by
  let o : ObjId := ([], (m.counts []).creations)
  let ob : Obj := {kind := k, handles := 1}
  let x : Machine P := {m with
    store := m.store.setRoot (k.root o) (some (.owned v))
    objects := m.objects ++ [(o, ob)]
    walks := m.walks ++ [(o, walk)]}
  have hf : ∀ b, (o, b) ∉ m.objects := fun b hb => Nat.lt_irrefl _ (h.older _ b hb)
  have look : ∀ q, x.obj? q = if q = o then some ob else m.obj? q :=
    fun q => ReleaseTrace.lookup_new _ _ _ _ hf
  have new : 0 < x.outstanding o := by simp [Machine.outstanding, look, ob]
  have hk : ∀ k' q, Retained m [] k' q → Retained x [] k' q := by
    intro k' q ⟨⟨z, here, kind⟩, hq⟩
    have he : q ≠ o := by
      intro eq
      obtain ⟨⟨i, y⟩, hi, _⟩ := Option.map_eq_some_iff.mp here
      have key : i = q := by simpa using List.find?_some hi
      exact hf y (eq ▸ key ▸ List.mem_of_find?_eq_some hi)
    refine ⟨⟨z, by simpa [look, he] using here, kind⟩, ?_⟩
    simpa [Machine.outstanding, look, he] using hq
  have hx : Safe x fs [] 1 := by
    refine ⟨h.running, h.one, h.solo, h.origins, h.jobs, ?_, ?_, ?_, ?_⟩
    · intro q z hz
      rw [look] at hz
      split at hz
      · cases hz; exact fun _ => rfl
      · exact h.table _ _ hz
    · intro q z hz
      rcases List.mem_append.mp hz with old | fresh
      · exact Nat.lt_succ_of_lt (h.older _ _ old)
      · cases List.mem_singleton.mp fresh; exact Nat.lt_succ_self _
    · refine (h.roots.mono (gs := fs) hk (fun _ ha => ha)).set
        (r := k.root o) (w := some (.owned v)) ?_
      intro u hu
      cases hu
      exact at_object ⟨⟨⟨ob, by simp [look], rfl⟩, Or.inl new⟩, hv⟩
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

private theorem Safe.end_one (h : Safe m fs ps) {o : ObjId}
    (he : endHandle m [] o none = .ok (m', more)) : Safe m' fs (more ++ ps) := by
  simp only [endHandle] at he
  split at he
  · cases he
  · rename_i ob ho
    split at he
    · cases he
    · let v := {ob with handles := ob.handles - 1, ended := ob.ended + 1}
      have old := h.table _ _ ho
      have hv : SoundObj v := fun hp => old (by change 0 < ob.handles - 1 at hp; omega)
      have update (l : List Pending) (hl : Unreceived l)
          (hz : v.handles = 0 → Pending.endOfLife o none ∈ l) :
          Safe ((m.setObj o v).emit [] [.handleEnd o]) fs (l ++ ps) := by
        apply Safe.emit
        refine h.replace ho v hv ?_ ?_
        · intro q r hr
          exact (List.mem_append.mp hr).elim (hl q r) (h.jobs q r)
        · intro k q ⟨kinds, hq⟩
          refine ⟨kind_set ho rfl kinds, ?_⟩
          rcases hq with pos | life | ⟨w, release⟩
          · rw [count_set ho]
            split
            · rename_i eq
              subst q
              by_cases hn : v.handles = 0
              · exact .inr (.inl (List.mem_append_left _ (hz hn)))
              · exact .inl (Nat.pos_of_ne_zero hn)
            · exact .inl pos
          · exact .inr (.inl (List.mem_append_right _ life))
          · exact .inr (.inr ⟨w, List.mem_append_right _ release⟩)
      split at he
      · rename_i hz
        cases he
        exact update _ (by simp [Unreceived]) (fun _ => by simp)
      · rename_i hz
        cases he
        exact update [] (by simp [Unreceived]) (fun hh => False.elim (hz (beq_iff_eq.mpr hh)))

private theorem Safe.end_many (h : Safe m fs ps) {os : List ObjId}
    (he : endHandles m [] os = .ok (m', more)) : Safe m' fs (more ++ ps) := by
  induction os generalizing m m' more ps with
  | nil => cases he; exact h
  | cons o os ih =>
    cases h1 : endHandle m [] o none with
    | error _ => simp [endHandles, h1] at he
    | ok a =>
      obtain ⟨m₁, p⟩ := a
      cases h2 : endHandles m₁ [] os with
      | error _ => simp [endHandles, h1, h2] at he
      | ok b =>
        obtain ⟨m₂, q⟩ := b
        simp only [endHandles, h1, h2] at he
        cases he
        have hb := ih (h.end_one h1) h2
        -- The recursive call prepends its work. The machine keeps encounter order.
        have heq : ∀ j, j ∈ q ++ (p ++ ps) ↔ j ∈ (p ++ q) ++ ps := by
          intro j; simp only [List.mem_append, or_assoc, or_left_comm]
        refine {hb with
          jobs := fun i r hr => hb.jobs i r ((heq _).mpr hr)
          roots := hb.roots.mono ?_ (fun _ ha => ha)}
        intro k i ⟨kinds, hi⟩
        refine ⟨kinds, ?_⟩
        rcases hi with pos | life | ⟨w, hw⟩
        · exact .inl pos
        · exact .inr (.inl ((heq _).mp life))
        · exact .inr (.inr ⟨w, (heq _).mp hw⟩)

private theorem Safe.life {o : ObjId} {r : Option Place}
    (h : Safe m fs (.endOfLife o r :: ps))
    (hz : ∃ ob, m.obj? o = some ob ∧ ob.handles = 0 ∧ ob.live = true)
    (he : endOfLife m [] o r = .ok (m', more)) : Safe m' fs (more ++ ps) := by
  obtain ⟨ob, ho, zero, alive⟩ := hz
  have hr := h.jobs o r (by simp)
  subst r
  simp only [endOfLife, ho, alive, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at he
  split at he
  · rename_i walk _
    cases he
    apply Safe.emit
    refine h.replace ho _ (fun hp => by change 0 < ob.handles at hp; omega) ?_ ?_
    · intro i d hd
      apply h.jobs i d
      exact List.mem_cons_of_mem _ (by simpa using hd)
    · intro k q ⟨kinds, hq⟩
      refine ⟨kind_set ho rfl kinds, ?_⟩
      rw [count_set ho]
      rcases hq with pos | life | ⟨w, hw⟩
      · split
        · rename_i eq
          subst q
          simp [Machine.outstanding, ho, zero] at pos
        · exact .inl pos
      · rcases List.mem_cons.mp life with eq | rest
        · cases eq
          obtain ⟨z, here, kind⟩ := kinds
          obtain rfl := Option.some.inj (ho.symm.trans here)
          exact .inr (.inr ⟨walk, by simp [kind]⟩)
        · exact .inr (.inl (List.mem_cons_of_mem _ rest))
      · exact .inr (.inr ⟨w, List.mem_cons_of_mem _ (by simpa using hw)⟩)
  · cases he

private theorem Safe.consume {p : Place} {walk : Owned → List ObjId}
    (h : Safe m fs (.release p walk :: ps)) (hp : m.store.put p none = some s') :
    Safe {m with store := s'} fs ps := by
  have pass (k : ObjKind) (q : ObjId) (hne : p ≠ ⟨k.root q, []⟩)
      (hq : Retained m (.release p walk :: ps) k q) : Retained m ps k q := by
    obtain ⟨kinds, hq⟩ := hq
    refine ⟨kinds, ?_⟩
    rcases hq with pos | life | ⟨w, hw⟩
    · exact .inl pos
    · exact .inr (.inl (by simpa using life))
    · rcases List.mem_cons.mp hw with eq | rest
      · cases eq; exact False.elim (hne rfl)
      · exact .inr (.inr ⟨w, rest⟩)
  have keep (r : Root) (v : Held) (hne : p ≠ ⟨r, []⟩) (hv : (r, v) ∈ m.store.roots) :
      AtRoot (Retained m ps) fs r v := by
    have hh := h.roots.entries r v hv
    cases r with
    | state q => exact ⟨pass .shared q hne hh.1, hh.2⟩
    | frozen q => exact ⟨pass .frozen q hne hh.1, hh.2⟩
    | word q => exact ⟨pass .word q hne hh.1, hh.2⟩
    | _ => exact hh
  refine ⟨h.running, h.one, h.solo, h.origins, fun i r hr => h.jobs i r (List.mem_cons_of_mem _ hr),
    h.table, h.older, ?_, below_put h.below (by simp) hp⟩
  obtain ⟨r,path⟩ := p
  cases path with
  | nil =>
    change some (m.store.setRoot r none) = some s' at hp
    cases hp
    refine ⟨h.roots.acts, ?_⟩
    intro q v hv
    have ne : q ≠ r := by
      intro eq; subst q
      cases keep_root (s := m.store) (w := none) hv
    exact keep q v (by simp [Ne.symm ne]) (old_root ne hv)
  | cons i path =>
    have hr : Roots (Retained m ps) fs m.store :=
      ⟨h.roots.acts, fun q v hv => keep q v (by simp) hv⟩
    cases hv : m.store.root? r with
    | none => simp [Store.put, hv] at hp
    | some v =>
      cases v <;> try solve | simp [Store.put, hv] at hp
      simp only [Store.put, hv] at hp
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hp
      have old := hr.entries _ _ (root_mem hv)
      refine hr.set (r := r) (w := some (.owned u)) ?_
      intro x hx
      cases hx
      cases r <;> try exact old
      all_goals first
        | exact ⟨old.1, set_at _ old.2 (by simp) hu⟩
        | exact set_at _ old (by simp) hu

private theorem Safe.release {p : Place} {walk : Owned → List ObjId}
    (h : Safe m fs (.release p walk :: ps)) (he : release walk m [] p = .ok (m', more)) :
    Safe m' fs (more ++ ps) := by
  simp only [Kernel.release] at he
  split at he
  · rename_i v store _ hp
    have hc := (h.consume hp).emit [.access {kind := .consume, place := p}]
    repeat' split at he
    all_goals first
      | (cases he; exact hc)
      | exact (hc.emit _).end_many he
      | exact hc.end_many he
  · cases he


/-! ## What an entry return implies

The count is needed only at the last machine. Root uniqueness is also
used there, to read the return-row conclusion at each binding in the list. -/

private def FinalCount (m : Machine P) : Prop :=
  ¬ EndsByHost m.trace →
  (m.store.roots.map Prod.fst).Nodup → HandlesCountedIn m →
    (∀ v, m.ended = some (.owned v) → v.handles = []) → ∀ o, m.outstanding o = 0

private def Inv (m : Machine P) : Prop :=
  (∃ st, m.strands = [st] ∧ Clean st ∧ Safe m st.frames st.pending) ∨
  (m.ended.isSome = true ∧ FinalCount m)

private theorem find_root (r : Root) (v : Held) (xs : List (Root × Held))
    (hn : (xs.map Prod.fst).Nodup) (hm : (r, v) ∈ xs) :
    (xs.find? (·.1 == r)).map (·.2) = some v := by
  induction xs with
  | nil => cases hm
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hm with eq | hm
    · subst x; simp
    · have ne : x.1 ≠ r := by
        intro he
        exact hn.1 (List.mem_map.mpr ⟨(r,v), hm, he.symm⟩)
      simpa [List.find?_cons, ne] using ih hn.2 hm

private theorem no_increase (N : Nat) (p : ObjId → Prop)
    (step : ∀ o, p o → o.2 < N ∧ ∃ q, o.2 < q.2 ∧ p q) (o : ObjId) : ¬ p o := by
  suffices ∀ k, ∀ i : ObjId, N - i.2 = k → ¬ p i from this _ o rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i hk hi
    obtain ⟨hN, q, hq, hp⟩ := step i hi
    exact ih (N - q.2) (by omega) q rfl hp

private def Clear (s : Store) (a : ActId) : Prop :=
  ∀ x v, s.root? (.binding a x) = some (.owned v) → v.releaseWork = false

private theorem Safe.finish {f : Frame P} (h : Safe m [f] []) (clear : Clear m.store f.act)
    (v : Owned) : Inv (({m with ended := some (.owned v)} : Machine P).emit [] [.ended]) := by
  let t := ({m with ended := some (.owned v)} : Machine P).emit [] [.ended]
  have he : t.ended = some (.owned v) := by unfold t Machine.emit; split <;> rfl
  have hs : t.store = m.store := by unfold t Machine.emit; split <;> rfl
  have ho : ∀ o, t.obj? o = m.obj? o := by intro o; unfold t Machine.emit; split <;> rfl
  refine Or.inr ⟨by change t.ended.isSome = true; rw [he]; rfl, ?_⟩
  change FinalCount t
  intro _ hn count status
  have hv := status v he
  rw [hs] at hn
  obtain ⟨st, hst, clean⟩ := h.one
  have strands : t.strands = [st] := (Machine.emit_strands _ _ _).trans hst
  have held (o : ObjId) : handlesHeld t o = (storeHandles m.store).count o := by
    simp [handlesHeld, storeHandles, strands, he, hs, Held.handleList, hv, clean.begun,
      clean.holding, List.filter_cons]
    split <;> simp [clean.result]
  have step : ∀ o, 0 < m.outstanding o →
      o.2 < (m.counts []).creations ∧ ∃ q : ObjId, o.2 < q.2 ∧ 0 < m.outstanding q := by
    intro o pos
    cases hx : m.obj? o with
    | none => simp [Machine.outstanding, hx] at pos
    | some ob =>
      have hp : 0 < ob.handles := by simpa [Machine.outstanding, hx] using pos
      rw [count o ob ((ho o).trans hx) (h.table o ob hx hp), held] at hp
      have mem : o ∈ storeHandles m.store := by
        by_cases mem : o ∈ storeHandles m.store
        · exact mem
        · simp [List.count_eq_zero_of_not_mem mem] at hp
      refine ⟨h.below o mem, ?_⟩
      obtain ⟨⟨r,w⟩, hw, hm⟩ := List.mem_flatMap.mp mem
      have hr := h.roots.entries _ _ hw
      cases r with
      | binding a x =>
        have ha : a = f.act := by simpa [AtRoot] using hr
        subst a
        cases w with
        | owned z =>
          have hc := clear x z (find_root _ _ _ hn hw)
          have hz : z.handles = [] := by simpa [Owned.releaseWork] using (Bool.or_eq_false_iff.mp hc).1
          simp [Held.handleList, hz] at hm
        | ref | range => cases hm
      | state q | frozen q | word q =>
        refine ⟨q, hr.2 o hm, ?_⟩
        exact hr.1.2.resolve_right (by simp [Owed])
      | constant _ => exact False.elim (Nat.not_lt_zero _ (hr o hm))
  intro o
  change t.outstanding o = 0
  have hz := no_increase _ _ step o
  rw [Machine.outstanding, ho]
  exact Nat.eq_zero_of_not_pos hz

private theorem Safe.install {st : Strand P} (h : Safe m st.frames st.pending) (hc : Clean st) :
    Inv (m.setStrand st) := by
  obtain ⟨x, hx, cx⟩ := h.one
  have hs : (m.setStrand st).strands = [st] := by
    simp [Machine.setStrand, hx, cx.id, hc.id]
  exact .inl ⟨st, hs, hc, h.running, ⟨st, hs, hc⟩, h.solo, h.origins, h.jobs,
    h.table, h.older, h.roots, h.below⟩

private theorem Safe.pendingDrop {a : ActId} (h : Safe m fs (.drop a :: ps)) :
    Safe (m.dropActivation a) fs ps := by
  have roots : Roots (Retained m ps) fs m.store :=
    h.roots.mono (fun _ _ hq => by simpa [Retained, Owed] using hq) (fun _ ha => ha)
  refine ⟨h.running, h.one, h.solo, h.origins, fun i r hr => h.jobs i r (List.mem_cons_of_mem _ hr),
    h.table, h.older, ⟨?_, ?_⟩, ?_⟩
  · intro b hb
    exact roots.acts b (List.mem_filter.mp hb).1
  · intro r v hv
    exact roots.entries r v (List.mem_filter.mp hv).1
  · intro o ho
    obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp ho
    exact h.below o (List.mem_flatMap.mpr ⟨x, (List.mem_filter.mp hx).1, hm⟩)

private theorem pending {st : Strand P} {p : Pending} {eff : List Effect} (hc : Clean st)
    (h : Safe m st.frames (p :: st.pending))
    (hz : ∀ o r, p = .endOfLife o r → ∃ ob, m.obj? o = some ob ∧ ob.handles = 0 ∧ ob.live = true)
    (he : pendingStep m st p = .next m' eff) : Inv m' := by
  cases p with
  | drop act =>
    simp only [pendingStep, hc.id] at he
    split at he
    · cases he
    · cases he
      exact Safe.install (h.emit (activationEnd m act)).pendingDrop
        ⟨rfl, hc.mode, hc.holding, hc.within, hc.result⟩
  | release q w =>
    cases hr : release w m st.id q with
    | error err => simp [pendingStep, hr] at he
    | ok res =>
      obtain ⟨m₂, pend⟩ := res
      simp only [pendingStep, hr] at he
      cases he
      rw [hc.id] at hr
      exact Safe.install (st := {st with pending := pend ++ st.pending}) (h.release hr)
        ⟨hc.id, hc.mode, hc.holding, hc.within, hc.result⟩
  | endOfLife o r =>
    cases hr : endOfLife m st.id o r with
    | error err => simp [pendingStep, hr] at he
    | ok res =>
      obtain ⟨m₂, pend⟩ := res
      simp only [pendingStep, hr] at he
      cases he
      rw [hc.id] at hr
      exact Safe.install (st := {st with pending := pend ++ st.pending}) (h.life (hz o r rfl) hr)
        ⟨hc.id, hc.mode, hc.holding, hc.within, hc.result⟩


/-! ## Controls and rows -/

private theorem Safe.advance {f : Frame P} (h : Safe m (f :: fs) []) (next : P) :
    Safe m ({f with point := next} :: fs) [] := by
  refine ⟨h.running, h.one, h.solo, ?_, h.jobs, h.table, h.older, h.roots.mono
    (fun _ _ hx => hx) (fun _ hx => hx), h.below⟩
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact h.origins f List.mem_cons_self
  · exact h.origins g (List.mem_cons_of_mem _ hg)

private theorem Safe.queue (h : Safe m fs []) (rel : List (Place × (Owned → List ObjId))) :
    Safe m fs (rel.map fun (p,w) => Pending.release p w) := by
  refine ⟨h.running, h.one, h.solo, h.origins, ?_, h.table, h.older,
    h.roots.mono ?_ (fun _ hx => hx), h.below⟩
  · intro o r hr
    obtain ⟨⟨p,w⟩, _, he⟩ := List.mem_map.mp hr
    cases he
  · intro k q hq
    exact ⟨hq.1, Or.inl (hq.2.resolve_right (by simp [Owed]))⟩

private theorem bind_ok (args : List (String × Held)) (a : ActId)
    (ha : a ∈ fs.map Frame.act) (hs : Roots live fs s)
    (hb : Below n (storeHandles s)) (hw : Below n (args.flatMap fun x => x.2.handleList)) :
    let t := args.foldl (fun t (x,v) => t.setRoot (.binding a x) (some v)) s
    Roots live fs t ∧ Below n (storeHandles t) := by
  induction args generalizing s with
  | nil => exact ⟨hs, hb⟩
  | cons x args ih =>
    obtain ⟨x,v⟩ := x
    simp only [List.flatMap_cons, below_append] at hw
    refine ih (s := s.setRoot (.binding a x) (some v)) (hs.set (fun _ _ => ha)) ?_ hw.2
    exact below_set hb _ _ (fun _ he => by cases he; exact hw.1)

private theorem Safe.call (h : Safe m fs []) (g : Frame P) (hg : g.origin = [])
    (args : List (String × Held)) (hw : Below (m.counts []).creations (args.flatMap fun x => x.2.handleList)) :
    Safe {m with store := bindArgs m.store g.act args} (g :: fs) [] := by
  have act : g.act ∈ (g :: fs).map Frame.act := List.mem_cons_self
  have start : Roots (Retained m []) (g :: fs) (m.store.beginActivation g.act) := by
    refine ⟨?_, (h.roots.mono (gs := g :: fs) (live' := Retained m [])
      (fun _ _ hx => hx) (fun _ hx => List.mem_cons_of_mem _ hx)).entries⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact act
    · exact List.mem_cons_of_mem _ (h.roots.acts _ ha)
  have hargs := bind_ok args g.act act start h.below hw
  refine ⟨h.running, h.one, h.solo, ?_, h.jobs, h.table, h.older, hargs.1, hargs.2⟩
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact hg
  · exact h.origins _ hf

private theorem Safe.drop {f : Frame P} (h : Safe m (f :: fs) []) :
    Safe (m.dropActivation f.act) fs [] := by
  have tail (a : ActId) (hm : a ∈ (f :: fs).map Frame.act) (hne : a ≠ f.act) :
      a ∈ fs.map Frame.act := (List.mem_cons.mp hm).resolve_left hne
  refine ⟨h.running, h.one, h.solo, fun g hg => h.origins g (List.mem_cons_of_mem _ hg),
    h.jobs, h.table, h.older, ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨mem, ne⟩ := List.mem_filter.mp ha
    exact tail a (h.roots.acts a mem) (by simpa using ne)
  · intro r v hv
    obtain ⟨mem, ne⟩ := List.mem_filter.mp hv
    have hr := h.roots.entries r v mem
    cases r <;> try exact hr
    exact tail _ hr (by simpa using ne)
  · intro o ho
    obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp ho
    exact h.below o (List.mem_flatMap.mpr ⟨x, (List.mem_filter.mp hx).1, hm⟩)

private theorem Safe.writeResults (h : Safe m fs []) (ds : List Place) (vs : List Owned)
    (hb : Below (m.counts []).creations (vs.flatMap Owned.handles))
    (he : writePairs m [] [] (ds.zip (vs.map Held.owned)) = .ok m') : Safe m' fs [] := by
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
          · cases hw; unfold Machine.emit; split <;> rfl
          · cases hw
        exact ih (m := z) (ds := ds) (h.write (v := .owned v) hb.1 hw)
          (by rw [hc]; exact hb.2) he

private theorem control {env : Env} {st : Strand P} {f : Frame P} {ctl : Control P}
    {accs : List Access} {eff e : List Effect}
    (h : Safe m (f :: fs) []) (hc : Clean st) (hp : st.pending = [])
    (hr : ctl.realizable = true) (hb : Below (m.counts []).creations ctl.carriedHandles)
    (clear : ∀ r, ctl = .ret r → Clear m.store f.act) (recording : m.record = true)
    (bare : ctl.hostHandles env [] (m.counts []) m.store = [])
    (he : applyControl env m st f fs ctl accs eff = .next m' e) : Inv m' := by
  have origin := h.origins f List.mem_cons_self
  cases ctl
  case goto next =>
    simp only [applyControl] at he
    cases he
    apply Safe.install
    · simp only [hp]; exact h.advance next
    · exact ⟨hc.id, hc.mode, hc.holding, hc.within, hc.result⟩
  case scopeExit ends rel next =>
    simp only [applyControl, hp, List.nil_append] at he
    split at he
    · cases he
      apply Safe.install
      · apply Safe.queue
        split
        · exact h.advance next
        · rw [hc.id]; exact (h.emit _).advance next
      · exact ⟨hc.id, hc.mode, hc.holding, hc.within, hc.result⟩
    · cases he
  case call entry args dests resume =>
    simp only [applyControl, hc.id, origin] at he
    cases he
    let c := m.counts []
    let g : Frame P := {point := entry, act := ([], c.acts), dests, origin := []}
    have h1 := (h.advance resume).call g rfl args hb
    have h2 := h1.emit (bindEvents g.act args)
    apply Safe.install
    · simp only [hp]
      have h3 := h2.set_counts {c with acts := c.acts + 1} (by unfold Machine.emit; split <;> rfl)
      simp only [origin] at h3
      exact h3
    · exact ⟨rfl, hc.mode, hc.holding, hc.within, hc.result⟩
  case create k w v d next =>
    simp only [applyControl, hc.id, hc.writes, origin] at he
    split at he
    · rename_i z hz
      cases he
      apply Safe.install
      · simp only [hp]
        have h1 := (h.advance next).create v w _ hb hz
        simp only [origin] at h1
        exact h1
      · exact ⟨rfl, hc.mode, hc.holding, hc.within, hc.result⟩
    · cases he
  case ret result =>
    cases fs with
    | nil =>
      simp only [applyControl, hc.id, List.isEmpty_nil, Bool.true_and, ↓reduceIte] at he
      split at he
      · cases he
      · cases he
        exact h.finish (clear _ rfl) _
    | cons g rest =>
      have hd := (h.emit (activationEnd m f.act)).drop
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
        · simp only [hp]
          apply hd.writeResults (f.dests.map st.reached) result _ hz
          unfold Machine.emit; split <;> exact hb
        · exact ⟨rfl, hc.mode, hc.holding, hc.within, hc.result⟩
      · cases he
  case input dest next =>
    simp only [applyControl, hc.id, hc.writes, origin] at he
    split at he
    · rename_i z hz
      cases he
      have h1 := (h.advance next).write (below_bare bare) hz
      apply Safe.install
      · simp only [hp]
        have h2 := h1.set_counts { m.counts [] with inputs := (m.counts []).inputs + 1 }
          (congrArg Counts.creations (write_counts hz [])).symm
        simp only [origin] at h2
        exact h2
      · exact ⟨rfl, hc.mode, hc.holding, hc.within, hc.result⟩
    · cases he
  case host name args waits dest writes next =>
    obtain ⟨_, outcome, written, _⟩ := CountHost.host_bare bare
    have h1 : ∀ (c : Counts) (ks : List EvKind), c.creations = (m.counts []).creations →
        Safe ((m.setCounts [] c).emit [] ks) ({f with point := next} :: fs) [] :=
      fun c ks eq => ((h.advance next).set_counts c eq).emit ks
    simp only [applyControl, hc.id, hc.writes, origin] at he
    cases waits with
    | true =>
      simp only [↓reduceIte] at he
      split at he
      · cases he
      · cases he
        apply Safe.install
        · simp only [hp]
          have h2 := h1 { m.counts [] with hostCalls := (m.counts []).hostCalls + 1 }
            [.hostCall name args (m.counts []).hostCalls] rfl
          simp only [origin] at h2
          exact h2
        · exact ⟨rfl, .inr ⟨_, _, _, _, _, rfl⟩, hc.holding, hc.within, hc.result⟩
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
          · simp only [hp]
            simp only [origin] at h3
            exact h3
          · exact ⟨rfl, hc.mode, hc.holding, hc.within, hc.result⟩
        · cases he
  case endExecution name args status dest =>
    obtain ⟨done, _, _, traced⟩ := CountHost.ends_by_host recording he
    exact .inr ⟨by rw [done]; rfl, fun no => (no traced).elim⟩
  all_goals cases hr


private theorem note_fields (as : List Access) (x : Machine P) :
    (x.noteClaims as).store = x.store ∧ (x.noteClaims as).counts [] = x.counts [] := by
  induction as generalizing x with
  | nil => exact ⟨rfl, rfl⟩
  | cons a as ih =>
    unfold Machine.noteClaims at ih ⊢
    simp only [List.foldl_cons]
    rw [(ih _).1, (ih _).2]
    split <;> (try split) <;> exact ⟨rfl, rfl⟩

private theorem Safe.no_race (h : Safe m fs ps) : ¬ Race m.trace := by
  have atIndex (i : Nat) (e : Event) (he : m.trace[i]? = some e) : e.strand = [] :=
    h.solo e (List.mem_of_getElem? (by simpa using he : m.trace.toList[i]? = some e))
  have none (i j : Nat) : conflict m.trace i j = false := by
    unfold conflict
    split
    · rename_i a _ _ _ b _ _ _ hi hj
      have eq : a = b := (atIndex i _ hi).trans (atIndex j _ hj).symm
      simp [eq]
    · rfl
  simp [Race, races, none]

private theorem row {C Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
    (hseq : R.prog.sequential = true) (hr : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R)
    (owners : ∀ x, R.premises x → R.OwnersReleasedAtRows x)
    (prem : R.premises m) {s : StrandId} {st : Strand P} {f : Frame P}
    (hc : Clean st) (hp : st.pending = []) (hf : st.frames = f :: fs)
    (run : RunningFrame R.code R.env m s st f) (h : Safe m (f :: fs) [])
    {e : List Effect} (he : rowStep R.code R.env m {st with steps := st.steps + 1} = .next m' e) :
    Inv m' := by
  obtain ⟨fn, j, node, hrz⟩ := realizes_at prem.1 run
  have reach : ({st with steps := st.steps + 1} : Strand P).reach = st.reach := rfl
  unfold rowStep at he
  rw [reach] at he
  cases hx : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
  | stuck why => simp [hf, hx] at he
  | ok store evs ctl =>
    rw [hx] at hrz
    simp only [hf, hx] at he
    have perm := (hr m s st f fn j store evs ctl run node hx).1
    have hb : Below (m.counts []).creations (storeHandles store ++ ctl.carriedHandles) :=
      fun o ho => h.below o (perm.mem_iff.mp ho)
    obtain ⟨hb₁, hb₂⟩ := below_append.mp hb
    -- the row leaves each word as it was, or with a claim's value
    have roots : Roots (Retained m []) (f :: fs) store := by
      have reached := Realized.reached_of_premises prem
      obtain ⟨_, _, _, _, rf⟩ := Hold.row_facts reached run hx
      have wf := reachableWellFormed C P R.code R.env m run.1
      refine roots_row st.reach hc.writes _ h.roots hx
        (Reachability.Clean.row _ ⟨wf.2.1, activationIds_nodup run.1⟩ hx).1 fun o => ?_
      exact WordsKept.row_words reached run hx rf.point rf.body rf.hn o
    let x : Machine P := {m with store}
    have hx' : Safe x (f :: fs) [] :=
      ⟨h.running, h.one, h.solo, h.origins, h.jobs, h.table, h.older, roots, hb₁⟩
    let ks := evs.map RowEvent.toEvKind
    let y := (x.emit [] ks).noteClaims (RowEvent.accesses evs)
    have hy : Safe y (f :: fs) [] := (hx'.emit ks).claims _
    have fields : y.store = store ∧ y.counts [] = m.counts [] := by
      unfold y
      rw [(note_fields _ _).1, (note_fields _ _).2]
      unfold Machine.emit; split <;> exact ⟨rfl, rfl⟩
    have ha := (owners m prem st f fn j ⟨prem, ⟨s, run⟩, node⟩ store evs ctl hx).2
    have cc : Clean ({st with id := [], frames := f :: fs, steps := st.steps + 1} : Strand P) :=
      ⟨rfl, hc.mode, hc.holding, hc.within, hc.result⟩
    simp only [hc.id] at he
    have none_ := bare m s st f store evs ctl run hx
    rw [h.origins f List.mem_cons_self] at none_
    exact control hy cc hp (stepRealizes_realizable hseq hrz) (by rw [fields.2]; exact hb₂)
      (by rw [fields.1]; exact ha) (afterRow_record prem.2.2.2.1 [] store evs) (by rw [fields.1, fields.2]; exact none_)
      he

private theorem Inv.commit_ok {eff : List Effect} (h : Inv m) : Inv (commit m eff) := by
  rcases h with ⟨st, hs, hc, h⟩ | ⟨hd, he⟩
  · exact Or.inl ⟨st, hs, hc, h.running, h.one, h.solo, h.origins, h.jobs,
      h.table, h.older, h.roots, h.below⟩
  · exact Or.inr ⟨hd, he⟩

private theorem goto_frames {st : Strand P} {g : Frame P} {rest : List (Frame P)} (h : st.frames = g :: rest) (n : P) :
    st.goto n = { st with frames := { g with point := n } :: rest } := by
  cases st
  dsimp only at h
  subst h
  rfl

private theorem reached {C Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
    (hseq : R.prog.sequential = true) (wf : ReachableWellFormed) (agreed : ∀ x, R.Reached x → R.AgreedRun x)
    (hr : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R)
    (owners : ∀ x, R.premises x → R.OwnersReleasedAtRows x) (prem : R.premises m) : Inv m := by
  have reach := Realized.reached_of_premises prem
  obtain ⟨real, proves, _, _, _, consts, _⟩ := prem
  refine reach.invariant Inv ?_ ?_
  · let st : Strand P := {id := [], frames := [{point := Code.entry R.code, act := ([], 0), origin := []}]}
    have hc : Clean st := ⟨rfl, .inl rfl, rfl, rfl, rfl⟩
    refine Or.inl ⟨st, rfl, hc, rfl, ⟨st, rfl, hc⟩, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    all_goals try simp only [storeHandles_start]
    all_goals first
      | (intro r v hv
         obtain ⟨x, w, hx, rfl, rfl⟩ := Machine.start_root_mem hv
         show Below 0 (Held.owned w).handleList
         intro o ho
         simp [Held.handleList, Owned.handles_nil_of_releaseWork (Code.releaseWork_of_mem hx)] at ho)
      | simp [Machine.start, Machine.obj?, st, Unreceived, Below]
  · intro x y src here _ inv step
    have pathx := here.2.2.1
    cases src
    case host s =>
      obtain ⟨t, k, dest, writes, next, live, _, mem, sid, _, mode, _⟩ := HostCalls.produced_strands step
      rcases inv with ⟨t', ht, hc, h⟩ | ⟨finished, _⟩
      rotate_left
      · rw [live] at finished
        cases finished
      have eq : t = t' := by
        rw [ht] at mem
        exact List.mem_singleton.mp mem
      subst eq sid
      have reach : R.Reached x := here
      obtain ⟨ks, u, wrote, rfl⟩ := OtherRoots.produced_writes reach mem mode step
      obtain ⟨_, written, _⟩ := CountHost.waiting_bare bare reach (agreed x reach) mem mode
      rw [hc.id, hc.writes] at wrote
      have done := Safe.writes _ (h.emit ks)
        (fun w hw => written _ (List.of_mem_zip (a := w.1) (b := w.2) hw).2) wrote
      apply Inv.commit_ok
      apply Safe.install
      · exact done.mark _
      · exact ⟨hc.id, .inr ⟨_, _, _, _, _, rfl⟩, hc.holding, hc.within, hc.result⟩
    case terminate =>
      obtain ⟨status, he, _, _, _, _, _, ht⟩ := stepAt_terminate step
      have recOn := (ReleaseTrace.of_reaches (R := R) wf real pathx).1
      refine Or.inr ⟨by simp [he], ?_⟩
      intro noHost
      exact False.elim (noHost (.inl
        ⟨{ strand := [], kind := .hostTermination status, origin := [], byHost := true },
          by rw [ht recOn, Array.toList_push]; simp, status, rfl⟩))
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
    rcases inv with ⟨t, ht, hc, h⟩ | finished
    · have eq := RunShape.strand_eq ht hst
      subst t
      cases hp : st.pending with
      | cons p rest =>
        rw [stepStrand_pending hend hst comp exh hp] at hs
        rw [hp] at h
        refine pending (st := {st with steps := st.steps + 1, pending := rest})
          ⟨hc.id, hc.mode, hc.holding, hc.within, hc.result⟩ h ?_ hs
        intro o r he
        have hz := (wf C P R.code R.env x pathx).2.2.2.2.2.2 st (by simp [ht])
        exact hz o r (by rw [hp, he]; exact List.mem_cons_self)
      | nil =>
        rcases hc.mode with mode | ⟨k, dest, writes, next, produced, mode⟩
        rotate_left
        · obtain rfl : st.id = s := ExitOthers.strand_id hst
          have mem : st ∈ x.strands := List.mem_of_find?_eq_some hst
          have reach : R.Reached x := here
          obtain ⟨g, rest, frames, _⟩ := StackOrder.waitingPlaces reach mem mode
          obtain ⟨outcome, _, _⟩ := CountHost.waiting_bare bare reach (agreed x reach) mem mode
          obtain ⟨v, m₁, given, wrote, rfl⟩ := HostCalls.resume_step hend hst comp exh hp mode hs
          have none_ : v.handleList = [] := by
            rcases (HostCalls.supplied_waiting real pathx mem mode).2 with none' | some'
            · cases none'.symm.trans given
            · rw [Option.some.inj (given.symm.trans some')]
              exact outcome
          rw [hc.id, hc.writes] at wrote
          have done := (h.emit [.hostResume k]).write (below_bare none_) wrote
          rw [frames, hp] at done
          refine (congrArg (fun x => Inv (m₁.setStrand x)) (goto_frames (g := g) (rest := rest) ?_ next)).mpr ?_
          · exact frames
          change Inv _
          apply Safe.install
          · show Safe m₁ _ st.pending
            rw [hp]
            exact done.advance next
          · exact ⟨hc.id, .inl rfl, hc.holding, hc.within, hc.result⟩
        rw [stepStrand_row hend hst comp exh hp mode] at hs
        cases hf : st.frames with
        | nil => simp [rowStep, hf] at hs
        | cons f fs =>
          have premx : R.premises x := ⟨real, proves, pathx,
            (ReleaseTrace.of_reaches (R := R) wf real pathx).1, h.no_race, consts, here.2.2.2.2⟩
          rw [hp, hf] at h
          exact row hseq hr bare owners premx hc hp hf ⟨pathx, hend, hst, hp, mode, fs, hf⟩ h hs
    · simp [hend] at finished

end Terminal

/-- At a realized entry return of a sequential program, every handle has
ended if the returned status carries none. The other parts supply the return
and count facts. -/
theorem Terminal.allHandlesEnded {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
    (hseq : R.prog.sequential = true) (wf : ReachableWellFormed) (agreed : ∀ x, R.Reached x → R.AgreedRun x)
    (rows : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R)
    (owners : ∀ m, R.premises m → R.OwnersReleasedAtRows m) {m : Machine P} (prem : R.premises m)
    (trace : ReleaseTrace m) (count : HandlesCountedIn m) : AllHandlesEnded m := by
  intro ended status noHost o
  rcases Terminal.reached hseq wf agreed rows bare owners prem with ⟨_, _, _, h⟩ | ⟨_, done⟩
  · simp [h.running] at ended
  · have path := prem.2.2.1
    have unique := (wf C P R.code R.env m path).2.1
    exact trace.ended_eq o (done noHost unique count status o)

end Kernel
