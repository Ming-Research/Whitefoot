import Whitefoot.ConcurrencyLemmas
import Whitefoot.OwnProofs.Store
import Whitefoot.OwnProofs.Handles
import Whitefoot.RelProofs

/-! # Protection of frozen values and private words through their lifetimes (#1122)

The object record distinguishes an absent object from a dead object
whose value may still await release. The handle count can differ between
two executions, even when both still have a handle.
-/

namespace Kernel
namespace ObjectPlaces

variable {C P Q : Type} {m n u v : Machine P} {o : ObjId} {r : Root} {s y : StrandId}

private def Target (o : ObjId) (r : Root) := r = .frozen o ∨ r = .word o

private def life (m : Machine P) (o : ObjId) := (m.obj? o).map Obj.live

private def Frames (s : StrandId) (fs : List (Frame P)) : Prop :=
  ∀ f ∈ fs, s <+: f.origin

/-- A program release cannot consume these roots. The machine queues
their consumption only after making the object dead. -/
private def Owed (r : Root) (l : Option Bool) : Pending → Prop
  | .release p _ => r = p.root → l = some false
  | .endOfLife _ dest => ∀ p ∈ dest, r ≠ p.root

private def Thread (r : Root) (l : Option Bool) (t : Strand P) :=
  Frames t.id t.frames ∧ ∀ p ∈ t.pending, Owed r l p

private structure Valid (o : ObjId) (r : Root) (m : Machine P) : Prop where
  target : Target o r
  records : m.record = true
  bound : life m o ≠ none → o.2 < (m.counts o.1).creations
  creation : life m o ≠ none → ∃ e ∈ m.trace.toList, e.kind = .create o ∧ e.origin = o.1
  threads : ∀ t ∈ m.strands, Thread r (life m o) t

private theorem initial [Code C P] (c : C) (target : Target o r) :
    Valid o r (Machine.start c) := by
  refine ⟨target, rfl, fun h => (h rfl).elim, fun h => (h rfl).elim, ?_⟩
  simp [Machine.start, Thread, Frames]

private theorem Valid.origin (h : Valid o r m) (s : StrandId) : s <+: m.originOf s := by
  unfold Machine.originOf
  cases ht : m.strand? s with
  | none => exact ⟨[], by simp⟩
  | some t =>
    have id : t.id = s := by simpa using List.find?_some ht
    unfold Strand.origin
    rw [← id]
    split
    · rename_i f fs hf
      exact (h.threads t (List.mem_of_find?_eq_some ht)).1 f (by rw [hf]; simp)
    · exact ⟨[], by simp⟩

private theorem appendPath [Code C P] {c : C} {env : Env} {a b d : Machine P}
    (ab : Reaches c env a b) (bd : Reaches c env b d) : Reaches c env a d := by
  induction ab with
  | refl => exact bd
  | step u v w s step _ ih => exact .step u v d s step (ih bd)

private def Seen (m n : Machine P) (a : Access) : Prop :=
  ∃ e ∈ stepEvents m n, e.kind = .access a

/-- The row read its sources in this step. In particular a saved return
destination alone cannot justify a write to a word. -/
private def RowUse [Code C P] (c : C) (m n : Machine P) (s : StrandId) (r : Root) : Prop :=
  ∃ t f fs store evs ctl a, m.strand? s = some t ∧ t.mode = .run ∧ t.pending = [] ∧
    t.frames = f :: fs ∧ execRow t.reach (Code.rowAt c f.point f.act) m.store [] =
      .ok store evs ctl ∧ a ∈ RowEvent.accesses evs ∧ a.place.root = r ∧
    ∀ b ∈ RowEvent.accesses evs, Seen m n b

private structure Change [Code C P] (c : C) (o : ObjId) (r : Root)
    (m n : Machine P) (s : StrandId) : Prop where
  valid : Valid o r n
  members : ∀ z ∈ m.members, z ∈ n.members
  stays : life m o ≠ none → life n o ≠ none
  dead : life m o = some false → life n o = some false
  born : life m o = none → life n o ≠ none → o.1 = m.originOf s
  changed : m.store.root? r ≠ n.store.root? r →
    (life m o = none ∧ o.1 = m.originOf s) ∨ life n o = some false ∨
    (r = .word o ∧ RowUse c m n s r)
  write : ∀ t, m.strand? s = some t → t.mode = .run → ∀ a, Seen m n a →
    a.place.root = r → a.kind = .write →
      (o = (m.originOf s, (m.counts (m.originOf s)).creations)) ∨ RowUse c m n s r

private def StepLaw [Code C P] (c : C) :=
  ∀ {env : Env} {m n : Machine P} {s : StrandId} {o : ObjId} {r : Root},
    Valid o r m → stepBy c env m s = some n → Change c o r m n s

/-! ## Operations on the store and trace -/

private theorem Target.binding (h : Target o r) (act : ActId) (name : String) :
    r ≠ .binding act name := by
  rcases h with rfl | rfl <;> simp

private theorem Target.identity {k : ObjKind} {x : ObjId} (h : Target o r)
    (eq : r = k.root x) : o = x := by
  subst r
  cases k <;> simp [Target, ObjKind.root] at h <;> exact h.symm

private theorem Target.other {a : Access} {hs : List ObjId} (h : Target o r)
    (ok : a.admitted hs = true) (write : a.kind ≠ .read) (plain : a.claim = false) :
    r ≠ a.place.root := by
  rintro rfl
  rcases h with root | root <;> simp [Access.admitted, root, write, plain] at ok

private theorem putOther {p : Place} {w : Option Held} {a b : Store}
    (put : a.put p w = some b) (ne : r ≠ p.root) : b.root? r = a.root? r := by
  unfold Store.put at put
  split at put
  · cases put
    exact Store.root?_setRoot_other _ _ ne
  · split at put <;> try contradiction
    all_goals
      obtain ⟨_, _, rfl⟩ := rel_map_some put
      exact Store.root?_setRoot_other _ _ ne

private theorem dropRoot (h : Target o r) (a : Store) (act : ActId) :
    (a.dropActivation act).root? r = a.root? r := by
  unfold Store.dropActivation Store.root?
  simp only
  congr 1
  apply own_find?_filter_of_keeps
  intro x hx
  rw [beq_iff_eq.mp hx]
  rcases h with rfl | rfl <;> rfl

private theorem dropRoots (h : Target o r) (a : Store) (acts : List ActId) :
    (acts.foldl Store.dropActivation a).root? r = a.root? r := by
  induction acts generalizing a with
  | nil => rfl
  | cons act rest ih => exact (ih _).trans (dropRoot h a act)

private theorem bindRoot (h : Target o r) (a : Store) (act : ActId) (args : List (String × Held)) :
    (bindArgs a act args).root? r = a.root? r := by
  suffices ∀ b : Store,
      (args.foldl (fun s (n, v) => s.setRoot (.binding act n) (some v)) b).root? r =
        b.root? r from this (a.beginActivation act)
  induction args with
  | nil => exact fun _ => rfl
  | cons x xs ih =>
    intro b
    rw [List.foldl_cons, ih]
    exact Store.root?_setRoot_other _ _ (h.binding _ _)

private theorem lifeUpdate {x : ObjId} {ob : Obj} (lookup : m.obj? x = some ob)
    (v : Obj) (q : ObjId) :
    life (m.setObj x v) q = if q = x then some v.live else life m q := by
  have h : (m.setObj x v).obj? q =
      (m.obj? q).map (fun w => if q = x then v else w) :=
    ReleaseTrace.lookup_set m.objects x q v
  unfold life
  rw [h]
  by_cases eq : q = x
  · subst q
    simp [lookup]
  · simp [eq]

private theorem sameLife {x : ObjId} {ob : Obj} (lookup : m.obj? x = some ob)
    (v : Obj) (same : v.live = ob.live) (q : ObjId) :
    life (m.setObj x v) q = life m q := by
  rw [lifeUpdate lookup]
  split
  · subst q
    simp [life, lookup, same]
  · rfl

private theorem countsSet (m : Machine P) (x : StrandId) (c : Counts) (z : StrandId) :
    (m.setCounts x c).counts z = if z = x then c else m.counts z := by
  by_cases eq : z = x
  · subst z
    simp [Machine.counts, Machine.setCounts]
  · have kept := own_find?_filter_of_keeps (fun e : StrandId × Counts => e.1 != x)
      (fun e => e.1 == z) (fun e he => own_bne_of_ne (fun h => eq ((beq_iff_eq.mp he).symm.trans h)))
      m.origins
    simp [Machine.counts, Machine.setCounts, eq, Ne.symm eq, kept]

private def NoWrite (r : Root) (k : EvKind) :=
  ∀ a : Access, k = .access a → a.place.root = r → a.kind ≠ .write

/-- The trace keeps its old events, and has no further plain or claiming
write to this root. Consumptions are accounted for by the lifetime. -/
private def Log (r : Root) (m n : Machine P) :=
  ∃ es, n.trace.toList = m.trace.toList ++ es ∧ ∀ e ∈ es, NoWrite r e.kind

private theorem Log.refl (m : Machine P) : Log r m m :=
  ⟨[], by simp, by simp⟩

private theorem Log.trans (a : Log r m n) (b : Log r n v) : Log r m v := by
  obtain ⟨xs, ex, hx⟩ := a
  obtain ⟨ys, ey, hy⟩ := b
  refine ⟨xs ++ ys, by rw [ey, ex, List.append_assoc], ?_⟩
  intro e he
  exact (List.mem_append.mp he).elim (hx e) (hy e)

private theorem Log.keeps (a : Log r m n) {e : Event} (h : e ∈ m.trace.toList) :
    e ∈ n.trace.toList := by
  obtain ⟨es, eq, _⟩ := a
  rw [eq]
  exact List.mem_append_left _ h

private theorem Log.emit (s : StrandId) {ks : List EvKind} (safe : ∀ k ∈ ks, NoWrite r k) :
    Log r m (m.emit s ks) := by
  unfold Machine.emit
  split
  · refine ⟨ks.map (fun k => (⟨s, k, m.originOf s⟩ : Event)), by simp, ?_⟩
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    exact safe _ hk
  · exact .refl _

private theorem noWriteAt {a : Access} (ne : r ≠ a.place.root) :
    NoWrite r (.access a) := by
  intro b eq root
  cases eq
  exact (ne root.symm).elim

private theorem noBindings (act : ActId) (args : List (String × Held)) :
    ∀ k ∈ bindEvents act args, NoWrite r k := by
  intro k hk
  obtain ⟨⟨name, h⟩, _, eq⟩ := List.mem_filterMap.mp hk
  obtain ⟨ts, _, rfl⟩ := rel_map_some eq
  intro _ he
  cases he

private theorem noEnds (a : Store) (act : ActId) :
    ∀ k ∈ activationEnd a act, NoWrite r k := by
  unfold activationEnd
  split <;> simp [NoWrite]

/-- Changes that preserve the observation of a single root, including
frame changes and steps affecting the count of outstanding handles. -/
private structure Quiet (o : ObjId) (r : Root) (m n : Machine P) : Prop where
  root : n.store.root? r = m.store.root? r
  live : life n o = life m o
  count : (n.counts o.1).creations = (m.counts o.1).creations
  record : n.record = m.record
  log : Log r m n
  members : ∀ z ∈ m.members, z ∈ n.members
  threads : ∀ t ∈ n.strands, t ∈ m.strands ∨ Thread r (life n o) t

private theorem Quiet.refl (m : Machine P) : Quiet o r m m :=
  ⟨rfl, rfl, rfl, rfl, .refl _, fun _ h => h, fun _ h => .inl h⟩

private theorem Quiet.trans (a : Quiet o r m n) (b : Quiet o r n v) : Quiet o r m v := by
  refine ⟨b.root.trans a.root, b.live.trans a.live, b.count.trans a.count,
    b.record.trans a.record, a.log.trans b.log, fun z hz => b.members z (a.members z hz), ?_⟩
  intro t ht
  rcases b.threads t ht with prev | new
  · rw [b.live]
    exact a.threads t prev
  · exact .inr new

private theorem Quiet.valid (h : Quiet o r m n) (good : Valid o r m) : Valid o r n := by
  refine ⟨good.target, h.record.trans good.records, ?_, ?_, ?_⟩
  · rw [h.count, h.live]
    exact good.bound
  · rw [h.live]
    intro present
    obtain ⟨e, he, eq⟩ := good.creation present
    exact ⟨e, h.log.keeps he, eq⟩
  · intro t ht
    rcases h.threads t ht with old | new
    · rw [h.live]
      exact good.threads t old
    · exact new

private theorem Quiet.emit (s : StrandId) {ks : List EvKind} (safe : ∀ k ∈ ks, NoWrite r k) :
    Quiet o r m (m.emit s ks) := by
  have log := Log.emit (m := m) s safe
  cases eq : m.record <;> simp only [Machine.emit, eq, Bool.false_eq_true, ↓reduceIte] at log ⊢
  all_goals exact ⟨rfl, rfl, rfl, rfl, log, fun _ h => h, fun _ h => .inl h⟩

private theorem Quiet.store (b : Store) (eq : b.root? r = m.store.root? r) :
    Quiet o r m {m with store := b} :=
  ⟨eq, rfl, rfl, rfl, ⟨[], by simp, by simp⟩, fun _ h => h, fun _ h => .inl h⟩

private theorem Quiet.update {x : ObjId} {ob : Obj} (lookup : m.obj? x = some ob)
    (v : Obj) (same : v.live = ob.live) : Quiet o r m (m.setObj x v) :=
  ⟨rfl, sameLife lookup v same o, rfl, rfl, ⟨[], by simp [Machine.setObj], by simp⟩,
    fun _ h => h, fun _ h => .inl h⟩

private theorem Quiet.counts (x : StrandId) (c : Counts)
    (same : c.creations = (m.counts x).creations) : Quiet o r m (m.setCounts x c) := by
  refine ⟨rfl, rfl, ?_, rfl, ⟨[], by simp [Machine.setCounts], by simp⟩,
    fun _ h => h, fun _ h => .inl h⟩
  rw [countsSet]
  split
  · rename_i eq
    rw [eq]
    exact same
  · rfl

private theorem Quiet.strand (t : Strand P) (good : Thread r (life m o) t) :
    Quiet o r m (m.setStrand t) := by
  refine ⟨rfl, rfl, rfl, rfl, ⟨[], by simp [Machine.setStrand], by simp⟩,
    fun _ h => h, ?_⟩
  intro x hx
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  split
  · exact .inr good
  · exact .inl hu

private theorem Quiet.write {hs : List ObjId} {p : Place} {w : Held}
    (target : Target o r) (h : lifecycleWrite m s hs p w = .ok n) : Quiet o r m n := by
  unfold lifecycleWrite at h
  split at h <;> try contradiction
  rename_i store ok put
  cases h
  have ne : r ≠ p.root := target.other (Bool.and_eq_true_iff.mp ok).2
    (by decide) rfl
  apply (Quiet.store store (putOther put ne)).trans
  apply Quiet.emit
  unfold EvKind.ofWrite RowEvent.ofWrite
  split <;> simp [NoWrite, Ne.symm ne]

private theorem Quiet.share {hs : List ObjId} {x : ObjId} {dest : Place}
    (target : Target o r) (h : Kernel.share m s hs x dest = .ok n) : Quiet o r m n := by
  unfold Kernel.share at h
  split at h <;> try contradiction
  rename_i ob ho
  split at h <;> try contradiction
  exact (Quiet.update ho {ob with handles := ob.handles + 1} rfl).trans
    ((Quiet.emit s (ks := [.share x]) (by simp [NoWrite])).trans (Quiet.write target h))

private theorem Quiet.beginAtomic {x : ObjId} (h : beginStatement m s x = .ok n) :
    Quiet o r m n := by
  unfold beginStatement at h
  split at h <;> try contradiction
  rename_i ob ho
  split at h <;> try contradiction
  cases h
  exact (Quiet.update ho {ob with handles := ob.handles + 1} rfl).trans
    (Quiet.emit s (by simp [NoWrite]))

private def Queue (r : Root) (l : Option Bool) (ps : List Pending) :=
  ∀ p ∈ ps, Owed r l p

private theorem Queue.append {l : Option Bool} {as bs : List Pending}
    (a : Queue r l as) (b : Queue r l bs) : Queue r l (as ++ bs) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (a p) (b p)

private theorem endOne {x : ObjId} {dest : Option Place} {ps : List Pending}
    (receive : ∀ p ∈ dest, r ≠ p.root) (h : endHandle m s x dest = .ok (n, ps)) :
    Quiet o r m n ∧ ∀ l, Queue r l ps := by
  unfold endHandle at h
  split at h <;> try contradiction
  rename_i ob ho
  split at h <;> try contradiction
  have keep : Quiet o r m
      ((m.setObj x { ob with handles := ob.handles - 1, ended := ob.ended + 1 }).emit s [.handleEnd x]) :=
    (Quiet.update ho _ rfl).trans (Quiet.emit s (by simp [NoWrite]))
  split at h <;> cases h
  · refine ⟨keep, ?_⟩
    intro l p hp
    simp only [List.mem_singleton] at hp
    subst p
    unfold Owed
    split
    · exact receive
    · simp
  · exact ⟨keep, by simp [Queue]⟩

private theorem endMany {xs : List ObjId} {ps : List Pending}
    (h : endHandles m s xs = .ok (n, ps)) :
    Quiet o r m n ∧ ∀ l, Queue r l ps := by
  induction xs generalizing m ps with
  | nil =>
    simp only [endHandles, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨.refl _, by simp [Queue]⟩
  | cons x xs ih =>
    rw [endHandles] at h
    split at h <;> try contradiction
    rename_i u a ha
    split at h <;> try contradiction
    rename_i v b hb
    cases h
    obtain ⟨keep, qa⟩ := endOne (o := o) (r := r) (by simp) ha
    obtain ⟨rest, qb⟩ := ih hb
    exact ⟨keep.trans rest, fun l => (qa l).append (qb l)⟩

private theorem endAtomic {xs : List ObjId} {ps : List Pending}
    (h : completeStatement m s xs = .ok (n, ps)) :
    Quiet o r m n ∧ ∀ l, Queue r l ps := by
  induction xs generalizing m ps with
  | nil =>
    simp only [completeStatement, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨.refl _, by simp [Queue]⟩
  | cons x xs ih =>
    rw [completeStatement] at h
    split at h <;> try contradiction
    rename_i u a ha
    split at h <;> try contradiction
    rename_i v b hb
    cases h
    obtain ⟨keep, qa⟩ := endOne (o := o) (r := r) (by simp) ha
    obtain ⟨rest, qb⟩ := ih hb
    exact ⟨(Quiet.emit s (by simp [NoWrite])).trans (keep.trans rest),
      fun l => (qa l).append (qb l)⟩

private theorem closed {handle dest : Place} {hs : List ObjId} {ps : List Pending}
    (target : Target o r) (h : close m s hs handle dest = .ok (n, ps)) :
    Quiet o r m n ∧ ∀ l, Queue r l ps := by
  unfold close at h
  split at h <;> try contradiction
  rename_i x store ok adm get put
  have handleNe : r ≠ handle.root :=
    target.other (Bool.and_eq_true_iff.mp ok).2 (by decide) rfl
  have destNe : r ≠ dest.root := target.other adm (by decide) rfl
  obtain ⟨keep, owed⟩ := endOne (o := o) (r := r) (by simpa using destNe) h
  exact ⟨(Quiet.store store (putOther put handleNe)).trans
    ((Quiet.emit s (by simp [NoWrite])).trans keep), owed⟩

private theorem Quiet.reduce {reach : StrandReach} {acts : List ActId} {i : Nat}
    {cells : List Cell} (target : Target o r)
    (h : reduceCells m s reach acts i cells = .ok n) : Quiet o r m n := by
  induction cells generalizing m i with
  | nil => simp only [reduceCells, Except.ok.injEq] at h; subst n; exact .refl _
  | cons cl cells ih =>
    rw [reduceCells] at h
    split at h <;> try contradiction
    rename_i u hu
    refine Quiet.trans ?_ (ih h)
    have copies : ∀ k ∈ acts.map (fun a => EvKind.access {kind := .read, place := copyPlace a i}),
        NoWrite r k := by
      intro k hk
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hk
      simp [NoWrite]
    unfold reduceCell at hu
    split at hu
    · split at hu <;> try contradiction
      split at hu <;> try contradiction
      refine Quiet.trans (Quiet.emit s ?_) (Quiet.write target hu)
      intro k hk
      rcases List.mem_cons.mp hk with rfl | rest
      · simp [NoWrite]
      · exact copies k rest
    · split at hu
      · exact (Quiet.emit s copies).trans (Quiet.write target hu)
      · cases hu
        exact Quiet.emit s copies

private theorem Quiet.results {reach : StrandReach} {ids : List StrandId}
    (target : Target o r) (h : joinResults m s reach ids = .ok n) : Quiet o r m n := by
  induction ids generalizing m with
  | nil => simp only [joinResults, Except.ok.injEq] at h; subst n; exact .refl _
  | cons id rest ih =>
    rw [joinResults] at h
    split at h <;> try exact ih h
    split at h <;> try contradiction
    · split at h <;> try contradiction
      rename_i u hu
      exact (Quiet.write target hu).trans (ih h)
    · exact ih h

private theorem Quiet.member (target : Target o r) (id : StrandId) (key : MemberKey)
    (act : ActId) (args : List (String × Held)) (added : List (Strand P))
    (good : ∀ t ∈ added, Thread r (life m o) t) :
    Quiet o r m {m with store := bindArgs m.store act args, strands := m.strands ++ added,
      members := m.members ++ [(id, key)]} := by
  refine ⟨bindRoot target _ _ _, rfl, rfl, rfl, ⟨[], by simp, by simp⟩,
    fun _ h => List.mem_append_left _ h, ?_⟩
  intro t ht
  rcases List.mem_append.mp ht with old | fresh
  · exact .inl old
  · exact .inr (good t fresh)

private theorem starts (target : Target o r) (s x : StrandId) (site : Nat) (cells : List Cell)
    (reach : StrandReach) (i : Nat) (entries : List (P × List (String × Held))) :
    Quiet o r m (startMembers m s x site cells reach i entries).1 := by
  induction entries generalizing m i with
  | nil => exact .refl _
  | cons pair more ih =>
    obtain ⟨entry, args⟩ := pair
    rw [startMembers]
    refine Quiet.trans ?_ (ih (i + 1))
    refine Quiet.trans ?_ (Quiet.emit s ?_)
    · refine Quiet.trans ?_ (Quiet.counts x _ rfl)
      apply Quiet.member target
      simp [Thread, Frames]
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | bind
      · simp [NoWrite]
      · exact noBindings _ _ k bind

private theorem inOrder (target : Target o r) (x : StrandId) (site i : Nat)
    (entries : List (P × List (String × Held))) (pre : s <+: x) :
    Quiet o r m (inOrderMembers m x site i entries).1 ∧
    Frames s (inOrderMembers m x site i entries).2 := by
  induction entries generalizing m i with
  | nil => exact ⟨.refl _, by simp [inOrderMembers, Frames]⟩
  | cons pair more ih =>
    obtain ⟨entry, args⟩ := pair
    let child := x ++ [(m.counts x).started]
    let key : MemberKey := {origin := x, site, index := i, taken := false}
    let u := ({m with store := bindArgs m.store (child, 0) args,
      members := m.members ++ [(child, key)]} : Machine P)
    have first : Quiet o r m u := by
      refine ⟨bindRoot target _ _ _, rfl, rfl, rfl, ⟨[], by simp [u], by simp⟩,
        fun _ h => List.mem_append_left _ h, fun _ h => .inl h⟩
    obtain ⟨tail, frames⟩ := ih (m := u.setCounts x
      {m.counts x with started := (m.counts x).started + 1}) (i + 1)
    rw [inOrderMembers]
    refine ⟨first.trans ((Quiet.counts x _ rfl).trans tail), ?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl | prev
    · obtain ⟨suffix, he⟩ := pre
      exact ⟨suffix ++ [(m.counts x).started], by rw [← List.append_assoc, he]⟩
    · exact frames f prev

private theorem Quiet.child (target : Target o r) (act : ActId)
    (args : List (String × Held)) (t : Strand P) (good : Thread r (life m o) t) :
    Quiet o r m {m with store := bindArgs m.store act args, strands := m.strands ++ [t]} := by
  refine ⟨bindRoot target _ _ _, rfl, rfl, rfl, ⟨[], by simp, by simp⟩,
    fun _ h => h, ?_⟩
  intro w hw
  rcases List.mem_append.mp hw with old | added
  · exact .inl old
  · rw [List.mem_singleton.mp added]
    exact .inr good

/-- Only a claim can change the protected root during a row. The
accumulator in execRow retains the access also when the row continues. -/
private theorem rowChanges (target : Target o r) (reach : StrandReach) (row : Row P)
    {a b : Store} {acc evs : List RowEvent} {ctl : Control P}
    (run : execRow reach row a acc = .ok b evs ctl) (diff : a.root? r ≠ b.root? r) :
    r = .word o ∧ ∃ x ∈ RowEvent.accesses evs, x.place.root = r := by
  induction row generalizing a acc with
  | outside => simp [execRow] at run
  | finish => simp only [execRow, RowResult.ok.injEq] at run; exact (diff (by rw [run.1])).elim
  | read p k ih =>
    rw [execRow] at run
    split at run <;> try contradiction
    exact ih _ run diff
  | consume p k mark ih =>
    rw [execRow] at run
    split at run <;> try contradiction
    rename_i h store ok _ put
    have eq := putOther put (target.other (Bool.and_eq_true_iff.mp ok).2 (by decide) rfl)
    exact ih _ run (fun same => diff (eq.symm.trans same))
  | write p w next ih =>
    rw [execRow] at run
    split at run <;> try contradiction
    rename_i store ok put
    have eq := putOther put (target.other (Bool.and_eq_true_iff.mp ok).2 (by decide) rfl)
    exact ih run (fun same => diff (eq.symm.trans same))
  | claim p update k ih =>
    rw [execRow] at run
    split at run <;> try contradiction
    rename_i old ok _
    split at run
    · exact ih _ run diff
    · split at run <;> try contradiction
      rename_i store put
      by_cases atRoot : r = (p.redirectBy reach.redirect).root
      · have word : r = .word o := by
          rcases target with frozen | word
          · simp [Access.defined, Access.admitted, ← atRoot, frozen] at ok
          · exact word
        obtain ⟨more, eq⟩ := own_execRow_extends reach (k old) _ _ _ _ _ run
        refine ⟨word, ⟨.write, p.redirectBy reach.redirect, true, false⟩, ?_, atRoot.symm⟩
        rw [eq]
        simp [RowEvent.accesses]
      · exact ih _ run (fun eq => diff ((putOther put atRoot).symm.trans eq))

private theorem noted (accs : List Access) :
    Quiet o r m (m.noteClaims accs) ∧ (m.noteClaims accs).trace = m.trace ∧
    (m.noteClaims accs).strands = m.strands ∧ (m.noteClaims accs).origins = m.origins := by
  induction accs generalizing m with
  | nil => exact ⟨.refl _, rfl, rfl, rfl⟩
  | cons a rest ih =>
    simp only [Machine.noteClaims, List.foldl_cons] at ih ⊢
    split
    · split
      · rename_i x _ _ ob ho
        obtain ⟨keep, eq⟩ := ih (m := m.setObj x {ob with claims := ob.claims + 1})
        exact ⟨(Quiet.update ho _ rfl).trans keep, eq⟩
      · exact ih
    · exact ih


private theorem part_handles {ps : Parts} {i : Nat} {v : Owned} {o : ObjId}
    (get : ps.get? i = some (some v)) (has : o ∈ v.handles) : o ∈ ps.handles := by
  induction i generalizing ps with
  | zero =>
    cases ps <;> simp [Parts.get?] at get
    subst v
    exact List.mem_append_left _ has
  | succ i ih =>
    cases ps with
    | nil => simp [Parts.get?] at get
    | vacant r => exact ih (ps := r) get
    | full w r => exact List.mem_append_right _ (ih (ps := r) get)

private theorem path_handles {v h : Owned} {l : Path} {o : ObjId}
    (get : v.at? l = some h) (has : o ∈ h.handles) : o ∈ v.handles := by
  induction l generalizing v with
  | nil => simp [Owned.at?] at get; exact get.symm ▸ has
  | cons i l ih =>
    cases v <;> simp only [Owned.at?] at get <;> try contradiction
    split at get <;> try contradiction
    rename_i a ha
    exact part_handles ha (ih get)

private theorem stored {store : Store} {p : Place} {h : Held}
    (get : store.get? p = some h) (has : o ∈ h.handleList) :
    ∃ w, (p.root, w) ∈ store.roots ∧ o ∈ w.handleList := by
  cases h with
  | ref | range => simp [Held.handleList] at has
  | owned v =>
    obtain ⟨w, root, atPath⟩ := rel_get?_owned get
    unfold Store.root? at root
    obtain ⟨entry, found, val⟩ := rel_map_some root
    have key : entry.1 = p.root := by simpa using List.find?_some found
    refine ⟨.owned w, ?_, path_handles atPath has⟩
    rw [← key, ← val]
    exact List.mem_of_find?_eq_some found

private theorem storedLive {t : Strand P} {p : Place} {h : Held}
    (res : MemberResources m t) (get : m.store.get? p = some h) (has : o ∈ h.handleList) :
    life m o = some true := by
  obtain ⟨w, entry, contains⟩ := stored get has
  obtain ⟨ob, ho, hl⟩ := res.1 _ entry o contains
  simp [life, ho, hl]

private theorem agreesRoot {p : Place} {a b : Store} (target : Target o p.root)
    (eq : a.root? p.root = b.root? p.root) : PlaceAgrees a b p := by
  have get : ∀ path, a.get? ⟨p.root, path⟩ = b.get? ⟨p.root, path⟩ := by
    intro path
    simp only [Store.get?, eq]
  constructor
  · have existsEq : a.rootExists p.root = b.rootExists p.root := by
      rcases target with h | h <;> simp [h, Store.rootExists]
    simp only [Store.placeExists, Store.holds, existsEq, get]
  · rintro ⟨root, path⟩ cover
    have he : root = p.root := beq_iff_eq.mp (Bool.and_eq_true_iff.mp cover).1
    subst root
    exact get path

private theorem readAt {a b : Store} {p : Place} (eq : PlaceAgrees a b p) :
    a.get? p = b.get? p :=
  eq.2 p (by simp [Place.covers])

private theorem selectedAny {store : Store} {t : Strand P} {f : Frame P} {src : Place → Prop}
    (sel : SelectsHandle store t f src o) : SelectsHandle store t f (fun _ => True) o := by
  induction sel with
  | selected _ loc get has root => exact .selected trivial loc get has root
  | frozen _ _ root get has ih => exact .frozen ih trivial root get has

private theorem chain {t : Strand P} {f : Frame P} {src : Place → Prop} {os : List ObjId}
    (closed : m.handlesConfined y os = true)
    (apart : ¬ y <+: t.id)
    (mem : t ∈ m.strands)
    (noRead : ∀ p, src p → ∀ act label, p.root = .binding act label → ¬ y <+: act.1)
    (sel : SelectsHandle m.store t f src o) (listed : o ∈ os) : False := by
  unfold Machine.handlesConfined at closed
  induction sel with
  | @selected p h x source _ get has root =>
    obtain ⟨w, entry, contains⟩ := stored get has
    have info := List.all_eq_true.mp closed x listed
    simp only [Bool.and_eq_true_iff] at info
    have fromRoot := List.all_eq_true.mp info.1.1.2 (p.root, w) entry
    rcases root with ⟨act, label, atBind⟩ | ⟨obj, atState, held⟩
    · apply noRead p source act label atBind
      simpa [contains, atBind, ownRootB, List.isPrefixOf_iff_prefix] using fromRoot
    · have inside : obj ∈ os := by simpa [contains, atState] using fromRoot
      have container := List.all_eq_true.mp closed obj inside
      simp only [Bool.and_eq_true_iff] at container
      have localOnly := List.all_eq_true.mp container.1.2 t mem
      simp [held, List.isPrefixOf_iff_prefix, apart] at localOnly
  | @frozen obj p h x _ source root get has ih =>
    obtain ⟨w, entry, contains⟩ := stored get has
    have info := List.all_eq_true.mp closed x listed
    simp only [Bool.and_eq_true_iff] at info
    have fromRoot := List.all_eq_true.mp info.1.1.2 (p.root, w) entry
    apply ih
    simpa [contains, root] using fromRoot

private theorem widenSelection {t : Strand P} {f : Frame P} {src dst : Place → Prop}
    (widen : ∀ p, src p → dst p) (sel : SelectsHandle m.store t f src o) :
    SelectsHandle m.store t f dst o := by
  induction sel with
  | selected src loc get has root => exact .selected (widen _ src) loc get has root
  | frozen _ src root get has ih => exact .frozen ih (widen _ src) root get has

private theorem selectAt {t : Strand P} {f : Frame P} {evs : List RowEvent}
    {a : Access} {words : List Place}
    (sources : HandleSources m t f (RowEvent.accesses evs) words)
    (access : a ∈ RowEvent.accesses evs) (target : Target o a.place.root) :
    SelectsHandle m.store t f (ReadIn (RowEvent.accesses evs)) o ∧
      m.liveRoot o a.place.root = true := by
  obtain ⟨prior, rest, eq⟩ := List.append_of_mem access
  have hs := sources.1 prior a rest eq
  have h : SelectsHandle m.store t f (ReadIn prior) o ∧ m.liveRoot o a.place.root = true := by
    rcases target with root | root <;> simpa [HandleSource, root] using hs
  refine ⟨?_, h.2⟩
  have widen : ∀ p, ReadIn prior p → ReadIn (RowEvent.accesses evs) p := by
    intro p hp
    rw [eq]
    exact List.mem_append_left _ hp
  exact widenSelection widen h.1

private theorem present (live : m.liveRoot o r = true) : life m o ≠ none := by
  cases h : m.obj? o <;> simp [life, Machine.liveRoot, h] at *

variable [Code C P] {c : C} {env : Env} {start : Machine P} {k : MemberKey} {st : Strand P}
  {J : Judges Q} {V : Views Q} {den : Denotes Q} {T : Place → Owned → Prop}

private theorem unbarred (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st) :
    ((V k.origin k.site).member k.index).barred J = false := by
  obtain ⟨b, launch, _, fromOrigin, site, _, hi, _⟩ := hist.launch
  rw [site, fromOrigin]
  exact MemberSite.unbarred launch facts.faithful.sites facts.permitted hi

private theorem noClaim (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st) (ok : Valid o (.word o) u)
    (path : Reaches c env start u) (step : stepBy c env u s = some v)
    (rest : Reaches c env v m) (outside : ¬ y <+: u.originOf s)
    (member : (y, k) ∈ u.members) (own : y <+: o.1)
    (use : RowUse c u v s (.word o)) : False := by
  obtain ⟨t, f, fs, store, evs, ctl, a, lookup, run, pending, frames, row, access, root, seen⟩ := use
  obtain ⟨_, _, before, launch, _⟩ := hist.birth
  have toU := appendPath (before.tail launch) path
  have taken : StepTaken c env m u s := ⟨toU, v, step, rest⟩
  have mem : t ∈ u.strands := List.mem_of_find?_eq_some lookup
  have id : t.id = s := by simpa using List.find?_some lookup
  have sources := facts.faithful.stayLocal.1 u t f fs store evs ctl (id.symm ▸ taken)
    mem run pending frames row
  obtain ⟨sel, live⟩ := selectAt sources.2.2.1 access (Or.inr root : Target o a.place.root)
  obtain ⟨e, recd, kind, origin⟩ := ok.creation (present live)
  have calls := facts.faithful.sites.2.2 u ⟨toU, .step _ _ _ _ step rest⟩
  unfold wordCallsIn at calls
  have atCreation := List.all_eq_true.mp calls e recd
  have word : (u.obj? o).any (·.kind == .word) = true := by
    rw [root] at live
    cases ho : u.obj? o with
    | none => simp [Machine.liveRoot, ho] at live
    | some ob => cases hk : ob.kind <;> simp [Machine.liveRoot, ho, hk, ObjKind.root] at *
  simp only [kind, word, Bool.not_true, Bool.false_or] at atCreation
  have atMember := List.all_eq_true.mp atCreation (y, k) member
  have free : J.reachesWord ((V k.origin k.site).member k.index).calls = false := by
    have unbar := unbarred facts hist
    cases h : J.reachesWord ((V k.origin k.site).member k.index).calls with
    | false => rfl
    | true => simp [Member.barred, h] at unbar
  have priv : u.privateWord y (.word o) = true := by
    have pref : y.isPrefixOf e.origin = true :=
      List.isPrefixOf_iff_prefix.mpr (by rw [origin]; exact own)
    simpa [pref, free] using atMember
  simp only [Machine.privateWord, Bool.and_eq_true_iff, List.contains_iff_mem] at priv
  have other : ¬ y <+: t.id := by
    rw [id]
    rintro ⟨xs, hs⟩
    obtain ⟨ys, hy⟩ := ok.origin s
    exact outside ⟨xs ++ ys, by rw [← List.append_assoc, hs, hy]⟩
  apply chain priv.2 other mem _ sel priv.1.2
  intro p src act label atBind inside
  obtain ⟨ev, he, heq⟩ := seen { kind := .read, place := p } src
  have na := ((hist.outside u v s path step rest outside).2 act inside).2 ev he _ heq label
  simp [Place.overlaps, Place.covers, Place.binding, atBind] at na

private theorem along (law : StepLaw c) (ok : Valid o r u) (path : Reaches c env u v) :
    Valid o r v ∧ (∀ z ∈ u.members, z ∈ v.members) ∧
    (life u o ≠ none → life v o ≠ none) ∧
    (life u o = some false → life v o = some false) := by
  induction path with
  | refl => exact ⟨ok, fun _ h => h, id, id⟩
  | step m n v s step _ ih =>
    have ch := law ok step
    obtain ⟨valid, members, stays, dead⟩ := ih ch.valid
    exact ⟨valid, fun z hz => members z (ch.members z hz), stays ∘ ch.stays, dead ∘ ch.dead⟩

private theorem solo (law : StepLaw c) (ok : Valid o r start)
    (path : StepsAlone c env.solo y (fun _ => True) start n) :
    Valid o r n ∧ (life n o ≠ none → life start o ≠ none ∨ y <+: o.1) := by
  induction path with
  | refl => exact ⟨ok, Or.inl⟩
  | step u v w _ step _ ih =>
    have ch := law ok step
    obtain ⟨valid, back⟩ := ih ch.valid
    refine ⟨valid, fun present => ?_⟩
    rcases back present with earlier | own
    · by_cases absent : life u o = none
      · right
        rw [ch.born absent earlier]
        exact ok.origin y
      · exact .inl absent
    · exact .inr own

private theorem launchValid (law : StepLaw c) (hist : MemberHistory c env start m y k st)
    (target : Target o r) : Valid o r start := by
  obtain ⟨_, _, path, step, _⟩ := hist.birth
  exact (along law (initial c target) (path.tail step)).1

/-- Even a creation in the isolated next step is a prospective access.
For that case the actual endpoint still has no record of this object. -/
private theorem protect (law : StepLaw c) (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st)
    {p : Place} (target : Target o p.root)
    (source : life start o ≠ none ∨ y <+: o.1)
    (endLife : life m o ≠ some false)
    (word : p.root = .word o → y <+: o.1) :
    OutsidePreserves c env start m y p := by
  intro u v s path step rest outside
  obtain ⟨ok, members, stays, _⟩ := along law (launchValid law hist target) path
  have ch := law ok step
  apply agreesRoot target
  apply Classical.byContradiction
  intro diff
  rcases ch.changed diff with ⟨absent, origin⟩ | death | ⟨root, row⟩
  · rcases source with prior | own
    · exact stays prior absent
    · exact outside (origin ▸ own)
  · exact endLife ((along law ch.valid rest).2.2.2 death)
  · obtain ⟨_, _, _, _, _, _, member, _⟩ := hist.birth
    have good : Valid o (.word o) u := root ▸ ok
    exact noClaim facts hist good path step rest outside (members _ member) (word root) (root ▸ row)

private theorem fresh (law : StepLaw c) (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st)
    (pos : MemberPosition c env m y k st start n) {p : Place} (target : Target o p.root)
    (own : y <+: o.1) (index : o.2 = (n.counts o.1).creations) :
    OutsidePreserves c env start m y p := by
  apply protect law facts hist target (.inr own) _ (fun _ => own)
  intro dead
  have ok := (along law (initial c target) facts.reached).1
  have lt := ok.bound (by rw [dead]; simp)
  rw [pos.counts _ own, ← index] at lt
  exact Nat.lt_irrefl _ lt

private theorem coverReads (law : StepLaw c) (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st)
    (pos : MemberPosition c env m y k st start n)
    (base : OrdinaryNeedsAgree c env m n y)
    {t : Strand P} {f : Frame P} {next : Machine P} {evs : List RowEvent}
    {prior : List Access} {words : List Place}
    (lookup : n.strand? y = some t) (frame : f ∈ t.frames)
    (move : stepBy c env.solo n y = some next)
    (sources : HandleSources n t f (RowEvent.accesses evs) words)
    (seen : ∀ a ∈ prior, Seen n next a)
    (included : ∀ a ∈ prior, a ∈ RowEvent.accesses evs)
    (sel : SelectsHandle n.store t f (ReadIn prior) o) : life m o = some true := by
  obtain ⟨t', ht', ctrl, compare⟩ := pos.control
  have same := Option.some.inj (ht'.symm.trans lookup)
  subst t'
  have member : st.member = true := ctrl.2.2.2.2.2.2.2.2.1
  have res := facts.resources m ⟨facts.reached, .refl _⟩ st
    (List.mem_of_find?_eq_some hist.current) member
  have needs : ∀ p, ReadIn prior p → MemberStorage n t p → MemberNeeds c env n y p := by
    intro p src storage
    obtain ⟨e, he, eq⟩ := seen { kind := .read, place := p } src
    exact ⟨t, lookup, storage, .inr ⟨next, move, .inl ⟨e, he, _, eq, rfl⟩⟩⟩
  induction sel with
  | @selected p h obj src _ get has root =>
    have ordinary : OrdinaryRoot p.root ∧ MemberStorage n t p := by
      rcases root with ⟨a, name, hr⟩ | ⟨obj, hr, held⟩ <;>
        simp [OrdinaryRoot, MemberStorage, hr, *]
    have agree := base p (needs p src ordinary.2) ordinary.1
    exact storedLive res ((readAt agree).trans get) has
  | @frozen obj p h x earlier src root get has ih =>
    have target : Target obj p.root := .inl root
    have storage : MemberStorage n t p := by
      unfold MemberStorage
      rw [root]
      exact ⟨f, frame, selectedAny earlier⟩
    have access := included { kind := .read, place := p } src
    have live := (selectAt sources access target).2
    have fromStart := (solo law (launchValid law hist target) pos.alone).2 (present live)
    have kept := protect law facts hist target fromStart (by rw [ih]; simp)
      (fun w => by rw [root] at w; contradiction)
    exact storedLive res ((readAt (compare p storage kept)).trans get) has

private theorem wordOrigin {p : Place} (pos : MemberPosition c env m y k st start n)
    (need : MemberNeeds c env n y p) (root : p.root = .word o) : y <+: o.1 := by
  obtain ⟨t, lookup, storage, _⟩ := need
  obtain ⟨t', ht', ctrl, _⟩ := pos.control
  have same := Option.some.inj (ht'.symm.trans lookup)
  subst t'
  have id : st.id = t.id := ctrl.2.2.2.2.2.2.2.1
  rw [← pos.id, id]
  simp only [MemberStorage, root, Machine.privateWord, Bool.and_eq_true_iff, List.contains_iff_mem,
    Machine.handlesConfined] at storage
  have info := List.all_eq_true.mp storage.1.2 o storage.1.1.2
  simp only [Bool.and_eq_true_iff, List.isPrefixOf_iff_prefix] at info
  exact info.1.1.1

private theorem byHandle (law : StepLaw c) (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st)
    (pos : MemberPosition c env m y k st start n)
    (base : OrdinaryNeedsAgree c env m n y)
    {t : Strand P} {f : Frame P} {fs : List (Frame P)} {next : Machine P}
    {evs : List RowEvent} {prior : List Access} {store : Store} {ctl : Control P} {p : Place}
    (need : MemberNeeds c env n y p) (target : Target o p.root)
    (lookup : n.strand? y = some t) (frames : t.frames = f :: fs)
    (pending : t.pending = []) (move : stepBy c env.solo n y = some next)
    (row : execRow t.reach (Code.rowAt c f.point f.act) n.store [] = .ok store evs ctl)
    (seen : ∀ a ∈ prior, Seen n next a)
    (included : ∀ a ∈ prior, a ∈ RowEvent.accesses evs)
    (sel : SelectsHandle n.store t f (ReadIn prior) o)
    (live : n.liveRoot o p.root = true) : OutsidePreserves c env start m y p := by
  obtain ⟨t', ht', ctrl, _⟩ := pos.control
  have same := Option.some.inj (ht'.symm.trans lookup)
  subst t'
  have free := unbarred facts hist
  simp [Member.barred] at free
  have soloRow := (facts.obligations y k start pos.birth free.2 n pos.alone).2.1
  have src := (soloRow t f fs store evs ctl lookup ctrl.2.2.2.2.2.2.1 pending frames row).2.1
  have alive := coverReads law facts hist pos base lookup (by rw [frames]; simp) move
    src.2.2.1 seen included sel
  exact protect law facts hist target
    ((solo law (launchValid law hist target) pos.alone).2 (present live))
    (by rw [alive]; simp) (wordOrigin pos need)

/-- The earlier scope exit checks every queued program release, even if
the current solo step has not run on the actual strand. -/
private theorem savedAccess {t : Strand P} {a : Access} (target : Target o a.place.root)
    (saved : MemberSavedPlace c env start m y t a) : a.kind = .write := by
  obtain ⟨u, x, f, fs, store, evs, ctl, p, _, taken, hx, frames, mode, pending, row, _, eq,
    branch⟩ := saved
  rcases branch with ⟨_, _, _, _, _, _, _, _, _, write⟩ | ⟨ends, rel, next, walk, _, rfl, listed, _⟩
  · exact write
  obtain ⟨_, v, step, _⟩ := taken
  obtain ⟨w, e, move⟩ := stepBy_next step
  obtain ⟨running, ⟨x', hx', active⟩, room⟩ := stepStrand_next_shape move
  have same := Option.some.inj (hx'.symm.trans hx)
  subst x'
  rw [stepStrand_row running hx active room pending mode] at move
  have reach : ({x with steps := x.steps + 1} : Strand P).reach = x.reach := rfl
  simp only [rowStep, frames, reach, row, applyControl] at move
  split at move
  · rename_i admitted
    have ok := List.all_eq_true.mp admitted _ (List.mem_map_of_mem listed)
    rw [eq] at target
    rcases target with root | root <;> simp [Access.admitted, root] at ok
  · contradiction

private theorem objectPlaces (law : StepLaw c) (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st)
    (pos : MemberPosition c env m y k st start n)
    (src : MemberSources c env V den start m n y) (base : OrdinaryNeedsAgree c env m n y)
    (p : Place) (need : MemberNeeds c env n y p) (target : Target o p.root) :
    OutsidePreserves c env start m y p := by
  obtain ⟨t, lookup, loc⟩ := src p need
  rcases loc with ⟨_, _, _, _, rfl⟩ | ⟨next, move, event⟩
  · rcases target with h | h <;> cases h
  rcases event with ⟨_, _, rfl, _⟩ | ⟨e, he, a, kind, rfl, _, _, fromPlace⟩
  · rcases target with h | h <;> cases h
  have good := (solo law (launchValid law hist target) pos.alone).1
  rcases fromPlace with ⟨f, fs, store, evs, ctl, frames, pending, row, atRow⟩ | saved
  · rcases atRow with ⟨_, prior, rest, _, _, splitRow, handles, seen⟩ |
        ⟨_, _, _, write, plain, ok⟩ | ⟨obj, _, _, _, _, _, init, _⟩
    · have pair : SelectsHandle n.store t f (ReadIn prior) o ∧ n.liveRoot o a.place.root = true := by
        rcases target with root | root <;> simpa [HandleSource, root] using handles
      exact byHandle law facts hist pos base need target lookup frames pending move row seen
        (fun b hb => by rw [splitRow]; exact List.mem_append_left _ hb) pair.1 pair.2
    · rcases target with root | root <;> simp [Access.admitted, root, write, plain] at ok
    · have own := (good.threads t (List.mem_of_find?_eq_some lookup)).1 f
        (by rw [frames]; simp)
      have id : t.id = y := by simpa using List.find?_some lookup
      rw [id] at own
      have eq : o = (f.origin, (n.counts f.origin).creations) := by
        rw [init] at target
        cases obj <;> simp [Target, ObjKind.root] at target <;> exact target.symm
      apply fresh law facts hist pos target
      · rw [eq]; exact own
      · rw [eq]
  · obtain ⟨t', ht', ctrl, _⟩ := pos.control
    have same := Option.some.inj (ht'.symm.trans lookup)
    subst t'
    have written := (law good move).write t lookup ctrl.2.2.2.2.2.2.1 a ⟨e, he, kind⟩ rfl
      (savedAccess target saved)
    rcases written with born | used
    · apply fresh law facts hist pos target
      · rw [born]; exact good.origin y
      · rw [born]
    · obtain ⟨z, f, fs, store, evs, ctl, b, hz, run, pending, frames, row, access, eq, seen⟩ := used
      have free := unbarred facts hist
      simp [Member.barred] at free
      have soloRow := (facts.obligations y k start pos.birth free.2 n pos.alone).2.1
      have sources := (soloRow z f fs store evs ctl hz run pending frames row).2.1.2.2.1
      obtain ⟨sel, live⟩ := selectAt sources access (show Target o b.place.root by rw [eq]; exact target)
      rw [eq] at live
      exact byHandle law facts hist pos base need target hz frames pending move row seen
        (fun _ h => h) sel live

end ObjectPlaces

end Kernel
