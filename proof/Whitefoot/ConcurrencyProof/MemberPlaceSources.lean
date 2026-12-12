import Whitefoot.ConcurrencyLemmas

/-! # Sources of the places needed by a member's next isolated step (#1120)

The statement `MemberPlaceSources` is shared with the member place proof.
-/

namespace Kernel
namespace PlaceSource

variable {C P : Type}

/-! The two continuations of a launch use different facts about its strand.
On the actual path remember the rows which saved places. On the isolated
path remember the origins of its frames. Both paths use the same bounds on
fresh names and the same distinction between program and object releases. -/

private abbrev Walk := Owned → List ObjId

private structure Keep where
  dest : StrandId → ActId → Place → Prop := fun _ _ _ => True
  rel : StrandId → Place → Walk → Prop := fun _ _ _ => True
  allow : StrandId → Prop := fun _ => True
  members : List (StrandId × MemberKey) := []

private def Bound (m : Machine P) (s : StrandId) : Prop :=
  ∀ o i, s = o ++ [i] → i < (m.counts o).started

private def EmptyObject (m : Machine P) (o : ObjId) : Prop :=
  ∃ b, m.obj? o = some b ∧ b.handles = 0

private def Cleanup (m : Machine P) (p : Place) : Prop :=
  ∃ o b, m.obj? o = some b ∧ b.handles = 0 ∧ b.live = false ∧
    p = ⟨b.kind.root o, []⟩

private theorem Cleanup.notProgram {m : Machine P} {p : Place} (h : Cleanup m p) (w : Walk) :
    (Pending.release p w).programPlace m = false := by
  obtain ⟨o, b, found, zero, dead, rfl⟩ := h
  cases k : b.kind <;>
    simp [Pending.programPlace, Machine.cleanupObject?, k, ObjKind.root, found, dead, zero]

private def FrameOK (d : Keep) (s : StrandId) (f : Frame P) : Prop :=
  f.act.1 = f.origin ∧ ∀ p, f.dest = some p → d.dest s f.act p

private def QueueOK (d : Keep) (m : Machine P) (s : StrandId) : Pending → Prop
  | .endOfLife o _ => EmptyObject m o
  | .release p w => Cleanup m p ∨ d.rel s p w

private structure Inv (d : Keep) (m : Machine P) : Prop where
  record : m.record = true
  bounds : ∀ t ∈ m.strands, Bound m t.id
  seen : ∀ e ∈ m.trace.toList, Bound m e.strand ∧ d.allow e.strand
  fresh : ∀ x ∈ m.objects, x.1.2 < (m.counts x.1.1).creations
  members : ∀ x ∈ d.members, x ∈ m.members
  frames : ∀ t ∈ m.strands, ∀ f ∈ t.frames, FrameOK d t.id f
  pending : ∀ t ∈ m.strands, ∀ q ∈ t.pending, QueueOK d m t.id q
  idle : ∀ t ∈ m.strands, ¬ d.allow t.id → t.mode = .run

variable {d : Keep} {s : StrandId} {m n u : Machine P}

private theorem Inv.absent (h : Inv d m) (o : StrandId) :
    m.obj? (o, (m.counts o).creations) = none := by
  unfold Machine.obj?
  cases e : m.objects.find? _ with
  | none => rfl
  | some x =>
    have lt := h.fresh x (List.mem_of_find?_eq_some e)
    have eq : x.1 = (o, (m.counts o).creations) := by simpa using List.find?_some e
    rw [eq] at lt
    exact False.elim ((Nat.lt_irrefl _) lt)

/-- An ended object's record persists, even while some strand has its
release queued. A zero count cannot be increased by sharing. -/
private def Zeros (m n : Machine P) : Prop :=
  ∀ o b, m.obj? o = some b → b.handles = 0 →
    ∃ b', n.obj? o = some b' ∧ b'.handles = 0 ∧ b'.kind = b.kind ∧
      (b.live = false → b'.live = false)

private theorem Zeros.refl (m : Machine P) : Zeros m m :=
  fun _ b h z => ⟨b, h, z, rfl, id⟩

private theorem Zeros.trans (a : Zeros m n) (b : Zeros n u) : Zeros m u := by
  intro o x hx zx
  obtain ⟨y, hy, zy, ky, dy⟩ := a o x hx zx
  obtain ⟨z, hz, zz, kz, dz⟩ := b o y hy zy
  exact ⟨z, hz, zz, kz.trans ky, fun h => dz (dy h)⟩

private theorem Zeros.empty (a : Zeros m n) {o : ObjId} (h : EmptyObject m o) :
    EmptyObject n o := by
  obtain ⟨b, hb, z⟩ := h
  obtain ⟨b', hb', z', _⟩ := a o b hb z
  exact ⟨b', hb', z'⟩

private theorem Zeros.queue (a : Zeros m n) {q : Pending} (h : QueueOK d m s q) :
    QueueOK d n s q := by
  cases q with
  | endOfLife => exact a.empty h
  | release p w =>
    rcases h with ⟨o, b, hb, z, dead, rfl⟩ | h
    · obtain ⟨b', hb', z', k, dead'⟩ := a o b hb z
      exact Or.inl ⟨o, b', hb', z', dead' dead, by rw [k]⟩
    · exact Or.inr h

/-- Before the final strand replacement, a step can append strands, emit
events and update objects and counters. -/
private structure Advances (s : StrandId) (m n : Machine P) : Prop where
  keep : ∀ {d}, Inv d m → Bound m s → d.allow s → Inv d n
  bound : ∀ {x}, Bound m x → Bound n x
  zeros : Zeros m n

private theorem Advances.refl (m : Machine P) : Advances s m m :=
  ⟨fun h _ _ => h, fun h => h, .refl m⟩

private theorem Advances.trans (a : Advances s m n) (b : Advances s n u) : Advances s m u :=
  ⟨fun h f l => b.keep (a.keep h f l) (a.bound f) l, fun h => b.bound (a.bound h),
   a.zeros.trans b.zeros⟩

private theorem storeChange (m : Machine P) (store : Store) :
    Advances s m { m with store } :=
  ⟨fun h _ _ => ⟨h.record, h.bounds, h.seen, h.fresh, h.members, h.frames, h.pending, h.idle⟩,
    fun h => h, .refl m⟩

private theorem emit (m : Machine P) (ks : List EvKind) :
    Advances s m (m.emit s ks) := by
  unfold Machine.emit
  split
  · refine ⟨?_, fun h => h, .refl m⟩
    intro d h f l
    refine ⟨h.record, h.bounds, ?_, h.fresh, h.members, h.frames, h.pending, h.idle⟩
    intro e he
    simp only [Array.toList_append, List.mem_append, List.mem_map] at he
    rcases he with he | ⟨k, _, rfl⟩
    · exact h.seen e he
    · exact ⟨f, l⟩
  · exact .refl _

private theorem setFound {o : ObjId} {b : Obj} (h : m.obj? o = some b) (v : Obj) (i : ObjId) :
    (m.setObj o v).obj? i = if i = o then some v else m.obj? i := by
  let upd := fun x : ObjId × Obj => if x.1 == o then (x.1, v) else x
  have aux : ∀ xs : List (ObjId × Obj),
      (xs.map upd).find? (·.1 == i) = (xs.find? (·.1 == i)).map upd := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have eq : (upd x).1 = x.1 := by unfold upd; split <;> rfl
      simp only [List.map_cons, List.find?_cons, eq, ih]
      split <;> rfl
  change (((m.objects.map upd).find? (·.1 == i)).map (·.2)) = _
  rw [aux]
  by_cases e : i = o
  · subst i
    unfold Machine.obj? at h
    cases f : m.objects.find? (·.1 == o) with
    | none => simp [f] at h
    | some x =>
      have k : x.1 = o := by simpa using List.find?_some f
      simp [upd, k]
  · rw [ite_eq_right e]
    unfold Machine.obj?
    cases f : m.objects.find? (·.1 == i) with
    | none => rfl
    | some x =>
      have k : x.1 = i := by simpa using List.find?_some f
      simp [upd, k, e]

private theorem setObject {o : ObjId} {b : Obj} (h : m.obj? o = some b) (v : Obj)
    (ok : b.handles = 0 → v.handles = 0 ∧ v.kind = b.kind ∧ (b.live = false → v.live = false)) :
    Advances s m (m.setObj o v) := by
  have z : Zeros m (m.setObj o v) := by
    intro i a ha za
    by_cases e : i = o
    · subst i
      have eq := Option.some.inj (ha.symm.trans h)
      subst a
      exact ⟨v, by rw [setFound h, ite_eq_left rfl], ok za⟩
    · exact ⟨a, by rw [setFound h, ite_eq_right e, ha], za, rfl, id⟩
  refine ⟨?_, fun h => h, z⟩
  intro d g _ _
  refine ⟨g.record, g.bounds, g.seen, ?_, g.members, g.frames,
    fun t ht q hq => z.queue (g.pending t ht q hq), g.idle⟩
  intro x hx
  obtain ⟨x, hi, rfl⟩ := List.mem_map.mp hx
  change (if x.1 == o then (x.1, v) else x).1.2 <
    (m.counts (if x.1 == o then (x.1, v) else x).1.1).creations
  split <;> exact g.fresh x hi

private theorem counts_set (m : Machine P) (o : StrandId) (c : Counts) (i : StrandId) :
    (m.setCounts o c).counts i = if o = i then c else m.counts i := by
  simp only [Machine.counts, Machine.setCounts, List.find?_cons]
  by_cases e : o = i
  · simp [e]
  · have aux : ∀ xs : List (StrandId × Counts),
        (xs.filter (·.1 != o)).find? (·.1 == i) = xs.find? (·.1 == i) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        by_cases h : x.1 = o
        · simp [h, e, ih]
        · simp [h, List.find?_cons, ih]
    rw [aux, ite_eq_right e]
    cases he : o == i
    · rfl
    · exact False.elim (e (eq_of_beq he))

private theorem grow (m : Machine P) (o : StrandId) (c : Counts)
    (hs : (m.counts o).started ≤ c.started) (hc : (m.counts o).creations ≤ c.creations) :
    Advances s m (m.setCounts o c) := by
  have up : ∀ {x}, Bound m x → Bound (m.setCounts o c) x := by
    intro x h i k eq
    rw [counts_set]
    split
    · subst i; exact Nat.lt_of_lt_of_le (h o k eq) hs
    · exact h i k eq
  refine ⟨?_, up, .refl m⟩
  intro d g _ _
  refine ⟨g.record, fun t ht => up (g.bounds t ht), fun e he =>
    ⟨up (g.seen e he).1, (g.seen e he).2⟩, ?_, g.members, g.frames, g.pending, g.idle⟩
  intro x hx
  have lt := g.fresh x hx
  rw [counts_set]
  split
  · next eq => rw [eq] at hc; exact Nat.lt_of_lt_of_le lt hc
  · exact lt

private theorem claims (m : Machine P) (as : List Access) :
    Advances s m (m.noteClaims as) ∧ (m.noteClaims as).origins = m.origins := by
  induction as generalizing m with
  | nil => exact ⟨.refl _, rfl⟩
  | cons a as ih =>
    simp only [Machine.noteClaims, List.foldl_cons]
    split
    · split
      · next ob h =>
          have a := setObject (s := s) h { ob with claims := ob.claims + 1 }
            (fun z => ⟨z, rfl, id⟩)
          exact ⟨a.trans (ih _).1, (ih (m.setObj _ { ob with claims := ob.claims + 1 })).2⟩
      · exact ih _
    · exact ih _

private theorem afterRow (m : Machine P) (store : Store) (es : List RowEvent) :
    let v := (({ m with store } : Machine P).emit s (es.map RowEvent.toEvKind)).noteClaims
      (RowEvent.accesses es)
    Advances s m v ∧ v.origins = m.origins := by
  intro v
  have c := claims (s := s) (({ m with store } : Machine P).emit s (es.map RowEvent.toEvKind))
    (RowEvent.accesses es)
  refine ⟨((storeChange _ _).trans (emit _ _)).trans c.1, c.2.trans ?_⟩
  unfold Machine.emit
  split <;> rfl

private theorem writeAdvance {hs : List ObjId} {p : Place} {v : Held}
    (h : lifecycleWrite m s hs p v = .ok n) : Advances s m n := by
  unfold lifecycleWrite at h
  dsimp only at h
  split at h <;> cases h
  exact (storeChange _ _).trans (emit _ _)

private theorem shareAdvance {hs : List ObjId} {o : ObjId} {p : Place}
    (h : share m s hs o p = .ok n) : Advances s m n := by
  unfold share at h
  split at h
  · next b hb =>
    split at h
    · next nz =>
      exact ((setObject hb _ (by simp at nz; intro hz; contradiction)).trans
        (emit _ _)).trans (writeAdvance h)
    · contradiction
  · contradiction

private theorem beginAdvance {o : ObjId} (h : beginStatement m s o = .ok n) :
    Advances s m n := by
  unfold beginStatement at h
  split at h
  · next b hb =>
    split at h
    · next nz =>
      cases h
      exact (setObject hb _ (by simp at nz; intro hz; contradiction)).trans (emit _ _)
    · contradiction
  · contradiction

private def Ends (m : Machine P) (qs : List Pending) : Prop :=
  ∀ q ∈ qs, ∃ o r, q = .endOfLife o r ∧ EmptyObject m o

private theorem Ends.queue {qs : List Pending} (h : Ends m qs) {q} (hq : q ∈ qs) :
    QueueOK d m s q := by
  obtain ⟨o, r, rfl, zero⟩ := h q hq
  exact zero

private theorem Ends.append {ps qs : List Pending} (a : Ends m ps) (z : Zeros m n)
    (b : Ends n qs) : Ends n (ps ++ qs) := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · obtain ⟨o, r, eq, zero⟩ := a q h
    exact ⟨o, r, eq, z.empty zero⟩
  · exact b q h

private theorem endAdvance {o : ObjId} {r : Option Place} {qs : List Pending}
    (h : endHandle m s o r = .ok (n, qs)) : Advances s m n ∧ Ends n qs := by
  unfold endHandle at h
  split at h
  · contradiction
  · next b hb =>
    split at h
    · contradiction
    · next hn =>
      let v := { b with handles := b.handles - 1, ended := b.ended + 1 }
      have a := setObject (s := s) hb v (by simp at hn; intro hz; contradiction)
      let r' := if b.kind == .shared then r else none
      let m' := (m.setObj o v).emit s [.handleEnd o]
      change (if v.handles == 0 then Except.ok (m', [Pending.endOfLife o r'])
        else Except.ok (m', [])) = (Except.ok (n, qs) : Except String _) at h
      by_cases zero : v.handles = 0
      · rw [ite_eq_left (beq_iff_eq.mpr zero)] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨hn, hq⟩ := h
        subst n qs
        refine ⟨a.trans (emit _ _), ?_⟩
        intro q hq
        obtain rfl := List.mem_singleton.mp hq
        refine ⟨_, _, rfl, v, ?_, zero⟩
        unfold m' Machine.emit
        split <;> exact (setFound hb v o).trans (ite_eq_left rfl)
      · rw [ite_eq_right (fun e => zero (eq_of_beq e))] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨hn, hq⟩ := h
        subst n qs
        exact ⟨a.trans (emit _ _), by simp [Ends]⟩

private theorem endsAdvance {os : List ObjId} {qs : List Pending}
    (h : endHandles m s os = .ok (n, qs)) : Advances s m n ∧ Ends n qs := by
  induction os generalizing m qs with
  | nil =>
    simp only [endHandles, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨.refl _, by simp [Ends]⟩
  | cons o os ih =>
    rw [endHandles] at h
    split at h
    · contradiction
    · next m' p e =>
      split at h
      · contradiction
      · next m'' q f =>
        cases h
        obtain ⟨a, b⟩ := endAdvance e
        obtain ⟨g, l⟩ := ih f
        exact ⟨a.trans g, b.append g.zeros l⟩

private theorem completeAdvance {os : List ObjId} {qs : List Pending}
    (h : completeStatement m s os = .ok (n, qs)) : Advances s m n ∧ Ends n qs := by
  induction os generalizing m qs with
  | nil =>
    simp only [completeStatement, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨.refl _, by simp [Ends]⟩
  | cons o os ih =>
    rw [completeStatement] at h
    split at h
    · contradiction
    · next m' p e =>
      split at h
      · contradiction
      · next m'' q f =>
        cases h
        obtain ⟨a, b⟩ := endAdvance e
        obtain ⟨g, l⟩ := ih f
        exact ⟨((emit _ _).trans a).trans g, b.append g.zeros l⟩

private theorem closeAdvance {hs : List ObjId} {p dest : Place} {qs : List Pending}
    (h : close m s hs p dest = .ok (n, qs)) : Advances s m n ∧ Ends n qs := by
  unfold close at h
  dsimp only at h
  split at h <;> try contradiction
  obtain ⟨a, ends⟩ := endAdvance h
  exact ⟨((storeChange _ _).trans (emit _ _)).trans a, ends⟩

private theorem releaseAdvance {w : Walk} {p : Place} {qs : List Pending}
    (h : release w m s p = .ok (n, qs)) : Advances s m n ∧ Ends n qs := by
  unfold release at h
  split at h
  · next value store _ _ =>
    let m' := ({ m with store } : Machine P).emit s [.access { kind := .consume, place := p }]
    have a : Advances s m m' := (storeChange _ _).trans (emit _ _)
    cases value with
    | ref | range => cases h; exact ⟨a, by simp [Ends]⟩
    | owned v =>
      have b : Advances s m' (if v.allocations == 0 then m' else m'.emit s [.free v.allocations]) := by
        split
        · exact .refl _
        · exact emit _ _
      obtain ⟨g, l⟩ := endsAdvance h
      exact ⟨(a.trans b).trans g, l⟩
  · contradiction

private theorem lifeAdvance {o : ObjId} {r : Option Place} {qs : List Pending}
    (z : EmptyObject m o) (h : endOfLife m s o r = .ok (n, qs)) :
    Advances s m n ∧ ∀ q ∈ qs, QueueOK d n s q := by
  obtain ⟨b, hb, zero⟩ := z
  simp only [endOfLife, hb] at h
  split at h
  · contradiction
  · have a := setObject (s := s) hb { b with live := false } (fun hz => ⟨hz, rfl, fun _ => rfl⟩)
    cases r with
    | none =>
      simp only [Option.isSome_none] at h
      split at h
      · cases h
        refine ⟨a.trans (emit _ _), ?_⟩
        intro q hq
        obtain rfl := List.mem_singleton.mp hq
        refine Or.inl ⟨o, { b with live := false }, ?_, zero, rfl, rfl⟩
        unfold Machine.emit
        split <;> exact (setFound hb _ o).trans (ite_eq_left rfl)
      · contradiction
    | some p =>
      dsimp only at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      split at h <;> try contradiction
      cases h
      exact ⟨((a.trans (emit _ _)).trans (storeChange _ _)).trans (emit _ _), by simp⟩

private theorem reduceAdvance {r : StrandReach} {acts : List ActId} {i : Nat} {cl : Cell}
    (h : reduceCell m s r acts i cl = .ok n) : Advances s m n := by
  unfold reduceCell at h
  dsimp only at h
  split at h
  · split at h <;> try contradiction
    split at h <;> try contradiction
    exact (emit _ _).trans (writeAdvance h)
  · split at h
    · exact (emit _ _).trans (writeAdvance h)
    · cases h; exact emit _ _

private theorem reducesAdvance {r : StrandReach} {acts : List ActId} {i : Nat} {cells : List Cell}
    (h : reduceCells m s r acts i cells = .ok n) : Advances s m n := by
  induction cells generalizing m i with
  | nil => rw [reduceCells] at h; cases h; exact .refl _
  | cons cl cells ih =>
    rw [reduceCells] at h
    split at h
    · next v a => exact (reduceAdvance a).trans (ih h)
    · contradiction

private theorem resultsAdvance {r : StrandReach} {ids : List StrandId}
    (h : joinResults m s r ids = .ok n) : Advances s m n := by
  induction ids generalizing m with
  | nil => rw [joinResults] at h; cases h; exact .refl _
  | cons i ids ih =>
    rw [joinResults] at h
    cases hx : m.strand? i with
    | none => exact ih (by simpa [hx] using h)
    | some x =>
      rw [hx] at h
      cases hd : x.resultTo <;> cases hv : x.result <;> simp only [hd, hv] at h
      · exact ih h
      · exact ih h
      · contradiction
      · split at h
        · next v a => exact (writeAdvance a).trans (ih h)
        · contradiction

private theorem newObject (m : Machine P) (o : ObjId) (v : Obj) (store : Store)
    (walks : List (ObjId × Walk)) (lt : o.2 < (m.counts o.1).creations) :
    Advances s m { m with objects := m.objects ++ [(o, v)], store, walks } := by
  have z : Zeros m { m with objects := m.objects ++ [(o, v)], store, walks } := by
    intro i b hb zero
    refine ⟨b, ?_, zero, rfl, id⟩
    unfold Machine.obj? at *
    simp only [List.find?_append]
    cases h : m.objects.find? (·.1 == i) <;> simp [h] at hb ⊢
    assumption
  refine ⟨?_, fun h => h, z⟩
  intro d g _ _
  refine ⟨g.record, g.bounds, g.seen, ?_, g.members, g.frames,
    fun t ht q hq => z.queue (g.pending t ht q hq), g.idle⟩
  intro x hx
  rcases List.mem_append.mp hx with old | new
  · exact g.fresh x old
  · obtain rfl := List.mem_singleton.mp new
    exact lt

private theorem createAdvance {o : StrandId} {kind : ObjKind} {walk : Walk} {value : Owned}
    {dest : Place} {hs : List ObjId}
    (h : create m s hs (o, (m.counts o).creations) kind walk value dest = .ok n) :
    Advances s m (n.setCounts o { m.counts o with creations := (m.counts o).creations + 1 }) := by
  let c := { m.counts o with creations := (m.counts o).creations + 1 }
  have a := grow (s := s) m o c (Nat.le_refl _) (Nat.le_succ _)
  let i := (o, (m.counts o).creations)
  let p : Place := ⟨kind.root i, []⟩
  have b := newObject (s := s) (m.setCounts o c) i { kind, handles := 1 }
    (m.store.setRoot p.root (some (.owned value))) (m.walks ++ [(i, walk)])
    (by simp [i, counts_set, c])
  let created : Machine P := { m with
    store := m.store.setRoot p.root (some (.owned value)),
    objects := m.objects ++ [(i, { kind, handles := 1 })], walks := m.walks ++ [(i, walk)] }
  let ks := [EvKind.create i, .access { kind := .write, place := p }]
  have commute (x : Machine P) (es : List EvKind) :
      (x.emit s es).setCounts o c = (x.setCounts o c).emit s es := by
    cases hr : x.record <;>
      simp [Machine.emit, Machine.setCounts, Machine.originOf, Machine.strand?, hr]
  have move (x : Machine P) (v : Held) (e : lifecycleWrite x s hs dest v = .ok n) :
      Advances s (x.setCounts o c) (n.setCounts o c) := by
    unfold lifecycleWrite at e
    dsimp only at e
    split at e <;> try contradiction
    cases e
    rw [commute]
    exact (storeChange _ _).trans (emit _ _)
  have k := move (created.emit s ks) (.owned (.handle i)) h
  rw [commute] at k
  exact ((a.trans b).trans (emit (created.setCounts o c) ks)).trans k

private theorem born (m : Machine P) (o : StrandId) (store : Store) (new : List (Strand P))
    (keys : List (StrandId × MemberKey))
    (hs : ∀ t ∈ new, t.id = o ++ [(m.counts o).started] ∧ t.pending = [] ∧ t.mode = .run ∧
      ∀ f ∈ t.frames, f.act.1 = f.origin ∧ f.dest = none) :
    Advances s m (({ m with store, strands := m.strands ++ new, members := m.members ++ keys } :
      Machine P).setCounts o { m.counts o with started := (m.counts o).started + 1 }) := by
  let c := { m.counts o with started := (m.counts o).started + 1 }
  have g := grow (s := s) m o c (Nat.le_succ _) (Nat.le_refl _)
  refine ⟨?_, g.bound, .refl m⟩
  intro d h f l
  have b := g.keep h f l
  refine ⟨h.record, ?_, b.seen, b.fresh, fun x hx => List.mem_append_left _ (h.members x hx), ?_, ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with old | add
    · exact b.bounds t old
    · change Bound (m.setCounts o c) t.id
      intro j i e
      rw [(hs t add).1] at e
      have rev := congrArg List.reverse e
      simp only [List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append,
        List.cons.injEq, List.reverse_inj] at rev
      obtain ⟨rfl, rfl⟩ := rev
      rw [counts_set, ite_eq_left rfl]
      exact Nat.lt_succ_self _
  · intro t ht x hx
    rcases List.mem_append.mp ht with old | add
    · exact h.frames t old x hx
    · obtain ⟨eq, no⟩ := (hs t add).2.2.2 x hx
      exact ⟨eq, fun p e => by rw [no] at e; contradiction⟩
  · intro t ht q hq
    rcases List.mem_append.mp ht with old | add
    · exact h.pending t old q hq
    · rw [(hs t add).2.1] at hq
      contradiction
  · intro t ht
    rcases List.mem_append.mp ht with old | add
    · exact h.idle t old
    · exact fun _ => (hs t add).2.2.1

private theorem forkAdvance (m : Machine P) (s o : StrandId) (site : Nat) (cells : List Cell)
    (r : StrandReach) (k : Nat) (ms : List (P × List (String × Held))) :
    Advances s m (startMembers m s o site cells r k ms).1 := by
  induction ms generalizing m k with
  | nil => exact .refl _
  | cons e ms ih =>
    obtain ⟨pt, args⟩ := e
    rw [startMembers]
    dsimp only
    refine Advances.trans ?_ (ih _ _)
    apply Advances.trans _ (emit _ _)
    apply born
    simp

private theorem inOrderAdvance (m : Machine P) (o : StrandId) (site k : Nat)
    (ms : List (P × List (String × Held))) :
    Advances s m (inOrderMembers m o site k ms).1 ∧
    ∀ f ∈ (inOrderMembers m o site k ms).2, f.act.1 = f.origin ∧ f.dest = none := by
  induction ms generalizing m k with
  | nil => exact ⟨.refl _, by simp [inOrderMembers]⟩
  | cons e ms ih =>
    obtain ⟨pt, args⟩ := e
    rw [inOrderMembers]
    dsimp only
    constructor
    · refine Advances.trans ?_ (ih _ _).1
      let child := o ++ [(m.counts o).started]
      simpa only [List.append_nil] using
        (born (s := s) m o (bindArgs m.store (child, 0) args) []
          [(child, { origin := o, site, index := k, taken := false })] (by simp))
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | h
      · exact ⟨rfl, rfl⟩
      · exact (ih _ _).2 f h

private theorem Inv.install (h : Inv d m) (t : Strand P) (b : Bound m t.id)
    (allowed : d.allow t.id)
    (fs : ∀ f ∈ t.frames, FrameOK d t.id f) (ps : ∀ q ∈ t.pending, QueueOK d m t.id q) :
    Inv d (m.setStrand t) := by
  refine ⟨h.record, ?_, h.seen, h.fresh, h.members, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    split
    · exact b
    · exact h.bounds v hv
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    split
    · exact fs
    · exact h.frames v hv
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    split
    · exact ps
    · exact h.pending v hv
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    split
    · exact fun no => False.elim (no allowed)
    · exact h.idle v hv

private theorem Inv.finish (h : Inv d m) (b : Bound m s) (l : d.allow s)
    (a : Advances s m n) (t : Strand P) (id : t.id = s)
    (fs : ∀ f ∈ t.frames, FrameOK d s f) (ps : ∀ q ∈ t.pending, QueueOK d n s q) :
    Inv d (n.setStrand t) :=
  (a.keep h b l).install t (id.symm ▸ a.bound b) (id.symm ▸ l)
    (by rw [id]; exact fs) (by rw [id]; exact ps)

private theorem Inv.ended (h : Inv d m) (v : Held) :
    Inv d { m with ended := some v } :=
  ⟨h.record, h.bounds, h.seen, h.fresh, h.members, h.frames, h.pending, h.idle⟩

private theorem Inv.commit (h : Inv d m) (eff : List Effect) : Inv d (Kernel.commit m eff) :=
  ⟨h.record, h.bounds, h.seen, h.fresh, h.members, h.frames, h.pending, h.idle⟩

private theorem framesGoto {st : Strand P} {pt : P}
    (fs : ∀ f ∈ st.frames, FrameOK d s f) : ∀ f ∈ (st.goto pt).frames, FrameOK d s f := by
  unfold Strand.goto
  split
  · next f rest h =>
    rw [h] at fs
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hr
    · exact fs f (by simp)
    · exact fs x (by simp [hr])
  · exact fs

/-- What the control may save, in the store before its operands ran. -/
private def CanSave (d : Keep) (s : StrandId) (a : ActId) (st : Strand P) :
    Control P → Prop
  | .call _ _ (some p) _ => d.dest s a p
  | .scopeExit _ rel _ => ∀ x ∈ rel, d.rel s (st.reached x.1) x.2
  | _ => True

private def Permits [Code C P] (d : Keep) (c : C) (m : Machine P) (s : StrandId) : Prop :=
  d.allow s ∧ ∀ t f fs store evs ctl, m.strand? s = some t → t.mode = .run →
    t.pending = [] → t.frames = f :: fs →
    execRow t.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl →
    CanSave d s (f.origin, (m.counts f.origin).acts) t ctl

private theorem pendingInv {st : Strand P} {p : Pending} {eff : List Effect}
    (h : Inv d m) (b : Bound m st.id) (l : d.allow st.id)
    (fs : ∀ f ∈ st.frames, FrameOK d st.id f)
    (ps : ∀ q ∈ st.pending, QueueOK d m st.id q) (head : QueueOK d m st.id p)
    (step : pendingStep m st p = .next n eff) : Inv d n := by
  have done : ∀ (v : Machine P) (qs : List Pending), Advances st.id m v →
      (∀ q ∈ qs, QueueOK d v st.id q) →
      Inv d (v.setStrand { st with pending := qs ++ st.pending }) := by
    intro v qs a ok
    refine h.finish b l a _ rfl fs ?_
    intro q hq
    rcases List.mem_append.mp hq with add | old
    · exact ok q add
    · exact a.zeros.queue (ps q old)
  cases p with
  | release p w =>
    simp only [pendingStep] at step
    split at step <;> try contradiction
    next v qs e =>
      cases step
      obtain ⟨a, j⟩ := releaseAdvance e
      exact done _ _ a (fun _ x => j.queue x)
  | endOfLife o r =>
    simp only [pendingStep] at step
    split at step <;> try contradiction
    next v qs e =>
      cases step
      obtain ⟨a, j⟩ := lifeAdvance (d := d) head e
      exact done _ _ a j

private theorem emitCounts (m : Machine P) (s : StrandId) (ks : List EvKind) (o : StrandId) :
    (m.emit s ks).counts o = m.counts o := by
  unfold Machine.emit
  split <;> rfl

private theorem writtenCounts {hs : List ObjId} {p : Place} {v : Held}
    (h : lifecycleWrite m s hs p v = .ok n) (o : StrandId) : n.counts o = m.counts o := by
  unfold lifecycleWrite at h
  dsimp only at h
  split at h <;> cases h
  rw [emitCounts]
  rfl

private theorem controlInv {env : Env} {st : Strand P} {f : Frame P} {fs : List (Frame P)}
    {ctl : Control P} {as : List Access} {eff out : List Effect}
    (h : Inv d m) (b : Bound m st.id) (l : d.allow st.id)
    (empty : st.pending = []) (stack : st.frames = f :: fs)
    (top : FrameOK d st.id f) (tail : ∀ x ∈ fs, FrameOK d st.id x)
    (save : CanSave d st.id (f.origin, (m.counts f.origin).acts) st ctl)
    (step : applyControl env m st f fs ctl as eff = .next n out) : Inv d n := by
  have cont : ∀ pt (v : Machine P), Advances st.id m v →
      Inv d (v.setStrand { st with frames := { f with point := pt } :: fs }) := by
    intro pt v a
    refine h.finish b l a _ rfl ?_ (by simp [empty])
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact top
    · exact tail x hx
  have more : ∀ (g : Frame P), g.act = f.act → g.dest = f.dest → g.origin = f.origin →
      ∀ x ∈ g :: fs, FrameOK d st.id x := by
    intro g ga gd go x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · unfold FrameOK
      rw [ga, gd, go]
      exact top
    · exact tail _ hx
  have remains : ∀ q ∈ st.pending, QueueOK d m st.id q := by simp [empty]
  have kept : ∀ x ∈ st.frames, FrameOK d st.id x := by rw [stack]; exact more f rfl rfl rfl
  cases ctl <;> simp only [applyControl] at step
  case goto => cases step; exact cont _ _ (.refl _)
  case call entry args dest resume =>
    cases step
    refine h.finish b l ?_ _ rfl ?_ (by simp [empty])
    · refine ((storeChange _ _).trans (emit _ _)).trans (grow _ _ _ ?_ ?_) <;>
        rw [emitCounts] <;> exact Nat.le_refl _
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨rfl, ?_⟩
      intro p eq
      change dest = some p at eq
      subst dest
      exact save
    · exact more { f with point := resume } rfl rfl rfl _ hx
  case ret result =>
    split at step <;> try contradiction
    split at step
    · cases step
      exact (emit _ _).keep (h.ended _) b l
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases fs with
    | nil =>
      dsimp only at step
      cases step
      exact h.finish b l (.refl _) _ rfl (by simp) remains
    | cons g rest =>
      dsimp only at step
      split at step
      · split at step <;> try contradiction
        next v e =>
          cases step
          exact h.finish b l (((emit _ _).trans (storeChange _ _)).trans (writeAdvance e))
            _ rfl tail (by simp [empty])
      · cases step
        exact h.finish b l ((emit _ _).trans (storeChange _ _)) _ rfl tail (by simp [empty])
  case start entry args dest next =>
    cases step
    let child := f.origin ++ [(m.counts f.origin).started]
    let new : Strand P := { id := child, frames :=
      [{ point := entry, act := (child, 0), origin := child }], resultTo := dest }
    have a := born (s := st.id) m f.origin (bindArgs m.store (child, 0) args)
      [new] [] (by simp [new, child])
    simp only [List.append_nil] at a
    exact h.finish b l (a.trans (emit _ _)) _ rfl (more _ rfl rfl rfl) (by simp [empty])
  case join =>
    cases step
    exact h.finish b l (.refl _) _ rfl (more _ rfl rfl rfl) remains
  case joinOne =>
    split at step <;> try contradiction
    cases step
    exact h.finish b l (.refl _) _ rfl (more _ rfl rfl rfl) remains
  case overlap ms cells next =>
    let o := f.origin
    let c := m.counts o
    let m' := m.setCounts o { c with sites := c.sites + 1 }
    have a : Advances st.id m m' := grow _ _ _ (Nat.le_refl _) (Nat.le_refl _)
    split at step
    · cases step
      refine h.finish b l (a.trans (forkAdvance _ _ _ _ _ _ _ _)) _ rfl ?_ (by simp [empty])
      rw [stack]
      exact more f rfl rfl rfl
    · cases step
      obtain ⟨g, j⟩ := inOrderAdvance (s := st.id) m' o c.sites 0 ms
      refine h.finish b l ((a.trans g).trans (emit _ _)) _ rfl ?_ (by simp [empty])
      intro x hx
      rcases List.mem_append.mp hx with add | old
      · obtain ⟨eq, no⟩ := j _ add
        exact ⟨eq, fun _ hp => by rw [no] at hp; contradiction⟩
      · exact more { f with point := next } rfl rfl rfl _ old
  case create =>
    split at step <;> try contradiction
    next v e =>
      cases step
      exact cont _ _ (createAdvance e)
  case share =>
    split at step <;> try contradiction
    next v e => cases step; exact cont _ _ (shareAdvance e)
  case close =>
    split at step <;> try contradiction
    next v pend e =>
      cases step
      obtain ⟨a, j⟩ := closeAdvance e
      refine h.finish b l a _ rfl (more _ rfl rfl rfl) ?_
      simp only [empty, List.append_nil]
      exact fun _ hq => j.queue hq
  case scopeExit ends rel next =>
    split at step <;> try contradiction
    cases step
    have a : Advances st.id m (if ends.isEmpty then m else m.emit st.id [.scopeEnd ends]) := by
      split
      · exact .refl _
      · exact emit _ _
    refine h.finish b l a _ rfl (more _ rfl rfl rfl) ?_
    intro q hq
    simp only [empty, List.nil_append, List.mem_map] at hq
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hq
    exact Or.inr (save x hx)
  case atomicBegin =>
    split at step <;> try contradiction
    split at step <;> try contradiction
    next v e =>
      cases step
      exact h.finish b l (beginAdvance e) _ rfl kept (by simp [empty])
  case atomicEnd =>
    split at step <;> try contradiction
    next v pend e =>
      cases step
      obtain ⟨a, j⟩ := completeAdvance e
      refine h.finish b l a _ rfl (more _ rfl rfl rfl) ?_
      simp only [empty, List.append_nil]
      exact fun _ hq => j.queue hq
  case host =>
    split at step <;> try contradiction
    cases step
    refine h.finish b l ?_ _ rfl kept (by simp [empty])
    refine (emit _ _).trans (grow _ _ _ ?_ ?_) <;> rw [emitCounts] <;> exact Nat.le_refl _
  case hostNow =>
    split at step <;> try contradiction
    next v e =>
      cases step
      refine cont _ _ (((emit _ _).trans (writeAdvance e)).trans ?_)
      apply grow <;> rw [writtenCounts e, emitCounts] <;> exact Nat.le_refl _
  case input =>
    split at step <;> try contradiction
    next v e =>
      cases step
      refine cont _ _ ((writeAdvance e).trans ?_)
      apply grow <;> rw [writtenCounts e] <;> exact Nat.le_refl _
  case endExecution =>
    cases step
    exact (emit _ _).keep (h.ended _) b l

private theorem gotoId (t : Strand P) (pt : P) : (t.goto pt).id = t.id := by
  unfold Strand.goto
  split <;> rfl

private theorem atomicInv {st : Strand P} {o : ObjId} {hdr : Atomic} {seen : List (Held × Nat)}
    {pt : P} {eff : List Effect} (h : Inv d m) (b : Bound m st.id) (l : d.allow st.id)
    (fs : ∀ f ∈ st.frames, FrameOK d st.id f) (empty : st.pending = [])
    (step : atomicStep m st o hdr seen pt = .next n eff) : Inv d n := by
  simp only [atomicStep] at step
  split at step
  · split at step <;> try contradiction
    cases step
    exact h.finish b l (emit _ _) _ rfl fs (by simp [empty])
  · split at step <;> try contradiction
    split at step
    · contradiction
    · cases step
      refine h.finish b l (emit _ _) _ (gotoId _ _) (framesGoto fs) ?_
      unfold Strand.goto
      split <;> simp [empty]
    · split at step <;> try contradiction
      cases step
      exact h.finish b l (.refl _) _ rfl fs (by simp [empty])

variable [Code C P] {c : C} {env : Env}

private theorem lookupId {t : Strand P} (e : m.strand? s = some t) : t.id = s := by
  simpa using List.find?_some e

private theorem taken {t : Strand P} (found : m.strand? s = some t) (run : t.mode = .run)
    (step : stepBy c env m s = some n) :
    ∃ v eff, (let r := { t with steps := t.steps + 1 }
      match t.pending with
      | p :: rest => pendingStep m { r with pending := rest } p
      | [] => rowStep c env m r) = .next v eff ∧ n = commit v eff := by
  unfold stepBy at step
  split at step <;> try contradiction
  next v eff h =>
    split at step <;> try contradiction
    cases step
    refine ⟨v, eff, ?_, rfl⟩
    simp only [stepStrand, found, run] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases hp : t.pending <;> simpa only [hp, run] using h

private theorem rowInv {st : Strand P} {eff : List Effect} (h : Inv d m)
    (allow : Permits d c m st.id) (found : m.strand? st.id = some st)
    (run : st.mode = .run) (empty : st.pending = [])
    (step : rowStep c env m { st with steps := st.steps + 1 } = .next n eff) : Inv d n := by
  have ht : st ∈ m.strands := List.mem_of_find?_eq_some found
  have b := h.bounds st ht
  have fs := h.frames st ht
  simp only [rowStep] at step
  split at step <;> try contradiction
  next f rest stack =>
    rw [stack] at fs
    split at step <;> try contradiction
    next store evs ctl row =>
      have save := allow.2 st f rest store evs ctl found run empty stack row
      obtain ⟨a, co⟩ := afterRow (s := st.id) m store evs
      refine controlInv (st := { st with steps := st.steps + 1 })
        (a.keep h b allow.1) (a.bound b) allow.1 empty stack
        (fs f (by simp)) (fun x hx => fs x (List.mem_cons_of_mem _ hx)) ?_ step
      unfold Machine.counts
      rw [co]
      exact save

private theorem stepInv (h : Inv d m) (allow : Permits d c m s)
    (step : stepBy c env m s = some n) : Inv d n := by
  unfold stepBy at step
  split at step <;> try contradiction
  next v eff act =>
    split at step <;> try contradiction
    cases step
    apply Inv.commit
    unfold stepStrand at act
    split at act <;> try contradiction
    split at act <;> try contradiction
    next st found =>
      have id := lookupId found
      subst s
      have ht : st ∈ m.strands := List.mem_of_find?_eq_some found
      have b := h.bounds st ht
      have l := allow.1
      have fs := h.frames st ht
      split at act <;> try contradiction
      split at act <;> try contradiction
      cases hp : st.pending with
      | cons p rest =>
        simp only [hp] at act
        have ps := h.pending st ht
        rw [hp] at ps
        exact pendingInv (st := { st with pending := rest, steps := st.steps + 1 }) h b l fs (fun q hq => ps q (List.mem_cons_of_mem _ hq))
          (ps p (by simp)) act
      | nil =>
        cases hm : st.mode <;> simp only [hp, hm] at act
        case run =>
          refine rowInv (env := env) (eff := eff) h allow found hm hp ?_
          simpa only [hp, hm] using act
        case joining =>
          split at act <;> try contradiction
          split at act <;> try contradiction
          next v' reduce =>
            split at act <;> try contradiction
            next w join =>
              cases act
              have a := ((emit _ _).trans (reducesAdvance reduce)).trans (resultsAdvance join)
              refine h.finish b l ((a.trans (emit _ _)).trans (storeChange _ _)) _ (gotoId _ _)
                (framesGoto fs) ?_
              unfold Strand.goto
              split <;> simp
        case host =>
          split at act <;> try contradiction
          next v' write =>
            cases act
            refine h.finish b l ((emit _ _).trans (writeAdvance write)) _ (gotoId _ _)
              (framesGoto fs) ?_
            unfold Strand.goto
            split <;> simp
        case atomic o hdr seen pt =>
          exact atomicInv (st := { st with
            steps := st.steps + 1, pending := [], mode := .atomic o hdr seen pt }) h b l fs rfl act

private theorem extend {x y z : Machine P} (f : Reaches c env x y) (g : Reaches c env y z) :
    Reaches c env x z := by
  induction f with
  | refl => exact g
  | step _ _ _ _ e _ ih => exact .step _ _ _ _ e (ih g)

private theorem along {start : Machine P} (path : Reaches c env m n) (h : Inv d m)
    (past : Reaches c env start m)
    (allow : ∀ u s, Reaches c env start u → (∃ v, stepBy c env u s = some v ∧ Reaches c env v n) →
      Permits d c u s) : Inv d n := by
  induction path with
  | refl => exact h
  | step a b z s step rest ih =>
    exact ih (stepInv h (allow a s past ⟨b, step, rest⟩) step)
      (extend past (.step _ _ _ s step (.refl _))) allow

private def basic (keys : List (StrandId × MemberKey) := []) : Keep := { members := keys }

private theorem free (keys : List (StrandId × MemberKey)) : Permits (basic keys) c m s := by
  refine ⟨trivial, ?_⟩
  intro t f fs store evs ctl _ _ _ _ row
  clear row
  cases ctl <;> try trivial
  case call _ _ dest _ => cases dest <;> trivial
  case scopeExit => exact fun _ _ => trivial

private theorem reachable (r : Reaches c env (Machine.start c) m) : Inv (basic []) m := by
  refine along r ?_ (.refl _) (fun _ _ _ _ => free _)
  constructor <;> simp [Machine.start, Bound, basic, FrameOK]

/-! Only the starter steps at the launch. By the bounds just before it,
the new identity has no old frame, queued release or event. -/

private def waiting (y : StrandId) : Keep where
  allow s := s ≠ y
  dest s _ _ := s ≠ y
  rel s _ _ := s ≠ y

private theorem launchInv {b : MemberSite P} {y : StrandId} {k : MemberKey}
    (occ : b.Occurs c env m) (starts : b.Starts y k) : Inv (waiting y) b.start := by
  obtain ⟨before, found, _, _, _, _, _, step, _⟩ := occ
  have h := reachable before
  have fresh : ∀ x, Bound b.before x → x ≠ y := by
    intro x hx eq
    have lt := hx _ _ (eq.trans starts.2.2.2.2.1)
    exact (Nat.not_lt_of_le (Nat.le_add_right _ _)) lt
  have other : b.starter.id ≠ y := fresh _ (h.bounds _ (List.mem_of_find?_eq_some found))
  have pre : Inv (waiting y) b.before := by
    refine ⟨h.record, h.bounds, fun e he => ⟨(h.seen e he).1, fresh _ (h.seen e he).1⟩,
      h.fresh, h.members, ?_, ?_, fun t ht no => False.elim (no (fresh _ (h.bounds _ ht)))⟩
    · exact fun t ht f hf => ⟨(h.frames t ht f hf).1, fun _ _ => fresh _ (h.bounds t ht)⟩
    · intro t ht q hq
      cases q with
      | endOfLife => exact h.pending t ht _ hq
      | release => exact Or.inr (fresh _ (h.bounds t ht))
  refine stepInv pre ⟨other, ?_⟩ step
  intro t f fs store evs ctl _ _ _ _ row
  clear row
  cases ctl <;> try trivial
  case call _ _ dest _ => cases dest <;> first | exact other | trivial
  case scopeExit => exact fun _ _ => other

private theorem soloInv {start : Machine P} {y : StrandId} (init : Inv (waiting y) start)
    (path : StepsAlone c env.solo y (fun _ => True) start n) : Inv (basic start.members) n := by
  have first : Inv (basic start.members) start := by
    refine ⟨init.record, init.bounds, fun e he => ⟨(init.seen e he).1, trivial⟩, init.fresh,
      fun _ h => h, ?_, ?_, fun _ _ no => False.elim (no trivial)⟩
    · exact fun t ht f hf => ⟨(init.frames t ht f hf).1, fun _ _ => trivial⟩
    · intro t ht q hq
      cases q with
      | endOfLife => exact init.pending t ht _ hq
      | release => exact Or.inr trivial
  suffices ∀ x z, StepsAlone c env.solo y (fun _ => True) x z →
      Inv (basic start.members) x → Inv (basic start.members) z from this _ _ path first
  intro x z steps inv
  induction steps with
  | refl => exact inv
  | step _ _ _ _ e _ ih => exact ih (stepInv inv (free _) e)

/-- Store the evidence at the selecting step. A frame retains the unredirected
destination and its new activation, a pending release retains the redirected
place and the precise walk. -/
private def saved (c : C) (env : Env) (start m : Machine P) (y : StrandId)
    (reach : StrandReach) : Keep where
  dest s act p := s = y → ∀ (t : Strand P) (a : Access) g gs, t.reach = reach →
    t.frames = g :: gs → g.dest = some p → g.act = act →
    a.place = t.reached p → a.kind = .write → MemberSavedPlace c env start m y t a
  rel s p w := s = y → ∀ (t : Strand P) (a : Access) rest, t.pending = .release p w :: rest →
    a.place = p → a.kind = .consume → MemberSavedPlace c env start m y t a

private theorem savedInv {start : Machine P} {y : StrandId} {k : MemberKey} {st : Strand P}
    (rows : RowsStayLocalIn c env m) (hist : MemberHistory c env start m y k st)
    (init : Inv (waiting y) start) : Inv (saved c env start m y st.reach) m := by
  obtain ⟨before, s, prior, step, later, _⟩ := hist.birth
  have toStart : Reaches c env (Machine.start c) start :=
    extend prior (.step before start start s step (.refl _))
  have first : Inv (saved c env start m y st.reach) start := by
    refine ⟨init.record, init.bounds, fun e he => ⟨(init.seen e he).1, trivial⟩, init.fresh,
      init.members, ?_, ?_, fun _ _ no => False.elim (no trivial)⟩
    · intro t ht f hf
      obtain ⟨eq, no⟩ := init.frames t ht f hf
      exact ⟨eq, fun p hp sy => False.elim (no p hp sy)⟩
    · intro t ht q hq
      have ok := init.pending t ht q hq
      cases q with
      | endOfLife => exact ok
      | release =>
        rcases ok with cleanup | no
        · exact Or.inl cleanup
        · exact Or.inr (fun sy => False.elim (no sy))
  refine along later first (.refl _) ?_
  intro u i past future
  refine ⟨trivial, ?_⟩
  intro r f fs store evs ctl found run empty stack row
  have id := lookupId found
  have taken : StepTaken c env m u i := ⟨extend toStart past, future⟩
  have src := rows.1 u r f fs store evs ctl (id.symm ▸ taken)
    (List.mem_of_find?_eq_some found) run empty stack row
  have loc (p) (mem : p ∈ ctl.places) : LocalTo [u.store] f.act r.reach.redirect p :=
    src.2.2.2.2 p (List.mem_append_left _ (List.mem_append_right _ mem))
  clear id
  have reach (eq : i = y) : r.reach = st.reach := by
    obtain ⟨v, hv, tail⟩ := future
    obtain ⟨t, ht, _, rt, _⟩ := hist.live u past (.step _ _ _ _ hv tail)
    rw [eq, ht] at found
    cases found
    exact rt
  cases ctl <;> try trivial
  case call entry args dest resume =>
    cases dest with
    | none => trivial
    | some p =>
      intro eq t a g gs tr tg gd ga place write
      subst i
      refine ⟨u, r, f, fs, store, evs, _, p, past, taken, found, stack, run, empty,
        row, loc p (by simp [Control.places]), ?_, Or.inl ⟨entry, args, resume, g, gs,
          rfl, tg, gd, ga, write⟩⟩
      rw [place, Strand.reached, Strand.reached, tr, reach rfl]
  case scopeExit ends rel next =>
    intro x hx eq t a rest head place consume
    subst i
    obtain ⟨p, w⟩ := x
    exact ⟨u, r, f, fs, store, evs, _, p, past, taken, found, stack, run, empty,
      row, loc p (List.mem_append_right _ (List.mem_map.mpr ⟨(p, w), hx, rfl⟩)),
      place, Or.inr ⟨ends, rel, next, w, rest, rfl, hx, by rw [place]; exact head, consume⟩⟩

private theorem savedRelease {start : Machine P} {y : StrandId} {st t : Strand P}
    (h : Inv (saved c env start m y st.reach) m) (found : m.strand? y = some st)
    (ctl : MemberControl m n st t) {p : Place} {w : Walk} {rest : List Pending}
    (head : t.pending = .release p w :: rest) (a : Access)
    (place : a.place = p) (kind : a.kind = .consume) : MemberSavedPlace c env start m y t a := by
  have program := ctl.2.2.2.2.1 (.release p w) (by simp [head])
  have mem : Pending.release p w ∈ st.pending.filter (Pending.programPlace m) := by
    rw [ctl.2.2.2.1]
    exact List.mem_filter.mpr ⟨by simp [head], program⟩
  obtain ⟨inQueue, live⟩ := List.mem_filter.mp mem
  rcases h.pending st (List.mem_of_find?_eq_some found) _ inQueue with clean | source
  · rw [clean.notProgram] at live
    contradiction
  · exact source (lookupId found) t a rest head place kind

/-! Trace segments of an isolated step. Until the final strand replacement,
the running origin is unchanged. A program access cannot immediately follow
a non-receiving end of life on this strand. -/

private def stamped (s o : StrandId) (ks : List EvKind) : List Event :=
  ks.map fun k => ⟨s, k, o⟩

private def Clean (ks : List EvKind) : Prop :=
  ∀ o, EvKind.endOfLife o false ∉ ks

private def Quiet (ks : List EvKind) : Prop :=
  Clean ks ∧ ∀ a, EvKind.access a ∉ ks

private theorem Quiet.append {ks ls : List EvKind} (a : Quiet ks) (b : Quiet ls) :
    Quiet (ks ++ ls) :=
  ⟨fun o h => (List.mem_append.mp h).elim (a.1 o) (b.1 o),
   fun x h => (List.mem_append.mp h).elim (a.2 x) (b.2 x)⟩

private def Clear (xs : List Event) (s : StrandId) : Prop :=
  ∀ o z, xs.reverse.find? (·.strand == s) ≠ some ⟨s, .endOfLife o false, z⟩

private theorem clearAppend {xs : List Event} {ks : List EvKind} {z : StrandId} (h : Clean ks)
    (base : ks = [] → Clear xs s) : Clear (xs ++ stamped s z ks) s := by
  intro o r eq
  rw [List.reverse_append] at eq
  cases e : (stamped s z ks).reverse with
  | nil =>
    have no : ks = [] := by simpa [stamped] using e
    rw [e, List.nil_append] at eq
    exact base no o r eq
  | cons a rest =>
    have mem : a ∈ stamped s z ks := List.mem_reverse.mp (by rw [e]; simp)
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mem
    simp [e] at eq
    obtain ⟨rfl, _⟩ := eq
    exact h o hk

private def Ready (m : Machine P) (y : StrandId) : Prop :=
  ∀ t, m.strand? y = some t → t.mode = .run ∧
    ((∀ p ∈ t.pending.head?, p.programPlace m = true) → Clear m.trace.toList y)

private theorem cleanEvents {ks : List EvKind} {y z : StrandId}
    (trace : n.trace.toList = m.trace.toList ++ stamped y z ks) :
    stepEvents m n = stamped y z ks := by
  unfold stepEvents
  rw [trace, show m.trace.size = m.trace.toList.length by simp, List.drop_left]

private theorem accessIndex {ks : List EvKind} {y z : StrandId} {e : Event} {a : Access}
    (trace : n.trace.toList = m.trace.toList ++ stamped y z ks)
    (clean : Clean ks) (clear : Clear m.trace.toList y)
    (mem : e ∈ stepEvents m n) (kind : e.kind = .access a) :
    e.origin = z ∧ ∃ i, n.trace[i]? = some e ∧ n.objectReleaseAt i = false := by
  rw [cleanEvents trace] at mem
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mem
  change k = .access a at kind
  subst k
  obtain ⟨before, after, eq⟩ := List.append_of_mem hk
  let xs := m.trace.toList ++ stamped y z before
  have prior : Clear xs y := clearAppend (ks := before)
    (fun o h => clean o (eq.symm ▸ List.mem_append_left _ h)) (fun _ => clear)
  have full : n.trace.toList = xs ++ ⟨y, .access a, z⟩ :: stamped y z after := by
    simp [trace, eq, xs, stamped, List.append_assoc]
  have atI : n.trace[xs.length]? = some ⟨y, .access a, z⟩ := by
    rw [← Array.getElem?_toList, full, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  refine ⟨rfl, xs.length, atI, ?_⟩
  unfold Machine.objectReleaseAt
  rw [atI, full, List.take_left]
  split
  · next strand p origin eq =>
    cases eq
    cases h : n.cleanupObject? p with
    | none => rfl
    | some o => simp; exact prior o _
  · rfl

private structure Part (s : StrandId) (m n : Machine P) (ks : List EvKind) : Prop where
  record : n.record = m.record
  strands : n.strands = m.strands
  acts : n.store.acts = m.store.acts
  trace : m.record = true → n.trace.toList = m.trace.toList ++ stamped s (m.originOf s) ks

private theorem Part.trans {ks ls : List EvKind} (a : Part s m n ks) (b : Part s n u ls) :
    Part s m u (ks ++ ls) := by
  refine ⟨b.record.trans a.record, b.strands.trans a.strands, b.acts.trans a.acts, ?_⟩
  intro recd
  have org : n.originOf s = m.originOf s := by
    simp only [Machine.originOf, Machine.strand?, a.strands]
  rw [b.trace (a.record.trans recd), a.trace recd, org]
  simp [stamped, List.append_assoc]

private theorem emitting (m : Machine P) (s : StrandId) (ks : List EvKind) :
    Part s m (m.emit s ks) ks := by
  unfold Machine.emit
  split
  · exact ⟨rfl, rfl, rfl, fun _ => by simp [stamped]⟩
  · next no => exact ⟨rfl, rfl, rfl, fun h => False.elim (no h)⟩

private theorem unchanged (acts : n.store.acts = m.store.acts) (r : n.record = m.record)
    (strands : n.strands = m.strands) (trace : n.trace = m.trace) : Part s m n [] :=
  ⟨r, strands, acts, fun _ => by simp [trace, stamped]⟩

private theorem putActs {a b : Store} {p : Place} {v : Option Held}
    (h : a.put p v = some b) : b.acts = a.acts := by
  unfold Store.put at h
  split at h
  · cases h; cases v <;> rfl
  · split at h <;> try contradiction
    all_goals
      obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl

private theorem writePart {hs : List ObjId} {p : Place} {v : Held}
    (h : lifecycleWrite m s hs p v = .ok n) :
    let a : Access := { kind := .write, place := p }
    Part s m n (EvKind.ofWrite a p v) ∧ a.admitted hs = true := by
  unfold lifecycleWrite at h
  dsimp only at h
  split at h <;> try contradiction
  next store ok put =>
    cases h
    have mid : Part s m { m with store } [] := unchanged (putActs put) rfl rfl rfl
    exact ⟨mid.trans (emitting _ _ _), (Bool.and_eq_true_iff.mp ok).2⟩

private theorem endPart {o : ObjId} {qs : List Pending}
    (h : endHandle m s o none = .ok (n, qs)) : Part s m n [.handleEnd o] := by
  simp only [endHandle, ite_self] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> cases h
  all_goals
    refine Part.trans (ks := []) (ls := [.handleEnd o]) ?_ (emitting _ _ _)
    exact unchanged rfl rfl rfl rfl

private theorem endsPart {os : List ObjId} {qs : List Pending}
    (h : endHandles m s os = .ok (n, qs)) : Part s m n (os.map EvKind.handleEnd) := by
  induction os generalizing m qs with
  | nil =>
    rw [endHandles] at h
    cases h
    exact unchanged rfl rfl rfl rfl
  | cons o os ih =>
    rw [endHandles] at h
    split at h <;> try contradiction
    next v ps e =>
      split at h <;> try contradiction
      next u rs f =>
        cases h
        exact (endPart e).trans (ih f)

private theorem releasePart {p : Place} {w : Walk} {qs : List Pending}
    (h : release w m s p = .ok (n, qs)) :
    ∃ ks, Quiet ks ∧ Part s m n (.access { kind := .consume, place := p } :: ks) := by
  unfold release at h
  split at h <;> try contradiction
  next value store _ put =>
    let k := EvKind.access { kind := .consume, place := p }
    let v := ({ m with store } : Machine P).emit s [k]
    have pre : Part s m { m with store } [] := unchanged (putActs put) rfl rfl rfl
    have a : Part s m v [k] := pre.trans (emitting _ _ _)
    cases value with
    | ref | range => cases h; exact ⟨[], by simp [Quiet, Clean], a⟩
    | owned x =>
      have tail (os : List ObjId) : Quiet (os.map EvKind.handleEnd) := by
        simp [Quiet, Clean]
      change endHandles (if x.allocations == 0 then v else v.emit s [.free x.allocations])
        s (w x) = .ok (n, qs) at h
      split at h
      · exact ⟨_, tail _, a.trans (endsPart h)⟩
      · have freed := (emitting v s [EvKind.free x.allocations]).trans (endsPart h)
        have quiet : Quiet [EvKind.free x.allocations] := by simp [Quiet, Clean]
        exact ⟨_, quiet.append (tail (w x)), a.trans freed⟩

private theorem installed (t : Strand P) {x : Strand P}
    (found : (m.setStrand t).strand? t.id = some x) : x = t := by
  have id := lookupId found
  obtain ⟨a, _, eq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
  split at eq
  · exact eq.symm
  · next ne =>
    subst x
    exact False.elim (ne (beq_iff_eq.mpr id))

private theorem pendingReady {st : Strand P} {p : Pending} {eff : List Effect}
    (recd : m.record = true) (run : st.mode = .run) (head : QueueOK d m st.id p)
    (step : pendingStep m st p = .next n eff) : Ready n st.id := by
  cases p with
  | release p w =>
    simp only [pendingStep] at step
    split at step <;> try contradiction
    next v qs e =>
      cases step
      obtain ⟨ks, quiet, a⟩ := releasePart e
      intro t ht
      obtain rfl := installed _ ht
      refine ⟨run, fun _ => ?_⟩
      change Clear v.trace.toList st.id
      rw [a.trace recd]
      apply clearAppend _ (by simp)
      intro o
      simp [quiet.1 o]
  | endOfLife o r =>
    simp only [pendingStep] at step
    split at step <;> try contradiction
    next v qs e =>
      cases step
      intro t ht
      obtain rfl := installed _ ht
      refine ⟨run, ?_⟩
      obtain ⟨b, hb, zero⟩ := (show EmptyObject m o from head)
      simp only [endOfLife, hb] at e
      split at e <;> try contradiction
      cases r with
      | none =>
        simp only [Option.isSome_none] at e
        split at e <;> try contradiction
        next w _ =>
          cases e
          intro program
          have clean : Cleanup
              ((((m.setObj o { b with live := false }).emit st.id [.endOfLife o false]).setStrand
                { st with pending := [.release ⟨b.kind.root o, []⟩ w] ++ st.pending }))
              ⟨b.kind.root o, []⟩ := by
            refine ⟨o, { b with live := false }, ?_, zero, rfl, rfl⟩
            unfold Machine.emit
            split <;> exact (setFound hb _ o).trans (ite_eq_left rfl)
          exact False.elim (Bool.false_ne_true ((clean.notProgram w).symm.trans
            (program _ (by simp))))
      | some dest =>
        dsimp only at e
        split at e <;> try contradiction
        split at e <;> try contradiction
        split at e <;> try contradiction
        cases e
        intro _
        simp [Machine.emit, Machine.setObj, Machine.setStrand, recd, Clear]

/-! A row's operands belong to its own access list. Its control can then
write a named destination, write the new root, or return through a saved
destination. Binding and dropping activations emit no accesses. -/

private def OutsideActs (o : StrandId) (a b : Store) : Prop :=
  ∀ i : ActId, ¬ o <+: i.1 → (i ∈ a.acts ↔ i ∈ b.acts)

private theorem bindActs (a : Store) (i : ActId) (args : List (String × Held)) :
    (bindArgs a i args).acts = i :: a.acts := by
  have aux (xs : List (String × Held)) (b : Store) :
      (xs.foldl (fun s x => s.setRoot (.binding i x.1) (some x.2)) b).acts = b.acts := by
    induction xs generalizing b with
    | nil => rfl
    | cons _ _ ih => exact ih _
  exact aux args (a.beginActivation i)

private theorem serialMembers (m : Machine P) (o : StrandId) (site k : Nat)
    (ms : List (P × List (String × Held))) :
    let n := (inOrderMembers m o site k ms).1
    n.strands = m.strands ∧ n.record = m.record ∧ n.trace = m.trace ∧
      OutsideActs o m.store n.store := by
  induction ms generalizing m k with
  | nil => exact ⟨rfl, rfl, rfl, fun _ _ => Iff.rfl⟩
  | cons x ms ih =>
    obtain ⟨entry, args⟩ := x
    rw [inOrderMembers]
    dsimp only
    refine ⟨(ih _ _).1, (ih _ _).2.1, (ih _ _).2.2.1, ?_⟩
    intro i outside
    let child := o ++ [(m.counts o).started]
    have diff : i ≠ (child, 0) := by
      intro eq
      subst i
      exact outside ⟨_, rfl⟩
    apply Iff.trans _ ((ih _ _).2.2.2 i outside)
    change _ ↔ i ∈ (bindArgs m.store (child, 0) args).acts
    simp [bindActs, diff]

private theorem quietBind (act : ActId) (args : List (String × Held)) :
    Quiet (bindEvents act args) := by
  constructor <;> intro x h <;>
    obtain ⟨arg, _, he⟩ := List.mem_filterMap.mp h <;>
    cases val : arg.2.targets <;> simp [val] at he

private theorem quietEnd (store : Store) (act : ActId) : Quiet (activationEnd store act) := by
  unfold activationEnd
  split <;> simp [Quiet, Clean]

private theorem quietBindings (ms : List (Frame P × P × List (String × Held))) :
    Quiet (ms.flatMap fun (g, _, args) => bindEvents g.act args) := by
  induction ms with
  | nil => simp [Quiet, Clean]
  | cons x _ ih =>
    obtain ⟨g, _, args⟩ := x
    exact (quietBind g.act args).append ih

private def ControlAccess (st : Strand P) (f : Frame P) (ctl : Control P) (i : ObjId)
    (ks : List EvKind) (a : Access) : Prop :=
  (∃ p ∈ ctl.places, a.place = st.reached p ∧ a.kind = .write ∧ a.claim = false ∧
      a.admitted st.writes = true) ∨
  (∃ kind walk value dest resume, ctl = .create kind walk value dest resume ∧
      a.place = ⟨kind.root i, []⟩ ∧ EvKind.create i ∈ ks) ∨
  (∃ p, f.dest = some p ∧ a.place = st.reached p ∧ a.kind = .write)

private def Output (m n : Machine P) (st : Strand P) (f : Frame P) (ctl : Control P) : Prop :=
  (∀ t, n.strand? st.id = some t → t.mode = .run) ∧
  (f.act.1 = f.origin → OutsideActs f.origin m.store n.store) ∧
  ∃ ks, (m.record = true → n.trace.toList = m.trace.toList ++ stamped st.id (m.originOf st.id) ks) ∧
    Clean ks ∧ ∀ a, EvKind.access a ∈ ks →
      ControlAccess st f ctl (f.origin, (m.counts f.origin).creations) ks a

private theorem runsInstalled {t : Strand P} (run : t.mode = .run) (m : Machine P) :
    ∀ x, (m.setStrand t).strand? t.id = some x → x.mode = .run := by
  intro x found
  rw [installed t found]
  exact run

private theorem quietOutput {st : Strand P} {f : Frame P} {ctl : Control P}
    {ks : List EvKind} (quiet : Quiet ks)
    (run : ∀ t, n.strand? st.id = some t → t.mode = .run)
    (acts : f.act.1 = f.origin → OutsideActs f.origin m.store n.store)
    (trace : m.record = true → n.trace.toList = m.trace.toList ++ stamped st.id (m.originOf st.id) ks) :
    Output m n st f ctl :=
  ⟨run, acts, ks, trace, quiet.1, fun a h => False.elim (quiet.2 a h)⟩

private theorem writeList (a : Access) (v : Held) :
    Clean (EvKind.ofWrite a a.place v) ∧
    ∀ b, EvKind.access b ∈ EvKind.ofWrite a a.place v → b = a := by
  unfold EvKind.ofWrite RowEvent.ofWrite
  split <;> simp [Clean, RowEvent.toEvKind]

private theorem destOutput {st : Strand P} {f : Frame P} {ctl : Control P} {ks : List EvKind}
    {p : Place} {v : Held} (pre : Part st.id m u ks) (quiet : Quiet ks) (mem : p ∈ ctl.places)
    (write : lifecycleWrite u st.id st.writes (st.reached p) v = .ok n) (t : Strand P)
    (id : t.id = st.id) (run : t.mode = .run) : Output m (n.setStrand t) st f ctl := by
  obtain ⟨part, admit⟩ := writePart write
  have all := pre.trans part
  obtain ⟨clean, onlyWrite⟩ := writeList { kind := .write, place := st.reached p } v
  refine ⟨by rw [← id]; exact runsInstalled run _, ?_, _, all.trace, ?_, ?_⟩
  · intro _ i _
    change _ ↔ i ∈ n.store.acts
    rw [all.acts]
  · exact fun o h => (List.mem_append.mp h).elim (quiet.1 o) (clean o)
  · intro a h
    have eq := onlyWrite a ((List.mem_append.mp h).resolve_left (quiet.2 a))
    subst a
    exact Or.inl ⟨p, mem, rfl, rfl, rfl, admit⟩

private theorem createdOutput {st : Strand P} {f : Frame P} {kind : ObjKind} {walk : Walk}
    {value : Owned} {dest : Place} {pt : P} {fs : List (Frame P)} (run : st.mode = .run)
    (step : create m st.id st.writes (f.origin, (m.counts f.origin).creations) kind walk
      value (st.reached dest) = .ok n) :
    Output m (n.setStrand { st with frames := { f with point := pt } :: fs }) st f
      (.create kind walk value dest pt) := by
  let i := (f.origin, (m.counts f.origin).creations)
  let p : Place := ⟨kind.root i, []⟩
  let v : Machine P := { m with
    store := m.store.setRoot p.root (some (.owned value)),
    objects := m.objects ++ [(i, { kind, handles := 1 })], walks := m.walks ++ [(i, walk)] }
  let ks := [EvKind.create i, .access { kind := .write, place := p }]
  have pre : Part st.id m v [] := unchanged rfl rfl rfl rfl
  change lifecycleWrite (v.emit st.id ks) st.id st.writes (st.reached dest)
    (.owned (.handle i)) = .ok n at step
  obtain ⟨part, admit⟩ := writePart step
  have all := (pre.trans (emitting v st.id ks)).trans part
  obtain ⟨clean, onlyWrite⟩ := writeList { kind := .write, place := st.reached dest } (.owned (.handle i))
  refine ⟨by apply runsInstalled; exact run, ?_, _, all.trace, ?_, ?_⟩
  · intro _ j _
    change _ ↔ j ∈ n.store.acts
    rw [all.acts]
  · intro o h
    exact clean o ((List.mem_append.mp h).resolve_left (by simp [ks]))
  · intro a h
    rcases List.mem_append.mp h with root | written
    · simp [ks] at root
      subst a
      exact Or.inr (Or.inl ⟨kind, walk, value, dest, pt, rfl, rfl,
        List.mem_append_left _ (by simp [ks, i])⟩)
    · have eq := onlyWrite a written
      subst a
      exact Or.inl ⟨dest, by simp [Control.places], rfl, rfl, rfl, admit⟩

private theorem dropActs {f : Frame P} (store : Store) (eq : f.act.1 = f.origin) :
    OutsideActs f.origin store (store.dropActivation f.act) := by
  intro i outside
  have ne : i ≠ f.act := by
    intro h
    rw [h, eq] at outside
    exact outside ⟨[], by simp⟩
  simp [Store.dropActivation, ne]

private theorem retOutput {st : Strand P} {f : Frame P} {fs : List (Frame P)}
    {result : Option Owned} {as : List Access} {eff out : List Effect}
    (running : ∀ t, m.strand? st.id = some t → t.mode = .run) (run : st.mode = .run)
    (step : applyControl env m st f fs (.ret result) as eff = .next n out) :
    Output m n st f (.ret result) := by
  simp only [applyControl] at step
  split at step <;> try contradiction
  split at step
  · cases step
    refine quietOutput (ks := [.ended]) (by simp [Quiet, Clean]) ?_ ?_ ?_
    · intro t ht
      unfold Machine.emit at ht
      split at ht <;> change m.strand? st.id = some t at ht <;>
        exact running _ ht
    · intro eq i _
      unfold Machine.emit
      split <;> exact Iff.rfl
    · intro recd
      simp [Machine.emit, recd, stamped, Machine.originOf, Machine.strand?]
  split at step <;> try contradiction
  split at step <;> try contradiction
  cases fs with
  | nil =>
    dsimp only at step
    cases step
    exact quietOutput (ks := []) (by simp [Quiet, Clean]) (by apply runsInstalled; exact run)
      (fun _ _ _ => Iff.rfl) (by simp [Machine.setStrand, stamped])
  | cons g rest =>
    let ks := activationEnd m.store f.act
    let v := m.emit st.id ks
    let u := { v with store := v.store.dropActivation f.act }
    have a := emitting m st.id ks
    have changeActs (eq : f.act.1 = f.origin) : OutsideActs f.origin m.store u.store := by
      intro i outside
      rw [← a.acts]
      exact dropActs v.store eq i outside
    dsimp only at step
    split at step
    · next p x dest _ =>
        split at step <;> try contradiction
        next w e =>
          cases step
          obtain ⟨part, _⟩ := writePart e
          obtain ⟨clean, onlyWrite⟩ := writeList { kind := .write, place := st.reached p } (.owned x)
          refine ⟨by apply runsInstalled; exact run, ?_, ks ++ EvKind.ofWrite
            { kind := .write, place := st.reached p } (st.reached p) (.owned x), ?_, ?_, ?_⟩
          · intro eq i outside
            change _ ↔ i ∈ w.store.acts
            rw [part.acts]
            exact changeActs eq i outside
          · intro recd
            have org : u.originOf st.id = m.originOf st.id := by
              change v.originOf st.id = _
              simp only [Machine.originOf, Machine.strand?, show v.strands = m.strands from a.strands]
            change w.trace.toList = _
            rw [part.trace (a.record.trans recd)]
            change u.trace.toList ++ stamped st.id (u.originOf st.id) _ = _
            rw [org, show u.trace.toList = _ from a.trace recd]
            simp [stamped, List.append_assoc]
          · exact fun o h => (List.mem_append.mp h).elim ((quietEnd _ _).1 o) (clean o)
          · intro b hb
            obtain rfl := onlyWrite b ((List.mem_append.mp hb).resolve_left ((quietEnd _ _).2 b))
            exact Or.inr (Or.inr ⟨p, dest, rfl, rfl⟩)
    · cases step
      exact quietOutput (quietEnd _ _) (by apply runsInstalled; exact run) changeActs a.trace

private theorem controlOutput {st : Strand P} {f : Frame P} {fs : List (Frame P)}
    {ctl : Control P} {as : List Access} {eff out : List Effect}
    (running : ∀ t, m.strand? st.id = some t → t.mode = .run) (run : st.mode = .run)
    (now : ctl.waits = false) (atomic : ∀ pt, ctl ≠ .atomicEnd pt)
    (step : applyControl env.solo m st f fs ctl as eff = .next n out) :
    Output m n st f ctl := by
  cases ctl <;> simp only [Control.waits] at now
  all_goals try contradiction
  case atomicEnd pt => exact False.elim (atomic pt rfl)
  case ret => exact retOutput running run step
  all_goals simp only [applyControl] at step
  case goto =>
    cases step
    exact quietOutput (ks := []) (by simp [Quiet, Clean])
      (by apply runsInstalled; exact run) (fun _ _ _ => Iff.rfl)
      (by simp [Machine.setStrand, stamped])
  case call entry args dest resume =>
    cases step
    let act : ActId := (f.origin, (m.counts f.origin).acts)
    refine quietOutput (quietBind act args) (by apply runsInstalled; exact run) ?_ ?_
    · intro _ i outside
      have ne : i ≠ act := by
        intro eq
        subst i
        exact outside ⟨[], by simp [act]⟩
      unfold Machine.emit
      split <;> change _ ↔ i ∈ (bindArgs m.store act args).acts <;> simp [bindActs, ne]
    · intro recd
      simp [Machine.setStrand, Machine.setCounts, Machine.emit, recd, stamped, act,
        Machine.originOf, Machine.strand?]
  case overlap ms cells next =>
    let o := f.origin
    let co := m.counts o
    let u := m.setCounts o { co with sites := co.sites + 1 }
    let v := (inOrderMembers u o co.sites 0 ms).1
    let frames := (inOrderMembers u o co.sites 0 ms).2
    let ks := (frames.zip ms).flatMap fun (g, _, args) => bindEvents g.act args
    have ser := serialMembers u o co.sites 0 ms
    have em := emitting v st.id ks
    rw [ite_eq_right (show ¬ env.solo.overlap f.origin (m.counts f.origin).sites = true from
      Bool.false_ne_true)] at step
    cases step
    refine quietOutput (quietBindings (frames.zip ms)) (by apply runsInstalled; exact run) ?_ ?_
    · intro _ i outside
      change _ ↔ i ∈ (v.emit st.id ks).store.acts
      rw [em.acts]
      exact ser.2.2.2 i outside
    · intro recd
      have org : v.originOf st.id = m.originOf st.id := by
        simp only [Machine.originOf, Machine.strand?, show v.strands = m.strands from ser.1]
      change (v.emit st.id ks).trace.toList = _
      rw [em.trace (ser.2.1.trans recd), org, show v.trace = m.trace from ser.2.2.1]
  case create kind walk value p pt =>
    split at step <;> try contradiction
    next v e =>
      cases step
      exact createdOutput (n := v) (fs := fs) (pt := pt) (f := f) (st := st) (dest := p) run e
  case share i p pt =>
    split at step <;> try contradiction
    next v e =>
      cases step
      unfold share at e
      split at e <;> try contradiction
      next b hb =>
        split at e <;> try contradiction
        let u := m.setObj i { b with handles := b.handles + 1 }
        have base : Part st.id m u [] := unchanged rfl rfl rfl rfl
        exact destOutput (f := f) (st := st) (ctl := .share i p pt) (base.trans (emitting u st.id [.share i])) (by simp [Quiet, Clean])
          (p := p) (by simp [Control.places]) e { st with frames := { f with point := pt } :: fs } rfl run
  case scopeExit ends rel pt =>
    split at step <;> try contradiction
    cases step
    split
    · exact quietOutput (ks := []) (by simp [Quiet, Clean]) (by apply runsInstalled; exact run)
        (fun _ _ _ => Iff.rfl) (by simp [Machine.setStrand, stamped])
    · have a := emitting m st.id [.scopeEnd ends]
      refine quietOutput (ks := [.scopeEnd ends]) (by simp [Quiet, Clean])
        (by apply runsInstalled; exact run) ?_ a.trace
      intro _ i _
      change _ ↔ i ∈ (m.emit st.id [.scopeEnd ends]).store.acts
      rw [a.acts]
  case hostNow p pt =>
    split at step <;> try contradiction
    next v e =>
      cases step
      exact destOutput (f := f) (st := st) (ctl := .hostNow p pt)
        (emitting m st.id [.hostNow as]) (by simp [Quiet, Clean])
        (p := p) (by simp [Control.places]) e { st with frames := { f with point := pt } :: fs } rfl run
  case input p pt =>
    split at step <;> try contradiction
    next v e =>
      cases step
      exact destOutput (f := f) (st := st) (ctl := .input p pt)
        (m := m) (u := m) (unchanged rfl rfl rfl rfl) (by simp [Quiet, Clean])
        (p := p) (by simp [Control.places]) e { st with frames := { f with point := pt } :: fs } rfl run

private def Operands (r : StrandReach) (es : List RowEvent) : Prop :=
  ∀ a ∈ RowEvent.accesses es, ∃ p : Place, a.place = p.redirectBy r.redirect

private theorem addOperand {r : StrandReach} {es : List RowEvent} {a : Access}
    (h : Operands r es) (p : Place) (eq : a.place = p.redirectBy r.redirect)
    (ls : List RowEvent) (onlyA : RowEvent.accesses ls = [a]) : Operands r (es ++ ls) := by
  intro b hb
  have parts : RowEvent.accesses (es ++ ls) = RowEvent.accesses es ++ RowEvent.accesses ls := by
    simp only [RowEvent.accesses, List.filterMap_append]
  rw [parts, onlyA] at hb
  rcases List.mem_append.mp hb with old | new
  · exact h b old
  · obtain rfl := List.mem_singleton.mp new
    exact ⟨p, eq⟩

private theorem rowOperands {r : StrandReach} {row : Row P} {store result : Store}
    {es evs : List RowEvent} {ctl : Control P} (h : Operands r es)
    (exec : execRow r row store es = .ok result evs ctl) :
    result.acts = store.acts ∧ Operands r evs := by
  induction row generalizing store es with
  | read p k ih =>
    simp only [execRow] at exec
    split at exec <;> try contradiction
    next v _ _ =>
      let a : Access := { kind := .read, place := p.redirectBy r.redirect }
      exact ih v (addOperand h p (a := a) rfl [.access a none] rfl) exec
  | consume p k mark ih =>
    simp only [execRow] at exec
    split at exec <;> try contradiction
    next v store' _ _ put =>
      let a : Access := { kind := .consume, place := p.redirectBy r.redirect, updateTarget := mark }
      obtain ⟨acts, ops⟩ := ih v (addOperand h p (a := a) rfl
        [.access a (if mark then some v else none)] rfl) exec
      exact ⟨acts.trans (putActs put), ops⟩
  | write p v row ih =>
    simp only [execRow] at exec
    split at exec <;> try contradiction
    next store' _ put =>
      let a : Access := { kind := .write, place := p.redirectBy r.redirect }
      have once : RowEvent.accesses (RowEvent.ofWrite a a.place v) = [a] := by
        unfold RowEvent.ofWrite
        split <;> rfl
      obtain ⟨acts, ops⟩ := ih (addOperand h p (a := a) rfl _ once) exec
      exact ⟨acts.trans (putActs put), ops⟩
  | claim p update k ih =>
    simp only [execRow] at exec
    split at exec <;> try contradiction
    next old _ _ =>
      let a : Access := { kind := .write, place := p.redirectBy r.redirect, claim := true }
      split at exec
      · exact ih old (addOperand h p (a := a) rfl [.access a none] rfl) exec
      · next new _ =>
        split at exec <;> try contradiction
        next store' put =>
          obtain ⟨acts, ops⟩ := ih old (addOperand h p (a := a) rfl [.access a (some new)] rfl) exec
          exact ⟨acts.trans (putActs put), ops⟩
  | outside => cases exec
  | finish => cases exec; exact ⟨rfl, h⟩

private theorem claimsPart (m : Machine P) (as : List Access) :
    Part s m (m.noteClaims as) [] := by
  induction as generalizing m with
  | nil => exact unchanged rfl rfl rfl rfl
  | cons a as ih =>
    simp only [Machine.noteClaims, List.foldl_cons]
    split
    · split
      · next b e =>
          refine Part.trans (ks := []) (ls := []) ?_ (ih _)
          exact unchanged rfl rfl rfl rfl
      · exact ih _
    · exact ih _

private theorem accessMember {es : List RowEvent} {a : Access} :
    EvKind.access a ∈ es.map RowEvent.toEvKind ↔ a ∈ RowEvent.accesses es := by
  constructor
  · intro h
    obtain ⟨e, he, eq⟩ := List.mem_map.mp h
    cases e <;> cases eq
    exact List.mem_filterMap.mpr ⟨_, he, rfl⟩
  · intro h
    obtain ⟨e, he, eq⟩ := List.mem_filterMap.mp h
    cases e <;> cases eq
    exact List.mem_map.mpr ⟨_, he, rfl⟩

private theorem operandPlace {es : List RowEvent} {a : Access}
    (h : a ∈ RowEvent.accesses es) : a.place ∈ RowEvent.places es := by
  obtain ⟨e, he, eq⟩ := List.mem_filterMap.mp h
  cases e <;> cases eq
  exact List.mem_flatMap.mpr ⟨_, he, by simp⟩

private def RowRun (c : C) (env : Env) (m n : Machine P) (t : Strand P) : Prop :=
  ∃ f fs store evs ctl ks, t.frames = f :: fs ∧
    execRow t.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl ∧
    RowSources env m t f evs ctl ∧ Operands t.reach evs ∧
    (∀ x, n.strand? t.id = some x → x.mode = .run) ∧
    (f.act.1 = f.origin → OutsideActs f.origin m.store n.store) ∧
    n.trace.toList = m.trace.toList ++ stamped t.id t.origin (evs.map RowEvent.toEvKind ++ ks) ∧
    Clean (evs.map RowEvent.toEvKind ++ ks) ∧
    ∀ a, EvKind.access a ∈ ks →
      ControlAccess t f ctl (f.origin, (m.counts f.origin).creations) ks a

private theorem rowRun {t : Strand P} {eff : List Effect}
    (recd : m.record = true) (found : m.strand? t.id = some t)
    (run : t.mode = .run) (empty : t.pending = []) (solo : SoloRow c env m t.id)
    (step : rowStep c env.solo m { t with steps := t.steps + 1 } = .next n eff) :
    RowRun c env m n t := by
  simp only [rowStep] at step
  split at step <;> try contradiction
  next f fs stack =>
    split at step <;> try contradiction
    next store evs ctl row =>
      obtain ⟨now, src, _, atomic⟩ := solo t f fs store evs ctl found run empty stack row
      obtain ⟨acts, operands⟩ := rowOperands (r := t.reach) (es := [])
        (by simp [Operands, RowEvent.accesses]) row
      let ks := evs.map RowEvent.toEvKind
      let v := ({ m with store } : Machine P).emit t.id ks
      let u := v.noteClaims (RowEvent.accesses evs)
      have a : Part t.id m { m with store } [] := unchanged acts rfl rfl rfl
      have b : Part t.id m u ks := by
        simpa only [List.nil_append, List.append_nil] using
          ((a.trans (emitting _ _ ks)).trans (claimsPart v (RowEvent.accesses evs)))
      have co : u.origins = m.origins := (afterRow (s := t.id) m store evs).2
      have lookup : u.strand? t.id = some t := by
        unfold Machine.strand?
        rw [b.strands]
        exact found
      have running : ∀ x, u.strand? t.id = some x → x.mode = .run := by
        intro x hx
        rw [lookup] at hx
        cases hx
        exact run
      obtain ⟨mode, changed, tail, trace, clean, source⟩ :=
        controlOutput (st := { t with steps := t.steps + 1 }) (f := f) (fs := fs)
          (env := env) (m := u) running run now atomic step
      refine ⟨f, fs, store, evs, ctl, tail, stack, row, src, operands, mode, ?_, ?_, ?_, ?_⟩
      · intro eq i out
        rw [← b.acts]
        exact changed eq i out
      · have org : m.originOf t.id = t.origin := by simp [Machine.originOf, found]
        have org' : u.originOf t.id = t.origin := by simp [Machine.originOf, lookup]
        have total : n.trace.toList = u.trace.toList ++ stamped t.id (u.originOf t.id) tail :=
          trace (b.record.trans recd)
        rw [total, b.trace recd, org, org']
        simp [stamped, ks, List.append_assoc]
      · intro o h
        rcases List.mem_append.mp h with prev | last
        · obtain ⟨e, _, eq⟩ := List.mem_map.mp prev
          cases e <;> contradiction
        · exact clean o last
      · have counts : m.counts f.origin = u.counts f.origin := by
          simp only [Machine.counts, co]
        rw [counts]
        exact source

private theorem soloReadyStep {y : StrandId} (inv : Inv d m) (ready : Ready m y)
    (solo : SoloRow c env m y) (step : stepBy c env.solo m y = some n) : Ready n y := by
  cases found : m.strand? y with
  | none => cases ended : m.ended <;> simp [stepBy, stepStrand, ended, found] at step
  | some t =>
    have id := lookupId found
    subst y
    obtain ⟨run, clear⟩ := ready _ found
    obtain ⟨v, eff, act, rfl⟩ := taken found run step
    change Ready v t.id
    cases hp : t.pending with
    | cons p rest =>
      simp only [hp] at act
      have head := inv.pending t (List.mem_of_find?_eq_some found) p (by simp [hp])
      exact pendingReady (st := { t with pending := rest, steps := t.steps + 1 })
        inv.record run head act
    | nil =>
      simp only [hp] at act
      obtain ⟨_, _, _, _, _, _, _, _, _, _, mode, _, trace, clean, _⟩ :=
        rowRun (n := v) (eff := eff) inv.record found run hp solo (by simpa only [hp] using act)
      intro x hx
      refine ⟨mode x hx, fun _ => ?_⟩
      change Clear v.trace.toList t.id
      rw [trace]
      exact clearAppend clean (fun _ => clear (by simp [hp]))

private theorem snoc {start : Machine P} {y : StrandId}
    (path : StepsAlone c env y (fun _ => True) start m) (step : stepBy c env m y = some n) :
    StepsAlone c env y (fun _ => True) start n := by
  induction path with
  | refl => exact .step _ _ _ trivial step (.refl _)
  | step _ _ _ _ e _ ih => exact .step _ _ _ trivial e (ih step)

private theorem soloReady {start : Machine P} {y : StrandId}
    (init : Inv (waiting y) start)
    (rows : ∀ u, StepsAlone c env.solo y (fun _ => True) start u → SoloRow c env u y)
    (path : StepsAlone c env.solo y (fun _ => True) start n) : Ready n y := by
  have first : Ready start y := by
    intro t found
    refine ⟨init.idle t (List.mem_of_find?_eq_some found) (fun no => no (lookupId found)), ?_⟩
    intro _ o z eq
    have mem := List.mem_reverse.mp (List.mem_of_find?_eq_some eq)
    exact (init.seen _ mem).2 rfl
  suffices ∀ x v, StepsAlone c env.solo y (fun _ => True) x v →
      StepsAlone c env.solo y (fun _ => True) start x → Ready x y → Ready v y from
    this _ _ path (.refl _) first
  intro x v rest past ready
  induction rest with
  | refl => exact ready
  | step _ _ _ _ e _ ih =>
    exact ih (snoc past e) (soloReadyStep (soloInv init past) ready (rows _ past) e)

private theorem moveLocal {st t : Strand P} {f : Frame P} {fs : List (Frame P)} {p : Place}
    (bind : MemberBindingsAgree m n st) (frames : st.frames = t.frames)
    (eq : t.frames = f :: fs) (loc : LocalTo [n.store] f.act t.reach.redirect p) :
    LocalTo [m.store] f.act t.reach.redirect p := by
  intro act name root
  rcases loc act name root with self | copy | ⟨store, mem, x, h, value, target⟩
  · exact Or.inl self
  · exact Or.inr (Or.inl copy)
  · obtain rfl := List.mem_singleton.mp mem
    have same := (bind f fs (frames.trans eq) x).2 (Place.binding f.act x)
      (by simp [Place.covers, Place.binding])
    exact Or.inr (Or.inr ⟨m.store, by simp, x, h, same.trans value, target⟩)

private theorem sourceRow {start next : Machine P} {st t : Strand P} {a : Access}
    (savedAt : Inv (saved c env start m t.id st.reach) m)
    (found : m.strand? t.id = some st) (ctl : MemberControl m n st t)
    (bind : MemberBindingsAgree m n st) (inv : Inv d n)
    (empty : t.pending = []) (row : RowRun c env n next t)
    (access : ∃ e ∈ stepEvents n next, e.kind = .access a) :
    MemberRowPlace c m n next t a ∨ MemberSavedPlace c env start m t.id t a := by
  obtain ⟨f, fs, store, evs, control, ks, stack, exec, src, ops, _, _, trace, _, fromCtl⟩ := row
  have loc (p) (mem : p ∈ RowEvent.places evs ++ control.places) :
      LocalTo [m.store] f.act t.reach.redirect p :=
    moveLocal bind ctl.1 stack (src.2.2.2.2 _ (List.mem_append_left _ mem))
  have events := cleanEvents trace
  have inTrace (k : EvKind) (hk : k ∈ evs.map RowEvent.toEvKind ++ ks) :
      ∃ e ∈ stepEvents n next, e.kind = k := by
    rw [events]
    exact ⟨_, List.mem_map.mpr ⟨k, hk, rfl⟩, rfl⟩
  obtain ⟨e, he, kind⟩ := access
  rw [events] at he
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
  change k = .access a at kind
  subst k
  rcases List.mem_append.mp hk with operand | tail
  · have mem := accessMember.mp operand
    obtain ⟨p, hp⟩ := ops a mem
    obtain ⟨prior, rest, split⟩ := List.append_of_mem mem
    refine Or.inl ⟨f, fs, store, evs, control, stack, empty, exec, Or.inl
      ⟨p, prior, rest, hp, loc _ (List.mem_append_left _ (operandPlace mem)), split,
        src.2.2.1.1 prior a rest split, ?_⟩⟩
    intro r hr
    apply inTrace
    apply List.mem_append_left
    apply accessMember.mpr
    rw [split]
    exact List.mem_append_left _ hr
  · rcases fromCtl _ tail with ⟨p, mem, hp, hwrite⟩ |
        ⟨kind, walk, value, dest, pt, eq, hp, create⟩ | ⟨p, dest, hp, write⟩
    · exact Or.inl ⟨f, fs, store, evs, control, stack, empty, exec, Or.inr (Or.inl
        ⟨p, mem, hp, loc _ (List.mem_append_right _ mem), hwrite⟩)⟩
    · exact Or.inl ⟨f, fs, store, evs, control, stack, empty, exec, Or.inr (Or.inr
        ⟨kind, walk, value, dest, pt, eq, hp, inv.absent _, inTrace _ (List.mem_append_right _ create)⟩)⟩
    · have ok := savedAt.frames st (List.mem_of_find?_eq_some found) f
        (by rw [ctl.1, stack]; simp)
      exact Or.inr (ok.2 p dest (lookupId found) t a f fs ctl.2.2.1.symm stack dest rfl hp write)

private def Next (c : C) (env : Env) (start m n next : Machine P) (t : Strand P) : Prop :=
  OutsideActs t.id n.store next.store ∧
  ∀ e ∈ stepEvents n next, ∀ a, e.kind = .access a →
    (∃ i, next.trace[i]? = some e ∧ t.id <+: e.origin ∧ next.objectReleaseAt i = false) ∧
    (MemberRowPlace c m n next t a ∨ MemberSavedPlace c env start m t.id t a)

private theorem nextSources {start next : Machine P} {st t : Strand P}
    (actual : Inv (saved c env start m t.id st.reach) m)
    (found : m.strand? t.id = some st) (lookup : n.strand? t.id = some t)
    (ctl : MemberControl m n st t) (bind : MemberBindingsAgree m n st)
    (live : ∀ f ∈ st.frames, t.id <+: f.act.1)
    (inv : Inv d n) (ready : Ready n t.id) (solo : SoloRow c env n t.id)
    (step : stepBy c env.solo n t.id = some next) : Next c env start m n next t := by
  have frames (f : Frame P) (hf : f ∈ t.frames) : f.act.1 = f.origin ∧ t.id <+: f.origin := by
    have mem : f ∈ st.frames := by rw [ctl.1]; exact hf
    have eq := (actual.frames st (List.mem_of_find?_eq_some found) f mem).1
    exact ⟨eq, eq ▸ live f mem⟩
  have prefixOrigin : t.id <+: t.origin := by
    unfold Strand.origin
    split
    · next f rest eq => exact (frames f (by simp [eq])).2
    · exact ⟨[], by simp⟩
  obtain ⟨run, last⟩ := ready t lookup
  have clear := last ctl.2.2.2.2.1
  obtain ⟨v, eff, step', rfl⟩ := taken lookup run step
  change Next c env start m n v t
  cases hp : t.pending with
  | nil =>
    simp only [hp] at step'
    have row := rowRun (n := v) (eff := eff) inv.record lookup run hp solo
      (by simpa only [hp] using step')
    have details := row
    obtain ⟨f, fs, _, _, _, _, stack, _, _, _, _, acts, trace, clean, _⟩ := details
    constructor
    · intro i out
      obtain ⟨eq, pref⟩ := frames f (by simp [stack])
      exact acts eq i (fun inside => out (pref.trans inside))
    · intro e he a kind
      obtain ⟨org, i, hi, no⟩ := accessIndex trace clean clear he kind
      exact ⟨⟨i, hi, by rw [org]; exact prefixOrigin, no⟩,
        sourceRow actual found ctl bind inv hp row ⟨e, he, kind⟩⟩
  | cons p rest =>
    have program := ctl.2.2.2.2.1 p (by simp [hp])
    cases p with
    | endOfLife => contradiction
    | release p w =>
      simp only [hp, pendingStep] at step'
      split at step' <;> try contradiction
      next u qs e =>
        cases step'
        obtain ⟨ks, quiet, part⟩ := releasePart e
        have org : n.originOf t.id = t.origin := by simp [Machine.originOf, lookup]
        have trace := part.trace inv.record
        rw [org] at trace
        have clean : Clean (.access { kind := .consume, place := p } :: ks) := by
          intro o
          simp [quiet.1 o]
        constructor
        · intro i _
          change _ ↔ i ∈ u.store.acts
          rw [part.acts]
        · intro ev he a kind
          change ev ∈ stepEvents n u at he
          obtain ⟨origin, i, hi, no⟩ := accessIndex trace clean clear he kind
          refine ⟨⟨i, hi, by rw [origin]; exact prefixOrigin, no⟩, Or.inr ?_⟩
          rw [cleanEvents trace] at he
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
          change k = .access a at kind
          subst k
          have first := (List.mem_cons.mp hk).resolve_right (quiet.2 a)
          cases first
          exact savedRelease actual found ctl hp _ rfl rfl

variable {Q : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q} {T : Place → Owned → Prop}

private theorem sources {start : Machine P} {y : StrandId} {k : MemberKey} {st : Strand P}
    (facts : MemberFacts c env J V den T m) (hist : MemberHistory c env start m y k st)
    (pos : MemberPosition c env m y k st start n) (bind : MemberBindingsAgree m n st) :
    MemberSources c env V den start m n y := by
  intro p needs
  obtain ⟨t, lookup, _, need⟩ := needs
  refine ⟨t, lookup, ?_⟩
  rcases need with binding | ⟨next, step, access⟩
  · exact Or.inl binding
  refine Or.inr ⟨next, step, ?_⟩
  obtain ⟨r, hr, ctl, _⟩ := pos.control
  rw [lookup] at hr
  cases hr
  have id := lookupId lookup
  subst y
  obtain ⟨b, occ, launched, starts⟩ := hist.launch
  have init : Inv (waiting t.id) start := launched ▸ launchInv occ starts
  have unbarred := MemberSite.unbarred occ facts.faithful.sites facts.permitted starts.2.2.2.1
  have proved : J.obligations ((V k.origin k.site).member k.index) = .proved := by
    rw [starts.2.1, starts.1]
    cases h : J.obligations ((V b.frame.origin (b.before.counts b.frame.origin).sites).member
        k.index) <;> first | rfl | simp [Member.barred, h] at unbarred
  have sound := facts.obligations _ _ _ hist.birth proved
  have inv := soloInv init pos.alone
  have ready := soloReady init (fun u h => (sound u h).2.1) pos.alone
  have actual := savedInv facts.faithful.stayLocal hist init
  obtain ⟨_, _, _, _, reached, _⟩ := hist.birth
  obtain ⟨x, hx, _, _, live, _⟩ := hist.live m reached (.refl _)
  rw [hist.current] at hx
  cases hx
  obtain ⟨acts, event⟩ := nextSources actual hist.current lookup ctl bind
    (fun f hf => (live f hf).1) inv ready (sound n pos.alone).2.1 step
  rcases access with ⟨e, he, a, kind, place⟩ | ⟨act, name, place, diff⟩
  · obtain ⟨⟨i, hi, origin, program⟩, source⟩ := event e he a kind
    have more := snoc pos.alone step
    exact Or.inr ⟨e, he, a, kind, place, (soloInv init more).members,
      (sound next more).2.2.2 i e a hi origin kind program, source⟩
  · refine Or.inl ⟨act, name, place, ?_, diff⟩
    exact Classical.byContradiction (fun outside => diff (acts act outside))

end PlaceSource

/-- The sources of every prospective place follow from the member history,
the position and agreement on the current bindings. -/
theorem memberPlaceSources : MemberPlaceSources := by
  intro C P Q inst c env J V den T m facts y k st start n hist pos bind
  exact PlaceSource.sources facts hist pos bind

end Kernel
