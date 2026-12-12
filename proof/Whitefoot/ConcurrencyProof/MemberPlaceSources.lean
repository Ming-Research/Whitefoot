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
  align : StrandId → Prop := fun _ => False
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
  (d.align s → f.act.1 = f.origin) ∧ ∀ p, f.dest = some p → d.dest s f.act p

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
  ⟨fun h _ _ => ⟨h.record, h.bounds, h.seen, h.fresh, h.members, h.frames, h.pending⟩,
    fun h => h, .refl m⟩

private theorem emit (m : Machine P) (ks : List EvKind) :
    Advances s m (m.emit s ks) := by
  unfold Machine.emit
  split
  · refine ⟨?_, fun h => h, .refl m⟩
    intro d h f l
    refine ⟨h.record, h.bounds, ?_, h.fresh, h.members, h.frames, h.pending⟩
    intro e he
    simp only [Array.toList_append, List.toList_toArray, List.mem_append, List.mem_map] at he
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
  · rw [if_neg e]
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
      exact ⟨v, by rw [setFound h, if_pos rfl], ok za⟩
    · exact ⟨a, by rw [setFound h, if_neg e, ha], za, rfl, id⟩
  refine ⟨?_, fun h => h, z⟩
  intro d g _ _
  refine ⟨g.record, g.bounds, g.seen, ?_, g.members, g.frames,
    fun t ht q hq => z.queue (g.pending t ht q hq)⟩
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
        · simp [h, e, List.find?_cons, ih]
        · simp [h, List.find?_cons, ih]
    rw [aux]
    simp [e]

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
    ⟨up (g.seen e he).1, (g.seen e he).2⟩, ?_, g.members, g.frames, g.pending⟩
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
      · rw [if_pos (beq_iff_eq.mpr zero)] at h
        cases h
        refine ⟨a.trans (emit _ _), ?_⟩
        intro q hq
        obtain rfl := List.mem_singleton.mp hq
        refine ⟨_, _, rfl, v, ?_, zero⟩
        unfold m' Machine.emit
        split <;> exact (setFound hb v o).trans (if_pos rfl)
      · rw [if_neg (fun e => zero (eq_of_beq e))] at h
        cases h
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
        split <;> exact (setFound hb _ o).trans (if_pos rfl)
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
    | none => simp [hx] at h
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
    fun t ht q hq => z.queue (g.pending t ht q hq)⟩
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
    simp only [Machine.emit, Machine.setCounts, Machine.originOf, Machine.strand?]
    split <;> rfl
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
    (hs : ∀ t ∈ new, t.id = o ++ [(m.counts o).started] ∧ t.pending = [] ∧
      ∀ f ∈ t.frames, f.act.1 = f.origin ∧ f.dest = none) :
    Advances s m (({ m with store, strands := m.strands ++ new, members := m.members ++ keys } :
      Machine P).setCounts o { m.counts o with started := (m.counts o).started + 1 }) := by
  let c := { m.counts o with started := (m.counts o).started + 1 }
  have g := grow (s := s) m o c (Nat.le_succ _) (Nat.le_refl _)
  refine ⟨?_, g.bound, .refl m⟩
  intro d h f l
  have b := g.keep h f l
  refine ⟨h.record, ?_, b.seen, b.fresh, fun x hx => List.mem_append_left _ (h.members x hx), ?_, ?_⟩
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
      rw [counts_set, if_pos rfl]
      exact Nat.lt_succ_self _
  · intro t ht x hx
    rcases List.mem_append.mp ht with old | add
    · exact h.frames t old x hx
    · obtain ⟨eq, no⟩ := (hs t add).2.2 x hx
      exact ⟨fun _ => eq, fun p e => by rw [no] at e; contradiction⟩
  · intro t ht q hq
    rcases List.mem_append.mp ht with old | add
    · exact h.pending t old q hq
    · rw [(hs t add).2.1] at hq
      contradiction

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
      exact born _ _ _ [] [_] (by simp)
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | h
      · exact ⟨rfl, rfl⟩
      · exact (ih _ _).2 f h

private theorem Inv.install (h : Inv d m) (t : Strand P) (b : Bound m t.id)
    (fs : ∀ f ∈ t.frames, FrameOK d t.id f) (ps : ∀ q ∈ t.pending, QueueOK d m t.id q) :
    Inv d (m.setStrand t) := by
  refine ⟨h.record, ?_, h.seen, h.fresh, h.members, ?_, ?_⟩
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

private theorem Inv.finish (h : Inv d m) (b : Bound m s) (l : d.allow s)
    (a : Advances s m n) (t : Strand P) (id : t.id = s)
    (fs : ∀ f ∈ t.frames, FrameOK d s f) (ps : ∀ q ∈ t.pending, QueueOK d n s q) :
    Inv d (n.setStrand t) :=
  (a.keep h b l).install t (id.symm ▸ a.bound b) (by rw [id]; exact fs) (by rw [id]; exact ps)

private theorem Inv.ended (h : Inv d m) (v : Held) :
    Inv d { m with ended := some v } :=
  ⟨h.record, h.bounds, h.seen, h.fresh, h.members, h.frames, h.pending⟩

private theorem Inv.commit (h : Inv d m) (eff : List Effect) : Inv d (Kernel.commit m eff) :=
  ⟨h.record, h.bounds, h.seen, h.fresh, h.members, h.frames, h.pending⟩

private theorem framesGoto {st : Strand P} {pt : P}
    (fs : ∀ f ∈ st.frames, FrameOK d s f) : ∀ f ∈ (st.goto pt).frames, FrameOK d s f := by
  unfold Strand.goto
  split
  · exact fs
  · next f rest h =>
    rw [h] at fs
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hr
    · exact fs f (by simp)
    · exact fs x (by simp [hr])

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
  cases ctl <;> simp only [applyControl] at step
  case goto => cases step; exact cont _ _ (.refl _)
  case call entry args dest resume =>
    cases step
    refine h.finish b l (((storeChange _ _).trans (emit _ _)).trans
      (grow _ _ _ (Nat.le_refl _) (Nat.le_refl _))) _ rfl ?_ (by simp [empty])
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨fun _ => rfl, ?_⟩
      intro p eq
      change dest = some p at eq
      subst dest
      exact save
    · exact more _ rfl rfl rfl _ hx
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
  case start =>
    cases step
    refine h.finish b l ((born _ _ _ [_] [] (by simp)).trans (emit _ _)) _ rfl
      (more _ rfl rfl rfl) (by simp [empty])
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
        exact ⟨fun _ => eq, fun _ hp => by rw [no] at hp; contradiction⟩
      · exact more _ rfl rfl rfl _ old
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
      exact h.finish b l (beginAdvance e) _ rfl (more _ rfl rfl rfl) (by simp [empty])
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
    exact h.finish b l ((emit _ _).trans (grow _ _ _ (Nat.le_refl _) (Nat.le_refl _)))
      _ rfl (more _ rfl rfl rfl) (by simp [empty])
  case hostNow =>
    split at step <;> try contradiction
    next v e =>
      cases step
      exact cont _ _ (((emit _ _).trans (writeAdvance e)).trans
        (grow _ _ _ (Nat.le_refl _) (Nat.le_refl _)))
  case input =>
    split at step <;> try contradiction
    next v e =>
      cases step
      exact cont _ _ ((writeAdvance e).trans (grow _ _ _ (Nat.le_refl _) (Nat.le_refl _)))
  case endExecution =>
    cases step
    exact (emit _ _).keep (h.ended _) b l


end PlaceSource
end Kernel
