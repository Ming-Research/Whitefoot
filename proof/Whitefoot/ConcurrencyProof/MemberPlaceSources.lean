module

public import Whitefoot.ConcurrencyLemmas

/-! # Sources of the places needed by a member's next isolated step (#1120)

The statement `MemberPlaceSources` is shared with the member place proof.
-/

@[expose] public section


namespace Kernel
namespace PlaceSource

variable {C P : Type}

/-! The two continuations of a launch use different facts about its strand.
On the actual path remember the rows which saved places. On the isolated
path remember the origins of its frames. Both paths use the same bounds on
fresh names, the same record of which strands are taken members and the
same distinction between program and object releases. -/

abbrev Walk := Owned → List ObjId

/-- What a saved destination, a queued release and a queued drop of an
activation satisfy, which strands may step, and which member entries
persist. A destination is read with the origin of its frame, the frame's
whole list of destinations and the frames below it. -/
structure Keep (F : Type) where
  dest : StrandId → StrandId → List Place → List (Frame F) → Place → Prop :=
    fun _ _ _ _ _ => True
  rel : StrandId → Place → Walk → Prop := fun _ _ _ => True
  drop : StrandId → ActId → Prop := fun _ _ => True
  allow : StrandId → Prop := fun _ => True
  members : List (StrandId × MemberKey) := []

def Bound (m : Machine P) (s : StrandId) : Prop :=
  ∀ o i, s = o ++ [i] → i < (m.counts o).started

private theorem boundRoot (m : Machine P) : Bound m [] := by
  intro o i e
  cases o <;> simp at e

def EmptyObject (m : Machine P) (o : ObjId) : Prop :=
  ∃ b, m.obj? o = some b ∧ b.handles = 0

def Cleanup (m : Machine P) (p : Place) : Prop :=
  ∃ o b, m.obj? o = some b ∧ b.handles = 0 ∧ b.live = false ∧
    p = ⟨b.kind.root o, []⟩

theorem Cleanup.notProgram {m : Machine P} {p : Place} (h : Cleanup m p) (w : Walk) :
    (Pending.release p w).programPlace m = false := by
  obtain ⟨o, b, found, zero, dead, rfl⟩ := h
  cases k : b.kind <;>
    simp [Pending.programPlace, Machine.cleanupObject?, k, ObjKind.root, found, dead, zero]

/-- Each frame's activation is of the frame's origin, and each destination
it saved satisfies `dest` with the frames below it. Those frames do not
change while it is on the stack. -/
inductive StackOK (d : Keep P) (s : StrandId) : List (Frame P) → Prop
  | nil : StackOK d s []
  | cons (g : Frame P) (gs : List (Frame P)) : g.act.1 = g.origin →
      (∀ p ∈ g.dests, d.dest s g.origin g.dests gs p) → StackOK d s gs →
      StackOK d s (g :: gs)

theorem StackOK.head {d : Keep P} {s : StrandId} {g : Frame P} {gs : List (Frame P)}
    (h : StackOK d s (g :: gs)) :
    g.act.1 = g.origin ∧ (∀ p ∈ g.dests, d.dest s g.origin g.dests gs p) ∧ StackOK d s gs := by
  cases h with
  | cons _ _ top saved tail => exact ⟨top, saved, tail⟩

theorem StackOK.origins {d : Keep P} {s : StrandId} :
    ∀ {fs : List (Frame P)}, StackOK d s fs → ∀ f ∈ fs, f.act.1 = f.origin
  | [], _, _, hf => by cases hf
  | _ :: _, h, f, hf => by
    obtain ⟨top, _, tail⟩ := h.head
    rcases List.mem_cons.mp hf with rfl | hf
    · exact top
    · exact StackOK.origins tail f hf

theorem StackOK.map {d e : Keep P} {s s' : StrandId}
    (f : ∀ o ds gs p, d.dest s o ds gs p → e.dest s' o ds gs p) :
    ∀ {fs : List (Frame P)}, StackOK d s fs → StackOK e s' fs
  | [], _ => .nil
  | _ :: _, h => by
    obtain ⟨top, saved, tail⟩ := h.head
    exact .cons _ _ top (fun p hp => f _ _ _ _ (saved p hp)) (StackOK.map f tail)

theorem StackOK.prepend {d : Keep P} {s : StrandId} {rest : List (Frame P)}
    (r : StackOK d s rest) :
    ∀ {new : List (Frame P)}, (∀ f ∈ new, f.act.1 = f.origin ∧ f.dests = []) →
      StackOK d s (new ++ rest)
  | [], _ => r
  | g :: gs, h => by
    have hg := h g (by simp)
    refine .cons g (gs ++ rest) hg.1 (fun p hp => ?_)
      (StackOK.prepend r fun f hf => h f (by simp [hf]))
    rw [hg.2] at hp
    cases hp

theorem StackOK.blank {d : Keep P} {s : StrandId} {fs : List (Frame P)}
    (h : ∀ f ∈ fs, f.act.1 = f.origin ∧ f.dests = []) : StackOK d s fs := by
  simpa using StackOK.prepend (StackOK.nil (d := d) (s := s)) h

def QueueOK (d : Keep P) (m : Machine P) (s : StrandId) : Pending → Prop
  | .endOfLife o _ => EmptyObject m o
  | .release p w => Cleanup m p ∨ d.rel s p w
  | .drop act => d.drop s act

/-- `flags` holds of every machine: a strand with a taken member entry is a
member strand, since member entries and strands get fresh identities. -/
structure Inv (d : Keep P) (m : Machine P) : Prop where
  record : m.record = true
  bounds : ∀ t ∈ m.strands, Bound m t.id
  seen : ∀ e ∈ m.trace.toList, Bound m e.strand ∧ d.allow e.strand
  fresh : ∀ x ∈ m.objects, x.1.2 < (m.counts x.1.1).creations
  members : ∀ x ∈ d.members, x ∈ m.members
  keyed : ∀ x ∈ m.members, Bound m x.1
  flags : ∀ t ∈ m.strands, ∀ k, (t.id, k) ∈ m.members → k.taken = true → t.member = true
  frames : ∀ t ∈ m.strands, StackOK d t.id t.frames
  pending : ∀ t ∈ m.strands, ∀ q ∈ t.pending, QueueOK d m t.id q
  idle : ∀ t ∈ m.strands, ¬ d.allow t.id → t.mode = .run

variable {d : Keep P} {s : StrandId} {m n u : Machine P}

private theorem lookupId {t : Strand P} (e : m.strand? s = some t) : t.id = s := by
  simpa using List.find?_some e

theorem Inv.absent (h : Inv d m) (o : StrandId) :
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
def Zeros (m n : Machine P) : Prop :=
  ∀ o b, m.obj? o = some b → b.handles = 0 →
    ∃ b', n.obj? o = some b' ∧ b'.handles = 0 ∧ b'.kind = b.kind ∧
      (b.live = false → b'.live = false)

theorem Zeros.refl (m : Machine P) : Zeros m m :=
  fun _ b h z => ⟨b, h, z, rfl, id⟩

theorem Zeros.trans (a : Zeros m n) (b : Zeros n u) : Zeros m u := by
  intro o x hx zx
  obtain ⟨y, hy, zy, ky, dy⟩ := a o x hx zx
  obtain ⟨z, hz, zz, kz, dz⟩ := b o y hy zy
  exact ⟨z, hz, zz, kz.trans ky, fun h => dz (dy h)⟩

theorem Zeros.empty (a : Zeros m n) {o : ObjId} (h : EmptyObject m o) :
    EmptyObject n o := by
  obtain ⟨b, hb, z⟩ := h
  obtain ⟨b', hb', z', _⟩ := a o b hb z
  exact ⟨b', hb', z'⟩

theorem Zeros.queue (a : Zeros m n) {q : Pending} (h : QueueOK d m s q) :
    QueueOK d n s q := by
  cases q with
  | endOfLife => exact a.empty h
  | release p w =>
    rcases h with ⟨o, b, hb, z, dead, rfl⟩ | h
    · obtain ⟨b', hb', z', k, dead'⟩ := a o b hb z
      exact Or.inl ⟨o, b', hb', z', dead' dead, by rw [k]⟩
    · exact Or.inr h
  | drop => exact h

/-- Before the final strand replacement, a step can append strands and
member entries, emit events and update objects and counters. -/
structure Advances (s : StrandId) (m n : Machine P) : Prop where
  keep : ∀ {d : Keep P}, Inv d m → Bound m s → d.allow s → Inv d n
  bound : ∀ {x}, Bound m x → Bound n x
  keys : ∀ {x}, Bound m x → ∀ k, (x, k) ∈ n.members → (x, k) ∈ m.members
  zeros : Zeros m n

theorem Advances.refl (m : Machine P) : Advances s m m :=
  ⟨fun h _ _ => h, fun h => h, fun _ _ h => h, .refl m⟩

theorem Advances.trans (a : Advances s m n) (b : Advances s n u) : Advances s m u :=
  ⟨fun h f l => b.keep (a.keep h f l) (a.bound f) l, fun h => b.bound (a.bound h),
   fun h k hk => a.keys h k (b.keys (a.bound h) k hk), a.zeros.trans b.zeros⟩

private theorem storeChange (m : Machine P) (store : Store) (ended : List Root) :
    Advances s m { m with store, endedBindings := ended } :=
  ⟨fun h _ _ => ⟨h.record, h.bounds, h.seen, h.fresh, h.members, h.keyed, h.flags, h.frames,
      h.pending, h.idle⟩, fun h => h, fun _ _ h => h, .refl m⟩

private theorem noteAdvance (m : Machine P) (o : StrandId) (site : Nat) (pt : P) :
    Advances s m (m.noteLaunch o site pt) :=
  ⟨fun h _ _ => ⟨h.record, h.bounds, h.seen, h.fresh, h.members, h.keyed, h.flags, h.frames,
      h.pending, h.idle⟩, fun h => h, fun _ _ h => h, .refl m⟩

private theorem dropAdvance (x : Machine P) (acts : List ActId) :
    Advances s x (x.dropActivations acts) :=
  storeChange x _ _

private theorem dropOne (x : Machine P) (act : ActId) :
    Advances s x (x.dropActivation act) :=
  dropAdvance x [act]

private theorem emit (m : Machine P) (ks : List EvKind) :
    Advances s m (m.emit s ks) := by
  unfold Machine.emit
  split
  · refine ⟨?_, fun h => h, fun _ _ h => h, .refl m⟩
    intro d h f l
    refine ⟨h.record, h.bounds, ?_, h.fresh, h.members, h.keyed, h.flags, h.frames, h.pending,
      h.idle⟩
    intro e he
    simp only [Array.toList_append, List.mem_append, List.mem_map] at he
    rcases he with he | ⟨k, _, rfl⟩
    · exact h.seen e he
    · exact ⟨f, l⟩
  · exact ⟨fun h _ _ => ⟨h.record, h.bounds, h.seen, h.fresh, h.members, h.keyed, h.flags, h.frames,
      h.pending, h.idle⟩, fun h => h, fun _ _ h => h, .refl m⟩

/-- A last return ends at most its replaced activation. -/
private theorem lastAdvance (m : Machine P) (act : ActId) : Advances s m (m.lastReturn s act) := by
  rcases Machine.lastReturn_cases m s act with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq]
  · exact .refl _
  · exact (emit _ _).trans (dropOne _ _)

private theorem markSeen (x : Machine P) (k : Nat) {e : Event}
    (he : e ∈ (x.markHost k).trace.toList) : ∃ e' ∈ x.trace.toList, e'.strand = e.strand := by
  simp only [Machine.markHost, Array.toList_append, Array.toList_map, Array.toList_extract,
    List.extract_eq_take_drop, List.mem_append, List.mem_map] at he
  rcases he with he | ⟨e', he', rfl⟩
  · exact ⟨e, List.mem_of_mem_drop (List.mem_of_mem_take he), rfl⟩
  · exact ⟨e', List.mem_of_mem_drop (List.mem_of_mem_take he'), rfl⟩

/-- A production marks events as the host's, keeping their strands. -/
private theorem markAdvance (x : Machine P) (k : Nat) : Advances s x (x.markHost k) := by
  refine ⟨?_, fun h => h, fun _ _ h => h, .refl x⟩
  intro d h _ _
  refine ⟨h.record, h.bounds, ?_, h.fresh, h.members, h.keyed, h.flags, h.frames, h.pending,
    h.idle⟩
  intro e he
  obtain ⟨e', he', eq⟩ := markSeen x k he
  rw [← eq]
  exact h.seen e' he'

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
  refine ⟨?_, fun h => h, fun _ _ h => h, z⟩
  intro d g _ _
  refine ⟨g.record, g.bounds, g.seen, ?_, g.members, g.keyed, g.flags, g.frames,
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
  refine ⟨?_, up, fun _ _ h => h, .refl m⟩
  intro d g _ _
  refine ⟨g.record, fun t ht => up (g.bounds t ht), fun e he =>
    ⟨up (g.seen e he).1, (g.seen e he).2⟩, ?_, g.members, fun x hx => up (g.keyed x hx),
    g.flags, g.frames, g.pending, g.idle⟩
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

private theorem afterRow (m : Machine P) (store : Store) (es : List RowEvent) (ks : List EvKind) :
    let v := (({ m with store } : Machine P).emit s ks).noteClaims
      (RowEvent.accesses es)
    Advances s m v ∧ v.origins = m.origins := by
  intro v
  have c := claims (s := s) (({ m with store } : Machine P).emit s ks)
    (RowEvent.accesses es)
  refine ⟨((storeChange _ _ _).trans (emit _ _)).trans c.1, c.2.trans ?_⟩
  unfold Machine.emit
  split <;> rfl

private theorem writeAdvance {hs : List ObjId} {p : Place} {v : Held}
    (h : lifecycleWrite m s hs p v = .ok n) : Advances s m n := by
  unfold lifecycleWrite at h
  dsimp only at h
  split at h <;> cases h
  exact (storeChange _ _ _).trans (emit _ _)

private theorem pairsAdvance {hs : List ObjId} {ws : List (Place × Held)}
    (h : writePairs m s hs ws = .ok n) : Advances s m n := by
  induction ws generalizing m with
  | nil =>
    rw [writePairs] at h
    cases h
    exact .refl _
  | cons w ws ih =>
    obtain ⟨p, v⟩ := w
    rw [writePairs] at h
    split at h
    · next u e => exact (writeAdvance e).trans (ih h)
    · contradiction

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

private theorem beginsAdvance {os : List ObjId} (h : beginStatements m s os = .ok n) :
    Advances s m n :=
  beginStatements_keeps (R := fun u => Advances s m u) (fun _ kept one => kept.trans (beginAdvance one)) (.refl m) h

def Ends (m : Machine P) (qs : List Pending) : Prop :=
  ∀ q ∈ qs, ∃ o r, q = .endOfLife o r ∧ EmptyObject m o

theorem Ends.queue {qs : List Pending} (h : Ends m qs) {q} (hq : q ∈ qs) :
    QueueOK d m s q := by
  obtain ⟨o, r, rfl, zero⟩ := h q hq
  exact zero

theorem Ends.append {ps qs : List Pending} (a : Ends m ps) (z : Zeros m n)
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
  exact ⟨((storeChange _ _ _).trans (emit _ _)).trans a, ends⟩

private theorem releaseAdvance {w : Walk} {p : Place} {qs : List Pending}
    (h : release w m s p = .ok (n, qs)) : Advances s m n ∧ Ends n qs := by
  unfold release at h
  split at h
  · next value store _ _ =>
    let m' := ({ m with store } : Machine P).emit s [.access { kind := .consume, place := p }]
    have a : Advances s m m' := (storeChange _ _ _).trans (emit _ _)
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
      exact ⟨((a.trans (emit _ _)).trans (storeChange _ _ _)).trans (emit _ _), by simp⟩

private theorem reduceAdvance {r : StrandReach} {acts : List ActId} {cl : CellPart}
    (h : reduceCell m s r acts cl = .ok n) : Advances s m n := by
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
    (h : reduceCells m s r acts i cells = .ok n) : Advances s m n :=
  reduceCells_keeps (R := Advances s m) h (fun _ _ => emit _ _) (fun _ _ _ _ g first => g.trans (reduceAdvance first))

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
  refine ⟨?_, fun h => h, fun _ _ h => h, z⟩
  intro d g _ _
  refine ⟨g.record, g.bounds, g.seen, ?_, g.members, g.keyed, g.flags, g.frames,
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
      simp [Machine.emit, Machine.setCounts, Machine.originOf, Machine.strand?,
        Machine.noteBindings, hr]
  have move (x : Machine P) (v : Held) (e : lifecycleWrite x s hs dest v = .ok n) :
      Advances s (x.setCounts o c) (n.setCounts o c) := by
    unfold lifecycleWrite at e
    dsimp only at e
    split at e <;> try contradiction
    cases e
    rw [commute]
    exact (storeChange _ _ _).trans (emit _ _)
  have k := move (created.emit s ks) (.owned (.handle i)) h
  rw [commute] at k
  exact ((a.trans b).trans (emit (created.setCounts o c) ks)).trans k

/-- A step that adds strands and member entries gives them the identity
the running origin's count of starts names. -/
private theorem born (m : Machine P) (o : StrandId) (store : Store) (new : List (Strand P))
    (keys : List (StrandId × MemberKey))
    (hs : ∀ t ∈ new, t.id = o ++ [(m.counts o).started] ∧ t.pending = [] ∧ t.mode = .run ∧
      (∀ f ∈ t.frames, f.act.1 = f.origin ∧ f.dests = []) ∧
      ∀ k, (t.id, k) ∈ keys → k.taken = true → t.member = true)
    (hk : ∀ x ∈ keys, x.1 = o ++ [(m.counts o).started]) :
    Advances s m (({ m with store, strands := m.strands ++ new, members := m.members ++ keys } :
      Machine P).setCounts o { m.counts o with started := (m.counts o).started + 1 }) := by
  let c := { m.counts o with started := (m.counts o).started + 1 }
  have g := grow (s := s) m o c (Nat.le_succ _) (Nat.le_refl _)
  have old : ∀ x, Bound m x → x ≠ o ++ [(m.counts o).started] := by
    intro x hx eq
    exact Nat.lt_irrefl _ (hx o _ eq)
  have child : Bound (m.setCounts o c) (o ++ [(m.counts o).started]) := by
    intro j i e
    have rev := congrArg List.reverse e
    simp only [List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append,
      List.cons.injEq, List.reverse_inj] at rev
    obtain ⟨rfl, rfl⟩ := rev
    rw [counts_set, ite_eq_left rfl]
    exact Nat.lt_succ_self _
  refine ⟨?_, g.bound, ?_, .refl m⟩
  · intro d h f l
    have b := g.keep h f l
    refine ⟨h.record, ?_, b.seen, b.fresh, fun x hx => List.mem_append_left _ (h.members x hx),
      ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with prev | add
      · exact b.bounds t prev
      · change Bound (m.setCounts o c) t.id
        rw [(hs t add).1]
        exact child
    · intro x hx
      rcases List.mem_append.mp hx with prev | add
      · exact b.keyed x prev
      · change Bound (m.setCounts o c) x.1
        rw [hk x add]
        exact child
    · intro t ht k hk' tk
      rcases List.mem_append.mp ht with prev | add
      · rcases List.mem_append.mp hk' with key | key
        · exact h.flags t prev k key tk
        · exact False.elim (old _ (h.bounds t prev) (hk _ key))
      · rcases List.mem_append.mp hk' with key | key
        · exact False.elim (old _ (h.keyed _ key) (hs t add).1)
        · exact (hs t add).2.2.2.2 k key tk
    · intro t ht
      rcases List.mem_append.mp ht with prev | add
      · exact h.frames t prev
      · exact StackOK.blank (hs t add).2.2.2.1
    · intro t ht q hq
      rcases List.mem_append.mp ht with prev | add
      · exact h.pending t prev q hq
      · rw [(hs t add).2.1] at hq
        cases hq
    · intro t ht
      rcases List.mem_append.mp ht with prev | add
      · exact h.idle t prev
      · exact fun _ => (hs t add).2.2.1
  · intro x hx k hk'
    rcases List.mem_append.mp hk' with prev | add
    · exact prev
    · exact False.elim (old x hx (hk _ add))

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
    refine born _ _ _ _ _ ?_ ?_ <;> simp

private theorem inOrderAdvance (m : Machine P) (o : StrandId) (site k : Nat)
    (ms : List (P × List (String × Held))) :
    Advances s m (inOrderMembers m o site k ms).1 ∧
    ∀ f ∈ (inOrderMembers m o site k ms).2, f.act.1 = f.origin ∧ f.dests = [] := by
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
          [(child, { origin := o, site, index := k, taken := false })] (by simp)
          (fun x hx => by obtain rfl := List.mem_singleton.mp hx; rfl))
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | h
      · exact ⟨rfl, rfl⟩
      · exact (ih _ _).2 f h

theorem Inv.install (h : Inv d m) (t : Strand P) (b : Bound m t.id)
    (allowed : d.allow t.id)
    (fl : ∀ k, (t.id, k) ∈ m.members → k.taken = true → t.member = true)
    (fs : StackOK d t.id t.frames) (ps : ∀ q ∈ t.pending, QueueOK d m t.id q) :
    Inv d (m.setStrand t) := by
  refine ⟨h.record, ?_, h.seen, h.fresh, h.members, h.keyed, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    split
    · exact b
    · exact h.bounds v hv
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    split
    · exact fl
    · exact h.flags v hv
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

theorem Inv.finish (h : Inv d m) (b : Bound m s) (l : d.allow s)
    (a : Advances s m n) (t : Strand P) (id : t.id = s)
    (fl : ∀ k, (s, k) ∈ m.members → k.taken = true → t.member = true)
    (fs : StackOK d s t.frames) (ps : ∀ q ∈ t.pending, QueueOK d n s q) :
    Inv d (n.setStrand t) :=
  (a.keep h b l).install t (id.symm ▸ a.bound b) (id.symm ▸ l)
    (by rw [id]; exact fun k hk tk => fl k (a.keys b k hk) tk) (by rw [id]; exact fs)
    (by rw [id]; exact ps)

theorem Inv.ended (h : Inv d m) (v : List Held) :
    Inv d { m with ended := some v } :=
  ⟨h.record, h.bounds, h.seen, h.fresh, h.members, h.keyed, h.flags, h.frames, h.pending, h.idle⟩

theorem Inv.commit (h : Inv d m) (eff : List Effect) : Inv d (Kernel.commit m eff) :=
  ⟨h.record, h.bounds, h.seen, h.fresh, h.members, h.keyed, h.flags, h.frames, h.pending, h.idle⟩

private theorem framesGoto {st : Strand P} {pt : P}
    (fs : StackOK d s st.frames) : StackOK d s (st.goto pt).frames := by
  unfold Strand.goto
  split
  · next f rest h =>
    rw [h] at fs
    obtain ⟨top, saved, tail⟩ := fs.head
    exact .cons _ _ top saved tail
  · exact fs

private theorem gotoId (t : Strand P) (pt : P) : (t.goto pt).id = t.id := by
  unfold Strand.goto
  split <;> rfl

private theorem gotoMember (t : Strand P) (pt : P) : (t.goto pt).member = t.member := by
  unfold Strand.goto
  split <;> rfl

/-- What the control may save, in the store before its operands ran: a
call's destinations with the caller frames below the callee, a scope exit's
or a tail transfer's releases, a tail transfer's drop of the replaced
activation, and a discarded result's release and drop. -/
def CanSave (d : Keep P) (s : StrandId) (st : Strand P) (f : Frame P)
    (fs : List (Frame P)) : Control P → Prop
  | .call _ _ dests resume =>
    ∀ p ∈ dests, d.dest s f.origin dests ({ f with point := resume } :: fs) p
  | .scopeExit _ rel _ => ∀ x ∈ rel, d.rel s (st.reached x.1) x.2
  | .tail _ _ rel => (∀ x ∈ rel, d.rel s (st.reached x.1) x.2) ∧ d.drop s f.act
  | .ret _ => st.member = false → (∀ p w, d.rel s p w) ∧ ∀ a, d.drop s a
  | _ => True

def RowPermits [Code C P] (d : Keep P) (c : C) (m : Machine P) (s : StrandId) : Prop :=
  d.allow s ∧ ∀ t f fs store evs ctl, m.strand? s = some t → t.mode = .run →
    t.pending = [] → t.frames = f :: fs →
    execRow t.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl →
    CanSave d s t f fs ctl

def Permits [Code C P] (d : Keep P) (c : C) (m : Machine P) : StepSource → Prop
  | .strand s => RowPermits d c m s
  | .host s => d.allow s
  | .terminate => d.allow []

private theorem pendingInv {st : Strand P} {p : Pending} {eff : List Effect}
    (h : Inv d m) (b : Bound m st.id) (l : d.allow st.id)
    (fl : ∀ k, (st.id, k) ∈ m.members → k.taken = true → st.member = true)
    (fs : StackOK d st.id st.frames)
    (ps : ∀ q ∈ st.pending, QueueOK d m st.id q) (head : QueueOK d m st.id p)
    (step : pendingStep m st p = .next n eff) : Inv d n := by
  have done : ∀ (v : Machine P) (qs : List Pending), Advances st.id m v →
      (∀ q ∈ qs, QueueOK d v st.id q) →
      Inv d (v.setStrand { st with pending := qs ++ st.pending }) := by
    intro v qs a ok
    refine h.finish b l a _ rfl fl fs ?_
    intro q hq
    rcases List.mem_append.mp hq with add | prev
    · exact ok q add
    · exact a.zeros.queue (ps q prev)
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
  | drop act =>
    simp only [pendingStep] at step
    split at step <;> try contradiction
    cases step
    have a : Advances st.id m ((m.emit st.id (activationEnd m act)).dropActivation act) :=
      (emit _ _).trans (dropOne _ _)
    exact h.finish b l a _ rfl fl fs (fun q hq => a.zeros.queue (ps q hq))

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

/-- A discarded result is released by its own strand, which is no member. -/
private theorem retDiscard {st : Strand P} {f : Frame P} {walk : Walk} {v : Machine P}
    {x : Held} {eff out : List Effect}
    (h : Inv d m) (b : Bound m st.id) (l : d.allow st.id)
    (fl : ∀ k, (st.id, k) ∈ m.members → k.taken = true → st.member = true)
    (save : st.member = false → (∀ p w, d.rel st.id p w) ∧ ∀ a, d.drop st.id a)
    (nm : ¬ st.member = true)
    (write : lifecycleWrite m st.id st.writes (discardedResultPlace f.act) x = .ok v)
    (step : StrandStep.next (v.setStrand
      { st with frames := [], resultRelease := none,
                pending := [.release (discardedResultPlace f.act) walk, .drop f.act] }) eff =
      .next n out) :
    Inv d n := by
  cases step
  have ok := save (Bool.eq_false_iff.mpr nm)
  refine h.finish b l (writeAdvance write) _ rfl fl .nil ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact Or.inr (ok.1 _ _)
  · exact ok.2 _

private theorem controlInv {env : Env} {st : Strand P} {f : Frame P} {fs : List (Frame P)}
    {ctl : Control P} {as : List Access} {eff out : List Effect}
    (h : Inv d m) (b : Bound m st.id) (l : d.allow st.id)
    (fl : ∀ k, (st.id, k) ∈ m.members → k.taken = true → st.member = true)
    (empty : st.pending = []) (stack : st.frames = f :: fs)
    (frames : StackOK d st.id st.frames)
    (save : CanSave d st.id st f fs ctl)
    (step : applyControl env m st f fs ctl as eff = .next n out) : Inv d n := by
  rw [stack] at frames
  obtain ⟨top, saved, tail⟩ := frames.head
  have here : ∀ pt, StackOK d st.id ({ f with point := pt } :: fs) :=
    fun _ => .cons _ _ top saved tail
  have kept : StackOK d st.id st.frames := by rw [stack]; exact .cons _ _ top saved tail
  have cont : ∀ pt (v : Machine P), Advances st.id m v →
      Inv d (v.setStrand { st with frames := { f with point := pt } :: fs }) :=
    fun pt _ a => h.finish b l a _ rfl fl (here pt) (by simp [empty])
  have remains : ∀ q ∈ st.pending, QueueOK d m st.id q := by simp [empty]
  cases ctl
  case ret results =>
    simp only [applyControl] at step
    cases fs with
    | nil =>
      repeat' (split at step <;> try (rename_i hc; simp at hc; done))
      all_goals first
        | (cases step; done)
        | (cases step; exact (emit _ _).keep (h.ended _) b l)
        | exact retDiscard h b l fl save (by assumption) (by assumption) step
        | (cases step; exact h.finish b l (lastAdvance _ _) _ rfl fl .nil (by simp [empty]))
    | cons g rest =>
      simp only [List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at step
      generalize hw : writePairs _ _ _ _ = wr at step
      cases wr with
      | error =>
        dsimp only at step
        repeat' split at step
        all_goals cases step
      | ok w =>
        dsimp only at step
        have eq : n = w.setStrand { st with frames := g :: rest } := by
          repeat' split at step
          all_goals first
            | (cases step; done)
            | (cases step; rfl)
        subst eq
        exact h.finish b l (((emit _ _).trans (dropOne _ _)).trans (pairsAdvance hw)) _ rfl fl
          tail (by simp [empty])
  all_goals simp only [applyControl] at step
  case goto => cases step; exact cont _ _ (.refl _)
  case call entry args dests resume =>
    cases step
    refine h.finish b l ?_ _ rfl fl (.cons _ _ rfl save (here resume)) (by simp [empty])
    refine ((storeChange _ _ _).trans (emit _ _)).trans (grow _ _ _ ?_ ?_) <;>
      rw [emitCounts] <;> exact Nat.le_refl _
  case tail entry args rel =>
    split at step
    · contradiction
    split at step
    · contradiction
    cases step
    refine h.finish b l ?_ _ rfl fl (.cons _ _ rfl saved tail) ?_
    · refine ((storeChange _ _ _).trans (emit _ _)).trans (grow _ _ _ ?_ ?_) <;>
        rw [emitCounts] <;> exact Nat.le_refl _
    · intro q hq
      simp only [empty, List.nil_append, List.mem_append, List.mem_map,
        List.mem_singleton] at hq
      rcases hq with ⟨_, ⟨x, hx, rfl⟩, rfl⟩ | rfl
      · exact Or.inr (save.1 x hx)
      · exact save.2
  case start entry args dest next walk =>
    cases step
    let child := f.origin ++ [(m.counts f.origin).started]
    let new : Strand P :=
      { id := child, frames := [{ point := entry, act := (child, 0), origin := child }],
        resultTo := dest, resultRelease := walk }
    have a := born (s := st.id) m f.origin (bindArgs m.store (child, 0) args)
      [new] [] (by simp [new, child]) (by simp)
    simp only [List.append_nil] at a
    exact h.finish b l (a.trans (emit _ _)) _ rfl fl (.cons _ _ top saved tail) (by simp [empty])
  case join =>
    cases step
    exact h.finish b l (.refl _) _ rfl fl (.cons _ _ top saved tail) remains
  case joinOne =>
    split at step <;> try contradiction
    cases step
    exact h.finish b l (.refl _) _ rfl fl (.cons _ _ top saved tail) remains
  case overlap ms cells next =>
    let o := f.origin
    let c := m.counts o
    let m' := m.setCounts o { c with sites := c.sites + 1 }
    have a : Advances st.id m m' := grow _ _ _ (Nat.le_refl _) (Nat.le_refl _)
    split at step
    · cases step
      exact h.finish b l ((a.trans (forkAdvance _ _ _ _ _ _ _ _)).trans (noteAdvance _ _ _ _)) _ rfl fl kept (by simp [empty])
    · cases step
      obtain ⟨g, j⟩ := inOrderAdvance (s := st.id) m' o c.sites 0 ms
      exact h.finish b l (((a.trans g).trans (emit _ _)).trans (noteAdvance _ _ _ _)) _ rfl fl (StackOK.prepend (here next) j)
        (by simp [empty])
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
      refine h.finish b l a _ rfl fl (here _) ?_
      simp only [empty, List.append_nil]
      exact fun _ hq => j.queue hq
  case scopeExit ends rel next =>
    split at step <;> try contradiction
    cases step
    have a : Advances st.id m (if (ends.map (Root.binding f.act)).isEmpty then m
        else m.emit st.id [.scopeEnd (ends.map (Root.binding f.act))]) := by
      split
      · exact .refl _
      · exact emit _ _
    refine h.finish b l a _ rfl fl (here _) ?_
    intro q hq
    simp only [empty, List.nil_append, List.mem_map] at hq
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hq
    exact Or.inr (save x hx)
  case atomicBegin =>
    split at step <;> try contradiction
    split at step <;> try contradiction
    next v e =>
      cases step
      exact h.finish b l (beginsAdvance e) _ rfl fl kept (by simp [empty])
  case atomicEnd =>
    split at step <;> try contradiction
    next v pend e =>
      cases step
      obtain ⟨a, j⟩ := completeAdvance e
      refine h.finish b l a _ rfl fl (here _) ?_
      simp only [empty, List.append_nil]
      exact fun _ hq => j.queue hq
  case host fn args waits dest writes next =>
    split at step
    · split at step
      · contradiction
      cases step
      refine h.finish b l ((grow _ _ _ ?_ ?_).trans (emit _ _)) _ rfl fl (here _) (by simp [empty]) <;>
        exact Nat.le_refl _
    · split at step <;> try contradiction
      next u e =>
        split at step <;> try contradiction
        next v e' =>
          cases step
          refine cont _ _ ((((grow _ _ _ ?_ ?_).trans (emit _ _)).trans (pairsAdvance e)).trans
            (writeAdvance e')) <;> exact Nat.le_refl _
  case input =>
    split at step <;> try contradiction
    next v e =>
      cases step
      refine cont _ _ ((writeAdvance e).trans ?_)
      apply grow <;> rw [writtenCounts e] <;> exact Nat.le_refl _
  case endExecution =>
    split at step
    · contradiction
    cases step
    refine Advances.keep ((emit _ _).trans (grow _ _ _ ?_ ?_)) (h.ended _) b l <;>
      rw [emitCounts] <;> exact Nat.le_refl _

private theorem atomicInv {st : Strand P} {o : ObjId} {hdr : Atomic} {seen : List (Held × Nat)}
    {pt : P} {eff : List Effect} (h : Inv d m) (b : Bound m st.id) (l : d.allow st.id)
    (fl : ∀ k, (st.id, k) ∈ m.members → k.taken = true → st.member = true)
    (fs : StackOK d st.id st.frames) (empty : st.pending = [])
    (step : atomicStep m st o hdr seen pt = .next n eff) : Inv d n := by
  simp only [atomicStep] at step
  split at step
  · split at step <;> try contradiction
    cases step
    exact h.finish b l (emit _ _) _ rfl fl fs (by simp [empty])
  · split at step <;> try contradiction
    split at step
    · split at step <;> try contradiction
      split at step <;> try contradiction
      cases step
      refine h.finish b l (.refl _) _ (gotoId _ _)
        (fun k hk tk => by rw [gotoMember]; exact fl k hk tk) ?_ ?_
      · apply framesGoto
        exact fs
      · unfold Strand.goto
        split <;> simp [empty]
    · split at step
      · contradiction
      · cases step
        refine h.finish b l (emit _ _) _ (gotoId _ _)
          (fun k hk tk => by rw [gotoMember]; exact fl k hk tk) (framesGoto fs) ?_
        unfold Strand.goto
        split <;> simp [empty]
      · split at step <;> try contradiction
        cases step
        exact h.finish b l (.refl _) _ rfl fl fs (by simp [empty])

variable [Code C P] {c : C} {env : Env}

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
    (allow : RowPermits d c m st.id) (found : m.strand? st.id = some st)
    (run : st.mode = .run) (empty : st.pending = [])
    (step : rowStep c env m { st with steps := st.steps + 1 } = .next n eff) : Inv d n := by
  have ht : st ∈ m.strands := List.mem_of_find?_eq_some found
  have b := h.bounds st ht
  have fs := h.frames st ht
  simp only [rowStep] at step
  split at step <;> try contradiction
  next f rest stack =>
    split at step <;> try contradiction
    next store evs ctl row =>
      have save := allow.2 st f rest store evs ctl found run empty stack row
      let stamp := rowStamp c m store st f rest ctl
      obtain ⟨a, _⟩ := afterRow (s := st.id) m store evs (stamp.kinds evs)
      exact controlInv (st := windowStrand { st with steps := st.steps + 1 } rest ctl stamp.localBoundary)
        (a.keep h b allow.1) (a.bound b) allow.1
        (fun k hk tk => h.flags st ht k (a.keys b k hk) tk) empty stack fs save step

private theorem stepInv (h : Inv d m) (allow : RowPermits d c m s)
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
      have fl := h.flags st ht
      have fs := h.frames st ht
      split at act <;> try contradiction
      split at act <;> try contradiction
      cases hp : st.pending with
      | cons p rest =>
        simp only [hp] at act
        have ps := h.pending st ht
        rw [hp] at ps
        exact pendingInv (st := { st with pending := rest, steps := st.steps + 1 }) h b l fl fs
          (fun q hq => ps q (List.mem_cons_of_mem _ hq)) (ps p (by simp)) act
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
              refine h.finish b l ((a.trans (emit _ _)).trans (dropAdvance _ _)) _ (gotoId _ _)
                (fun k hk tk => by rw [gotoMember]; exact fl k hk tk) (framesGoto fs) ?_
              unfold Strand.goto
              split <;> simp
        case host =>
          split at act <;> try contradiction
          split at act <;> try contradiction
          next v' write =>
            cases act
            refine h.finish b l ((emit _ _).trans (writeAdvance write)) _ (gotoId _ _)
              (fun k hk tk => by rw [gotoMember]; exact fl k hk tk) (framesGoto fs) ?_
            unfold Strand.goto
            split <;> simp
        case atomic o hdr seen pt =>
          exact atomicInv (st := { st with
            steps := st.steps + 1, pending := [], mode := .atomic o hdr seen pt }) h b l fl fs rfl act

private theorem produceInv (h : Inv d m) (l : d.allow s)
    (step : produceStep env m s = some n) : Inv d n := by
  unfold produceStep at step
  split at step <;> try contradiction
  rename_i st found
  split at step <;> try contradiction
  split at step <;> try contradiction
  dsimp only at step
  split at step <;> try contradiction
  rename_i u made
  cases step
  apply Inv.commit
  have id := lookupId found
  subst s
  have ht : st ∈ m.strands := List.mem_of_find?_eq_some found
  unfold produce at made
  generalize hw : writePairs _ _ _ _ = result at made
  cases result with
  | error => contradiction
  | ok w =>
    change (Except.ok (w.markHost m.trace.size) : Except String (Machine P)) = .ok u at made
    cases made
    have a : Advances st.id m (w.markHost m.trace.size) :=
      ((emit _ _).trans (pairsAdvance hw)).trans (markAdvance _ _)
    exact h.finish (h.bounds st ht) l a _ rfl (h.flags st ht) (h.frames st ht)
      (fun q hq => a.zeros.queue (h.pending st ht q hq))

private theorem terminateInv (h : Inv d m) (l : d.allow [])
    (step : terminateStep env m = some n) : Inv d n := by
  unfold terminateStep at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  cases step
  apply Inv.commit
  refine ⟨h.record, h.bounds, ?_, h.fresh, h.members, h.keyed, h.flags, h.frames, h.pending,
    h.idle⟩
  intro e he
  change e ∈ (if m.record then m.trace.push _ else m.trace).toList at he
  rw [ite_eq_left h.record, Array.toList_push] at he
  rcases List.mem_append.mp he with prev | new
  · exact h.seen e prev
  · obtain rfl := List.mem_singleton.mp new
    exact ⟨boundRoot _, l⟩

private theorem sourceInv {src : StepSource} (h : Inv d m) (allow : Permits d c m src)
    (step : stepAt c env m src = some n) : Inv d n := by
  cases src with
  | strand s => exact stepInv h allow step
  | host s =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    exact produceInv h allow step
  | terminate =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    exact terminateInv h allow step

private theorem extend {x y z : Machine P} (f : Reaches c env x y) (g : Reaches c env y z) :
    Reaches c env x z := by
  induction f with
  | refl => exact g
  | step _ _ _ _ e _ ih => exact .step _ _ _ _ e (ih g)

private theorem along {start : Machine P} (path : Reaches c env m n) (h : Inv d m)
    (past : Reaches c env start m)
    (allow : ∀ u src, Reaches c env start u → Inv d u →
      (∃ v, stepAt c env u src = some v ∧ Reaches c env v n) → Permits d c u src) :
    Inv d n := by
  induction path with
  | refl => exact h
  | step a b z src step rest ih =>
    exact ih (sourceInv h (allow a src past h ⟨b, step, rest⟩) step)
      (extend past (.step _ _ _ src step (.refl _))) allow

def basic (keys : List (StrandId × MemberKey) := []) : Keep P := { members := keys }

private theorem free (keys : List (StrandId × MemberKey)) :
    ∀ src, Permits (basic (P := P) keys) c m src
  | .strand _ => by
    refine ⟨trivial, ?_⟩
    intro t f fs store evs ctl _ _ _ _ row
    clear row
    cases ctl <;> first
      | exact trivial
      | exact fun _ _ => trivial
      | exact ⟨fun _ _ => trivial, trivial⟩
      | exact fun _ => ⟨fun _ _ => trivial, fun _ => trivial⟩
  | .host _ => trivial
  | .terminate => trivial

private theorem reachable (r : Reaches c env (Machine.start c) m) : Inv (basic []) m := by
  refine along r ?_ (.refl _) (fun _ src _ _ _ => free _ src)
  have root : ∀ t ∈ (Machine.start c : Machine P).strands,
      t = { id := [], frames := [{ point := Code.entry c, act := (Code.entryStart c).act, origin := [] }] } := by
    simp [Machine.start, Machine.startAt]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [root t ht]
    exact boundRoot _
  · intro e he
    rw [(Machine.start_event he).1]
    exact ⟨boundRoot _, trivial⟩
  · intro x hx
    obtain ⟨_, _, _, _, _, lt⟩ := Machine.start_objects_mem (b := x.2) hx
    exact lt
  · intro x hx
    simp [basic] at hx
  · intro x hx
    simp [Machine.start, Machine.startAt] at hx
  · intro t _ k hk
    simp [Machine.start, Machine.startAt] at hk
  · intro t ht
    rw [root t ht]
    exact .cons _ _ rfl (fun p hp => by simp at hp) .nil
  · intro t ht q hq
    rw [root t ht] at hq
    simp at hq
  · intro t _ no
    exact absurd trivial no

/-! Only the starter steps at the launch. By the bounds just before it,
the new identity has no old frame, queued release or event. -/

def waiting (y : StrandId) : Keep P where
  allow s := s ≠ y
  dest s _ _ _ _ := s ≠ y
  rel s _ _ := s ≠ y
  drop s _ := s ≠ y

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
      h.fresh, h.members, h.keyed, h.flags, ?_, ?_,
      fun t ht no => False.elim (no (fresh _ (h.bounds _ ht)))⟩
    · exact fun t ht => (h.frames t ht).map (fun _ _ _ _ _ => fresh _ (h.bounds t ht))
    · intro t ht q hq
      cases q with
      | endOfLife => exact h.pending t ht _ hq
      | release => exact Or.inr (fresh _ (h.bounds t ht))
      | drop => exact fresh _ (h.bounds t ht)
  refine stepInv pre ⟨other, ?_⟩ step
  intro t f fs store evs ctl _ _ _ _ row
  clear row
  cases ctl <;> try trivial
  case call => exact fun _ _ => other
  case scopeExit => exact fun _ _ => other
  case tail => exact ⟨fun _ _ => other, other⟩
  case ret => exact fun _ => ⟨fun _ _ => other, fun _ => other⟩

private theorem soloInv {start : Machine P} {y : StrandId} (init : Inv (waiting y) start)
    (path : StepsAlone c env.solo y (fun _ => True) start n) : Inv (basic start.members) n := by
  have first : Inv (basic start.members) start := by
    refine ⟨init.record, init.bounds, fun e he => ⟨(init.seen e he).1, trivial⟩, init.fresh,
      fun _ h => h, init.keyed, init.flags,
      fun t ht => (init.frames t ht).map (fun _ _ _ _ _ => trivial), ?_,
      fun _ _ no => False.elim (no trivial)⟩
    intro t ht q hq
    cases q with
    | endOfLife => exact init.pending t ht _ hq
    | release => exact Or.inr trivial
    | drop => trivial
  suffices ∀ x z, StepsAlone c env.solo y (fun _ => True) x z →
      Inv (basic start.members) x → Inv (basic start.members) z from this _ _ path first
  intro x z steps inv
  induction steps with
  | refl => exact inv
  | step _ _ _ _ e _ ih => exact ih (stepInv inv (free _ (.strand y)) e)

/-- Store the evidence at the selecting step. A frame retains the
unredirected destinations and the frames below it, a pending release
retains the redirected place and the precise walk, and a pending drop
retains an activation of the member. -/
def saved (c : C) (env : Env) (start m : Machine P) (y : StrandId) (k : MemberKey)
    (reach : StrandReach) : Keep P where
  dest s o dests gs p := s = y → ∀ (t : Strand P) (a : Access) g, t.reach = reach →
    t.frames = g :: gs → g.origin = o → g.dests = dests →
    a.place = t.reached p → a.kind = .write → MemberSavedPlace c env start m y t a
  rel s p w := s = y → ∀ (t : Strand P) (a : Access) rest, t.pending = .release p w :: rest →
    a.place = p → a.kind = .consume → MemberSavedPlace c env start m y t a
  drop s act := s = y → y <+: act.1
  members := [(y, k)]

private theorem savedInv {start : Machine P} {y : StrandId} {k : MemberKey} {st : Strand P}
    (rows : RowsStayLocalIn c env m) (hist : MemberHistory c env start m y k st)
    (init : Inv (waiting y) start) (key : (y, k) ∈ start.members) (tk : k.taken = true) :
    Inv (saved c env start m y k st.reach) m := by
  obtain ⟨before, s, prior, step, later, _⟩ := hist.birth
  have toStart : Reaches c env (Machine.start c) start :=
    extend prior (.step before start start (.strand s) step (.refl _))
  have first : Inv (saved c env start m y k st.reach) start := by
    refine ⟨init.record, init.bounds, fun e he => ⟨(init.seen e he).1, trivial⟩, init.fresh,
      ?_, init.keyed, init.flags,
      fun t ht => StackOK.map (d := waiting y) (fun _ _ _ _ no sy => False.elim (no sy))
        (init.frames t ht), ?_,
      fun _ _ no => False.elim (no trivial)⟩
    · intro x hx
      obtain rfl := List.mem_singleton.mp hx
      exact key
    · intro t ht q hq
      have ok := init.pending t ht q hq
      cases q with
      | endOfLife => exact ok
      | release =>
        rcases ok with cleanup | no
        · exact Or.inl cleanup
        · exact Or.inr (fun sy => False.elim (no sy))
      | drop => exact fun sy => False.elim (ok sy)
  refine along later first (.refl _) ?_
  intro u src past inv future
  cases src with
  | host => trivial
  | terminate => trivial
  | strand i =>
    refine ⟨trivial, ?_⟩
    intro r f fs store evs ctl found run empty stack row
    have id := lookupId found
    have stepTaken : StepTaken c env m u i := ⟨extend toStart past, future⟩
    have src := rows.1 u r f fs store evs ctl (id.symm ▸ stepTaken)
      (List.mem_of_find?_eq_some found) run empty stack row
    have loc (p) (mem : p ∈ ctl.places) : LocalTo [u.store] f.act r.reach.redirect p :=
      src.2.2.2.2 p (List.mem_append_left _ (List.mem_append_right _ mem))
    have liveAt (eq : i = y) : r.reach = st.reach ∧ ∀ g ∈ r.frames, y <+: g.act.1 := by
      obtain ⟨v, hv, tail⟩ := future
      obtain ⟨t, ht, _, rt, fr, _⟩ := hist.live u past (.step _ _ _ (.strand i) hv tail)
      rw [eq, ht] at found
      cases found
      exact ⟨rt, fun g hg => (fr g hg).1⟩
    have memberAt (eq : i = y) : r.member = true := by
      have mem : (r.id, k) ∈ u.members := by
        rw [id, eq]
        exact inv.members (y, k) (List.mem_singleton.mpr rfl)
      exact inv.flags r (List.mem_of_find?_eq_some found) k mem tk
    clear id
    cases ctl <;> try trivial
    case call entry args dests resume =>
      intro p mem sy t a g tr tg go gd place write
      subst i
      refine ⟨u, r, f, fs, store, evs, _, p, past, stepTaken, found, stack, run, empty,
        row, loc p mem, ?_, Or.inl ⟨entry, args, dests, resume, g, rfl, tg, go, gd, mem, write⟩⟩
      rw [place, Strand.reached, Strand.reached, tr, (liveAt rfl).1]
    case scopeExit ends rel next =>
      intro x hx sy t a rest head place consume
      subst i
      obtain ⟨p, w⟩ := x
      exact ⟨u, r, f, fs, store, evs, _, p, past, stepTaken, found, stack, run, empty,
        row, loc p (List.mem_map.mpr ⟨(p, w), hx, rfl⟩),
        place, Or.inr ⟨rel, w, rest, Or.inl ⟨ends, next, rfl⟩, hx, by rw [place]; exact head,
          consume⟩⟩
    case tail entry args rel =>
      refine ⟨?_, ?_⟩
      · intro x hx sy t a rest head place consume
        subst i
        obtain ⟨p, w⟩ := x
        exact ⟨u, r, f, fs, store, evs, _, p, past, stepTaken, found, stack, run, empty,
          row, loc p (List.mem_map.mpr ⟨(p, w), hx, rfl⟩),
          place, Or.inr ⟨rel, w, rest, Or.inr ⟨entry, args, rfl⟩, hx, by rw [place]; exact head,
            consume⟩⟩
      · intro sy
        subst i
        exact (liveAt rfl).2 f (by simp [stack])
    case ret =>
      intro nm
      refine ⟨fun _ _ sy => ?_, fun _ sy => ?_⟩ <;>
        exact absurd (nm.symm.trans (memberAt sy)) Bool.false_ne_true

private theorem savedRelease {start : Machine P} {y : StrandId} {k : MemberKey} {st t : Strand P}
    (h : Inv (saved c env start m y k st.reach) m) (found : m.strand? y = some st)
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

private theorem savedDrop {start : Machine P} {y : StrandId} {k : MemberKey} {st t : Strand P}
    (h : Inv (saved c env start m y k st.reach) m) (found : m.strand? y = some st)
    (ctl : MemberControl m n st t) {act : ActId} {rest : List Pending}
    (head : t.pending = .drop act :: rest) : y <+: act.1 := by
  have mem : Pending.drop act ∈ st.pending.filter (Pending.programPlace m) := by
    rw [ctl.2.2.2.1]
    exact List.mem_filter.mpr ⟨by simp [head], rfl⟩
  obtain ⟨inQueue, _⟩ := List.mem_filter.mp mem
  exact h.pending st (List.mem_of_find?_eq_some found) _ inQueue (lookupId found)

/-! Trace segments of an isolated step. Until the final strand replacement,
the running origin is unchanged. A program access cannot immediately follow
a non-receiving end of life on this strand. -/

def stamped (s o : StrandId) (ks : List EvKind) : List Event :=
  ks.map fun k => ⟨s, k, o, false⟩

def Clean (ks : List EvKind) : Prop :=
  ∀ o, EvKind.endOfLife o false ∉ ks

def Quiet (ks : List EvKind) : Prop :=
  Clean ks ∧ ∀ a, EvKind.access a ∉ ks

theorem Quiet.append {ks ls : List EvKind} (a : Quiet ks) (b : Quiet ls) :
    Quiet (ks ++ ls) :=
  ⟨fun o h => (List.mem_append.mp h).elim (a.1 o) (b.1 o),
   fun x h => (List.mem_append.mp h).elim (a.2 x) (b.2 x)⟩

def Clear (xs : List Event) (s : StrandId) : Prop :=
  ∀ o z, xs.reverse.find? (·.strand == s) ≠ some ⟨s, .endOfLife o false, z, false⟩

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

def Ready (m : Machine P) (y : StrandId) : Prop :=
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
  have full : n.trace.toList = xs ++ ⟨y, .access a, z, false⟩ :: stamped y z after := by
    simp [trace, eq, xs, stamped, List.append_assoc]
  have atI : n.trace[xs.length]? = some ⟨y, .access a, z, false⟩ := by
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

structure Part (s : StrandId) (m n : Machine P) (ks : List EvKind) : Prop where
  record : n.record = m.record
  strands : n.strands = m.strands
  acts : n.store.acts = m.store.acts
  trace : m.record = true → n.trace.toList = m.trace.toList ++ stamped s (m.originOf s) ks

theorem Part.trans {ks ls : List EvKind} (a : Part s m n ks) (b : Part s n u ls) :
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

private theorem pairsPart {hs : List ObjId} {ws : List (Place × Held)}
    (h : writePairs m s hs ws = .ok n) :
    Part s m n (ws.flatMap fun w => EvKind.ofWrite { kind := .write, place := w.1 } w.1 w.2) ∧
      ∀ w ∈ ws, ({ kind := .write, place := w.1 } : Access).admitted hs = true := by
  induction ws generalizing m with
  | nil =>
    rw [writePairs] at h
    cases h
    exact ⟨unchanged rfl rfl rfl rfl, by simp⟩
  | cons w ws ih =>
    obtain ⟨p, v⟩ := w
    rw [writePairs] at h
    split at h
    · next u e =>
      obtain ⟨part, admit⟩ := writePart e
      obtain ⟨rest, admits⟩ := ih h
      refine ⟨by simpa only [List.flatMap_cons] using part.trans rest, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact admit
      · exact admits x hx
    · contradiction

private theorem writeList (a : Access) (v : Held) :
    Clean (EvKind.ofWrite a a.place v) ∧
    ∀ b, EvKind.access b ∈ EvKind.ofWrite a a.place v → b = a := by
  unfold EvKind.ofWrite RowEvent.ofWrite
  split <;> simp [Clean, RowEvent.toEvKind]

private theorem pairsList (ws : List (Place × Held)) :
    Clean (ws.flatMap fun w => EvKind.ofWrite { kind := .write, place := w.1 } w.1 w.2) ∧
    ∀ b, EvKind.access b ∈
        ws.flatMap (fun w => EvKind.ofWrite { kind := .write, place := w.1 } w.1 w.2) →
      ∃ w ∈ ws, b = { kind := .write, place := w.1 } := by
  constructor
  · intro o h
    obtain ⟨w, _, hw⟩ := List.mem_flatMap.mp h
    exact (writeList { kind := .write, place := w.1 } w.2).1 o hw
  · intro b h
    obtain ⟨w, hw, hb⟩ := List.mem_flatMap.mp h
    exact ⟨w, hw, (writeList { kind := .write, place := w.1 } w.2).2 b hb⟩

private theorem zipDest (st : Strand P) {ps : List Place} {vs : List Held} {x : Place × Held}
    (h : x ∈ (ps.map st.reached).zip vs) : ∃ p ∈ ps, x.1 = st.reached p := by
  obtain ⟨q, v⟩ := x
  obtain ⟨p, hp, eq⟩ := List.mem_map.mp (List.of_mem_zip h).1
  exact ⟨p, hp, eq.symm⟩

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

private theorem quietEnd (m : Machine P) (act : ActId) : Quiet (activationEnd m act) := by
  constructor
  · intro o h
    obtain ⟨_, eq⟩ := activationEnd_scope h
    cases eq
  · intro a h
    obtain ⟨_, eq⟩ := activationEnd_scope h
    cases eq

private theorem pendingReady {st : Strand P} {p : Pending} {eff : List Effect}
    (recd : m.record = true) (run : st.mode = .run) (head : QueueOK d m st.id p)
    (prior : p.programPlace m = true → Clear m.trace.toList st.id)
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
  | drop act =>
    simp only [pendingStep] at step
    split at step <;> try contradiction
    cases step
    intro t ht
    obtain rfl := installed _ ht
    refine ⟨run, fun _ => ?_⟩
    change Clear (m.emit st.id (activationEnd m act)).trace.toList st.id
    rw [(emitting m st.id _).trace recd]
    exact clearAppend (quietEnd _ _).1 (fun _ => prior rfl)

/-! A row's operands belong to its own access list. Its control can then
write a named destination, write the new root, or return through a saved
destination. Binding and dropping activations emit no accesses. -/

def OutsideActs (o : StrandId) (a b : Store) : Prop :=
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

private theorem quietBindings (ms : List (Frame P × P × List (String × Held))) :
    Quiet (ms.flatMap fun (g, _, args) => bindEvents g.act args) := by
  induction ms with
  | nil => simp [Quiet, Clean]
  | cons x _ ih =>
    obtain ⟨g, _, args⟩ := x
    exact (quietBind g.act args).append ih

def ControlAccess (st : Strand P) (f : Frame P) (ctl : Control P) (i : ObjId)
    (ks : List EvKind) (a : Access) : Prop :=
  (∃ p ∈ ctl.places, a.place = st.reached p ∧ a.kind = .write ∧ a.claim = false ∧
      a.admitted st.writes = true) ∨
  (∃ kind walk value dest resume, ctl = .create kind walk value dest resume ∧
      a.place = ⟨kind.root i, []⟩ ∧ EvKind.create i ∈ ks) ∨
  (∃ p ∈ f.dests, a.place = st.reached p ∧ a.kind = .write)

def Output (m n : Machine P) (st : Strand P) (f : Frame P) (ctl : Control P) : Prop :=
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

/-- A write of a destination the control names, after a prefix of events
whose accesses write such destinations too. -/
private theorem destOutput {st : Strand P} {f : Frame P} {ctl : Control P} {ks : List EvKind}
    {p : Place} {v : Held} (pre : Part st.id m u ks) (clean : Clean ks)
    (prev : ∀ a, EvKind.access a ∈ ks → ∃ q ∈ ctl.places, a.place = st.reached q ∧
      a.kind = .write ∧ a.claim = false ∧ a.admitted st.writes = true)
    (mem : p ∈ ctl.places)
    (write : lifecycleWrite u st.id st.writes (st.reached p) v = .ok n) (t : Strand P)
    (id : t.id = st.id) (run : t.mode = .run) : Output m (n.setStrand t) st f ctl := by
  obtain ⟨part, admit⟩ := writePart write
  have all := pre.trans part
  obtain ⟨clean', onlyWrite⟩ := writeList { kind := .write, place := st.reached p } v
  refine ⟨by rw [← id]; exact runsInstalled run _, ?_, _, all.trace, ?_, ?_⟩
  · intro _ i _
    change _ ↔ i ∈ n.store.acts
    rw [all.acts]
  · exact fun o h => (List.mem_append.mp h).elim (clean o) (clean' o)
  · intro a h
    rcases List.mem_append.mp h with old | new
    · exact Or.inl (prev a old)
    · have eq := onlyWrite a new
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

private theorem endedOutput {st : Strand P} {f : Frame P} {ctl : Control P} {v : List Held}
    (running : ∀ t, m.strand? st.id = some t → t.mode = .run) :
    Output m (({ m with ended := some v } : Machine P).emit st.id [.ended]) st f ctl := by
  refine quietOutput (ks := [.ended]) (by simp [Quiet, Clean]) ?_ ?_ ?_
  · intro t ht
    unfold Machine.emit at ht
    split at ht <;> change m.strand? st.id = some t at ht <;> exact running _ ht
  · intro _ i _
    unfold Machine.emit
    split <;> exact Iff.rfl
  · intro recd
    simp [Machine.emit, recd, stamped, Machine.originOf, Machine.strand?]

/-- A return to a caller writes the results to the callee frame's
destinations after its activation is dropped. -/
private theorem popOutput {st : Strand P} {f g : Frame P} {rest : List (Frame P)}
    {results : List Owned} {ws : List (Place × Held)} {w : Machine P}
    (run : st.mode = .run)
    (hw : writePairs ((m.emit st.id (activationEnd m f.act)).dropActivation f.act) st.id
      st.writes ws = .ok w)
    (dests : ∀ x ∈ ws, ∃ p ∈ f.dests, x.1 = st.reached p) :
    Output m (w.setStrand { st with frames := g :: rest }) st f (.ret results) := by
  let ks := activationEnd m f.act
  let v := m.emit st.id ks
  let u := v.dropActivation f.act
  have a := emitting m st.id ks
  have pp := (pairsPart hw).1
  obtain ⟨clean, onlyPairs⟩ := pairsList ws
  refine ⟨by apply runsInstalled; exact run, ?_,
    ks ++ ws.flatMap (fun x => EvKind.ofWrite { kind := .write, place := x.1 } x.1 x.2),
    ?_, ?_, ?_⟩
  · intro eq i outside
    change _ ↔ i ∈ w.store.acts
    rw [pp.acts, ← a.acts]
    exact dropActs v.store eq i outside
  · intro recd
    have org : u.originOf st.id = m.originOf st.id := by
      simp only [Machine.originOf, Machine.strand?, show u.strands = m.strands from a.strands]
    change w.trace.toList = _
    rw [pp.trace (a.record.trans recd)]
    change u.trace.toList ++ stamped st.id (u.originOf st.id) _ = _
    rw [org, show u.trace.toList = _ from a.trace recd]
    simp [stamped, List.append_assoc]
  · exact fun o h => (List.mem_append.mp h).elim ((quietEnd _ _).1 o) (clean o)
  · intro b hb
    rcases List.mem_append.mp hb with old | new
    · exact False.elim ((quietEnd _ _).2 b old)
    · obtain ⟨x, hx, rfl⟩ := onlyPairs b new
      obtain ⟨p, hp, eq⟩ := dests x hx
      exact Or.inr (Or.inr ⟨p, hp, eq, rfl⟩)

/-- A last return ends its running activation only where a self-tail
transfer began it (`Machine.lastReturn`), and writes nothing. -/
private theorem lastOutput {st : Strand P} {f : Frame P} {results : List Owned} (t : Strand P)
    (id : t.id = st.id) (run : t.mode = .run) :
    Output m ((m.lastReturn st.id f.act).setStrand t) st f (.ret results) := by
  have installedRun : ∀ v : Machine P, ∀ x, (v.setStrand t).strand? st.id = some x →
      x.mode = .run := by
    intro v
    rw [← id]
    exact runsInstalled run v
  rcases Machine.lastReturn_cases m st.id f.act with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq]
  · exact quietOutput (ks := []) (by simp [Quiet, Clean]) (installedRun m) (fun _ _ _ => Iff.rfl)
      (by simp [Machine.setStrand, stamped])
  · have a := emitting m st.id (activationEnd m f.act)
    refine quietOutput (quietEnd m f.act) (installedRun _) ?_ ?_
    · intro origin i outside
      change _ ↔ i ∈ ((m.emit st.id (activationEnd m f.act)).store.dropActivation f.act).acts
      rw [← a.acts]
      exact dropActs (m.emit st.id (activationEnd m f.act)).store origin i outside
    · intro recd
      exact a.trace recd

private theorem retOutput {st : Strand P} {f : Frame P} {fs : List (Frame P)}
    {results : List Owned} {as : List Access} {eff out : List Effect}
    (running : ∀ t, m.strand? st.id = some t → t.mode = .run) (run : st.mode = .run)
    (member : st.member = true)
    (step : applyControl env m st f fs (.ret results) as eff = .next n out) :
    Output m n st f (.ret results) := by
  simp only [applyControl] at step
  cases fs with
  | nil =>
    repeat' (split at step <;> try (rename_i hc; simp at hc; done))
    all_goals first
      | (cases step; done)
      | (cases step; exact endedOutput running)
      | exact absurd member (by assumption)
      | (cases step; exact lastOutput _ rfl run)
  | cons g rest =>
    simp only [List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at step
    generalize hw : writePairs _ _ _ _ = wr at step
    cases wr with
    | error =>
      dsimp only at step
      repeat' split at step
      all_goals cases step
    | ok w =>
      dsimp only at step
      have eq : n = w.setStrand { st with frames := g :: rest } := by
        simp only [resumeCaller, member, Bool.not_true, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte] at step ⊢
        repeat' split at step
        all_goals cases step <;> rfl
      subst eq
      refine popOutput run hw ?_
      intro x hx
      split at hx
      · exact zipDest st hx
      · cases hx

private theorem controlOutput {st : Strand P} {f : Frame P} {fs : List (Frame P)}
    {ctl : Control P} {as : List Access} {eff out : List Effect}
    (running : ∀ t, m.strand? st.id = some t → t.mode = .run) (run : st.mode = .run)
    (member : st.member = true)
    (now : ctl.waits = false) (atomic : ∀ pt, ctl ≠ .atomicEnd pt)
    (step : applyControl env.solo m st f fs ctl as eff = .next n out) :
    Output m n st f ctl := by
  cases ctl <;> simp only [Control.waits] at now
  all_goals try contradiction
  case atomicEnd pt => exact False.elim (atomic pt rfl)
  case ret => exact retOutput running run member step
  all_goals simp only [applyControl] at step
  case goto =>
    cases step
    exact quietOutput (ks := []) (by simp [Quiet, Clean])
      (by apply runsInstalled; exact run) (fun _ _ _ => Iff.rfl)
      (by simp [Machine.setStrand, stamped])
  case call entry args dests resume =>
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
  case tail entry args rel =>
    split at step
    · contradiction
    split at step
    · contradiction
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
        exact destOutput (f := f) (st := st) (ctl := .share i p pt)
          (base.trans (emitting u st.id [.share i])) (by simp [Clean])
          (fun _ h => by simp at h) (p := p) (by simp [Control.places]) e
          { st with frames := { f with point := pt } :: fs } rfl run
  case scopeExit ends rel pt =>
    split at step <;> try contradiction
    cases step
    split
    · exact quietOutput (ks := []) (by simp [Quiet, Clean]) (by apply runsInstalled; exact run)
        (fun _ _ _ => Iff.rfl) (by simp [Machine.setStrand, stamped])
    · have a := emitting m st.id [.scopeEnd (ends.map (Root.binding f.act))]
      refine quietOutput (ks := [.scopeEnd (ends.map (Root.binding f.act))]) (by simp [Quiet, Clean])
        (by apply runsInstalled; exact run) ?_ a.trace
      intro _ i _
      change _ ↔ i ∈ (m.emit st.id [.scopeEnd (ends.map (Root.binding f.act))]).store.acts
      rw [a.acts]
  case host fn args waits dest writes next =>
    subst now
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    split at step <;> try contradiction
    rename_i u e
    split at step <;> try contradiction
    rename_i v e'
    cases step
    have pre : Part st.id m (m.setCounts f.origin { m.counts f.origin with
        hostCalls := (m.counts f.origin).hostCalls + 1 }) [] := unchanged rfl rfl rfl rfl
    obtain ⟨pp, admits⟩ := pairsPart e
    refine destOutput (ctl := .host fn args false dest writes next)
      ((pre.trans (emitting _ _ _)).trans pp) ?_ ?_ (List.mem_cons_self ..) e' _ rfl run
    · intro o h
      rcases List.mem_append.mp h with h | h
      · simp at h
      · exact (pairsList _).1 o h
    · intro a h
      rcases List.mem_append.mp h with h | h
      · simp at h
      · obtain ⟨x, hx, rfl⟩ := (pairsList _).2 a h
        obtain ⟨p, hp, eq⟩ := zipDest st hx
        exact ⟨p, List.mem_cons_of_mem _ hp, eq, rfl, rfl, admits x hx⟩
  case input p pt =>
    split at step <;> try contradiction
    next v e =>
      cases step
      exact destOutput (f := f) (st := st) (ctl := .input p pt)
        (m := m) (u := m) (unchanged rfl rfl rfl rfl) (by simp [Clean])
        (fun _ h => by simp at h) (p := p) (by simp [Control.places]) e
        { st with frames := { f with point := pt } :: fs } rfl run

/-- Each access is at a place the row names, reached through the redirects. -/
def Operands (r : StrandReach) (es : List RowEvent) : Prop :=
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

theorem rowOperands {r : StrandReach} {row : Row P} {store result : Store}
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

private theorem operandPlace {es : List RowEvent} {a : Access}
    (h : a ∈ RowEvent.accesses es) : a.place ∈ RowEvent.places es := by
  obtain ⟨e, he, eq⟩ := List.mem_filterMap.mp h
  cases e <;> cases eq
  exact List.mem_flatMap.mpr ⟨_, he, by simp⟩

def RowRun (c : C) (env : Env) (m n : Machine P) (t : Strand P) : Prop :=
  ∃ f fs store evs ctl ks, t.frames = f :: fs ∧
    execRow t.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl ∧
    RowSources env m t f evs ctl ∧ Operands t.reach evs ∧
    (∀ x, n.strand? t.id = some x → x.mode = .run) ∧
    (f.act.1 = f.origin → OutsideActs f.origin m.store n.store) ∧
    n.trace.toList = m.trace.toList ++ stamped t.id t.origin ((rowStamp c m store t f fs ctl).kinds evs ++ ks) ∧
    Clean ((rowStamp c m store t f fs ctl).kinds evs ++ ks) ∧
    ∀ a, EvKind.access a ∈ ks →
      ControlAccess t f ctl (f.origin, (m.counts f.origin).creations) ks a

private theorem rowRun {t : Strand P} {eff : List Effect}
    (recd : m.record = true) (found : m.strand? t.id = some t)
    (run : t.mode = .run) (empty : t.pending = []) (member : t.member = true)
    (solo : SoloRow c env m t.id)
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
      let stamp := rowStamp c m store t f fs ctl
      let ks := stamp.kinds evs
      let v := ({ m with store } : Machine P).emit t.id ks
      let u := v.noteClaims (RowEvent.accesses evs)
      have a : Part t.id m { m with store } [] := unchanged acts rfl rfl rfl
      have b : Part t.id m u ks := by
        simpa only [List.nil_append, List.append_nil] using
          ((a.trans (emitting _ _ ks)).trans (claimsPart v (RowEvent.accesses evs)))
      have co : u.origins = m.origins := (afterRow (s := t.id) m store evs ks).2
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
        controlOutput (st := windowStrand { t with steps := t.steps + 1 } fs ctl stamp.localBoundary) (f := f) (fs := fs)
          (env := env) (m := u) running run member now atomic step
      refine ⟨f, fs, store, evs, ctl, tail, stack, row, src, operands, mode, ?_, ?_, ?_, ?_⟩
      · intro eq i out
        rw [← b.acts]
        exact changed eq i out
      · have org : m.originOf t.id = t.origin := by simp [Machine.originOf, found]
        have org' : u.originOf t.id = t.origin := by simp [Machine.originOf, lookup]
        have total : n.trace.toList = u.trace.toList ++ stamped t.id (u.originOf t.id) tail :=
          trace (b.record.trans recd)
        rw [total, b.trace recd, org, org']
        simp [stamped, ks, stamp, List.append_assoc]
      · intro o h
        rcases List.mem_append.mp h with prev | last
        · rcases List.mem_append.mp prev with h | h
          · obtain ⟨e, _, eq⟩ := List.mem_map.mp h
            cases e <;> cases eq
          · obtain ⟨_, _, eq⟩ := List.mem_map.mp h
            cases eq
        · exact clean o last
      · have counts : m.counts f.origin = u.counts f.origin := by
          simp only [Machine.counts, co]
        rw [counts]
        exact source

private theorem soloReadyStep {y : StrandId} {k : MemberKey} {keys : List (StrandId × MemberKey)}
    (inv : Inv (basic keys) m) (key : (y, k) ∈ keys) (tk : k.taken = true) (ready : Ready m y)
    (solo : SoloRow c env m y) (step : stepBy c env.solo m y = some n) : Ready n y := by
  cases found : m.strand? y with
  | none => cases ended : m.ended <;> simp [stepBy, stepStrand, ended, found] at step
  | some t =>
    have id := lookupId found
    subst y
    have ht : t ∈ m.strands := List.mem_of_find?_eq_some found
    have member : t.member = true := inv.flags t ht k (inv.members _ key) tk
    obtain ⟨run, clear⟩ := ready _ found
    obtain ⟨v, eff, act, rfl⟩ := taken found run step
    change Ready v t.id
    cases hp : t.pending with
    | cons p rest =>
      simp only [hp] at act
      have head := inv.pending t ht p (by simp [hp])
      exact pendingReady (st := { t with pending := rest, steps := t.steps + 1 })
        inv.record run head (fun prog => clear (by simp [hp, prog])) act
    | nil =>
      simp only [hp] at act
      obtain ⟨_, _, _, _, _, _, _, _, _, _, mode, _, trace, clean, _⟩ :=
        rowRun (n := v) (eff := eff) inv.record found run hp member solo
          (by simpa only [hp] using act)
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

private theorem soloReady {start : Machine P} {y : StrandId} {k : MemberKey}
    (init : Inv (waiting y) start) (key : (y, k) ∈ start.members) (tk : k.taken = true)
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
    exact ih (snoc past e) (soloReadyStep (soloInv init past) key tk ready (rows _ past) e)

/-- A solo member can queue only the drop of an activation below it.
Keep this fact across intervening releases, including object cleanup. -/
def ownedDrops (y : StrandId) : Keep P where
  drop s a := s = y → y <+: a.1

private theorem dropsAlong {b : MemberSite P} {y : StrandId} {k : MemberKey}
    (init : Inv (waiting y) b.start) (starts : b.Starts y k)
    (origins : ∀ u, StepsAlone c env.solo y (fun _ => True) b.start u → y <+: u.originOf y)
    (path : StepsAlone c env.solo y (fun _ => True) b.start n) : Inv (ownedDrops y) n := by
  have first : Inv (ownedDrops y) b.start := by
    refine ⟨init.record, init.bounds, fun e he => ⟨(init.seen e he).1, trivial⟩, init.fresh,
      by simp [ownedDrops], init.keyed, init.flags,
      fun t ht => (init.frames t ht).map (fun _ _ _ _ _ => trivial), ?_,
      fun _ _ no => False.elim (no trivial)⟩
    intro t ht q hq
    have ok := init.pending t ht q hq
    cases q with
    | endOfLife => exact ok
    | release => exact Or.inr trivial
    | drop => exact fun eq => False.elim (ok eq)
  suffices ∀ u v, StepsAlone c env.solo y (fun _ => True) u v →
      StepsAlone c env.solo y (fun _ => True) b.start u → Inv (ownedDrops y) u →
      Inv (ownedDrops y) v from this _ _ path (.refl _) first
  intro u v rest pre inv
  induction rest with
  | refl => exact inv
  | step a d v _ step _ ih =>
    refine ih (snoc pre step) (stepInv inv ⟨trivial, ?_⟩ step)
    intro t f fs store evs ctl get run empty stack row
    have ht := List.mem_of_find?_eq_some get
    have prior := soloInv init pre
    have member : t.member = true := by
      refine prior.flags _ ht k ?_ starts.2.2.1
      rw [lookupId get]
      exact prior.members _ starts.2.2.2.2.2.2
    cases ctl <;> try trivial
    case call => exact fun _ _ => trivial
    case scopeExit => exact fun _ _ => trivial
    case ret => simp [CanSave, member]
    case tail =>
      refine ⟨fun _ _ => trivial, fun _ => ?_⟩
      rw [(inv.frames _ ht).origins f (by rw [stack]; exact List.mem_cons_self)]
      simpa [Machine.originOf, get, Strand.origin, stack] using origins a pre

private theorem lifeActs {o : ObjId} {dest : Option Place} {qs : List Pending}
    (ok : endOfLife m s o dest = .ok (n, qs)) : n.store.acts = m.store.acts := by
  have emitted (x : Machine P) (ks : List EvKind) :
      (x.emit s ks).store.acts = x.store.acts := (emitting x s ks).acts
  simp only [endOfLife] at ok
  split at ok <;> try contradiction
  next ob found =>
    split at ok <;> try contradiction
    cases dest with
    | none =>
      simp only [Option.isSome_none] at ok
      split at ok <;> try contradiction
      cases ok
      exact emitted (m.setObj o { ob with live := false }) [.endOfLife o false]
    | some p =>
      simp only [Option.isSome_some] at ok
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      next store put =>
        cases ok
        rw [emitted]
        change store.acts = m.store.acts
        rw [putActs put]
        exact emitted (m.setObj o { ob with live := false }) [.endOfLife o true]

/-- An end of life emits its events under the running origin the strand had
before it: the object's record is replaced and the emitted events leave the
strands alone. -/
private theorem lifePart {o : ObjId} {dest : Option Place} {qs : List Pending}
    (ok : endOfLife m s o dest = .ok (n, qs)) : ∃ ks, Part s m n ks := by
  simp only [endOfLife] at ok
  split at ok <;> try contradiction
  next ob found =>
    split at ok <;> try contradiction
    have swapped : Part s m (m.setObj o { ob with live := false }) [] := unchanged rfl rfl rfl rfl
    cases dest with
    | none =>
      simp only [Option.isSome_none] at ok
      split at ok <;> try contradiction
      cases ok
      exact ⟨_, swapped.trans (emitting (m.setObj o { ob with live := false }) s [.endOfLife o false])⟩
    | some p =>
      simp only [Option.isSome_some] at ok
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      next store put =>
        cases ok
        have first := swapped.trans
          (emitting (m.setObj o { ob with live := false }) s [.endOfLife o true])
        have mid : Part s ((m.setObj o { ob with live := false }).emit s [.endOfLife o true])
            { ((m.setObj o { ob with live := false }).emit s [.endOfLife o true]) with store } [] :=
          unchanged ((putActs put).trans rfl) rfl rfl rfl
        exact ⟨_, (first.trans mid).trans (emitting _ s _)⟩

/-- Run alone from the launch of a site it is a direct child of, a member
whose rows have `SoloRow` runs rows at every machine of the run. -/
theorem soloRunning {b : MemberSite P} {y : StrandId} {k : MemberKey}
    (occ : b.Occurs c env m) (starts : b.Starts y k)
    (rows : ∀ u, StepsAlone c env.solo y (fun _ => True) b.start u → SoloRow c env u y)
    (path : StepsAlone c env.solo y (fun _ => True) b.start n) :
    ∀ t, n.strand? y = some t → t.mode = .run := fun t found =>
  (soloReady (launchInv occ starts) starts.2.2.2.2.2.2 starts.2.2.1 rows path t found).1

/-- Every change in activation membership made by a solo step is below
the member. The step may be a return or an earlier tail transfer's drop. -/
theorem soloActivations {b : MemberSite P} {y : StrandId} {k : MemberKey} {v : Machine P}
    (occ : b.Occurs c env m) (starts : b.Starts y k)
    (origins : ∀ u, StepsAlone c env.solo y (fun _ => True) b.start u → y <+: u.originOf y)
    (rows : ∀ u, StepsAlone c env.solo y (fun _ => True) b.start u → SoloRow c env u y)
    (path : StepsAlone c env.solo y (fun _ => True) b.start n)
    (step : stepBy c env.solo n y = some v) :
    ∀ i : ActId, ¬ y <+: i.1 → (i ∈ n.store.acts ↔ i ∈ v.store.acts) := by
  have init := launchInv occ starts
  have inv := dropsAlong init starts origins path
  have key := starts.2.2.2.2.2.2
  have tk := starts.2.2.1
  have ready := soloReady init key tk rows path
  cases found : n.strand? y with
  | none => cases ended : n.ended <;> simp [stepBy, stepStrand, ended, found] at step
  | some t =>
    have id := lookupId found
    subst y
    have ht := List.mem_of_find?_eq_some found
    have prior := soloInv init path
    have member := prior.flags _ ht k (prior.members _ key) tk
    have run := (ready _ found).1
    obtain ⟨w, eff, move, rfl⟩ := taken found run step
    change OutsideActs t.id n.store w.store
    cases hp : t.pending with
    | nil =>
      obtain ⟨f, fs, _, _, _, _, stack, _, _, _, _, acts, _⟩ :=
        rowRun (n := w) (eff := eff) inv.record found run hp member (rows n path)
          (by simpa only [hp] using move)
      have sub : t.id <+: f.origin := by
        simpa [Machine.originOf, found, Strand.origin, stack] using origins n path
      intro i out
      exact acts ((inv.frames _ ht).origins f (by rw [stack]; exact List.mem_cons_self))
        i (fun inside => out (sub.trans inside))
    | cons p rest =>
      have head := inv.pending t ht p (by simp [hp])
      cases p with
      | release p walk =>
        simp only [hp, pendingStep] at move
        split at move <;> try contradiction
        next u qs e =>
          cases move
          obtain ⟨_, _, part⟩ := releasePart e
          intro i _
          change _ ↔ i ∈ u.store.acts
          rw [part.acts]
      | endOfLife o dest =>
        simp only [hp, pendingStep] at move
        split at move <;> try contradiction
        next u qs e =>
          cases move
          intro i _
          change _ ↔ i ∈ u.store.acts
          rw [lifeActs e]
      | drop act =>
        simp only [hp, pendingStep] at move
        split at move <;> try contradiction
        cases move
        intro i out
        have ne : i ≠ act := fun eq => out (by rw [eq]; exact head rfl)
        change _ ↔ i ∈ ((n.emit t.id (activationEnd n act)).store.dropActivation act).acts
        simp [Store.dropActivation, (emitting n t.id (activationEnd n act)).acts, ne]

/-- A step of a member's run alone from its actual launch appends events of
the member's own strand, stamped with the origin its running activation had
before the step. -/
theorem soloStepEvents {b : MemberSite P} {y : StrandId} {k : MemberKey} {v : Machine P}
    (occ : b.Occurs c env m) (starts : b.Starts y k)
    (rows : ∀ u, StepsAlone c env.solo y (fun _ => True) b.start u → SoloRow c env u y)
    (path : StepsAlone c env.solo y (fun _ => True) b.start n)
    (step : stepBy c env.solo n y = some v) :
    ∃ ks, v.trace.toList = n.trace.toList ++ stamped y (n.originOf y) ks := by
  have init := launchInv occ starts
  have inv := soloInv init path
  have key := starts.2.2.2.2.2.2
  have tk := starts.2.2.1
  have ready := soloReady init key tk rows path
  cases found : n.strand? y with
  | none => cases ended : n.ended <;> simp [stepBy, stepStrand, ended, found] at step
  | some t =>
    have id := lookupId found
    subst y
    have ht := List.mem_of_find?_eq_some found
    have member := inv.flags _ ht k (inv.members _ key) tk
    have run := (ready _ found).1
    obtain ⟨w, eff, move, rfl⟩ := taken found run step
    cases hp : t.pending with
    | nil =>
      obtain ⟨f, fs, store, evs, ctl, ks, _, _, _, _, _, _, trace, _⟩ :=
        rowRun (n := w) (eff := eff) inv.record found run hp member (rows n path)
          (by simpa only [hp] using move)
      have org : n.originOf t.id = t.origin := by simp [Machine.originOf, found]
      exact ⟨(rowStamp c n store t f fs ctl).kinds evs ++ ks, by rw [org]; exact trace⟩
    | cons p rest =>
      cases p with
      | release p walk =>
        simp only [hp, pendingStep] at move
        split at move <;> try contradiction
        next u qs e =>
          cases move
          obtain ⟨ks, _, part⟩ := releasePart e
          exact ⟨_, part.trace inv.record⟩
      | endOfLife o dest =>
        simp only [hp, pendingStep] at move
        split at move <;> try contradiction
        next u qs e =>
          cases move
          obtain ⟨ks, part⟩ := lifePart e
          exact ⟨ks, part.trace inv.record⟩
      | drop act =>
        simp only [hp, pendingStep] at move
        split at move <;> try contradiction
        cases move
        exact ⟨activationEnd n act, (emitting n t.id (activationEnd n act)).trace inv.record⟩

/-- Everything a member's run alone from its actual launch appends to the trace
is an event of its own strand under an origin the member's origin is a prefix
of: the origin of its running activation is below it at every machine
(`origins`). -/
theorem soloEvents {b : MemberSite P} {y : StrandId} {k : MemberKey}
    (occ : b.Occurs c env m) (starts : b.Starts y k)
    (origins : ∀ u, StepsAlone c env.solo y (fun _ => True) b.start u → y <+: u.originOf y)
    (rows : ∀ u, StepsAlone c env.solo y (fun _ => True) b.start u → SoloRow c env u y)
    (path : StepsAlone c env.solo y (fun _ => True) b.start n) :
    ∃ es, n.trace.toList = b.start.trace.toList ++ es ∧
      ∀ e ∈ es, e.strand = y ∧ y <+: e.origin := by
  suffices ∀ x v, StepsAlone c env.solo y (fun _ => True) x v →
      StepsAlone c env.solo y (fun _ => True) b.start x →
      (∃ es, x.trace.toList = b.start.trace.toList ++ es ∧
        ∀ e ∈ es, e.strand = y ∧ y <+: e.origin) →
      ∃ es, v.trace.toList = b.start.trace.toList ++ es ∧
        ∀ e ∈ es, e.strand = y ∧ y <+: e.origin from
    this _ _ path (.refl _) ⟨[], by simp, by simp⟩
  intro x v rest past ih
  induction rest with
  | refl => exact ih
  | step m1 m2 m3 _ e _ ihr =>
    refine ihr (snoc past e) ?_
    obtain ⟨es, tr, ok⟩ := ih
    obtain ⟨ks, step⟩ := soloStepEvents occ starts rows past e
    refine ⟨es ++ stamped y (m1.originOf y) ks, ?_, ?_⟩
    · rw [step, tr, List.append_assoc]
    · intro ev hev
      rcases List.mem_append.mp hev with old | new
      · exact ok ev old
      · obtain ⟨k', _, rfl⟩ := List.mem_map.mp new
        exact ⟨rfl, origins m1 past⟩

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

private theorem sourceRow {start next : Machine P} {k : MemberKey} {st t : Strand P} {a : Access}
    (savedAt : Inv (saved c env start m t.id k st.reach) m)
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
  let stamp := rowStamp c n store t f fs control
  have inTrace (k : EvKind) (hk : k ∈ stamp.kinds evs ++ ks) :
      ∃ e ∈ stepEvents n next, e.kind = k := by
    rw [events]
    exact ⟨_, List.mem_map.mpr ⟨k, hk, rfl⟩, rfl⟩
  obtain ⟨e, he, kind⟩ := access
  rw [events] at he
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
  change k = .access a at kind
  subst k
  rcases List.mem_append.mp hk with operand | tail
  · obtain ⟨raw, mem, rfl⟩ := stamp.mem.mp operand
    obtain ⟨p, hp⟩ := ops raw mem
    obtain ⟨prior, rest, split⟩ := List.append_of_mem mem
    refine Or.inl ⟨f, fs, store, evs, control, stack, empty, exec, Or.inl
      ⟨p, prior, rest, hp, loc raw.place (List.mem_append_left _ (operandPlace mem)), raw, split, rfl,
        src.2.2.1.1 prior raw rest split, ?_⟩⟩
    intro r hr
    apply inTrace
    apply List.mem_append_left
    refine stamp.mem.mpr ⟨r, ?_, rfl⟩
    rw [split]
    exact List.mem_append_left _ hr
  · rcases fromCtl _ tail with ⟨p, mem, hp, hwrite⟩ |
        ⟨kind, walk, value, dest, pt, eq, hp, create⟩ | ⟨p, dest, hp, write⟩
    · exact Or.inl ⟨f, fs, store, evs, control, stack, empty, exec, Or.inr (Or.inl
        ⟨p, mem, hp, loc _ (List.mem_append_right _ mem), hwrite⟩)⟩
    · exact Or.inl ⟨f, fs, store, evs, control, stack, empty, exec, Or.inr (Or.inr
        ⟨kind, walk, value, dest, pt, eq, hp, inv.absent _, inTrace _ (List.mem_append_right _ create)⟩)⟩
    · have ok := savedAt.frames st (List.mem_of_find?_eq_some found)
      rw [ctl.1, stack] at ok
      obtain ⟨_, saved, _⟩ := ok.head
      exact Or.inr (saved p dest (lookupId found) t a f ctl.2.2.1.symm stack rfl rfl hp write)

def Next (c : C) (env : Env) (start m n next : Machine P) (t : Strand P) : Prop :=
  OutsideActs t.id n.store next.store ∧
  ∀ e ∈ stepEvents n next, ∀ a, e.kind = .access a →
    (∃ i, next.trace[i]? = some e ∧ t.id <+: e.origin ∧ next.objectReleaseAt i = false) ∧
    (MemberRowPlace c m n next t a ∨ MemberSavedPlace c env start m t.id t a)

private theorem nextSources {start next : Machine P} {k : MemberKey} {st t : Strand P}
    (actual : Inv (saved c env start m t.id k st.reach) m)
    (found : m.strand? t.id = some st) (lookup : n.strand? t.id = some t)
    (ctl : MemberControl m n st t) (bind : MemberBindingsAgree m n st)
    (live : ∀ f ∈ st.frames, t.id <+: f.act.1)
    (inv : Inv d n) (ready : Ready n t.id) (solo : SoloRow c env n t.id)
    (step : stepBy c env.solo n t.id = some next) : Next c env start m n next t := by
  have frames (f : Frame P) (hf : f ∈ t.frames) : f.act.1 = f.origin ∧ t.id <+: f.origin := by
    have mem : f ∈ st.frames := by rw [ctl.1]; exact hf
    have eq := (actual.frames st (List.mem_of_find?_eq_some found)).origins f mem
    exact ⟨eq, eq ▸ live f mem⟩
  have prefixOrigin : t.id <+: t.origin := by
    unfold Strand.origin
    split
    · next f rest eq => exact (frames f (by simp [eq])).2
    · exact ⟨[], by simp⟩
  have member : t.member = true := ctl.2.2.2.2.2.2.2.2.2.1
  obtain ⟨run, last⟩ := ready t lookup
  have clear := last ctl.2.2.2.2.1
  obtain ⟨v, eff, step', rfl⟩ := taken lookup run step
  change Next c env start m n v t
  cases hp : t.pending with
  | nil =>
    simp only [hp] at step'
    have row := rowRun (n := v) (eff := eff) inv.record lookup run hp member solo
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
    | drop act =>
      simp only [hp, pendingStep] at step'
      split at step' <;> try contradiction
      cases step'
      have owned := savedDrop actual found ctl hp
      have part := emitting n t.id (activationEnd n act)
      constructor
      · intro i out
        have ne : i ≠ act := fun eq => out (by rw [eq]; exact owned)
        change _ ↔ i ∈ ((n.emit t.id (activationEnd n act)).store.dropActivation act).acts
        rw [← part.acts]
        simp [Store.dropActivation, ne]
      · intro ev he a kind
        exfalso
        change ev ∈ stepEvents n (n.emit t.id (activationEnd n act)) at he
        rw [cleanEvents (part.trace inv.record)] at he
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
        change k = .access a at kind
        subst k
        exact (quietEnd _ _).2 a hk

variable {Q : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q} {T : CellDomain}

/-- A step of the member's run alone changes no activation outside the member,
and the views of the sites that enclose the member cover each of its accesses. -/
theorem stepCovers {start next : Machine P} {y : StrandId} {k : MemberKey} {st : Strand P}
    (facts : MemberFacts c env J V den T m) (hist : MemberHistory c env start m y k st)
    (pos : MemberPosition c env m y k st start n) (bind : MemberBindingsAgree m n st)
    (step : stepBy c env.solo n y = some next) :
    ∃ t, n.strand? y = some t ∧
      (∀ i : ActId, ¬ y <+: i.1 → (i ∈ n.store.acts ↔ i ∈ next.store.acts)) ∧
      ∀ e ∈ stepEvents n next, ∀ a, e.kind = .access a →
        (∀ x ∈ start.members, x ∈ next.members) ∧ EnclosingCover V den next y a ∧
        (MemberRowPlace c m n next t a ∨ MemberSavedPlace c env start m y t a) := by
  obtain ⟨t, lookup, ctl, _⟩ := pos.control
  refine ⟨t, lookup, ?_⟩
  have id := lookupId lookup
  subst y
  obtain ⟨b, occ, launched, starts⟩ := hist.launch
  have init : Inv (waiting t.id) start := launched ▸ launchInv occ starts
  have key : (t.id, k) ∈ start.members := launched ▸ starts.2.2.2.2.2.2
  have tk : k.taken = true := starts.2.2.1
  have unbarred := MemberSite.unbarred occ facts.faithful.sites facts.permitted starts.2.2.2.1
  have proved : J.obligations ((V k.origin k.site).member k.index) = .proved := by
    rw [starts.2.1, starts.1]
    cases h : J.obligations ((V b.frame.origin (b.before.counts b.frame.origin).sites).member
        k.index) <;> first | rfl | simp [Member.barred, h] at unbarred
  have sound := facts.obligations _ _ _ hist.birth proved
  have inv := soloInv init pos.alone
  have ready := soloReady init key tk (fun u h => (sound u h).2.1) pos.alone
  have actual := savedInv facts.faithful.stayLocal hist init key tk
  obtain ⟨_, _, _, _, reached, _⟩ := hist.birth
  obtain ⟨x, hx, _, _, live, _⟩ := hist.live m reached (.refl _)
  rw [hist.current] at hx
  cases hx
  obtain ⟨acts, event⟩ := nextSources actual hist.current lookup ctl bind
    (fun f hf => (live f hf).1) inv ready (sound n pos.alone).2.1 step
  refine ⟨acts, fun e he a kind => ?_⟩
  obtain ⟨⟨i, hi, origin, program⟩, source⟩ := event e he a kind
  have more := snoc pos.alone step
  exact ⟨(soloInv init more).members, (sound next more).2.2.2.1 i e a hi origin kind program, source⟩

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
  obtain ⟨r, hr, acts, event⟩ := stepCovers facts hist pos bind step
  rw [lookup] at hr
  cases hr
  rcases access with ⟨e, he, a, kind, place⟩ | ⟨act, name, place, diff⟩
  · exact Or.inr ⟨e, he, a, kind, place, event e he a kind⟩
  · refine Or.inl ⟨act, name, place, ?_, diff⟩
    exact Classical.byContradiction (fun outside => diff (acts act outside))

/-- A member's run alone from its actual launch keeps every member the
launch lists. -/
theorem soloMembers {b : MemberSite P} {y : StrandId} {k : MemberKey}
    (occ : b.Occurs c env m) (starts : b.Starts y k)
    (path : StepsAlone c env.solo y (fun _ => True) b.start n) :
    ∀ x ∈ b.start.members, x ∈ n.members :=
  (soloInv (launchInv occ starts) path).members

end PlaceSource

/-- The sources of every prospective place follow from the member history,
the position and agreement on the current bindings. -/
theorem memberPlaceSources : MemberPlaceSources := by
  intro C P Q inst c env J V den T m facts y k st start n hist pos bind
  exact PlaceSource.sources facts hist pos bind

end Kernel
