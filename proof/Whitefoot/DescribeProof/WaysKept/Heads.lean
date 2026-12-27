import Whitefoot.OwnProofs.RowKept
import Whitefoot.RowPrefix
import Whitefoot.LedPlaces

/-! # What a step keeps above a place it does not write

`FrameStep.frameWrites` says that a step changes only the places that overlap
one its events write or consume, so a write below a place counts as a change
of it. The step of a type [PRE-1] reads less of the values above a place: which
variant each is and how many parts it has, its head (`SameHead`). A write below
a value keeps both. So a step keeps the head of every place that none of its
events writes or consumes at that place or above it (`stepAt_heads`), and
between two machines of one execution so does the whole trace between them
(`reaches_heads`). An event at a strict ancestor of a place ends every
reference to the place [REF-2]; the heads above a place that no event ended are
therefore the ones they were (`Path.above`), and so are those above each
place a reference refers to that is still valid (`Path.valid`).

The proof is an instance of the walk over every kind of step (`StepWalk`)
beside the one of `FrameStep`, whose relation gives the trace, the activations
and the record; the claim here adds the heads. -/

namespace Kernel

open RowKept (Edit SameHead)

theorem RowKept.SameHead.trans {x y z : Option Held} (h : SameHead x y) (k : SameHead y z) : SameHead x z := by
  cases h with
  | same => exact k
  | agg len =>
    cases k with
    | same => exact .agg len
    | agg len' => exact .agg (len.trans len')
  | keyed numbers =>
    cases k with
    | same => exact .keyed numbers
    | keyed numbers' => exact .keyed (numbers'.trans numbers)

namespace StepHeads

open FrameStep

variable {P : Type}

/-- An event of the list writes or consumes `q` or a place above it. -/
def Covered (new : List Event) (q : Place) : Prop :=
  ∃ e ∈ new, ∃ x, e.kind = .access x ∧ x.writes = true ∧ x.place.covers q = true

/-- The activation that holds `q`, where one does, is in both machines. -/
def Alive (a m : Machine P) (q : Place) : Prop :=
  ∀ act name, q.root = .binding act name → act ∈ a.store.acts ∧ act ∈ m.store.acts

/-- `m` keeps the head of every place of `a` that no event since covers. -/
def Heads (a m : Machine P) : Prop :=
  ∀ q, Alive a m q → SameHead (a.store.get? q) (m.store.get? q) ∨ Covered (stepEvents a m) q

/-- The relation of `FrameStep` with the heads. -/
def Kept (s : StrandId) (a m : Machine P) : Prop := FrameStep.Rel s a m ∧ Heads a m

variable {s y : StrandId} {a m n : Machine P} {x st : Strand P}

theorem Kept.refl (h : Inv a) : Kept s a a := ⟨.refl h, fun _ _ => .inl (.same _)⟩

/-- The heads go on from `m` to `n`, which appends the events `new`. -/
theorem Kept.go (h : Kept s a m) (rel : FrameStep.Rel s a n) (new : List Event)
    (trace : n.trace.toList = m.trace.toList ++ new)
    (acts : ∀ act ∈ n.store.acts, act ∈ a.store.acts → act ∈ m.store.acts)
    (store : ∀ q, Alive a n q → SameHead (m.store.get? q) (n.store.get? q) ∨ Covered new q) :
    Kept s a n := by
  refine ⟨rel, fun q live => ?_⟩
  have ev := stepEvents_extend h.1.trace trace
  rcases store q live with same | ⟨e, he, more⟩
  · rcases h.2 q (fun act name r => ⟨(live act name r).1, acts act (live act name r).2 (live act name r).1⟩) with
      old | ⟨e, he, more⟩
    · exact .inl (old.trans same)
    · exact .inr ⟨e, by rw [ev]; exact List.mem_append_left _ he, more⟩
  · exact .inr ⟨e, by rw [ev]; exact List.mem_append_right _ he, more⟩

/-- A machine with the store of `m`. -/
theorem Kept.still (h : Kept s a m) (rel : FrameStep.Rel s a n) (new : List Event)
    (trace : n.trace.toList = m.trace.toList ++ new) (store : n.store = m.store) : Kept s a n :=
  h.go rel new trace (fun act ha _ => by rw [store] at ha; exact ha)
    (fun q _ => .inl (by rw [store]; exact .same _))

theorem Kept.quiet (h : Kept s a m) (rel : FrameStep.Rel s a n) (trace : n.trace = m.trace) (store : n.store = m.store) :
    Kept s a n :=
  h.still rel [] (by rw [trace, List.append_nil]) store

theorem Kept.emit (h : Kept s a m) (y : StrandId) (ks : List EvKind) : Kept s a (m.emit y ks) :=
  h.still (h.1.emit y ks) (emitted m y ks)
    (by rw [emit_eq m y ks h.1.now.record]; exact trace_toList_append _ _) (emit_store _ _ _)

theorem put_heads {t t' : Store} {p : Place} {w : Option Held} (put : t.put p w = some t') (q : Place) :
    SameHead (t.get? q) (t'.get? q) ∨ p.covers q = true := by
  by_cases c : p.covers q = true
  · exact .inr c
  · exact .inl (Edit.head (.inr ⟨w, put⟩) c)

/-- A store whose heads change only where the events `ks` cover. -/
theorem Kept.stores (h : Kept s a m) (t : Store) (y : StrandId) (ks : List EvKind)
    (acts : t.acts = m.store.acts) (rel : FrameStep.Rel s a (({ m with store := t } : Machine P).emit y ks))
    (changed : ∀ q, SameHead (m.store.get? q) (t.get? q) ∨
      ∃ x, EvKind.access x ∈ ks ∧ x.writes = true ∧ x.place.covers q = true) :
    Kept s a (({ m with store := t } : Machine P).emit y ks) := by
  have hr : ({ m with store := t } : Machine P).record = true := h.1.now.record
  have store : (({ m with store := t } : Machine P).emit y ks).store = t := emit_store _ _ _
  refine h.go rel (emitted { m with store := t } y ks)
    (by rw [emit_eq _ y ks hr]; exact trace_toList_append _ _) ?_ ?_
  · intro act ha _
    rw [store, acts] at ha
    exact ha
  · intro q _
    rw [store]
    rcases changed q with same | ⟨x, hx, hw, hc⟩
    · exact .inl same
    · obtain ⟨e, he, hk⟩ := emitted_kind (m := ({ m with store := t } : Machine P)) (y := y) hx
      exact .inr ⟨e, he, x, hk, hw, hc⟩

theorem Kept.touch (h : Kept s a m) (o : ObjId) (v : Obj) (y : StrandId) (ks : List EvKind)
    (named : ∃ k ∈ ks, ∀ e : Event, e.kind = k → o ∈ e.objects) :
    Kept s a ((m.setObj o v).emit y ks) := by
  have hr : (m.setObj o v).record = true := h.1.now.record
  exact h.still (h.1.touch o v y ks named) (emitted (m.setObj o v) y ks)
    (by rw [emit_eq _ y ks hr]; exact trace_toList_append _ _) (emit_store _ _ _)

theorem Kept.write (h : Kept s a m) {hs : List ObjId} {p : Place} {v : Held}
    (ok : lifecycleWrite m y hs p v = .ok n) : Kept s a n := by
  have rel := h.1.write ok
  simp only [lifecycleWrite] at ok
  split at ok <;> try contradiction
  rename_i t dfd put
  cases ok
  refine h.stores t y _ (put_acts put) rel (fun q => ?_)
  rcases put_heads put q with same | c
  · exact .inl same
  · exact .inr ⟨_, access_mem_ofWrite _ _ _, rfl, c⟩

theorem Kept.drop (h : Kept s a m) (act : ActId) : Kept s a (m.dropActivation act) := by
  refine h.go (h.1.drop act) [] (List.append_nil _).symm (fun act' ha _ => (mem_drop.mp ha).1) ?_
  intro q live
  refine .inl ?_
  have same : (m.store.dropActivation act).get? q = m.store.get? q :=
    get?_of_root (root?_drop_other _ _ (fun n e => (mem_drop.mp (live act n e).2).2 rfl))
  show SameHead _ ((m.store.dropActivation act).get? q)
  rw [same]
  exact .same _

theorem Kept.set (h : Kept s a m) (rel : FrameStep.Rel s a (m.setStrand st)) : Kept s a (m.setStrand st) :=
  h.quiet rel rfl rfl

theorem Kept.setCounts (h : Kept s a m) {o : StrandId} {k : Counts} (rel : FrameStep.Rel s a (m.setCounts o k)) :
    Kept s a (m.setCounts o k) :=
  h.quiet rel rfl rfl

/-- A machine that begins one activation, which `a` does not have. -/
theorem Kept.begun (h : Kept s a m) (rel : FrameStep.Rel s a n) {act : ActId} {args : List (String × Held)}
    (new : List Event) (trace : n.trace.toList = m.trace.toList ++ new)
    (store : n.store = bindArgs m.store act args) (fresh : act ∉ a.store.acts) : Kept s a n := by
  obtain ⟨hacts, hroots⟩ := bindArgs_roots m.store act args
  refine h.go rel new trace ?_ ?_
  · intro act' ha old
    rw [store, hacts] at ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact absurd old fresh
    · exact ha
  · intro q live
    refine .inl ?_
    rw [store, get?_of_root (hroots _ (fun n e => fresh (live act n e).1))]
    exact .same _

/-! ## The operations a step composes -/

theorem Kept.memberNext (h : Kept s a m) {o : StrandId} (ho : a.originOf s = o) (hx : ∃ x, a.strand? s = some x)
    (y : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) (k : Nat) (entry : P)
    (args : List (String × Held)) : Kept s a (startNext m y o site cells r k entry args) := by
  have rel := h.1.memberNext ho hx y site cells r k entry args
  have hr : (startBase m y o site cells r k entry args).record = true := h.1.now.record
  revert rel
  show FrameStep.Rel s a ((startBase m y o site cells r k entry args).emit y _) →
    Kept s a ((startBase m y o site cells r k entry args).emit y _)
  rw [emit_eq _ y _ hr]
  intro rel
  exact h.begun rel _ (trace_toList_append _ _) rfl (h.1.freshChild o)

theorem Kept.launch {o : StrandId} (ho : a.originOf s = o) (hx : ∃ x, a.strand? s = some x) (y : StrandId)
    (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (k : Nat), Kept s a m →
      Kept s a (startMembers m y o site cells r k entries).1
  | [], _, _, h => h
  | (entry, args) :: rest, m, k, h => by
    rw [startMembers_cons]
    exact Kept.launch ho hx y site cells r rest _ (k + 1) (h.memberNext ho hx y site cells r k entry args)

theorem Kept.inOrder {o : StrandId} (ho : a.originOf s = o) (hx : ∃ x, a.strand? s = some x) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat), Kept s a m →
      Kept s a (inOrderMembers m o site i entries).1
  | [], _, _, h => h
  | (entry, args) :: rest, m, i, h => by
    rw [inOrderMembers_cons]
    refine Kept.inOrder ho hx site rest _ (i + 1) ?_
    exact h.begun (h.1.inOrderStep ho hx site i args) [] (by simp [inOrderNext, Machine.setCounts]) rfl
      (h.1.freshChild o)

theorem Kept.made (h : Kept s a m) (o : ObjId) (k : ObjKind) (w : Owned → List ObjId) (v : Owned)
    (ho : o.1 = a.originOf s) :
    Kept s a (({ m with store := m.store.setRoot (k.root o) (some (.owned v)),
                        objects := m.objects ++ [(o, { kind := k, handles := 1 })],
                        walks := m.walks ++ [(o, w)] } : Machine P).emit y
      [.create o, .access { kind := .write, place := ⟨k.root o, []⟩ }]) := by
  have rel := h.1.made (y := y) o k w v ho
  let N : Machine P :=
    { m with store := m.store.setRoot (k.root o) (some (.owned v)),
             objects := m.objects ++ [(o, { kind := k, handles := 1 })],
             walks := m.walks ++ [(o, w)] }
  have hr : N.record = true := h.1.now.record
  have store : (N.emit y [.create o, .access { kind := .write, place := ⟨k.root o, []⟩ }]).store =
      m.store.setRoot (k.root o) (some (.owned v)) := emit_store _ _ _
  refine h.go rel (emitted N y [.create o, .access { kind := .write, place := ⟨k.root o, []⟩ }]) ?_ ?_ ?_
  · show (N.emit y _).trace.toList = _
    rw [emit_eq N y _ hr]
    exact trace_toList_append _ _
  · intro act ha _
    change act ∈ (N.emit y _).store.acts at ha
    rw [store, setRoot_acts] at ha
    exact ha
  · intro q _
    show SameHead _ ((N.emit y _).store.get? q) ∨ _
    rw [store]
    by_cases hq : q.root = k.root o
    · obtain ⟨ev, hev, hk⟩ := emitted_kind (m := N) (y := y)
        (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl) :
          EvKind.access { kind := .write, place := ⟨k.root o, []⟩ } ∈
            [.create o, .access { kind := .write, place := ⟨k.root o, []⟩ }])
      exact .inr ⟨ev, hev, _, hk, rfl, ov_covers_iff.mpr ⟨hq, List.nil_prefix⟩⟩
    · exact .inl (by rw [Store.get?_setRoot_other _ _ hq]; exact .same _)

theorem Kept.create (h : Kept s a m) {hs : List ObjId} {o : ObjId} {k : ObjKind}
    {w : Owned → List ObjId} {v : Owned} {p : Place}
    (ho : o.1 = a.originOf s) (ok : Kernel.create m y hs o k w v p = .ok n) : Kept s a n := by
  simp only [Kernel.create] at ok
  exact (h.made o k w v ho).write ok

theorem Kept.share (h : Kept s a m) {hs : List ObjId} {o : ObjId} {p : Place}
    (ok : Kernel.share m y hs o p = .ok n) : Kept s a n := by
  unfold Kernel.share at ok
  split at ok
  · rename_i ob _
    split at ok
    · exact (h.touch o _ y [.share o] ⟨_, List.mem_singleton.mpr rfl,
        fun e he => by simp [Event.objects, he, EvKind.objectUse]⟩).write ok
    · cases ok
  · cases ok

theorem Kept.begin (h : Kept s a m) {o : ObjId} (ok : beginStatement m y o = .ok n) : Kept s a n := by
  unfold beginStatement at ok
  split at ok
  · split at ok
    · cases ok
      exact h.touch o _ y [.atomicBegin o] ⟨_, List.mem_singleton.mpr rfl,
        fun e he => by simp [Event.objects, he, EvKind.objectUse]⟩
    · cases ok
  · cases ok

theorem Kept.endOne (h : Kept s a m) {o : ObjId} {r : Option Place} {ps : List Pending}
    (ok : endHandle m y o r = .ok (n, ps)) : Kept s a n := by
  simp only [endHandle] at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok
    · split at ok <;>
      · cases ok
        exact h.touch o _ y [.handleEnd o] ⟨_, List.mem_singleton.mpr rfl,
          fun e he => by simp [Event.objects, he, EvKind.objectUse]⟩

theorem Kept.endMany : ∀ {os : List ObjId} {m n : Machine P} {ps : List Pending},
    Kept s a m → endHandles m y os = .ok (n, ps) → Kept s a n
  | [], _, _, _, h, ok => by cases ok; exact h
  | o :: os, m, n, ps, h, ok => by
    rw [endHandles] at ok
    split at ok
    · cases ok
    · rename_i m₁ p₁ first
      split at ok
      · cases ok
      · rename_i m₂ p₂ rest
        cases ok
        exact Kept.endMany (h.endOne first) rest

theorem Kept.complete : ∀ {os : List ObjId} {m n : Machine P} {ps : List Pending},
    Kept s a m → completeStatement m y os = .ok (n, ps) → Kept s a n
  | [], _, _, _, h, ok => by cases ok; exact h
  | o :: os, m, n, ps, h, ok => by
    rw [completeStatement] at ok
    split at ok
    · cases ok
    · rename_i m₁ p₁ first
      split at ok
      · cases ok
      · rename_i m₂ p₂ rest
        cases ok
        exact Kept.complete ((h.emit y [.atomicEnd o]).endOne first) rest

/-- A put whose access is among the events. -/
theorem Kept.put (h : Kept s a m) {t : Store} {p : Place} {w : Option Held} (y : StrandId) (ks : List EvKind)
    (put : m.store.put p w = some t) (bound : FrameStep.Bound t) {x : Access} (mem : EvKind.access x ∈ ks)
    (writes : x.writes = true) (at_ : x.place = p) :
    Kept s a (({ m with store := t } : Machine P).emit y ks) := by
  refine h.stores t y ks (put_acts put)
    (h.1.stores t y ks (put_acts put) bound (fun q hq => ⟨x, mem, writes, by rw [at_]; exact put_overlaps put hq⟩))
    (fun q => ?_)
  rcases put_heads put q with same | c
  · exact .inl same
  · exact .inr ⟨x, mem, writes, by rw [at_]; exact c⟩

theorem Kept.close (h : Kept s a m) {hs : List ObjId} {hd d : Place} {ps : List Pending}
    (ok : Kernel.close m y hs hd d = .ok (n, ps)) : Kept s a n := by
  simp only [Kernel.close] at ok
  split at ok
  · rename_i x t dfd adm get put
    exact (h.put y _ put (put_bound put h.1.now.bound (.inl rfl)) List.mem_cons_self rfl rfl).endOne ok
  · cases ok
  · cases ok

theorem Kept.release (h : Kept s a m) {walk : Owned → List ObjId} {p : Place} {ps : List Pending}
    (ok : Kernel.release walk m y p = .ok (n, ps)) : Kept s a n := by
  simp only [Kernel.release] at ok
  split at ok
  · rename_i x t get put
    have base := h.put y [.access { kind := .consume, place := p }] put
      (put_bound put h.1.now.bound (.inl rfl)) (List.mem_singleton.mpr rfl) rfl rfl
    cases x with
    | owned v =>
      simp only at ok
      split at ok
      · exact Kept.endMany base ok
      · exact Kept.endMany (base.emit y _) ok
    | _ => cases ok; exact base
  · cases ok

theorem Kept.receive (h : Kept s a m) {root : Root} (nb : ∀ act name, root ≠ .binding act name)
    {rr : Place} {state : Held} {t : Store} (ex : m.store.placeExists rr = true)
    (hput : (m.store.setRoot root none).put rr (some state) = some t) :
    Kept s a (({ m with store := t } : Machine P).emit y
      [.access { kind := .consume, place := ⟨root, []⟩ }, .access { kind := .write, place := rr }]) := by
  refine h.stores t y _ ((put_acts hput).trans (setRoot_acts _ _ _)) (h.1.receive nb ex hput) ?_
  intro q
  rcases put_heads hput q with same | c
  · by_cases hr : q.root = root
    · exact .inr ⟨_, List.mem_cons_self, rfl, ov_covers_iff.mpr ⟨hr, List.nil_prefix⟩⟩
    · rw [Store.get?_setRoot_other _ _ hr] at same
      exact .inl same
  · exact .inr ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl), rfl, c⟩

theorem Kept.life (h : Kept s a m) {o : ObjId} {r : Option Place} {ps : List Pending}
    (ok : endOfLife m y o r = .ok (n, ps)) : Kept s a n := by
  cases ho : m.obj? o with
  | none => simp [endOfLife, ho] at ok
  | some ob =>
    have base := h.touch o { ob with live := false } y [.endOfLife o r.isSome]
      ⟨_, List.mem_singleton.mpr rfl, fun e he => by simp [Event.objects, he, EvKind.objectUse]⟩
    cases r with
    | none =>
      simp only [endOfLife, ho] at ok
      split at ok
      · cases ok
      · split at ok
        · cases ok
          exact base
        · cases ok
    | some rr =>
      simp only [endOfLife, ho] at ok
      split at ok
      · cases ok
      · split at ok
        · cases ok
        · rename_i hex
          split at ok
          · cases ok
          · split at ok
            · cases ok
            · rename_i t hput
              cases ok
              exact base.receive (root_not_binding ob.kind o) (by simpa using hex) hput

theorem Kept.reduceOne (h : Kept s a m) {r : StrandReach} {acts : List ActId} {part : CellPart}
    (ok : reduceCell m y r acts part = .ok n) : Kept s a n := by
  simp only [reduceCell] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | exact (h.emit _ _).write ok
    | (cases ok; exact h.emit _ _)

theorem Kept.reduceEach {r : StrandReach} {acts : List ActId} :
    ∀ {parts : List CellPart} {m n : Machine P}, Kept s a m → reduceParts m y r acts parts = .ok n → Kept s a n
  | [], _, _, h, ok => by cases ok; exact h
  | _ :: _, _, _, h, ok => by
    rw [reduceParts] at ok
    split at ok
    · rename_i _ first
      exact Kept.reduceEach (h.reduceOne first) ok
    · cases ok

theorem Kept.reduceAll {r : StrandReach} {acts : List ActId} {cells : List Cell} {i : Nat} (h : Kept s a m)
    (ok : reduceCells m y r acts i cells = .ok n) : Kept s a n :=
  Kept.reduceEach (h.emit _ _) ok

theorem Kept.results {r : StrandReach} :
    ∀ {ids : List StrandId} {m n : Machine P}, Kept s a m → joinResults m y r ids = .ok n → Kept s a n
  | [], _, _, h, ok => by cases ok; exact h
  | i :: is, m, n, h, ok => by
    rw [joinResults] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; done)
      | exact Kept.results h ok
      | (rename_i _ hw; exact Kept.results (h.write hw) ok)

theorem claims_trace (accs : List Access) (m : Machine P) : (m.noteClaims accs).trace = m.trace := by
  induction accs generalizing m with
  | nil => rfl
  | cons x xs ih => rw [noteClaims_cons, ih]; exact (noteOne m x).2.2.1

/-- A row changes the head of a place only where one of its writes or
consumptions covers it. -/
theorem execRow_heads {r : StrandReach} : ∀ (row : Row P) (t : Store) (acc : List RowEvent) (t' : Store)
    (evs : List RowEvent) (c : Control P), execRow r row t acc = .ok t' evs c →
      ∀ q, SameHead (t.get? q) (t'.get? q) ∨ ∃ x v, RowEvent.access x v ∈ evs ∧ x.writes = true ∧
        x.place.covers q = true := by
  intro row
  induction row with
  | read p k ih =>
    intro t acc t' evs c ok
    simp only [execRow] at ok
    split at ok
    · exact ih _ _ _ _ _ _ ok
    · cases ok
  | consume p k mark ih =>
    intro t acc t' evs c ok q
    simp only [execRow] at ok
    split at ok
    · rename_i hv t1 dfd get put
      rcases put_heads put q with same | c
      · exact (ih _ _ _ _ _ _ ok q).imp same.trans id
      · obtain ⟨more, hmore⟩ := own_execRow_extends r _ _ _ _ _ _ ok
        exact .inr ⟨_, _, by
          rw [hmore]
          exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)), rfl, c⟩
    · cases ok
  | write p v next ih =>
    intro t acc t' evs c ok q
    simp only [execRow] at ok
    split at ok
    · rename_i t1 dfd put
      rcases put_heads put q with same | c
      · exact (ih _ _ _ _ _ ok q).imp same.trans id
      · obtain ⟨more, hmore⟩ := own_execRow_extends r _ _ _ _ _ _ ok
        exact .inr ⟨_, _, by
          rw [hmore]
          exact List.mem_append_left _ (List.mem_append_right _ (rowAccess_mem_ofWrite _ _ _)), rfl, c⟩
    · cases ok
  | claim p u k ih =>
    intro t acc t' evs c ok q
    simp only [execRow] at ok
    split at ok
    · rename_i old dfd get
      split at ok
      · exact ih _ _ _ _ _ _ ok q
      · split at ok
        · rename_i t1 put
          rcases put_heads put q with same | c
          · exact (ih _ _ _ _ _ _ ok q).imp same.trans id
          · obtain ⟨more, hmore⟩ := own_execRow_extends r _ _ _ _ _ _ ok
            exact .inr ⟨_, _, by
              rw [hmore]
              exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)), rfl, c⟩
        · cases ok
    · cases ok
  | outside why =>
    intro t acc t' evs c ok
    simp [execRow] at ok
  | finish c =>
    intro t acc t' evs c' ok q
    simp only [execRow, RowResult.ok.injEq] at ok
    obtain ⟨rfl, rfl, rfl⟩ := ok
    exact .inl (.same _)

theorem Kept.row (h : Kept s a a) {r : StrandReach} {code : Row P} {t : Store} {evs : List RowEvent}
    {ctl : Control P} (ok : execRow r code a.store [] = .ok t evs ctl) :
    Kept s a ((({ a with store := t } : Machine P).emit y (evs.map RowEvent.toEvKind)).noteClaims
      (RowEvent.accesses evs)) := by
  obtain ⟨bound, acts, changed⟩ := execRow_frame code a.store [] t evs ctl ok h.1.now.bound
  have base : Kept s a (({ a with store := t } : Machine P).emit y (evs.map RowEvent.toEvKind)) := by
    refine h.stores t y _ acts (h.1.stores t y _ acts bound (fun q hq => ?_)) (fun q => ?_)
    · obtain ⟨x, v, hx, hw, ho⟩ := changed q hq
      exact ⟨x, List.mem_map.mpr ⟨_, hx, rfl⟩, hw, ho⟩
    · rcases execRow_heads code a.store [] t evs ctl ok q with same | ⟨x, v, hx, hw, hc⟩
      · exact .inl same
      · exact .inr ⟨x, List.mem_map.mpr ⟨_, hx, rfl⟩, hw, hc⟩
  exact base.quiet (h.1.row ok) (claims_trace _ _) (Machine.noteClaims_store _ _)

/-! ## The walk -/

theorem headsWalk {C : Type} [Code C P] (c : C) (env : Env) (s : StrandId) :
    StepWalk c env s (Kept (P := P) s) := by
  let w := frameWalk c env s
  exact {
    pending := by
      intro a n x st p es h hs ok hid hp hfr hst hm hrec
      have rel := w.pending h.1 hs ok hid hp hfr hst hm hrec
      cases p with
      | release q walk =>
        cases hr : Kernel.release walk a st.id q with
        | error _ => simp [pendingStep, hr] at ok
        | ok res =>
          obtain ⟨b, more⟩ := res
          simp only [pendingStep, hr] at ok
          cases ok
          exact (h.release hr).set rel
      | endOfLife o r =>
        cases hr : endOfLife a st.id o r with
        | error _ => simp [pendingStep, hr] at ok
        | ok res =>
          obtain ⟨b, more⟩ := res
          simp only [pendingStep, hr] at ok
          cases ok
          exact (h.life hr).set rel
      | drop act =>
        simp only [pendingStep] at ok
        split at ok
        · cases ok
        · cases ok
          exact ((h.emit _ _).drop act).set rel
    row := fun h ok _ => h.row ok
    set := fun h hs hid quiet fr adm adv src take => h.set (w.set h.1 hs hid quiet fr adm adv src take)
    emit := fun h _ _ => h.emit _ _
    ended := fun h => h.quiet (w.ended h.1) rfl rfl
    drop := fun h _ _ => h.drop _
    write := fun h ok _ => h.write ok
    counts := fun h ho ha hs hc => h.setCounts (w.counts h.1 ho ha hs hc)
    call := by
      intro a m y o args h ho hx
      have rel := w.call (y := y) (args := args) h.1 ho hx
      have hr : ({ m with store := bindArgs m.store (o, (m.counts o).acts) args } : Machine P).record = true :=
        h.1.now.record
      rw [emit_eq _ y _ hr] at rel ⊢
      exact h.begun rel _ (trace_toList_append _ _) rfl (h.1.freshCall o)
    start := by
      intro a m y o entry args dest walk h ho hx src
      have rel := w.start (y := y) (args := args) (dest := dest) (walk := walk) h.1 ho hx src
      let N : Machine P := ({ m with
                  store := bindArgs m.store (o ++ [(m.counts o).started], 0) args,
                  strands := m.strands ++
                    [{ id := o ++ [(m.counts o).started],
                       frames := [{ point := entry, act := (o ++ [(m.counts o).started], 0),
                                    origin := o ++ [(m.counts o).started] }],
                       resultTo := dest, resultRelease := walk }] } : Machine P).setCounts o
        { m.counts o with started := (m.counts o).started + 1 }
      have hr : N.record = true := h.1.now.record
      change FrameStep.Rel s a (N.emit y _) at rel
      show Kept s a (N.emit y _)
      rw [emit_eq N y _ hr] at rel ⊢
      exact h.begun rel _ (trace_toList_append _ _) rfl (h.1.freshChild o)
    launch := fun h ho hx => Kept.launch ho hx _ _ _ _ _ _ _ h
    inOrder := fun h ho hx => Kept.inOrder ho hx _ _ _ _ h
    create := fun h ho ok src own first =>
      (h.create ho.symm ok).setCounts (w.create h.1 ho ok src own first)
    share := fun h ok _ _ => h.share ok
    close := fun h ok hs hid hp fr adv mode same own reach take =>
      (h.close ok).set (w.close h.1 ok hs hid hp fr adv mode same own reach take)
    begin := fun h ok _ => h.begin ok
    complete := fun h ok hs hid hp fr adv mode same take =>
      (Kept.complete h ok).set (w.complete h.1 ok hs hid hp fr adv mode same take)
    reduce := fun h ok _ => Kept.reduceAll h ok
    results := fun h ok _ => Kept.results h ok
    commit := fun h => h.quiet (w.commit h.1) rfl rfl
    note := fun h => h.quiet (w.note h.1) rfl rfl }

theorem headsHost (s : StrandId) : HostWalk s (Kept (P := P) s) where
  mark := by
    intro a m h
    refine ⟨h.1.mark, fun q live => ?_⟩
    rcases h.2 q live with same | ⟨e, he, more⟩
    · exact .inl same
    · exact .inr ⟨{ e with byHost := true }, by rw [stepEvents_mark h.1.trace]; exact List.mem_map_of_mem he, more⟩
  produced := fun here h hs eq mode => h.set ((frameHost s).produced here.1 h.1 hs eq mode)
  hostEnded := by
    intro a m v h
    refine h.still ((frameHost s).hostEnded h.1)
      [{ strand := [], kind := .hostTermination v, origin := [], byHost := true }] ?_ rfl
    show (if m.record then m.trace.push _ else m.trace).toList = _
    rw [h.1.now.record]
    exact Array.toList_push

/-- A step keeps the head of every place that no event of it covers. -/
theorem stepAt_heads {C : Type} [Code C P] {c : C} {env : Env} {src : StepSource}
    (h : Inv m) (step : stepAt c env m src = some n) : Heads m n :=
  ((headsWalk c env src.concerns).source (headsHost src.concerns) (Kept.refl h) step).2

/-! ## An execution -/

/-- What the machines between `m` and `n` keep of the trace, the activations
and the heads. -/
structure Path (m n : Machine P) : Prop where
  trace : m.trace.toList <+: n.trace.toList
  numbered : ∀ act ∈ n.store.acts, act ∈ m.store.acts ∨ ¬ Allocated m act
  grow : ∀ act, Allocated m act → Allocated n act
  heads : Heads m n

theorem Path.refl (m : Machine P) : Path m m :=
  ⟨List.prefix_refl _, fun _ ha => .inl ha, fun _ al => al, fun _ _ => .inl (.same _)⟩

theorem Kept.path (h : Kept s m n) : Path m n where
  trace := h.1.trace
  numbered := h.1.numbered
  grow := fun _ al =>
    ⟨Nat.lt_of_lt_of_le al.1 (h.1.grow _).1, reservedGrow al.2 (fun y => (h.1.grow y).2)⟩
  heads := h.2

theorem Path.trans {k : Machine P} (h : Inv m) (p : Path m n) (r : Path n k) : Path m k := by
  refine ⟨p.trace.trans r.trace, ?_, fun act al => r.grow act (p.grow act al), ?_⟩
  · intro act ha
    rcases r.numbered act ha with mid | new
    · exact p.numbered act mid
    · exact .inr fun al => new (p.grow act al)
  · intro q live
    have mid : Alive m n q := fun act name root => by
      obtain ⟨old, now⟩ := live act name root
      refine ⟨old, ?_⟩
      rcases r.numbered act now with yes | new
      · exact yes
      · exact absurd (p.grow act (h.acts act old)) new
    obtain ⟨es, eq⟩ := r.trace
    have ev : stepEvents m k = stepEvents m n ++ es := stepEvents_extend p.trace eq.symm
    have ev' : stepEvents n k = es := by
      unfold stepEvents
      rw [← eq, ← Array.length_toList, List.drop_left]
    rcases p.heads q mid with same | ⟨e, he, more⟩
    · rcases r.heads q (fun act name root => ⟨(mid act name root).2, (live act name root).2⟩) with
        same' | ⟨e, he, more⟩
      · exact .inl (same.trans same')
      · rw [ev'] at he
        exact .inr ⟨e, by rw [ev]; exact List.mem_append_right _ he, more⟩
    · exact .inr ⟨e, by rw [ev]; exact List.mem_append_left _ he, more⟩

theorem reaches_heads {C : Type} [Code C P] {c : C} {env : Env} {m n : Machine P}
    (path : Reaches c env m n) (h : Inv m) : Path m n := by
  induction path with
  | refl => exact .refl _
  | step m m' m'' src first _ ih =>
    have kept := (headsWalk c env src.concerns).source (headsHost src.concerns) (Kept.refl h) first
    exact kept.path.trans h (ih kept.1.now)

/-- The machine just after a row's events is on the way too. -/
theorem Path.row (h : Inv m) (p : Path m n) (now : Inv n) {r : StrandReach} {code : Row P} {t : Store}
    {evs : List RowEvent} {ctl : Control P} (ok : execRow r code n.store [] = .ok t evs ctl) (y : StrandId) :
    Path m (n.afterRow y t evs) :=
  p.trans h ((Kept.refl (s := y) now).row (y := y) ok).path

/-- An event that writes or consumes a strict ancestor of `z` ends a reference
to `z` [REF-2]. -/
theorem covered_ends {e : Event} {x : Access} {q z : Place} (kind : e.kind = .access x)
    (writes : x.writes = true) (covers : x.place.covers q = true) (above : q.covers z = true)
    (lt : q.path.length < z.path.length) :
    ∃ ev, invEvOf (fun _ => none) e = some ev ∧ invalidates machineRel ev z = true := by
  have over := ov_covers_trans covers above
  have shorter : x.place.path.length < z.path.length :=
    Nat.lt_of_le_of_lt (ov_covers_iff.mp covers).2.length_le lt
  obtain ⟨root, pre⟩ := ov_covers_iff.mp over
  have proper : invalidates machineRel (.write x.place) z = true := by
    simp [invalidates, machineRel, root, shorter, List.isPrefixOf_iff_prefix.mpr pre]
  have eaten : invalidates machineRel (.consume x.place) z = true := over
  unfold invEvOf
  rw [kind]
  dsimp only
  cases hk : x.kind with
  | read => simp [Access.writes, hk] at writes
  | write => exact ⟨_, rfl, proper⟩
  | consume =>
    refine ⟨_, rfl, ?_⟩
    split
    · exact proper
    · exact eaten

/-- On the way from one machine to another, the head of every place above `z` is
kept where no event between them ends a reference to `z`. -/
theorem Path.above (path : Path m n) {z : Place} (live : Alive m n z)
    (spared : ∀ e ∈ stepEvents m n, ∀ ev, invEvOf (fun _ => none) e = some ev →
      invalidates machineRel ev z = false)
    {q : Place} (above : q.covers z = true) (lt : q.path.length < z.path.length) :
    SameHead (m.store.get? q) (n.store.get? q) := by
  have root := (ov_covers_iff.mp above).1
  rcases path.heads q (fun act name r => live act name (root.trans r)) with
    same | ⟨e, he, x, kind, writes, covers⟩
  · exact same
  · obtain ⟨ev, is, ends⟩ := covered_ends kind writes covers above lt
    rw [spared e he ev is] at ends
    cases ends

/-- No event after a reference was put into a root ends it, where the root's
reference is valid [REF-2]. -/
theorem spared_after {h : History} {r : Root} {i : Nat} {ts : List Place} {base : RefSupport}
    (valid : refValid h r = true) (last : lastBind h r = some (i, ts, base)) {k : Nat} (later : i < k)
    {e : Event} (at_ : h[k]? = some e) {ev : InvEv Place Root} (is : invEvOf (fun _ => none) e = some ev)
    {z : Place} (mem : z ∈ ts) : invalidates machineRel ev z = false := by
  simp only [refValid, refValidWith, last, List.all_eq_true, List.mem_filter, List.mem_range] at valid
  have inside : k < h.size := (Array.getElem?_eq_some_iff.1 at_).1
  have here := valid k ⟨inside, decide_eq_true later⟩
  rw [at_] at here
  simp only [is, Bool.and_eq_true, Bool.not_eq_true'] at here
  exact Bool.eq_false_iff.2 (List.any_eq_false.1 here.2.1.1 z mem)

/-- A reference that a root had at the machine `m` and that is valid at a later
one keeps the head of every value above each place it refers to. -/
theorem Path.valid (path : Path m n) {r : Root} {i : Nat} {ts : List Place} {base : RefSupport}
    (valid : refValid n.trace r = true) (last : lastBind n.trace r = some (i, ts, base)) (old : i < m.trace.size)
    {z : Place} (mem : z ∈ ts) (live : Alive m n z) {q : Place} (above : q.covers z = true)
    (lt : q.path.length < z.path.length) : SameHead (m.store.get? q) (n.store.get? q) := by
  refine path.above live (fun e he ev is => ?_) above lt
  obtain ⟨j, at_⟩ := List.getElem?_of_mem he
  unfold stepEvents at at_
  rw [List.getElem?_drop, Array.getElem?_toList] at at_
  exact spared_after valid last (Nat.lt_of_lt_of_le old (Nat.le_add_right _ _)) at_ is mem

/-- The tag of the value at a place is part of its head. -/
theorem head_tag {s t : Store} {q : Place} (h : SameHead (s.get? q) (t.get? q)) : tagAt t q = tagAt s q := by
  unfold tagAt ownedAt
  generalize s.get? q = x at h ⊢
  generalize t.get? q = y at h ⊢
  cases h <;> rfl

end StepHeads
end Kernel
