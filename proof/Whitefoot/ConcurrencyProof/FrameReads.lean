module

public import Whitefoot.ConcurrencyProof.StorePut
public import Whitefoot.ConcurrencyProof.JoinReduce
public import Whitefoot.Reachability
public import Whitefoot.OwnProofs.StrandLocal

/-! # What a step reads, shared by the three classes of step (#825)

`FrameRepeats` compares one step at two machines that agree on what it reads
(`ReadsAgree`). Its three parts, `ConcurrencyProof/FrameRows.lean`,
`FrameObjects.lean` and `FrameSites.lean`, each split the step function for
their own class; this file proves what they share.

- A row (`rowAlike`), one write of a lifecycle step (`writeAlike`,
  `writesAlike`) and the end of an activation (`activationEnd_alike`,
  `Agree.drop`) are taken alike from two machines that agree at the places
  they access or on the activation that ends, and keep every agreement there
  was.
- `Agree` is the agreement two machines a step has built so far keep. The
  operations a step composes keep it, whatever they do to an object's record.
- `frameFromEvents` proves `FrameFromEvents`: what a step makes of an object
  that existed and of the bindings out of scope is computed from its events.
  It is one instance of the walk over every kind of step (`StepWalk.lean`)
  beside `FrameStep.Rel`.

Two stores agree at a place (`Reads`) where they hold the same there, the
place exists in both or in neither, and it is an entry of a map in both or in
neither. The last bounds what a write may put there: an entry holds only an
`Option` value [PRE-1].

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine, for part L12.
-/

@[expose] public section


namespace Kernel
namespace FrameReads

open StorePut FrameStep

variable {C P : Type}

/-! ## Two stores at one place -/

/-- Two stores agree at a place as `ReadsAgree` compares them. -/
structure Reads (a b : Store) (q : Place) : Prop where
  held : Compared a b q
  entry : a.selectsEntry q = b.selectsEntry q

variable {a b a' b' : Store} {p q : Place} {x : Option Held}

theorem Reads.get (h : Reads a b q) : a.get? q = b.get? q := h.held.1

theorem Reads.exist (h : Reads a b q) : a.placeExists q = b.placeExists q :=
  Bool.eq_iff_iff.mpr h.held.2

theorem Reads.symm (h : Reads a b q) : Reads b a q :=
  ⟨⟨h.held.1.symm, h.held.2.symm⟩, h.entry.symm⟩

theorem Reads.trans {c : Store} (h : Reads a b q) (h' : Reads b c q) : Reads a c q :=
  ⟨⟨h.held.1.trans h'.held.1, h.held.2.trans h'.held.2⟩, h.entry.trans h'.entry⟩

/-- Stores that hold the same at a root which exists in both or in neither
agree at every place under it. -/
theorem reads_of_root (root : a.root? q.root = b.root? q.root)
    (live : a.rootExists q.root = b.rootExists q.root) : Reads a b q := by
  have get : ∀ l, a.get? ⟨q.root, l⟩ = b.get? ⟨q.root, l⟩ := fun l => by simp only [Store.get?, root]
  refine ⟨⟨get q.path, ?_⟩, ?_⟩
  · apply Bool.eq_iff_iff.mp
    simp only [Store.placeExists, Store.holds, live, get]
  · simp only [Store.selectsEntry, get]

/-- What `ReadsAgree` says of the place of an access gives the agreement at
it. -/
theorem reads_of_agree (ex : a.placeExists q = b.placeExists q)
    (get : ∀ l, q.covers l = true → a.get? l = b.get? l) (entry : a.selectsEntry q = b.selectsEntry q) :
    Reads a b q :=
  ⟨⟨get q (ov_covers_refl q), Bool.eq_iff_iff.mp ex⟩, entry⟩

theorem keyedRead_shape {v w : Option Held} (h : v.map Held.shape = w.map Held.shape) :
    keyedRead v = keyedRead w := StorePut.keyedRead_of_shape h

/-- Two stores that agree at `q` still do once both hold one value at `p`. -/
theorem Reads.put (h : Reads a b q) (left : a.put p x = some a') (right : b.put p x = some b')
    (liveL : a.placeExists p = true) (liveR : b.placeExists p = true) : Reads a' b' q := by
  refine ⟨⟨pairedPut left right h.held.1, pairedExists left right liveR h.held.2.mp,
    pairedExists right left liveL h.held.2.mpr⟩, ?_⟩
  cases hq : q.path with
  | nil => simp [Store.selectsEntry, hq]
  | cons i l =>
    have old := h.entry
    simp only [Store.selectsEntry, hq, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at old ⊢
    by_cases over : p.covers ⟨q.root, (i :: l).dropLast⟩ = true
    · obtain ⟨hr, d, hd⟩ := ov_covers_iff.mp over
      dsimp only at hr hd
      rw [← hd, hr]
      exact congrArg keyedRead
        (below_of ((StateProof.get?_put_self left).trans (StateProof.get?_put_self right).symm) d)
    · rw [keyedRead_shape (PlaceFrame.put_held left over), keyedRead_shape (PlaceFrame.put_held right over)]
      exact old

/-- A write that one store takes is taken by another in which the place
exists, and is an entry of a map where it was one in the first. -/
theorem put_reads (h : Reads a b p) (put : a.put p x = some a') (live : b.placeExists p = true) :
    ∃ b', b.put p x = some b' := by
  obtain ⟨r, path⟩ := p
  rcases rel_nil_or_snoc path with rfl | ⟨l, i, rfl⟩
  · exact ⟨_, rfl⟩
  · have same := h.entry
    obtain ⟨j, tail, cons⟩ : ∃ j tail, l ++ [i] = j :: tail := by
      cases l with
      | nil => exact ⟨i, [], rfl⟩
      | cons j l => exact ⟨j, l ++ [i], rfl⟩
    rw [cons] at put
    obtain ⟨v, v', y, hv, hx, edit, _⟩ := putPart put
    rw [← cons] at edit
    obtain ⟨c, hc, fits⟩ := (StateProof.setAt_isSome l v i y).mp (by rw [edit]; rfl)
    simp only [Store.placeExists, (rel_snoc_last l i).1, (rel_snoc_last l i).2, Bool.and_eq_true] at live
    have slot := live.2
    simp only [Store.selectsEntry, (rel_snoc_last l i).2] at same
    have atA : a.get? ⟨r, l⟩ = some (.owned c) := rel_get?_of_root hv hc
    obtain ⟨u, atB, takes⟩ : ∃ u, b.get? ⟨r, l⟩ = some (.owned u) ∧ (u.setAt [i] y).isSome = true := by
      split at slot
      · rename_i hp tag ps eq
        refine ⟨_, eq, StateProof.setAt_lt ?_ y⟩
        simpa [Owned.partCount] using of_decide_eq_true slot
      · rename_i entries eq
        refine ⟨_, eq, ?_⟩
        rw [atA, eq] at same
        cases c <;> simp [keyedRead] at same
        simpa [Owned.setAt, Sparse.set?, same] using fits
      · cases slot
    obtain ⟨w, hw, hu⟩ := rel_get?_owned atB
    obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp ((StateProof.setAt_isSome l w i y).mpr ⟨u, hu, takes⟩)
    rw [cons] at hw' ⊢
    subst hx
    refine ⟨b.setRoot r (some (.owned w')), ?_⟩
    cases y <;> simp only [Option.map_none, Option.map_some, Store.put, hw, hw']

theorem defined_exists {acc : Access} {hs : List ObjId} (h : acc.defined a hs = true) :
    a.placeExists acc.place = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

/-- An access defined at one store is defined at another that agrees at its
place. -/
theorem Reads.defined {acc : Access} {hs : List ObjId} (h : Reads a b acc.place)
    (d : acc.defined a hs = true) : acc.defined b hs = true := by
  simp only [Access.defined, Store.holds] at d ⊢
  rw [← h.get, ← h.exist]
  exact d

/-! ## A row -/

theorem accessed {evs : List RowEvent} {acc : Access} {v : Option Held}
    (h : RowEvent.access acc v ∈ evs) : acc ∈ RowEvent.accesses evs :=
  List.mem_filterMap.mpr ⟨_, h, rfl⟩

/-- A row executed from two stores that agree at every place it accesses makes
the same events and ends with the same control; it begins and ends no
activation; and the stores agree after it wherever they did before. -/
theorem rowAlike {r : StrandReach} (row : Row P) {a b a' : Store} {acc evs : List RowEvent} {ctl : Control P}
    (ok : execRow r row a acc = .ok a' evs ctl)
    (same : ∀ z ∈ RowEvent.accesses evs, Reads a b z.place) :
    ∃ b', execRow r row b acc = .ok b' evs ctl ∧ a'.acts = a.acts ∧ b'.acts = b.acts ∧
      ∀ q, Reads a b q → Reads a' b' q := by
  induction row generalizing a b acc with
  | read p k ih =>
    simp only [execRow] at ok
    split at ok <;> try contradiction
    rename_i h d g
    obtain ⟨more, hm⟩ := own_execRow_extends r _ _ _ _ _ _ ok
    have at_ := same _ (accessed (by
      rw [hm]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))))
    have d' := at_.defined d
    have g' := at_.get.symm.trans g
    obtain ⟨b', run, keep⟩ := ih h ok same
    exact ⟨b', by simp only [execRow, d', g']; exact run, keep⟩
  | consume p k mark ih =>
    simp only [execRow] at ok
    split at ok <;> try contradiction
    rename_i h t d g put
    obtain ⟨more, hm⟩ := own_execRow_extends r _ _ _ _ _ _ ok
    have at_ := same _ (accessed (by
      rw [hm]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))))
    have d' := at_.defined d
    have g' := at_.get.symm.trans g
    obtain ⟨u, put'⟩ := put_reads at_ put (defined_exists d')
    have carry : ∀ q, Reads a b q → Reads t u q := fun q hq => hq.put put put' (defined_exists d) (defined_exists d')
    obtain ⟨b', run, al, ar, keep⟩ := ih h ok (fun z hz => carry _ (same z hz))
    exact ⟨b', by simp only [execRow, d', g', put']; exact run, al.trans (put_acts put), ar.trans (put_acts put'),
      fun q hq => keep q (carry q hq)⟩
  | write p v next ih =>
    simp only [execRow] at ok
    split at ok <;> try contradiction
    rename_i t d put
    obtain ⟨more, hm⟩ := own_execRow_extends r _ _ _ _ _ _ ok
    have at_ := same _ (accessed (by
      rw [hm]; exact List.mem_append_left _ (List.mem_append_right _ (rowAccess_mem_ofWrite _ _ _))))
    have d' := at_.defined d
    obtain ⟨u, put'⟩ := put_reads at_ put (defined_exists d')
    have carry : ∀ q, Reads a b q → Reads t u q := fun q hq => hq.put put put' (defined_exists d) (defined_exists d')
    obtain ⟨b', run, al, ar, keep⟩ := ih ok (fun z hz => carry _ (same z hz))
    exact ⟨b', by simp only [execRow, d', put']; exact run, al.trans (put_acts put), ar.trans (put_acts put'),
      fun q hq => keep q (carry q hq)⟩
  | claim p update k ih =>
    simp only [execRow] at ok
    split at ok <;> try contradiction
    rename_i old d g
    split at ok
    · rename_i no
      obtain ⟨more, hm⟩ := own_execRow_extends r _ _ _ _ _ _ ok
      have at_ := same _ (accessed (by
        rw [hm]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))))
      have d' := at_.defined d
      have g' := at_.get.symm.trans g
      obtain ⟨b', run, keep⟩ := ih old ok same
      exact ⟨b', by simp only [execRow, d', g', no]; exact run, keep⟩
    · rename_i new changed
      split at ok <;> try contradiction
      rename_i t put
      obtain ⟨more, hm⟩ := own_execRow_extends r _ _ _ _ _ _ ok
      have at_ := same _ (accessed (by
        rw [hm]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))))
      have d' := at_.defined d
      have g' := at_.get.symm.trans g
      obtain ⟨u, put'⟩ := put_reads at_ put (defined_exists d')
      have carry : ∀ q, Reads a b q → Reads t u q :=
        fun q hq => hq.put put put' (defined_exists d) (defined_exists d')
      obtain ⟨b', run, al, ar, keep⟩ := ih old ok (fun z hz => carry _ (same z hz))
      exact ⟨b', by simp only [execRow, d', g', changed, put']; exact run, al.trans (put_acts put),
        ar.trans (put_acts put'), fun q hq => keep q (carry q hq)⟩
  | outside why => simp [execRow] at ok
  | finish c =>
    simp only [execRow, RowResult.ok.injEq] at ok
    obtain ⟨rfl, rfl, rfl⟩ := ok
    exact ⟨b, rfl, rfl, rfl, fun _ h => h⟩

/-! ## A write of a lifecycle step -/

/-- The events of a lifecycle write of `v` to `p`. -/
def written (p : Place) (v : Held) : List EvKind := EvKind.ofWrite { kind := .write, place := p } p v

/-- A lifecycle write defined at one machine is defined at another that agrees
at its place, makes the same events there, and keeps every agreement between
the stores. -/
theorem writeAlike {m n m' : Machine P} {s : StrandId} {hs : List ObjId} {p : Place} {v : Held}
    (same : Reads m.store n.store p) (ok : lifecycleWrite m s hs p v = .ok m') :
    ∃ t u, m' = ({ m with store := t } : Machine P).emit s (written p v) ∧
      lifecycleWrite n s hs p v = .ok (({ n with store := u } : Machine P).emit s (written p v)) ∧
      t.acts = m.store.acts ∧ u.acts = n.store.acts ∧
      ∀ q, Reads m.store n.store q → Reads t u q := by
  simp only [lifecycleWrite] at ok
  split at ok <;> try contradiction
  rename_i t d put
  cases ok
  have d' := same.defined (acc := { kind := .write, place := p }) d
  obtain ⟨u, put'⟩ := put_reads same put (defined_exists d')
  exact ⟨t, u, rfl, by simp only [lifecycleWrite, d', put']; rfl, put_acts put, put_acts put',
    fun q hq => hq.put put put' (defined_exists d) (defined_exists d')⟩

theorem emit_nil (m : Machine P) (s : StrandId) : m.emit s [] = m := Machine.emit_nil m s

/-- Events appended to a machine whose store an operation changed after it
appended others. -/
theorem emit_store_emit (m : Machine P) (t u : Store) (s : StrandId) (ks ks' : List EvKind) :
    ({ (({ m with store := t } : Machine P).emit s ks) with store := u } : Machine P).emit s ks' =
      ({ m with store := u } : Machine P).emit s (ks ++ ks') := by
  unfold Machine.emit Machine.noteBindings
  cases m.record <;> simp [Machine.originOf, Machine.strand?, List.foldl_append]

/-- The same of the writes of places in order (`writePairs`). -/
theorem writesAlike {s : StrandId} {hs : List ObjId} : ∀ (ps : List (Place × Held)) {m n m' : Machine P},
    (∀ x ∈ ps, Reads m.store n.store x.1) → writePairs m s hs ps = .ok m' →
    ∃ t u, m' = ({ m with store := t } : Machine P).emit s (ps.flatMap fun x => written x.1 x.2) ∧
      writePairs n s hs ps = .ok (({ n with store := u } : Machine P).emit s (ps.flatMap fun x => written x.1 x.2)) ∧
      t.acts = m.store.acts ∧ u.acts = n.store.acts ∧
      ∀ q, Reads m.store n.store q → Reads t u q
  | [], m, n, m', _, ok => by
    rw [writePairs] at ok
    cases ok
    exact ⟨m.store, n.store, (emit_nil _ _).symm, by rw [writePairs]; exact congrArg _ (emit_nil _ _).symm,
      rfl, rfl, fun _ h => h⟩
  | (p, v) :: ps, m, n, m', same, ok => by
    rw [writePairs] at ok
    split at ok <;> try contradiction
    rename_i m₁ first
    obtain ⟨t, u, rfl, right, ta, ua, keep⟩ := writeAlike (same _ List.mem_cons_self) first
    obtain ⟨t', u', rfl, right', ta', ua', keep'⟩ := writesAlike ps
      (n := ({ n with store := u } : Machine P).emit s (written p v))
      (fun x hx => by
        rw [emit_store, emit_store]
        exact keep _ (same x (List.mem_cons_of_mem _ hx))) ok
    refine ⟨t', u', ?_, ?_, ta'.trans ((congrArg Store.acts (emit_store _ _ _)).trans ta),
      ua'.trans ((congrArg Store.acts (emit_store _ _ _)).trans ua), fun q hq => keep' q ?_⟩
    · rw [emit_store_emit]; rfl
    · simp only [writePairs, right, right']
      rw [emit_store_emit]; rfl
    · rw [emit_store, emit_store]
      exact keep q hq

/-! ## Alike events -/

theorem shape_clear {e e' : Event} (h : e.shape = e'.shape) : e.clear.shape = e'.clear.shape := by
  rcases Event.key_cases (congrArg Prod.fst h) with rfl | ⟨rs, rs', k, k'⟩
  · rfl
  · have plain : ∀ {x : Event} {ts : List Root}, x.kind = .scopeEnd ts → x.clear = x := by
      intro x ts k
      obtain ⟨_, _, _, _⟩ := x
      subst k
      rfl
    rw [plain k, plain k', h]

theorem alike_cons {e e' : Event} {l l' : List Event} (key : e.key = e'.key)
    (roots : ∀ r, e.scopeRoots.count r = e'.scopeRoots.count r) (h : EventsAlike l l') :
    EventsAlike (e :: l) (e' :: l') := by
  have shape : e.shape = e'.shape := Prod.ext key (funext roots)
  have same := eventsAlike_iff.mp h
  have clear := shape_clear shape
  have kinds : e.kind.records = e'.kind.records := by
    rcases Event.key_cases key with rfl | ⟨rs, rs', k, k'⟩
    · rfl
    · rw [k, k']
      rfl
  refine eventsAlike_iff.mpr ?_
  cases some_ : e.kind.records with
  | true => rw [shapes_window some_, shapes_window (kinds.symm.trans some_), same]
  | false => rw [shapes_cons some_, shapes_cons (kinds.symm.trans some_), same, clear]

theorem alike_append {l l' k k' : List Event} (h : EventsAlike l l') (h' : EventsAlike k k') :
    EventsAlike (l ++ k) (l' ++ k') := by
  rw [eventsAlike_iff, shapes_append, shapes_append, eventsAlike_iff.mp h, eventsAlike_iff.mp h']

/-- Two lists of events to emit alike, their window records left out: one by
one the same but for what a window record gives an access, or the ends of one
scope with its roots in another order. -/
inductive KindsAlike : List EvKind → List EvKind → Prop
  | nil : KindsAlike [] []
  | clear {k k' : EvKind} {l l' : List EvKind} : k.clear = k'.clear → KindsAlike l l' →
      KindsAlike (k :: l) (k' :: l')
  | scope {rs rs' : List Root} {l l' : List EvKind} : rs.Perm rs' → KindsAlike l l' →
      KindsAlike (.scopeEnd rs :: l) (.scopeEnd rs' :: l')
  | left (b : WindowBoundary) {l l' : List EvKind} : KindsAlike l l' → KindsAlike (.window b :: l) l'
  | right (b : WindowBoundary) {l l' : List EvKind} : KindsAlike l l' → KindsAlike l (.window b :: l')

theorem KindsAlike.same (k : EvKind) {l l' : List EvKind} (h : KindsAlike l l') : KindsAlike (k :: l) (k :: l') :=
  .clear rfl h

theorem KindsAlike.refl : ∀ ks : List EvKind, KindsAlike ks ks
  | [] => .nil
  | k :: ks => .same k (KindsAlike.refl ks)

theorem KindsAlike.append {l l' k k' : List EvKind} (h : KindsAlike l l') (h' : KindsAlike k k') :
    KindsAlike (l ++ k) (l' ++ k') := by
  induction h with
  | nil => exact h'
  | clear same _ ih => exact .clear same ih
  | scope p _ ih => exact .scope p ih
  | left b _ ih => exact .left b ih
  | right b _ ih => exact .right b ih

/-- One row's events alike whatever window records it makes. -/
theorem KindsAlike.stamps (w v : WindowStamp) (evs : List RowEvent) : KindsAlike (w.kinds evs) (v.kinds evs) := by
  unfold WindowStamp.kinds
  refine .append ?_ ?_
  · induction evs with
    | nil => exact .nil
    | cons e evs ih => cases e <;> exact .clear rfl ih
  · cases w.boundary <;> cases v.boundary
    · exact .nil
    · exact .right _ .nil
    · exact .left _ .nil
    · exact .left _ (.right _ .nil)

variable {m n : Machine P}

/-- Events of one strand of alike kinds have the same shapes. -/
theorem KindsAlike.shapes {ks ks' : List EvKind} (h : KindsAlike ks ks') (x o : StrandId) :
    Kernel.shapes (ks.map fun k => ({ strand := x, kind := k, origin := o } : Event)) =
      Kernel.shapes (ks'.map fun k => ({ strand := x, kind := k, origin := o } : Event)) := by
  induction h with
  | nil => rfl
  | @clear k k' l l' same _ ih =>
    have kinds : k.records = k'.records := by rw [← k.records_clear, same, k'.records_clear]
    have events : ({ strand := x, kind := k, origin := o } : Event).clear =
        ({ strand := x, kind := k', origin := o } : Event).clear :=
      congrArg (fun k => ({ strand := x, kind := k, origin := o } : Event)) same
    rw [List.map_cons, List.map_cons]
    cases some_ : k.records with
    | true => rw [shapes_window some_, shapes_window (kinds.symm.trans some_), ih]
    | false => rw [shapes_cons some_, shapes_cons (kinds.symm.trans some_), ih, events]
  | @scope rs rs' l l' p _ ih =>
    rw [List.map_cons, List.map_cons, shapes_cons rfl, shapes_cons rfl, ih]
    exact congrArg (· :: _) (Prod.ext rfl (funext fun r => p.count_eq r))
  | left b _ ih => rw [List.map_cons, shapes_window rfl, ih]
  | right b _ ih => rw [List.map_cons, shapes_window rfl, ih]

theorem emitted_alike {y : StrandId} {ks ks' : List EvKind} (h : KindsAlike ks ks')
    (origin : m.originOf y = n.originOf y) : EventsAlike (emitted m y ks) (emitted n y ks') := by
  unfold emitted
  rw [origin]
  exact eventsAlike_iff.mpr (h.shapes y _)

/-- The events of a step grow by those it appends. -/
theorem stepEvents_emit {s : Machine P} (pre : s.trace.toList <+: m.trace.toList) (hr : m.record = true)
    (y : StrandId) (ks : List EvKind) : stepEvents s (m.emit y ks) = stepEvents s m ++ emitted m y ks :=
  stepEvents_extend pre (by rw [emit_eq m y ks hr]; exact trace_toList_append _ _)

/-- Alike events appended by two steps whose events so far are alike leave
them alike. -/
theorem stepEvents_alike {s t : Machine P} {y : StrandId} {ks ks' : List EvKind}
    (preL : s.trace.toList <+: m.trace.toList) (preR : t.trace.toList <+: n.trace.toList)
    (hl : m.record = true) (hr : n.record = true) (same : EventsAlike (stepEvents s m) (stepEvents t n))
    (h : KindsAlike ks ks') (origin : m.originOf y = n.originOf y) :
    EventsAlike (stepEvents s (m.emit y ks)) (stepEvents t (n.emit y ks')) := by
  rw [stepEvents_emit preL hl, stepEvents_emit preR hr]
  exact alike_append same (emitted_alike h origin)

/-! ## The bindings out of scope -/

def noteScope (ended : List Root) (r : Root) : List Root :=
  match r with
  | .binding .. => if ended.contains r then ended else r :: ended
  | _ => ended

private theorem mem_noteScope {l : List Root} {r x : Root} :
    r ∈ noteScope l x ↔ r ∈ l ∨ (r = x ∧ ∃ a n, r = .binding a n) := by
  cases x with
  | binding a n =>
    simp only [noteScope]
    split
    · rename_i h
      constructor
      · exact .inl
      · rintro (h' | ⟨rfl, _⟩)
        · exact h'
        · exact List.contains_iff_mem.mp h
    · constructor
      · intro h
        rcases List.mem_cons.mp h with rfl | h
        · exact .inr ⟨rfl, _, _, rfl⟩
        · exact .inl h
      · rintro (h | ⟨rfl, _⟩)
        · exact List.mem_cons_of_mem _ h
        · exact List.mem_cons_self
  | _ =>
    constructor
    · exact .inl
    · rintro (h | ⟨rfl, _, _, e⟩)
      · exact h
      · cases e

private theorem mem_noteScopes {r : Root} : ∀ {rs l : List Root},
    r ∈ rs.foldl noteScope l ↔ r ∈ l ∨ (r ∈ rs ∧ ∃ a n, r = .binding a n)
  | [], l => by simp
  | x :: rs, l => by
    rw [List.foldl_cons, mem_noteScopes, mem_noteScope, List.mem_cons]
    constructor
    · rintro ((h | ⟨h, k⟩) | ⟨h, k⟩)
      · exact .inl h
      · exact .inr ⟨.inl h, k⟩
      · exact .inr ⟨.inr h, k⟩
    · rintro (h | ⟨h | h, k⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨h, k⟩)
      · exact .inr ⟨h, k⟩

/-- Which bindings a scope's end puts out of scope: those that were and those
it lists. -/
theorem mem_scopeEnd {r : Root} {l rs : List Root} :
    r ∈ Machine.noteBindingEvent l (.scopeEnd rs) ↔ r ∈ l ∨ (r ∈ rs ∧ ∃ a n, r = .binding a n) :=
  mem_noteScopes

/-- Whether one binding is out of scope after an event depends on whether it
was before, and on nothing else of the list. -/
theorem mem_note {r : Root} {l l' : List Root} (h : r ∈ l ↔ r ∈ l') (k : EvKind) :
    r ∈ Machine.noteBindingEvent l k ↔ r ∈ Machine.noteBindingEvent l' k := by
  cases k with
  | scopeEnd rs => rw [mem_scopeEnd, mem_scopeEnd, h]
  | access x =>
    simp only [Machine.noteBindingEvent]
    split
    · simp only [List.mem_filter, h]
    · exact h
  | refBind x ts b => simp only [Machine.noteBindingEvent, List.mem_filter, h]
  | _ => exact h

theorem mem_notes {r : Root} {ks ks' : List EvKind} (same : KindsAlike ks ks') :
    ∀ {l l' : List Root}, (r ∈ l ↔ r ∈ l') →
      (r ∈ ks.foldl Machine.noteBindingEvent l ↔ r ∈ ks'.foldl Machine.noteBindingEvent l') := by
  induction same with
  | nil => exact fun h => h
  | @clear k k' _ _ same _ ih =>
    have clear : ∀ (l : List Root) (k : EvKind), Machine.noteBindingEvent l k.clear = Machine.noteBindingEvent l k :=
      fun _ k => by cases k <;> rfl
    intro l l' h
    refine ih ?_
    rw [← clear l k, same, clear]
    exact mem_note h k'
  | scope p _ ih => exact fun h => ih (by rw [mem_scopeEnd, mem_scopeEnd, h, p.mem_iff])
  | left _ _ ih => exact fun h => ih h
  | right _ _ ih => exact fun h => ih h

theorem emit_ended (m : Machine P) (y : StrandId) (ks : List EvKind) :
    (m.emit y ks).endedBindings = ks.foldl Machine.noteBindingEvent m.endedBindings := by
  unfold Machine.emit
  split <;> rfl

/-! ## The end of an activation -/

/-- Two machines agree on an activation as `ReadsAgree` compares the ones a
step begins, ends, leaves, drops or joins: whether it exists, what its
bindings hold and which of them have left scope. -/
structure SameAct (m n : Machine P) (act : ActId) : Prop where
  live : act ∈ m.store.acts ↔ act ∈ n.store.acts
  roots : ∀ name, m.store.root? (.binding act name) = n.store.root? (.binding act name)
  ended : ∀ name, Root.binding act name ∈ m.endedBindings ↔ Root.binding act name ∈ n.endedBindings

variable {act : ActId}

/-- The roots the end of an activation takes out of scope. -/
def leaving (m : Machine P) (act : ActId) : List Root :=
  (m.store.activationRoots act).filter fun r => !m.endedBindings.contains r

theorem activationEnd_eq (m : Machine P) (act : ActId) :
    activationEnd m act = if leaving m act = [] then [] else [.scopeEnd (leaving m act)] := by
  unfold activationEnd leaving
  split
  · rename_i h
    rw [ite_eq_left h]
  · rename_i roots h
    rw [ite_eq_right h]

theorem mem_leaving {r : Root} : r ∈ leaving m act ↔
    (∃ name, r = .binding act name ∧ (m.store.root? r).isSome = true) ∧ r ∉ m.endedBindings := by
  unfold leaving
  rw [List.mem_filter, StrandLocal.SameOn.mem_activationRoots]
  simp

private theorem activationRoots_sub (act : ActId) : ∀ l : List (Root × Held),
    (l.filterMap fun (r, _) => match r with
      | .binding a _ => if a == act then some r else none
      | _ => none).Sublist (l.map (·.1))
  | [] => .slnil
  | (r, h) :: l => by
    have ih := activationRoots_sub act l
    rw [List.filterMap_cons, List.map_cons]
    split
    · exact ih.cons _
    · rename_i x hx
      have e : x = r := by
        cases r with
        | binding a n =>
          dsimp only at hx
          split at hx
          · exact (Option.some.inj hx).symm
          · cases hx
        | _ => cases hx
      rw [e]
      exact ih.cons_cons _

theorem leaving_nodup (h : (m.store.roots.map (·.1)).Nodup) (act : ActId) : (leaving m act).Nodup :=
  ((activationRoots_sub act m.store.roots).nodup h).filter _

/-- The end of an activation on which two machines agree lists the same roots,
in an order of each. -/
theorem leaving_perm (h : SameAct m n act) (um : (m.store.roots.map (·.1)).Nodup)
    (un : (n.store.roots.map (·.1)).Nodup) : (leaving m act).Perm (leaving n act) := by
  refine (List.perm_ext_iff_of_nodup (leaving_nodup um act) (leaving_nodup un act)).mpr fun r => ?_
  rw [mem_leaving, mem_leaving]
  constructor
  · rintro ⟨⟨name, rfl, some⟩, no⟩
    exact ⟨⟨name, rfl, by rw [← h.roots]; exact some⟩, fun e => no ((h.ended name).mpr e)⟩
  · rintro ⟨⟨name, rfl, some⟩, no⟩
    exact ⟨⟨name, rfl, by rw [h.roots]; exact some⟩, fun e => no ((h.ended name).mp e)⟩

/-- The end of an activation makes no event at one of two machines that agree
on it exactly where it makes none at the other. -/
theorem activationEnd_silent (h : SameAct m n act) (um : (m.store.roots.map (·.1)).Nodup)
    (un : (n.store.roots.map (·.1)).Nodup) : activationEnd m act = [] ↔ activationEnd n act = [] := by
  have p := leaving_perm h um un
  have e : leaving m act = [] ↔ leaving n act = [] :=
    ⟨fun z => List.Perm.nil_eq (z ▸ p) ▸ rfl, fun z => List.Perm.nil_eq (z ▸ p.symm) ▸ rfl⟩
  rw [activationEnd_eq, activationEnd_eq]
  by_cases z : leaving m act = []
  · simp [z, e.mp z]
  · have z' : ¬ leaving n act = [] := fun w => z (e.mpr w)
    simp [z, z']

/-- An activation ends alike at two machines that agree on it. -/
theorem activationEnd_alike (h : SameAct m n act) (um : (m.store.roots.map (·.1)).Nodup)
    (un : (n.store.roots.map (·.1)).Nodup) : KindsAlike (activationEnd m act) (activationEnd n act) := by
  have silent := activationEnd_silent h um un
  by_cases z : activationEnd m act = []
  · rw [z, silent.mp z]
    exact .nil
  · have z' : activationEnd n act ≠ [] := fun w => z (silent.mpr w)
    rw [activationEnd_eq] at z z' ⊢
    rw [activationEnd_eq n]
    split at z
    · exact absurd rfl z
    · split at z'
      · exact absurd rfl z'
      · rename_i no no'
        rw [ite_eq_right no, ite_eq_right no']
        exact .scope (leaving_perm h um un) .nil

/-- So do several, as at a join. -/
theorem activationEnds_alike (um : (m.store.roots.map (·.1)).Nodup) (un : (n.store.roots.map (·.1)).Nodup) :
    ∀ {acts : List ActId}, (∀ act ∈ acts, SameAct m n act) →
      KindsAlike (acts.flatMap (activationEnd m)) (acts.flatMap (activationEnd n))
  | [], _ => .nil
  | act :: acts, h => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (activationEnd_alike (h act List.mem_cons_self) um un).append
      (activationEnds_alike um un fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- No store an execution reaches lists a root twice. -/
theorem roots_nodup [Code C P] {c : C} {env : Env} {m : Machine P} (path : Reaches c env (Machine.start c) m) :
    (m.store.roots.map (·.1)).Nodup :=
  (reachableWellFormed C P c env m path).2.1

theorem Reads.drop {a b : Store} (h : Reads a b q) (act : ActId) :
    Reads (a.dropActivation act) (b.dropActivation act) q := by
  by_cases mine : ∃ name, q.root = .binding act name
  · obtain ⟨name, e⟩ := mine
    apply reads_of_root
    · rw [e, root?_drop_self, root?_drop_self]
    · rw [e]
      simp [Store.rootExists, Store.dropActivation]
  · have old : ∀ t : Store, Reads (t.dropActivation act) t q := by
      intro t
      apply reads_of_root (root?_drop_other _ _ fun n e => mine ⟨n, e⟩)
      cases hr : q.root with
      | binding a n =>
        have ne : a ≠ act := fun e => mine ⟨n, by rw [hr, e]⟩
        apply Bool.eq_iff_iff.mpr
        simp only [Store.rootExists, List.contains_iff_mem, mem_drop]
        exact ⟨fun h => h.1, fun h => ⟨h, ne⟩⟩
      | _ => rfl
    exact ((old a).trans h).trans (old b).symm

/-- An activation agrees at each of its bindings. -/
theorem SameAct.reads (h : SameAct m n act) (name : String) (l : Path) :
    Reads m.store n.store ⟨.binding act name, l⟩ :=
  reads_of_root (h.roots name) (Bool.eq_iff_iff.mpr (by simpa [Store.rootExists] using h.live))

theorem mem_dropped {r : Root} {act : ActId} (m : Machine P) :
    r ∈ (m.dropActivation act).endedBindings ↔ r ∈ m.endedBindings ∧ ∀ name, r ≠ .binding act name := by
  show r ∈ m.endedBindings.filter _ ↔ _
  rw [List.mem_filter]
  cases r with
  | binding a n =>
    constructor
    · rintro ⟨h, ne⟩
      exact ⟨h, fun name e => by cases e; simp at ne⟩
    · rintro ⟨h, ne⟩
      exact ⟨h, bne_iff_ne.mpr fun e => ne n (by rw [e])⟩
  | _ => simp

theorem SameAct.drop {act' : ActId} (h : SameAct m n act) :
    SameAct (m.dropActivation act') (n.dropActivation act') act := by
  refine ⟨?_, fun name => ?_, fun name => ?_⟩
  · show act ∈ (m.store.dropActivation act').acts ↔ act ∈ (n.store.dropActivation act').acts
    rw [mem_drop, mem_drop, h.live]
  · exact ((h.reads name []).drop act').get
  · rw [mem_dropped, mem_dropped, h.ended]

/-! ## Two machines a step has built so far -/

/-- What two machines keep in agreement while a step builds them from two
that agree on what it reads: at the places `Z`, on the activations `A`, on the
records of the strands `T` and on the counts of the origin `o`. It says
nothing of an object's record, whose changes the events give
(`FrameFromEvents`). -/
structure Agree (Z : Place → Prop) (A : ActId → Prop) (T : StrandId → Prop) (o : StrandId)
    (m n : Machine P) : Prop where
  recordL : m.record = true
  recordR : n.record = true
  ended : m.ended = n.ended
  counts : m.counts o = n.counts o
  strands : ∀ t, T t → m.strand? t = n.strand? t
  places : ∀ q, Z q → Reads m.store n.store q
  acts : ∀ act, A act → SameAct m n act

namespace Agree

variable {Z : Place → Prop} {A : ActId → Prop} {T : StrandId → Prop} {o y : StrandId}

theorem origin (h : Agree Z A T o m n) (hy : T y) : m.originOf y = n.originOf y := by
  unfold Machine.originOf
  rw [h.strands y hy]

theorem emit (h : Agree Z A T o m n) (y : StrandId) {ks ks' : List EvKind} (same : KindsAlike ks ks') :
    Agree Z A T o (m.emit y ks) (n.emit y ks') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [emit_eq m y ks h.recordL]; exact h.recordL
  · rw [emit_eq n y ks' h.recordR]; exact h.recordR
  · rw [emit_eq m y ks h.recordL, emit_eq n y ks' h.recordR]; exact h.ended
  · rw [StepWalk.counts_emit, StepWalk.counts_emit]; exact h.counts
  · intro t ht
    rw [emit_eq m y ks h.recordL, emit_eq n y ks' h.recordR]; exact h.strands t ht
  · intro q hq
    rw [emit_store, emit_store]; exact h.places q hq
  · intro act ha
    have g := h.acts act ha
    refine ⟨by rw [emit_store, emit_store]; exact g.live,
      fun name => by rw [emit_store, emit_store]; exact g.roots name, fun name => ?_⟩
    rw [emit_ended, emit_ended]
    exact mem_notes same (g.ended name)

/-- An object's record may change to another on each side. -/
theorem setObj (h : Agree Z A T o m n) (x : ObjId) (v w : Obj) :
    Agree Z A T o (m.setObj x v) (n.setObj x w) :=
  ⟨h.recordL, h.recordR, h.ended, h.counts, h.strands, h.places, fun act ha =>
    ⟨(h.acts act ha).live, (h.acts act ha).roots, (h.acts act ha).ended⟩⟩

theorem setCounts (h : Agree Z A T o m n) (c : Counts) :
    Agree Z A T o (m.setCounts o c) (n.setCounts o c) :=
  ⟨h.recordL, h.recordR, h.ended, by rw [StepWalk.counts_setCounts, StepWalk.counts_setCounts], h.strands,
    h.places, fun act ha => ⟨(h.acts act ha).live, (h.acts act ha).roots, (h.acts act ha).ended⟩⟩

theorem setStrand (h : Agree Z A T o m n) (st : Strand P) (hm : (m.strand? st.id).isSome = true)
    (hn : (n.strand? st.id).isSome = true) :
    Agree Z A T o (m.setStrand st) (n.setStrand st) := by
  refine ⟨h.recordL, h.recordR, h.ended, h.counts, fun t ht => ?_, h.places, fun act ha =>
    ⟨(h.acts act ha).live, (h.acts act ha).roots, (h.acts act ha).ended⟩⟩
  by_cases e : t = st.id
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hm
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hn
    rw [e, strand?_setStrand_self m rfl hx, strand?_setStrand_self n rfl hz]
  · rw [strand?_setStrand_other m e, strand?_setStrand_other n e]
    exact h.strands t ht

/-- The ends of activations, once their events are made. -/
theorem drop (h : Agree Z A T o m n) (act : ActId) :
    Agree Z A T o (m.dropActivation act) (n.dropActivation act) :=
  ⟨h.recordL, h.recordR, h.ended, h.counts, h.strands, fun q hq => (h.places q hq).drop act,
    fun x hx => (h.acts x hx).drop⟩

theorem drops (h : Agree Z A T o m n) (acts : List ActId) :
    Agree Z A T o (m.dropActivations acts) (n.dropActivations acts) := by
  induction acts generalizing m n with
  | nil => exact h
  | cons act acts ih => exact ih (h.drop act)

/-- Stores that agree wherever the two machines' stores did. -/
theorem stores (h : Agree Z A T o m n) {t u : Store} (ta : t.acts = m.store.acts) (ua : u.acts = n.store.acts)
    (keep : ∀ q, Reads m.store n.store q → Reads t u q) :
    Agree Z A T o { m with store := t } { n with store := u } := by
  refine ⟨h.recordL, h.recordR, h.ended, h.counts, h.strands, fun q hq => keep q (h.places q hq), fun act ha => ?_⟩
  have g := h.acts act ha
  refine ⟨?_, fun name => (keep _ (g.reads name [])).get, g.ended⟩
  show act ∈ t.acts ↔ act ∈ u.acts
  rw [ta, ua]
  exact g.live

/-- One write of a lifecycle step, at a place where the two agree. -/
theorem write (h : Agree Z A T o m n) {hs : List ObjId} {p : Place} {v : Held} {m' : Machine P} (hp : Z p)
    (ok : lifecycleWrite m y hs p v = .ok m') :
    ∃ n', lifecycleWrite n y hs p v = .ok n' ∧ Agree Z A T o m' n' := by
  obtain ⟨t, u, rfl, right, ta, ua, keep⟩ := writeAlike (h.places p hp) ok
  exact ⟨_, right, (h.stores ta ua keep).emit y (.refl _)⟩

theorem writes (h : Agree Z A T o m n) {hs : List ObjId} {ps : List (Place × Held)} {m' : Machine P}
    (hp : ∀ x ∈ ps, Z x.1) (ok : writePairs m y hs ps = .ok m') :
    ∃ n', writePairs n y hs ps = .ok n' ∧ Agree Z A T o m' n' := by
  obtain ⟨t, u, rfl, right, ta, ua, keep⟩ := writesAlike ps (fun x hx => h.places _ (hp x hx)) ok
  exact ⟨_, right, (h.stores ta ua keep).emit y (.refl _)⟩

end Agree

/-- Counting the claims of accesses changes objects' records alone. -/
theorem noteClaims_objects (xs : List Access) (m : Machine P) :
    ∃ os, m.noteClaims xs = { m with objects := os } := by
  induction xs generalizing m with
  | nil => exact ⟨m.objects, rfl⟩
  | cons x xs ih =>
    obtain ⟨os, first⟩ : ∃ os, m.noteClaims [x] = { m with objects := os } := by
      simp only [Machine.noteClaims, List.foldl]
      cases x.claim <;> cases x.place.root <;> dsimp only
      all_goals first
        | exact ⟨m.objects, rfl⟩
        | (rename_i w
           cases m.obj? w with
           | none => exact ⟨m.objects, rfl⟩
           | some ob => exact ⟨_, rfl⟩)
    obtain ⟨os', rest⟩ := ih (m.noteClaims [x])
    rw [noteClaims_cons, rest, first]
    exact ⟨os', rfl⟩

theorem Agree.noteClaims {Z : Place → Prop} {A : ActId → Prop} {T : StrandId → Prop} {o : StrandId}
    (h : Agree Z A T o m n) (xs : List Access) : Agree Z A T o (m.noteClaims xs) (n.noteClaims xs) := by
  obtain ⟨os, el⟩ := noteClaims_objects xs m
  obtain ⟨os', er⟩ := noteClaims_objects xs n
  rw [el, er]
  exact ⟨h.recordL, h.recordR, h.ended, h.counts, h.strands, h.places, fun act ha =>
    ⟨(h.acts act ha).live, (h.acts act ha).roots, (h.acts act ha).ended⟩⟩

/-! ## What a step's events decide -/

/-- The activation is one the step of `s` at `a` drops, and is not in `m`
where `a` had numbered it. -/
def Gone (s : StrandId) (a m : Machine P) (act : ActId) : Prop :=
  Drops a s act ∧ (Allocated a act → act ∉ m.store.acts)

/-- Machine `m`, built by strand `s`'s step from `a`, has the record its
events so far give each object that existed, and that object's walk, and has
out of scope the bindings they leave, but for those of the activations dropped
so far. Each object of `a` is numbered below its origin's count of creations,
which does not fall, so a creation makes a new object. -/
structure Told (s : StrandId) (a m : Machine P) : Prop where
  numbered : ∀ o ob, a.obj? o = some ob → o.2 < (a.counts o.1).creations
  grow : ∀ y, (a.counts y).creations ≤ (m.counts y).creations
  record : m.record = true
  trace : a.trace.toList <+: m.trace.toList
  windows : m.memberWindows = ((stepEvents a m).map (·.kind)).foldl Machine.noteMemberWindow a.memberWindows
  located : ∀ k ∈ (stepEvents a m).map (·.kind), WindowLocated a s k
  objects : ∀ o ob, a.obj? o = some ob →
    m.obj? o = some ((stepEvents a m).foldl (Obj.after o) ob) ∧ m.walk? o = a.walk? o
  scopes : ∀ r, (∀ act name, r = .binding act name → ¬ Gone s a m act) →
    (r ∈ m.endedBindings ↔ r ∈ ((stepEvents a m).map (·.kind)).foldl Machine.noteBindingEvent a.endedBindings)

theorem after_quiet {o : ObjId} {ob : Obj} {e : Event} (h : e.kind.touchesObject = false) :
    Obj.after o ob e = ob := by
  unfold Obj.after
  cases hk : e.kind <;> rw [hk] at h <;> simp_all [EvKind.touchesObject]

theorem afters_quiet {o : ObjId} {ob : Obj} : ∀ {es : List Event},
    (∀ e ∈ es, e.kind.touchesObject = false) → es.foldl (Obj.after o) ob = ob
  | [], _ => rfl
  | e :: es, h => by
    rw [List.foldl_cons, after_quiet (h e List.mem_cons_self)]
    exact afters_quiet fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem emitted_quiet {y : StrandId} {ks : List EvKind} (h : ∀ k ∈ ks, k.touchesObject = false) :
    ∀ e ∈ emitted m y ks, e.kind.touchesObject = false := by
  intro e he
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
  exact h k hk

theorem emitted_kinds (m : Machine P) (y : StrandId) (ks : List EvKind) : (emitted m y ks).map (·.kind) = ks := by
  simp [emitted, Function.comp_def]

theorem written_quiet (p : Place) (v : Held) : ∀ k ∈ written p v, k.touchesObject = false := by
  intro k hk
  unfold written EvKind.ofWrite RowEvent.ofWrite at hk
  split at hk <;> simp [RowEvent.toEvKind] at hk
  · rcases hk with rfl | rfl <;> rfl
  · rw [hk]; rfl

theorem obj?_set {o : ObjId} {b : Obj} (h : m.obj? o = some b) (v : Obj) : (m.setObj o v).obj? o = some v := by
  let upd := fun x : ObjId × Obj => if x.1 == o then (x.1, v) else x
  have key : ((fun x : ObjId × Obj => x.1 == o) ∘ upd) = fun x => x.1 == o := by
    funext x
    simp only [Function.comp_apply, upd]
    split <;> rfl
  change ((m.objects.map upd).find? (·.1 == o)).map (·.2) = _
  rw [List.find?_map, key]
  unfold Machine.obj? at h
  cases hf : m.objects.find? (·.1 == o) with
  | none => rw [hf] at h; cases h
  | some x =>
    have hx : (x.1 == o) = true := by simpa using List.find?_some hf
    show some (upd x).2 = some v
    simp only [upd, hx, ↓reduceIte]

theorem reads_quiet (acts : List ActId) (x : CellPart) :
    ∀ k ∈ acts.map fun a => EvKind.access { kind := .read, place := x.copy a }, k.touchesObject = false := by
  intro k hk
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk
  rfl

/-- An access counts a claim of the word it claims as its event says. -/
theorem noteOne_after {o : ObjId} {ob : Obj} {x : Access} {e : Event} (h : m.obj? o = some ob)
    (he : e.kind = .access x) : (m.noteClaims [x]).obj? o = some (Obj.after o ob e) := by
  simp only [Machine.noteClaims, List.foldl, Obj.after, he]
  cases x.claim with
  | false => simpa using h
  | true =>
    cases x.place.root with
    | word w =>
      by_cases eq : w = o
      · subst eq
        simp only [h, and_self, ↓reduceIte]
        exact obj?_set h _
      · have miss : ¬ (true = true ∧ Root.word w = .word o) := fun z => eq (Root.word.inj z.2)
        rw [ite_eq_right miss]
        dsimp only
        split
        · rw [obj?_setObj_other m _ (Ne.symm eq)]
          exact h
        · exact h
    | _ => simpa using h

theorem claims_after (stamp : WindowStamp) (m₀ : Machine P) (y : StrandId) {o : ObjId} : ∀ (evs : List RowEvent) {m : Machine P} {ob : Obj},
    m.obj? o = some ob → (m.noteClaims (RowEvent.accesses evs)).obj? o =
      some ((emitted m₀ y (stamp.kinds evs)).foldl (Obj.after o) ob)
  | [], _, _, h => by
    cases hb : stamp.boundary <;>
      simpa [WindowStamp.kinds, hb, emitted, Obj.after, RowEvent.accesses, Machine.noteClaims] using h
  | .refBind _ _ _ :: evs, _, _, h => claims_after stamp m₀ y evs h
  | .access x v :: evs, m, ob, h => by
    show ((m.noteClaims [x]).noteClaims (RowEvent.accesses evs)).obj? o =
      some ((emitted m₀ y (stamp.kinds evs)).foldl (Obj.after o)
        (Obj.after o ob { strand := y, kind := .access x, origin := m₀.originOf y }))
    exact claims_after stamp m₀ y evs (noteOne_after h rfl)

theorem grow_set (m : Machine P) {o : StrandId} {k : Counts} (h : (m.counts o).creations ≤ k.creations) :
    ∀ y, (m.counts y).creations ≤ ((m.setCounts o k).counts y).creations := by
  intro y
  rw [counts_ite]
  split
  · rename_i e
    rw [e]
    exact h
  · exact Nat.le_refl _

namespace Told

variable {s y : StrandId} {a m n : Machine P} {x st : Strand P} {act : ActId}

theorem refl (record : a.record = true) (numbered : ∀ o ob, a.obj? o = some ob → o.2 < (a.counts o.1).creations) :
    Told s a a := by
  have none : stepEvents a a = [] := by simp [stepEvents]
  exact ⟨numbered, fun _ => Nat.le_refl _, record, List.prefix_refl _, by rw [none]; rfl, by simp [none],
    fun o ob ho => ⟨by rw [none]; exact ho, rfl⟩, fun r _ => by rw [none]; rfl⟩

/-- The machine goes on from `m` to `n` by the events `new`. -/
theorem extend (h : Told s a m) (new : List Event) (grow : ∀ y, (m.counts y).creations ≤ (n.counts y).creations)
    (record : n.record = true) (trace : n.trace.toList = m.trace.toList ++ new)
    (objects : ∀ o ob, (∃ ob₀, a.obj? o = some ob₀) → m.obj? o = some ob →
      n.obj? o = some (new.foldl (Obj.after o) ob) ∧ n.walk? o = m.walk? o)
    (windows : n.memberWindows = (new.map (·.kind)).foldl Machine.noteMemberWindow m.memberWindows)
    (ended : n.endedBindings = (new.map (·.kind)).foldl Machine.noteBindingEvent m.endedBindings)
    (acts : ∀ act ∈ n.store.acts, act ∈ m.store.acts ∨ ¬ Allocated a act)
    (loc : ∀ k ∈ new.map (·.kind), WindowLocated a s k) : Told s a n := by
  have ev : stepEvents a n = stepEvents a m ++ new := stepEvents_extend h.trace trace
  refine ⟨h.numbered, fun y => Nat.le_trans (h.grow y) (grow y), record, h.trace.trans ⟨new, trace.symm⟩,
    by rw [ev, List.map_append, List.foldl_append, ← h.windows, windows],
    by rw [ev, List.map_append]; exact fun k hk => (List.mem_append.mp hk).elim (h.located k) (loc k),
    fun o ob ho => ?_, fun r no => ?_⟩
  · obtain ⟨hm, hw⟩ := h.objects o ob ho
    obtain ⟨hn, hw'⟩ := objects o _ ⟨ob, ho⟩ hm
    exact ⟨by rw [ev, List.foldl_append]; exact hn, hw'.trans hw⟩
  · rw [ev, ended, List.map_append, List.foldl_append]
    refine mem_notes (.refl _) (h.scopes r fun act name e g => no act name e ⟨g.1, fun al hn => ?_⟩)
    rcases acts act hn with hm | fresh
    · exact g.2 al hm
    · exact fresh al

/-- A machine that differs from `m` in nothing the relation reads but
activations it begins and counts it raises. -/
theorem same (h : Told s a m) (grow : ∀ y, (m.counts y).creations ≤ (n.counts y).creations)
    (record : n.record = m.record) (trace : n.trace = m.trace)
    (objects : n.objects = m.objects) (walks : n.walks = m.walks) (ended : n.endedBindings = m.endedBindings)
    (windows : n.memberWindows = m.memberWindows)
    (acts : ∀ act ∈ n.store.acts, act ∈ m.store.acts ∨ ¬ Allocated a act) : Told s a n :=
  h.extend [] grow (record.trans h.record) (by rw [trace, List.append_nil])
    (fun o ob _ ho => ⟨by unfold Machine.obj? at ho ⊢; rw [objects]; exact ho, by unfold Machine.walk?; rw [walks]⟩)
    windows ended acts (by simp)

/-- The events `ks` appended to a machine `m₀` that differs from `m` in its
store, strands, counts, members and the objects the events change. -/
theorem emits (h : Told s a m) {m₀ : Machine P} (y : StrandId) (ks : List EvKind)
    (grow : ∀ y, (m.counts y).creations ≤ (m₀.counts y).creations) (record : m₀.record = m.record)
    (trace : m₀.trace = m.trace) (ended : m₀.endedBindings = m.endedBindings)
    (windows : m₀.memberWindows = m.memberWindows)
    (objects : ∀ o ob, (∃ ob₀, a.obj? o = some ob₀) → m.obj? o = some ob →
      m₀.obj? o = some ((emitted m₀ y ks).foldl (Obj.after o) ob) ∧ m₀.walk? o = m.walk? o)
    (acts : ∀ act ∈ m₀.store.acts, act ∈ m.store.acts ∨ ¬ Allocated a act)
    (loc : ∀ k ∈ ks, WindowLocated a s k) : Told s a (m₀.emit y ks) := by
  have hr : m₀.record = true := record.trans h.record
  rw [emit_eq m₀ y ks hr]
  refine h.extend (emitted m₀ y ks) grow hr ?_ objects ?_ ?_ acts (by rw [emitted_kinds]; exact loc)
  · rw [← trace]
    exact trace_toList_append _ _
  · rw [emitted_kinds, ← windows]
    rfl
  · rw [emitted_kinds, ← ended]
    rfl

/-- Events that change no object, after a change of the store that ends no
activation. -/
theorem stores (h : Told s a m) (t : Store) (y : StrandId) {ks : List EvKind} (acts : t.acts = m.store.acts)
    (quiet : ∀ k ∈ ks, k.touchesObject = false) (loc : ∀ k ∈ ks, WindowLocated a s k) :
    Told s a (({ m with store := t } : Machine P).emit y ks) :=
  h.emits y ks (fun _ => Nat.le_refl _) rfl rfl rfl rfl
    (fun o ob _ ho => ⟨by rw [afters_quiet (emitted_quiet quiet)]; exact ho, rfl⟩)
    (fun act ha => .inl (by rw [← acts]; exact ha)) loc

theorem emit (h : Told s a m) (y : StrandId) {ks : List EvKind} (quiet : ∀ k ∈ ks, k.touchesObject = false)
    (loc : ∀ k ∈ ks, WindowLocated a s k) : Told s a (m.emit y ks) :=
  h.stores m.store y rfl quiet loc

/-- An object changed as the one event that names it says. -/
theorem touch (h : Told s a m) {o : ObjId} {ob v : Obj} (ho : m.obj? o = some ob) (y : StrandId) (k : EvKind)
    (loc : WindowLocated a s k) (mine : ∀ e : Event, e.kind = k → Obj.after o ob e = v)
    (other : ∀ (e : Event) (o' : ObjId) (ob' : Obj), e.kind = k → o' ≠ o → Obj.after o' ob' e = ob') :
    Told s a ((m.setObj o v).emit y [k]) := by
  refine h.emits y [k] (fun _ => Nat.le_refl _) rfl rfl rfl rfl (fun o' ob' _ ho' => ⟨?_, rfl⟩) (fun _ ha => .inl ha)
    (by simpa using loc)
  show (m.setObj o v).obj? o' = some (Obj.after o' ob' { strand := y, kind := k, origin := _ })
  by_cases e : o' = o
  · subst e
    cases ho.symm.trans ho'
    rw [obj?_set ho, mine _ rfl]
  · rw [obj?_setObj_other m v e, other _ o' ob' rfl e]
    exact ho'

theorem write (h : Told s a m) {hs : List ObjId} {p : Place} {v : Held}
    (ok : lifecycleWrite m y hs p v = .ok n) : Told s a n := by
  simp only [lifecycleWrite] at ok
  split at ok <;> try contradiction
  rename_i t _ put
  cases ok
  exact h.stores t y (put_acts put) (written_quiet p v) (by
    intro k hk
    unfold EvKind.ofWrite RowEvent.ofWrite at hk
    split at hk <;> simp only [List.map_cons, List.map_nil, RowEvent.toEvKind, List.mem_cons,
      List.not_mem_nil, or_false] at hk
    · rcases hk with rfl | rfl <;> trivial
    · subst hk; trivial)

theorem drop (h : Told s a m) (d : Drops a s act) : Told s a (m.dropActivation act) := by
  refine ⟨h.numbered, h.grow, h.record, h.trace, h.windows, h.located, h.objects, fun r no => ?_⟩
  have away : ∀ x, x ∈ (m.dropActivation act).store.acts → x ∈ m.store.acts ∧ x ≠ act := fun x hx => mem_drop.mp hx
  have other : ∀ name, r ≠ .binding act name := fun name e =>
    no act name e ⟨d, fun _ hx => (away act hx).2 rfl⟩
  have old := h.scopes r fun x name e g => no x name e ⟨g.1, fun al hx => g.2 al (away x hx).1⟩
  rw [mem_dropped]
  exact ⟨fun hr => old.mp hr.1, fun hr => ⟨old.mpr hr, other⟩⟩

theorem set (h : Told s a m) (st : Strand P) : Told s a (m.setStrand st) :=
  h.same (fun _ => Nat.le_refl _) rfl rfl rfl rfl rfl rfl fun _ ha => .inl ha

theorem setCounts (h : Told s a m) {o : StrandId} {k : Counts} (le : (m.counts o).creations ≤ k.creations) :
    Told s a (m.setCounts o k) :=
  h.same (grow_set m le) rfl rfl rfl rfl rfl rfl fun _ ha => .inl ha

/-- The activations after one is begun. -/
theorem begun {t : Store} {args : List (String × Held)} (fresh : ¬ Allocated a act) :
    ∀ x ∈ (bindArgs t act args).acts, x ∈ t.acts ∨ ¬ Allocated a x := by
  intro x hx
  rw [(bindArgs_roots t act args).1] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact .inr fresh
  · exact .inl hx

/-- An activation begun with its events, beside changes to strands, members
and counts. -/
theorem begins (h : Told s a m) {m₀ : Machine P} {args : List (String × Held)} (y : StrandId) {ks : List EvKind}
    (fresh : ¬ Allocated a act) (grow : ∀ y, (m.counts y).creations ≤ (m₀.counts y).creations)
    (store : m₀.store = bindArgs m.store act args) (record : m₀.record = m.record)
    (trace : m₀.trace = m.trace) (ended : m₀.endedBindings = m.endedBindings)
    (windows : m₀.memberWindows = m.memberWindows) (objects : m₀.objects = m.objects)
    (walks : m₀.walks = m.walks) (quiet : ∀ k ∈ ks, k.touchesObject = false)
    (loc : ∀ k ∈ ks, WindowLocated a s k) : Told s a (m₀.emit y ks) := by
  refine h.emits y ks grow record trace ended windows (fun o ob _ ho => ⟨?_, ?_⟩) (by rw [store]; exact begun fresh) loc
  · rw [afters_quiet (emitted_quiet quiet)]
    unfold Machine.obj? at ho ⊢
    rw [objects]
    exact ho
  · unfold Machine.walk?
    rw [walks]

theorem quietStart (child : StrandId) (act : ActId) (args : List (String × Held)) :
    ∀ k ∈ EvKind.start child :: bindEvents act args, k.touchesObject = false := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl | hk
  · rfl
  · exact StepWalk.fixedArgs _ _ k hk

theorem locatedStart (child : StrandId) (act : ActId) (args : List (String × Held)) :
    ∀ k ∈ EvKind.start child :: bindEvents act args, WindowLocated a s k := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl | hk
  · trivial
  · exact StepWalk.locatedArgs _ _ k hk

theorem launch {o : StrandId} (ho : a.originOf s = o) (hx : ∃ x, a.strand? s = some x) (y : StrandId)
    (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (k : Nat), FrameStep.Rel s a m → Told s a m →
      Told s a (startMembers m y o site cells r k entries).1
  | [], _, _, _, h => h
  | (entry, args) :: rest, m, k, rel, h => by
    rw [startMembers_cons]
    exact launch ho hx y site cells r rest _ (k + 1) (rel.memberNext ho hx y site cells r k entry args)
      (h.begins (m₀ := startBase m y o site cells r k entry args) y (rel.allocChild o)
        (grow_set m (Nat.le_refl _)) rfl rfl rfl rfl rfl rfl rfl (quietStart _ _ _) (locatedStart _ _ _))

theorem inOrder {o : StrandId} (ho : a.originOf s = o) (hx : ∃ x, a.strand? s = some x) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat), FrameStep.Rel s a m → Told s a m →
      Told s a (inOrderMembers m o site i entries).1
  | [], _, _, _, h => h
  | (entry, args) :: rest, m, i, rel, h => by
    rw [inOrderMembers_cons]
    exact inOrder ho hx site rest _ (i + 1) (rel.inOrderStep ho hx site i args)
      (h.same (n := inOrderNext m o site i args) (grow_set m (Nat.le_refl _)) rfl rfl rfl rfl rfl rfl
        (begun (rel.allocChild o)))

/-- A creation at the next number of an origin makes an object `a` had not. -/
theorem create (h : Told s a m) {hs : List ObjId} {o : StrandId} {k : ObjKind} {w : Owned → List ObjId}
    {v : Owned} {p : Place} (ok : Kernel.create m y hs (o, (m.counts o).creations) k w v p = .ok n) :
    Told s a n := by
  simp only [Kernel.create] at ok
  refine Told.write (h.emits (m₀ :=
    { m with store := m.store.setRoot (k.root (o, (m.counts o).creations)) (some (.owned v)),
             objects := m.objects ++ [((o, (m.counts o).creations), { kind := k, handles := 1 })],
             walks := m.walks ++ [((o, (m.counts o).creations), w)] }) y _ (fun _ => Nat.le_refl _) rfl rfl rfl rfl (fun o' ob old ho => ⟨?_, ?_⟩)
    (fun act ha => .inl (by
      rw [← setRoot_acts m.store (k.root (o, (m.counts o).creations)) (some (.owned v))]; exact ha)) (by simp [WindowLocated])) ok
  · rw [afters_quiet (emitted_quiet (by simp [EvKind.touchesObject]))]
    unfold Machine.obj? at ho ⊢
    cases hf : m.objects.find? (·.1 == o') with
    | none => rw [hf] at ho; cases ho
    | some z =>
      rw [hf] at ho
      dsimp only
      rw [find?_append_some hf]
      exact ho
  · obtain ⟨ob₀, there⟩ := old
    have ne : (o, (m.counts o).creations) ≠ o' := by
      rintro rfl
      exact absurd (h.numbered _ _ there) (Nat.not_lt.mpr (h.grow o))
    unfold Machine.walk?
    dsimp only
    cases hf : m.walks.find? (·.1 == o') with
    | some z => rw [find?_append_some hf]
    | none =>
      rw [find?_append_none hf]
      have miss : ((o, (m.counts o).creations) == o') = false := by simp [ne]
      simp [List.find?, miss]

theorem share (h : Told s a m) {hs : List ObjId} {o : ObjId} {p : Place}
    (ok : Kernel.share m y hs o p = .ok n) : Told s a n := by
  unfold Kernel.share at ok
  split at ok <;> try contradiction
  rename_i ob ho
  split at ok <;> try contradiction
  exact (h.touch ho y (.share o) True.intro (fun e he => by simp [Obj.after, he])
    (fun e o' ob' he ne => by simp [Obj.after, he, Ne.symm ne])).write ok

theorem begin (h : Told s a m) {o : ObjId} (ok : beginStatement m y o = .ok n) : Told s a n := by
  unfold beginStatement at ok
  split at ok <;> try contradiction
  rename_i ob ho
  split at ok <;> try contradiction
  cases ok
  exact h.touch ho y (.atomicBegin o) True.intro (fun e he => by simp [Obj.after, he])
    (fun e o' ob' he ne => by simp [Obj.after, he, Ne.symm ne])

theorem endOne (h : Told s a m) {o : ObjId} {r : Option Place} {ps : List Pending}
    (ok : endHandle m y o r = .ok (n, ps)) : Told s a n := by
  simp only [endHandle] at ok
  split at ok <;> try contradiction
  rename_i ob ho
  have base := h.touch ho y (.handleEnd o) True.intro (fun e he => by simp [Obj.after, he]; rfl)
    (fun e o' ob' he ne => by simp [Obj.after, he, Ne.symm ne])
  split at ok <;> try contradiction
  split at ok <;>
  · cases ok
    exact base

theorem endMany : ∀ {os : List ObjId} {m n : Machine P} {ps : List Pending},
    Told s a m → endHandles m y os = .ok (n, ps) → Told s a n
  | [], _, _, _, h, ok => by cases ok; exact h
  | o :: os, m, n, ps, h, ok => by
    rw [endHandles] at ok
    split at ok <;> try contradiction
    rename_i m₁ p₁ first
    split at ok <;> try contradiction
    rename_i m₂ p₂ rest
    cases ok
    exact endMany (h.endOne first) rest

theorem complete : ∀ {os : List ObjId} {m n : Machine P} {ps : List Pending},
    Told s a m → completeStatement m y os = .ok (n, ps) → Told s a n
  | [], _, _, _, h, ok => by cases ok; exact h
  | o :: os, m, n, ps, h, ok => by
    rw [completeStatement] at ok
    split at ok <;> try contradiction
    rename_i m₁ p₁ first
    split at ok <;> try contradiction
    rename_i m₂ p₂ rest
    cases ok
    exact complete ((h.emit y (ks := [.atomicEnd o]) (by simp [EvKind.touchesObject]) (by simp [WindowLocated])).endOne first) rest

theorem close (h : Told s a m) {hs : List ObjId} {hd d : Place} {ps : List Pending}
    (ok : Kernel.close m y hs hd d = .ok (n, ps)) : Told s a n := by
  simp only [Kernel.close] at ok
  split at ok <;> try contradiction
  rename_i x t _ _ _ put
  exact (h.stores t y (put_acts put) (by simp [EvKind.touchesObject]) (by simp [WindowLocated])).endOne ok

theorem release (h : Told s a m) {walk : Owned → List ObjId} {p : Place} {ps : List Pending}
    (ok : Kernel.release walk m y p = .ok (n, ps)) : Told s a n := by
  simp only [Kernel.release] at ok
  split at ok <;> try contradiction
  rename_i x t _ put
  have base := h.stores t y (ks := [.access { kind := .consume, place := p }]) (put_acts put)
    (by simp [EvKind.touchesObject]) (by simp [WindowLocated])
  cases x with
  | owned v =>
    simp only at ok
    split at ok
    · exact endMany base ok
    · exact endMany (base.emit y (by simp [EvKind.touchesObject]) (by simp [WindowLocated])) ok
  | _ => cases ok; exact base

theorem life (h : Told s a m) {o : ObjId} {r : Option Place} {ps : List Pending}
    (ok : endOfLife m y o r = .ok (n, ps)) : Told s a n := by
  cases ho : m.obj? o with
  | none => simp [endOfLife, ho] at ok
  | some ob =>
    have base := h.touch ho (v := { ob with live := false }) y (.endOfLife o r.isSome) True.intro
      (fun e he => by simp [Obj.after, he]) (fun e o' ob' he ne => by simp [Obj.after, he, Ne.symm ne])
    cases r with
    | none =>
      simp only [endOfLife, ho] at ok
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      cases ok
      exact base
    | some rr =>
      simp only [endOfLife, ho] at ok
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      rename_i t hput
      cases ok
      exact base.stores t y ((put_acts hput).trans (setRoot_acts _ _ _)) (by simp [EvKind.touchesObject]) (by simp [WindowLocated])

theorem reads_located (acts : List ActId) (x : CellPart) :
    ∀ k ∈ acts.map fun a => EvKind.access { kind := .read, place := x.copy a }, WindowLocated a s k := by
  intro k hk
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk
  trivial

theorem reduceOne (h : Told s a m) {r : StrandReach} {acts : List ActId} {cl : CellPart}
    (ok : reduceCell m y r acts cl = .ok n) : Told s a n := by
  simp only [reduceCell] at ok
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    refine (h.emit y (fun k hk => ?_) fun k hk => ?_).write ok
    case refine_2 =>
      rcases List.mem_cons.mp hk with rfl | hk
      · trivial
      · exact reads_located _ _ k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · rfl
    · exact reads_quiet _ _ k hk
  · split at ok
    · exact (h.emit y (reads_quiet _ _) (reads_located _ _)).write ok
    · cases ok
      exact h.emit y (reads_quiet _ _) (reads_located _ _)

theorem reduceAll {r : StrandReach} {acts : List ActId} {cells : List Cell} {m n : Machine P} {i : Nat}
    (h : Told s a m) (ok : reduceCells m y r acts i cells = .ok n) : Told s a n :=
  reduceCells_keeps (R := Told s a) ok
    (fun ks reads => h.emit y
      (fun k hk => by obtain ⟨_, _, _, rfl⟩ := reads k hk; rfl)
      (fun k hk => by obtain ⟨_, _, _, rfl⟩ := reads k hk; trivial))
    (fun _ _ _ _ g first => g.reduceOne first)

theorem results {r : StrandReach} :
    ∀ {ids : List StrandId} {m n : Machine P}, Told s a m → joinResults m y r ids = .ok n → Told s a n
  | [], _, _, h, ok => by cases ok; exact h
  | i :: is, m, n, h, ok => by
    rw [joinResults] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; done)
      | exact results h ok
      | (rename_i _ hw; exact results (h.write hw) ok)

/-- A row's events, and the claims it counts. -/
theorem row {stamp : WindowStamp} (h : Told s a a) (rel : FrameStep.Rel s a a) {r : StrandReach}
    {code : Row P} {t : Store} {evs : List RowEvent}
    {ctl : Control P} (ok : execRow r code a.store [] = .ok t evs ctl)
    (loc : ∀ k ∈ stamp.kinds evs, WindowLocated a s k) :
    Told s a ((({ a with store := t } : Machine P).emit y (stamp.kinds evs)).noteClaims
      (RowEvent.accesses evs)) := by
  have acts : t.acts = a.store.acts := (execRow_frame code a.store [] t evs ctl ok rel.now.bound).2.1
  have hr : ({ a with store := t } : Machine P).record = true := h.record
  rw [emit_eq _ y _ hr]
  obtain ⟨os, eq⟩ := noteClaims_objects (RowEvent.accesses evs)
    { ({ a with store := t } : Machine P).noteBindings (stamp.kinds evs) with
      trace := a.trace ++ (emitted { a with store := t } y (stamp.kinds evs)).toArray }
  have claims : ∀ o ob, a.obj? o = some ob → _ := fun o ob ho =>
    claims_after stamp ({ a with store := t } : Machine P) y evs
      (m := { ({ a with store := t } : Machine P).noteBindings (stamp.kinds evs) with
        trace := a.trace ++ (emitted { a with store := t } y (stamp.kinds evs)).toArray })
      (o := o) (ob := ob) ho
  refine h.extend (emitted { a with store := t } y (stamp.kinds evs)) ?_ ?_ ?_
    (fun o ob _ ho => ⟨claims o ob ho, ?_⟩) ?_ ?_ ?_ ?_
  · rw [eq]; exact fun _ => Nat.le_refl _
  · rw [eq]; exact h.record
  · rw [eq]; exact trace_toList_append _ _
  · rw [eq]; rfl
  · rw [eq, emitted_kinds]; rfl
  · rw [eq, emitted_kinds]; rfl
  · rw [eq]; exact fun act ha => .inl (by rw [← acts]; exact ha)
  · rw [emitted_kinds]; exact loc

/-- The events since `a`, marked as the host's, say the same of objects and
scopes. -/
theorem mark (h : Told s a m) : Told s a (m.markHost a.trace.size) := by
  have ev := stepEvents_mark h.trace
  obtain ⟨es, eq⟩ := h.trace
  refine ⟨h.numbered, h.grow, h.record, ⟨_, (Machine.markHost_append eq.symm).symm⟩,
    by rw [ev, List.map_map]; exact h.windows,
    by rw [ev, List.map_map]; exact h.located, fun o ob ho => ?_,
    fun r no => ?_⟩
  · rw [ev, List.foldl_map]
    exact h.objects o ob ho
  · rw [ev, List.map_map]
    exact h.scopes r no

theorem hostEnded (h : Told s a m) (v : Held) :
    Told s a { m with ended := some [v], endedByHost := true,
                      trace := if m.record then m.trace.push
                        { strand := [], kind := .hostTermination v, origin := [], byHost := true } else m.trace } := by
  refine h.extend [{ strand := [], kind := .hostTermination v, origin := [], byHost := true }]
    (fun _ => Nat.le_refl _) h.record ?_ (fun _ _ _ ho => ⟨ho, rfl⟩) rfl rfl (fun _ ha => .inl ha) (by simp [WindowLocated])
  show (if m.record then m.trace.push _ else m.trace).toList = _
  rw [ite_eq_left h.record, Array.toList_push]

end Told

/-- The walk of the records and scopes the events decide, beside the frame of
a step's own changes, which says that an activation it begins is new. -/
theorem toldWalk [Code C P] (c : C) (env : Env) (s : StrandId) :
    StepWalk c env s fun (a m : Machine P) => FrameStep.Rel s a m ∧ Told s a m where
  pending := by
    intro a n x st p es h hs ok hid hp hfr hst hm hr
    refine ⟨(frameWalk c env s).pending h.1 hs ok hid hp hfr hst hm hr, ?_⟩
    obtain ⟨_, h⟩ := h
    cases p with
    | release q w =>
      simp only [pendingStep] at ok
      split at ok <;> try contradiction
      rename_i ran
      cases ok
      exact (h.release ran).set _
    | endOfLife o r =>
      simp only [pendingStep] at ok
      split at ok <;> try contradiction
      rename_i ran
      cases ok
      exact (h.life ran).set _
    | drop act =>
      simp only [pendingStep] at ok
      split at ok <;> try contradiction
      cases ok
      exact ((h.emit _ (StepWalk.fixedExit _ _) (StepWalk.locatedExit _ _)).drop ⟨x, hs, .inl ⟨_, hp⟩⟩).set _
  row := fun h ok _ loc => ⟨h.1.row ok, h.2.row h.1 ok loc⟩
  set := fun h hs hid ow fr ad av fu take =>
    ⟨(frameWalk c env s).set h.1 hs hid ow fr ad av fu take, h.2.set _⟩
  emit := fun h quiet _ loc => ⟨h.1.emit _ _, h.2.emit _ quiet loc⟩
  ended := fun h => ⟨(frameWalk c env s).ended h.1,
    h.2.same (fun _ => Nat.le_refl _) rfl rfl rfl rfl rfl rfl fun _ ha => .inl ha⟩
  drop := fun h d _ => ⟨h.1.drop _, h.2.drop d⟩
  write := fun h ok _ => ⟨h.1.write ok, h.2.write ok⟩
  counts := fun h ho ha hs hc =>
    ⟨h.1.setCounts ho _ (Nat.le_of_eq ha.symm) (Nat.le_of_eq hs.symm), h.2.setCounts hc⟩
  call := fun {_ m _ o args} h ho hx => ⟨h.1.call ho hx _ _,
    (h.2.begins (m₀ := { m with store := bindArgs m.store (o, (m.counts o).acts) args }) _ (h.1.allocCall o)
      (fun _ => Nat.le_refl _) rfl rfl rfl rfl rfl rfl rfl (StepWalk.fixedArgs _ _) (StepWalk.locatedArgs _ _)).setCounts
      (by rw [StepWalk.counts_emit]; exact Nat.le_refl _)⟩
  start := fun {_ m _ o _ _ _ _} h ho hx _ => ⟨h.1.start ho hx _ _ _ _ _,
    h.2.begins _ (h.1.allocChild o) (grow_set m (Nat.le_refl _)) rfl rfl rfl rfl rfl rfl rfl (Told.quietStart _ _ _) (Told.locatedStart _ _ _)⟩
  launch := fun h ho hx => ⟨FrameStep.Rel.launch ho hx _ _ _ _ _ _ _ h.1, Told.launch ho hx _ _ _ _ _ _ _ h.1 h.2⟩
  inOrder := fun h ho hx => ⟨FrameStep.Rel.inOrder ho hx _ _ _ _ h.1, Told.inOrder ho hx _ _ _ _ h.1 h.2⟩
  create := fun h ho ok from_ own first => ⟨(frameWalk c env s).create h.1 ho ok from_ own first,
    (h.2.create ok).setCounts (by rw [StepWalk.create_counts ok]; exact Nat.le_succ _)⟩
  share := fun h ok _ _ => ⟨h.1.share ok, h.2.share ok⟩
  close := fun h ok hs hid hp fr av hm hr own reach take =>
    ⟨(frameWalk c env s).close h.1 ok hs hid hp fr av hm hr own reach take, (h.2.close ok).set _⟩
  begin := fun h ok _ => ⟨h.1.begin ok, h.2.begin ok⟩
  complete := fun h ok hs hid hp fr av hm hr take =>
    ⟨(frameWalk c env s).complete h.1 ok hs hid hp fr av hm hr take, (h.2.complete ok).set _⟩
  reduce := fun h ok _ => ⟨FrameStep.Rel.reduceAll h.1 ok, Told.reduceAll h.2 ok⟩
  results := fun h ok _ => ⟨FrameStep.Rel.results h.1 ok, Told.results h.2 ok⟩
  commit := fun h => ⟨(frameWalk c env s).commit h.1,
    h.2.same (fun _ => Nat.le_refl _) rfl rfl rfl rfl rfl rfl fun _ ha => .inl ha⟩
  note := fun h => ⟨(frameWalk c env s).note h.1,
    h.2.same (fun _ => Nat.le_refl _) rfl rfl rfl rfl rfl rfl fun _ ha => .inl ha⟩

theorem toldHost (s : StrandId) : HostWalk s fun (a m : Machine P) => FrameStep.Rel s a m ∧ Told s a m where
  mark := fun h => ⟨h.1.mark, h.2.mark⟩
  produced := fun here h hs eq mode => ⟨(frameHost s).produced here.1 h.1 hs eq mode, h.2.set _⟩
  hostEnded := fun h => ⟨h.1.hostEnded _, h.2.hostEnded _⟩

/-- An activation a step dropped is one of those `ReadsAgree` compares. -/
theorem gone_acts {s : StrandId} {act : ActId} (inv : Inv m) (g : Gone s m n act) : act ∈ m.stepActs n s := by
  obtain ⟨⟨x, hx, d⟩, out⟩ := g
  unfold Machine.stepActs
  by_cases differ : (m.store.acts.contains act != n.store.acts.contains act) = true
  · refine List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_append.mpr ?_, differ⟩)
    by_cases hm : act ∈ m.store.acts
    · exact .inl hm
    · refine .inr (Classical.byContradiction fun hn => ?_)
      exact contains_bne_iff.mp differ ⟨fun h => absurd h hm, fun h => absurd h hn⟩
  · have both : act ∈ m.store.acts ↔ act ∈ n.store.acts :=
      Classical.byContradiction fun no => differ (contains_bne_iff.mpr no)
    have no : act ∉ n.store.acts := fun h => out (inv.acts act (both.mpr h)) h
    refine List.mem_append_right _ ?_
    rw [hx]
    dsimp only
    rcases d with ⟨rest, hp⟩ | ⟨hp, ids, cells, next, hm, t, ht, rfl⟩ | ⟨hp, hm, f, rest, hf, rfl⟩
    · rw [hp]
      exact List.mem_singleton.mpr rfl
    · rw [hp, hm]
      exact List.mem_map.mpr ⟨t, ht, rfl⟩
    · have miss : n.store.acts.contains f.act = false :=
        Bool.eq_false_iff.mpr fun h => no (List.contains_iff_mem.mp h)
      rw [hp, hm, hf]
      simp [no]

end FrameReads

open FrameStep FrameReads in
theorem stepTold {C P : Type} [Code C P] {c : C} {env : Env} {m m' : Machine P} {s : StepSource}
    (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m s = some m') :
    Told s.concerns m m' := by
  have inv := inv_reaches reach (inv_start c)
  have numbered : ∀ o ob, m.obj? o = some ob → o.2 < (m.counts o.1).creations := by
    intro o ob ho
    unfold Machine.obj? at ho
    obtain ⟨z, hz, _⟩ := Option.map_eq_some_iff.mp ho
    have e : z.1 = o := by simpa using List.find?_some hz
    exact e ▸ (Reachability.reached reach).bound z.1 z.2 (List.mem_of_find?_eq_some hz)
  exact ((toldWalk c env s.concerns).source (toldHost s.concerns)
    ⟨FrameStep.Rel.refl inv, Told.refl inv.record numbered⟩ step).2

open FrameStep FrameReads in
/-- What a step makes of an object that existed, and of the bindings out of
scope of the activations it does not compare, its events decide. -/
theorem frameFromEvents : FrameFromEvents := by
  intro C P _ c env m m' s reach step
  have inv := inv_reaches reach (inv_start c)
  have told := stepTold reach step
  exact ⟨told.objects, fun r no => told.scopes r fun act name e g => no act name e (gone_acts inv g)⟩

end Kernel
