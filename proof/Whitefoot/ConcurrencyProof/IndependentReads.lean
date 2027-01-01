module

public import Whitefoot.ConcurrencyProof.MemberOtherSteps
public import Whitefoot.ConcurrencyProof.StepKeeps
public import Whitefoot.ConcurrencyProof.StepSquare
public import Whitefoot.ConcurrencyProof.StorePut
public import Whitefoot.ConcurrencyProof.WordAccess

/-! # A step leaves in agreement what an independent step reads (#832)

Of two steps that do not depend on each other (`StepLabel.Independent`), each
leaves the other what it reads (`ReadsAgree`): `independentReads` compares the
machine before and the machine after the one with either as the machine the
other is taken from (`Beside`). So it serves both exchanges: two steps of one
machine, and a step after another.

`Beside` asks less than independence: the two steps may both count the handles
of one object, as those of drained steps do (`DrainedExchange.lean`), and the
one compared may end the execution. What it reads of the objects is then given
apart (`reads`).

Each part of the machine is compared by the step that is not taken from it.
A place none of its writes overlaps keeps what it shows (`untouched`); a
binding its events do not name keeps its value and its scope (`unbound`); and
an object's record changes by its events alone (`claimsKept`, `handlesKept`,
`recordKept`). What the events do not show comes from the machine an
execution reaches: no two strands compare one activation (`actsApart`), a
step after which the execution has ended has an event that ends it, and a
step takes no host effect at a place where the host's termination has come
(`hostOpen`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel.IndependentReads

open FrameStep Lineage StrandOrigins StepActs StepKeeps StepSquare

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n : Machine P} {src : StepSource} {act : ActId}

/-! ## What a step leaves -/

/-- A place that no write of the step overlaps, and that is no binding of an
activation the step compares, is the same after it. -/
theorem untouched (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n) {p : Place}
    (out : ∀ e ∈ stepEvents m n, ∀ x, e.kind = .access x → x.writes = true → x.place.overlaps p = false)
    (acts : ∀ act name, p.root = .binding act name → act ∉ m.stepActs n src.concerns) :
    n.store.placeExists p = m.store.placeExists p ∧ n.store.selectsEntry p = m.store.selectsEntry p ∧
      ∀ q, p.covers q = true → n.store.get? q = m.store.get? q := by
  have same : ∀ act name, p.root = .binding act name → (act ∈ m.store.acts ↔ act ∈ n.store.acts) :=
    fun act name e => Classical.byContradiction fun d => acts act name e (stepActs_of_changed d)
  have seen : ∀ q : Place, q.covers p = true → m.store.observe q = n.store.observe q := by
    intro q hq
    refine observes reach step ?_ fun act name e => same act name ((ov_covers_iff.mp hq).1.trans e)
    rintro ⟨e, he, x, k, w, cv⟩
    have over := ov_covers_trans cv hq
    rw [(StorePut.not_covers_of_overlaps (out e he x k w)).1] at over
    cases over
  refine ⟨(congrArg Prod.fst (seen p (ov_covers_refl p))).symm,
    (StorePut.selectsEntry_of_observe (seen _ (StorePut.parentCovers p))).symm, fun q hq => ?_⟩
  refine Classical.byContradiction fun d => ?_
  rcases frameWrites C P c env m n src q reach step d with ⟨e, he, x, k, w, ov⟩ | ⟨act, name, e, d⟩
  · rw [ov_apart_of_covers (out e he x k w) (ov_covers_refl _) hq] at ov
    cases ov
  · exact d (same act name ((ov_covers_iff.mp hq).1.symm.trans e))

/-- An activation the step does not compare, none of whose bindings its events
name, is the same after it. -/
theorem unbound (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (no : act ∉ m.stepActs n src.concerns)
    (unnamed' : ∀ e ∈ stepEvents m n, ∀ name, ¬ e.names (.binding act name)) :
    (act ∈ n.store.acts ↔ act ∈ m.store.acts) ∧
      ∀ name, n.store.root? (.binding act name) = m.store.root? (.binding act name) ∧
        (Root.binding act name ∈ n.endedBindings ↔ Root.binding act name ∈ m.endedBindings) := by
  have same : act ∈ m.store.acts ↔ act ∈ n.store.acts :=
    Classical.byContradiction fun d => no (stepActs_of_changed d)
  refine ⟨same.symm, fun name => ⟨Classical.byContradiction fun d => ?_, ?_⟩⟩
  · rcases frameWrites C P c env m n src ⟨.binding act name, []⟩ reach step d with
      ⟨e, he, x, k, _, ov⟩ | ⟨act', name', eq, d⟩
    · refine unnamed' e he name ?_
      unfold Event.names
      rw [k]
      have ov : (x.place.covers ⟨.binding act name, []⟩ || Place.covers ⟨.binding act name, []⟩ x.place) = true := ov
      rcases Bool.or_eq_true _ _ ▸ ov with h | h
      · exact ((ov_covers_iff.mp h).1).symm
      · exact (ov_covers_iff.mp h).1
    · cases eq
      exact d same
  · rw [scopes reach step (r := .binding act name) fun act' name' e h => no (by cases e; exact h),
      unnamed fun e he => unnamed' e he name]

/-! ## What a step's events leave of an object -/

theorem fold_keeps {α : Type} {o : ObjId} (f : Obj → α) : ∀ {es : List Event},
    (∀ e ∈ es, ∀ ob, f (Obj.after o ob e) = f ob) → ∀ ob, f (es.foldl (Obj.after o) ob) = f ob
  | [], _, _ => rfl
  | e :: es, h, ob => by
    rw [List.foldl_cons, fold_keeps f (fun e' he => h e' (List.mem_cons_of_mem _ he)), h e List.mem_cons_self]

theorem after_claims {o : ObjId} {e : Event}
    (no : ∀ x, e.kind = .access x → x.place.root = .word o → x.claim = false) (ob : Obj) :
    (Obj.after o ob e).claims = ob.claims := by
  rcases Classical.em (∃ x, e.kind = .access x) with ⟨x, k⟩ | plain
  · have skip : ¬ (x.claim = true ∧ x.place.root = .word o) := by
      rintro ⟨yes, root⟩
      rw [no x k root] at yes
      cases yes
    simp only [Obj.after, k, skip, ↓reduceIte]
  · unfold Obj.after
    split
    · split <;> rfl
    · split <;> rfl
    · split <;> rfl
    · split <;> rfl
    · rename_i x k
      exact absurd ⟨x, k⟩ plain
    · rfl

theorem after_record {o : ObjId} {e : Event} (no : ∀ u, e.kind.objectUse ≠ some (o, u)) (ob : Obj) :
    ((Obj.after o ob e).kind, (Obj.after o ob e).live, (Obj.after o ob e).handles) =
      (ob.kind, ob.live, ob.handles) := by
  rcases after_forms o e with q | ⟨u, _⟩ | q | ⟨u, _⟩
  · simp only [q]
  · exact absurd u (no _)
  · simp only [q]
  · exact absurd u (no _)

theorem after_grows {o : ObjId} {e : Event} (no : e.kind.objectUse ≠ some (o, false)) (ob : Obj) :
    ob.handles ≤ (Obj.after o ob e).handles := by
  rcases after_forms o e with q | ⟨_, q⟩ | q | ⟨u, _⟩
  · exact Nat.le_of_eq (congrArg Obj.handles (q ob)).symm
  · exact Nat.le_of_lt (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) (congrArg Obj.handles (q ob)).symm)
  · exact Nat.le_of_eq (congrArg Obj.handles (q ob)).symm
  · exact absurd u no

theorem fold_grows {o : ObjId} : ∀ {es : List Event}, (∀ e ∈ es, e.kind.objectUse ≠ some (o, false)) →
    ∀ ob : Obj, ob.handles ≤ (es.foldl (Obj.after o) ob).handles
  | [], _, _ => Nat.le_refl _
  | e :: _, h, ob =>
    Nat.le_trans (after_grows (h e List.mem_cons_self) ob)
      (fold_grows (fun e' he => h e' (List.mem_cons_of_mem _ he)) _)

/-- A step that claims no part of an object's word, and does not create the
object, keeps its count of claims. -/
theorem claimsKept (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n) {w : ObjId}
    (no : ∀ e ∈ stepEvents m n, ∀ x, e.kind = .access x → x.place.root = .word w → x.claim = false)
    (old : m.obj? w = none → n.obj? w = none) :
    (n.obj? w).map (·.claims) = (m.obj? w).map (·.claims) := by
  cases hm : m.obj? w with
  | none => rw [old hm]
  | some ob =>
    rw [((frameFromEvents C P c env m n src reach step).1 w ob hm).1]
    exact congrArg some (fold_keeps Obj.claims (fun e he ob => after_claims (no e he) ob) ob)

/-- A step that at most adds handles to an object keeps whether it has one
left. -/
theorem handlesKept (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n) {o : ObjId}
    (no : ∀ e ∈ stepEvents m n, e.kind.objectUse ≠ some (o, false)) :
    (n.obj? o).map (·.handles == 0) = (m.obj? o).map (·.handles == 0) := by
  cases hm : m.obj? o with
  | none =>
    cases hn : n.obj? o with
    | none => rfl
    | some ob =>
      obtain ⟨e, he, k⟩ := ObjectBirths.created (inv_reaches reach (inv_start c)).record step
        (.inl ⟨hm, by rw [hn]; simp⟩)
      exact absurd (by rw [k]; rfl) (no e he)
  | some ob =>
    have hn := ((frameFromEvents C P c env m n src reach step).1 o ob hm).1
    have life := (OtherStep.Inv.step (OtherStep.Inv.path reach (.start c)) step).life o
    rw [hm, hn] at life
    have grows := fold_grows no ob
    rw [hn]
    refine congrArg some (Bool.eq_iff_iff.mpr ?_)
    simp only [beq_iff_eq]
    exact ⟨fun h => by omega, life.2.1⟩

/-- A step that uses an object in no event keeps its kind, its life, its
handles and its release walk. -/
theorem recordKept (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n) {o : ObjId}
    (no : ∀ e ∈ stepEvents m n, ∀ u, e.kind.objectUse ≠ some (o, u)) :
    (n.obj? o).map (fun x => (x.kind, x.live, x.handles)) =
      (m.obj? o).map (fun x => (x.kind, x.live, x.handles)) ∧ n.walk? o = m.walk? o := by
  have born : ¬ ∃ e ∈ stepEvents m n, e.kind = .create o :=
    fun ⟨e, he, k⟩ => no e he false (by rw [k]; rfl)
  have made := ObjectBirths.created (o := o) (inv_reaches reach (inv_start c)).record step
  refine ⟨?_, Classical.byContradiction fun d => born (made (.inr d))⟩
  cases hm : m.obj? o with
  | none => rw [Classical.byContradiction fun h => born (made (.inl ⟨hm, h⟩))]
  | some ob =>
    rw [((frameFromEvents C P c env m n src reach step).1 o ob hm).1]
    exact congrArg some
      (fold_keeps (fun x => (x.kind, x.live, x.handles)) (fun e he ob => after_record (no e he) ob) ob)

theorem after_life {o : ObjId} {e : Event} (no : ∀ b, e.kind ≠ .endOfLife o b) (ob : Obj) :
    ((Obj.after o ob e).kind, (Obj.after o ob e).live) = (ob.kind, ob.live) := by
  have kind : (Obj.after o ob e).kind = ob.kind := by
    unfold Obj.after
    split
    · split <;> rfl
    · split <;> rfl
    · split <;> rfl
    · split <;> rfl
    · split <;> rfl
    · rfl
  have live : (Obj.after o ob e).live = ob.live := by
    unfold Obj.after
    split
    · split <;> rfl
    · split <;> rfl
    · split <;> rfl
    · rename_i x b k
      split
      · rename_i eq
        exact absurd (by rw [k, eq]) (no b)
      · rfl
    · split <;> rfl
    · rfl
  rw [kind, live]

/-- A step that neither begins nor ends an object's life keeps its kind, its
life and its release walk. -/
theorem lifeKept (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n) {o : ObjId}
    (no : ∀ e ∈ stepEvents m n, e.kind ≠ .create o ∧ ∀ b, e.kind ≠ .endOfLife o b) :
    (n.obj? o).map (fun x => (x.kind, x.live)) = (m.obj? o).map (fun x => (x.kind, x.live)) ∧
      n.walk? o = m.walk? o := by
  have born : ¬ ∃ e ∈ stepEvents m n, e.kind = .create o := fun ⟨e, he, k⟩ => (no e he).1 k
  have made := ObjectBirths.created (o := o) (inv_reaches reach (inv_start c)).record step
  refine ⟨?_, Classical.byContradiction fun d => born (made (.inr d))⟩
  cases hm : m.obj? o with
  | none => rw [Classical.byContradiction fun h => born (made (.inl ⟨hm, h⟩))]
  | some ob =>
    rw [((frameFromEvents C P c env m n src reach step).1 o ob hm).1]
    exact congrArg some
      (fold_keeps (fun x => (x.kind, x.live)) (fun e he ob => after_life (no e he).2 ob) ob)

/-- An access a step makes at a word that holds nothing where it starts is the
write of the whole word that creates it, by the step's own strand, or a
consumption after which the object is dead. -/
theorem wordAccess (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n) {w : ObjId}
    (empty : m.store.root? (.word w) = none) {e : Event} (he : e ∈ stepEvents m n) {x : Access}
    (k : e.kind = .access x) (root : x.place.root = .word w) :
    (x.place.path = [] ∧ w.1 = m.originOf src.concerns) ∨ ObjectPlaces.life n w = some false := by
  have ok := (ObjectPlaces.reachedFacts (ObjectPlaces.stepLaw c) reach).2 w (.word w) (Or.inr rfl)
  obtain ⟨notRead, runs⟩ := WordAccess.accesses reach step empty e he x k root
  rcases JoinWords.stepWord (ObjectPlaces.stepLaw c) ok step empty x ⟨e, he, k⟩ root notRead with
    ⟨wr, path⟩ | ⟨_, dead⟩
  · obtain ⟨s, st, rfl, hs, hm⟩ := runs wr
    have change := ObjectPlaces.stepLaw c ok (step : stepBy c env m s = some n)
    rcases change.write st hs hm x ⟨e, he, k⟩ root wr with
      eq | ⟨t, f, fs, store, evs, ctl, a, _, _, _, _, row, ha, hr, _⟩
    · exact .inl ⟨path, congrArg Prod.fst eq⟩
    · exact absurd hr (ObjectPlaces.rowNone (o := w) (r := .word w) (Or.inl (Or.inr rfl)) _
        (fun _ h => by cases h) _ row empty (fun x hx => by simp [RowEvent.accesses] at hx) a ha)
  · exact .inr dead

/-! ## The activations two strands compare -/

/-- What an activation is that the step of a strand with the record `x`,
running in origin `o`, compares: one the record holds, the first of a strand
it joins once it owes no step, or one the step's counts `k` number anew. -/
def Compares (m : Machine P) (x : Strand P) (o : StrandId) (k : Counts) (act : ActId) : Prop :=
  act ∈ heldOf x.frames x.pending ∨ (x.pending = [] ∧ ∃ i ∈ joined x.mode, act = (i, 0)) ∨ Born o (m.counts o) k act

theorem compares (step : stepAt c env m src = some n) {x : Strand P} (hs : m.strand? src.concerns = some x)
    (h : act ∈ m.stepActs n src.concerns) :
    Compares m x (m.originOf src.concerns) (n.counts (m.originOf src.concerns)) act := by
  have drops : Drops m src.concerns act →
      act ∈ heldOf x.frames x.pending ∨ (x.pending = [] ∧ ∃ i ∈ joined x.mode, act = (i, 0)) := by
    rintro ⟨y, hy, d⟩
    obtain rfl : x = y := Option.some.inj (hs.symm.trans hy)
    rcases d with ⟨rest, hp⟩ | ⟨owes, ids, cells, next, hm, t, ht, rfl⟩ | ⟨_, _, f, rest, hf, rfl⟩
    · refine .inl (List.mem_append_right _ ?_)
      rw [hp]
      show act ∈ act :: dropsOf rest
      exact List.mem_cons_self
    · refine .inr ⟨owes, t, ?_, rfl⟩
      rw [hm]
      exact ht
    · exact .inl (List.mem_append_left _ (List.mem_map_of_mem (by rw [hf]; exact List.mem_cons_self)))
  unfold Machine.stepActs at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨_, diff⟩ := List.mem_filter.mp h
    have diff : ¬ (act ∈ m.store.acts ↔ act ∈ n.store.acts) := contains_bne_iff.mp diff
    by_cases hm : act ∈ m.store.acts
    · exact (drops (((begins step).kept act hm).resolve_left fun hn => diff ⟨fun _ => hn, fun _ => hm⟩)).imp
        id .inl
    · have hn : act ∈ n.store.acts :=
        Classical.byContradiction fun hn => diff ⟨fun h => absurd h hm, fun h => absurd h hn⟩
      exact .inr (.inr (((begins step).new act hn).resolve_left hm))
  · refine (drops ⟨x, hs, ?_⟩).imp id .inl
    rw [hs] at h
    obtain ⟨id, frames, mode, pending⟩ := x
    cases pending with
    | cons p ps =>
      cases p with
      | drop a =>
        have h : act ∈ [a] := h
        exact .inl ⟨ps, by rw [List.mem_singleton.mp h]⟩
      | _ =>
        have h : act ∈ ([] : List ActId) := h
        cases h
    | nil =>
      cases mode with
      | run =>
        cases frames with
        | nil =>
          have h : act ∈ ([] : List ActId) := h
          cases h
        | cons f fs =>
          have h : act ∈ if stays n src.concerns f.act = true then [] else [f.act] := h
          split at h
          · cases h
          · exact .inr (.inr ⟨rfl, rfl, f, fs, rfl, List.mem_singleton.mp h⟩)
      | joining ids cells next =>
        have h : act ∈ ids.map fun t => ((t, 0) : ActId) := h
        obtain ⟨t, ht, e⟩ := List.mem_map.mp h
        exact .inr (.inl ⟨rfl, ids, cells, next, rfl, t, ht, e.symm⟩)
      | _ =>
        have h : act ∈ ([] : List ActId) := h
        cases h

/-- The numbers two origins count anew name no activation both. -/
theorem bornApart {o o' : StrandId} {k k' : Counts} (inv : Inv m) (ne : o ≠ o')
    (b : Born o (m.counts o) k act) (b' : Born o' (m.counts o') k' act) : False := by
  rcases b with ⟨e, lo, _⟩ | ⟨i, _, _, e⟩ <;> rcases b' with ⟨e', lo', _⟩ | ⟨j, _, _, e'⟩
  · exact ne (e.symm.trans e')
  · have lo : (m.counts o).acts ≤ 0 := by
      rw [e'] at lo
      exact lo
    exact absurd (inv.first o) (Nat.not_lt.mpr lo)
  · have lo' : (m.counts o').acts ≤ 0 := by
      rw [e] at lo'
      exact lo'
    exact absurd (inv.first o') (Nat.not_lt.mpr lo')
  · exact ne (sameEdge (congrArg Prod.fst (e.symm.trans e'))).1

/-- Two strands of a reached machine, neither of which joins the other, compare
no activation both. -/
theorem actsApart (reach : Reaches c env (Machine.start c) m) {s t : StrandId} {x y : Strand P} {k k' : Counts}
    (hs : m.strand? s = some x) (ht : m.strand? t = some y) (ne : s ≠ t)
    (js : ∀ i ∈ joined x.mode, i ≠ t) (jt : ∀ i ∈ joined y.mode, i ≠ s)
    (hx : Compares m x (m.originOf s) k act) (hy : Compares m y (m.originOf t) k' act) : False := by
  have inv := inv_reaches reach (inv_start c)
  have all := everyone reach
  have held : ∀ {s x}, m.strand? s = some x → act ∈ heldOf x.frames x.pending → Allocated m act :=
    fun hs h => inv.acts act ((all _ _ hs).live act h)
  have there : ∀ {s x i}, m.strand? s = some x → i ∈ joined x.mode → Present m i :=
    fun hs h => (all _ _ hs).kids _ (List.mem_append_right _ h)
  have first : ∀ {i}, Present m i → act = (i, 0) → Allocated m act := by
    rintro i ⟨z, hz⟩ rfl
    exact ⟨inv.first i, foundId hz ▸ inv.ids z (List.mem_of_find?_eq_some hz)⟩
  have owned : ∀ {s x i}, m.strand? s = some x → act ∈ heldOf x.frames x.pending → Present m i →
      act = (i, 0) → i = s := by
    intro s x i hs h pi e
    have own := (all _ _ hs).owner act h
    have eq : act.1 = i := congrArg Prod.fst e
    rw [eq] at own
    exact equal (own.longest i pi (Lineage.self i)) (lengthLe own.under)
  have origins : m.originOf s ≠ m.originOf t := fun one => ne (runningApart reach hs ht one)
  rcases hx with hx | ⟨_, i, hi, ei⟩ | bx <;> rcases hy with hy | ⟨_, j, hj, ej⟩ | bo
  · exact ne (((all _ _ hs).owner act hx).unique ((all _ _ ht).owner act hy) ⟨x, hs⟩ ⟨y, ht⟩)
  · exact jt j hj (owned hs hx (there ht hj) ej)
  · exact bo.fresh (held hs hx)
  · exact js i hi (owned ht hy (there hs hi) ei)
  · obtain rfl : i = j := congrArg Prod.fst (ei.symm.trans ej)
    exact ne (kidsApart reach hs ht (List.mem_append_right _ hi) (List.mem_append_right _ hj))
  · exact bo.fresh (first (there hs hi) ei)
  · exact bx.fresh (held ht hy)
  · exact bx.fresh (first (there ht hj) ej)
  · exact bornApart inv origins bx bo

/-! ## The test of a guard -/

/-- A step that tests its guard has read each of the guard's words. -/
theorem guardRead {s : StrandId} {g : GuardReads} (h : m.guardReads s = some g) :
    ∃ x, m.strand? s = some x ∧ ∀ p ∈ g.words, Read x.mode p := by
  cases hs : m.strand? s with
  | none => simp [Machine.guardReads, hs] at h
  | some x =>
    refine ⟨x, rfl, ?_⟩
    cases hp : x.pending with
    | cons p ps => cases hm : x.mode <;> simp [Machine.guardReads, hs, hp, hm] at h
    | nil =>
      cases hm : x.mode with
      | atomic o hd seen next =>
        simp only [Machine.guardReads, hs, hp, hm] at h
        split at h
        · rename_i full
          cases h
          intro p mem
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
          exact ⟨o, hd, seen, next, i, rfl, Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hi).1 full, hi⟩
        · cases h
      | _ => simp [Machine.guardReads, hs, hp, hm] at h

/-! ## The order of host effects -/

theorem nth_of_lt {x : Effect} : ∀ {es : List Effect} {i : Nat}, i < es.count x →
    ∃ j, es[j]? = some x ∧ (es.take j).count x = i
  | [], _, h => by simp at h
  | e :: es, i, h => by
    by_cases eq : e = x
    · subst eq
      cases i with
      | zero => exact ⟨0, rfl, rfl⟩
      | succ i =>
        rw [List.count_cons_self] at h
        obtain ⟨j, hj, hc⟩ := nth_of_lt (Nat.lt_of_succ_lt_succ h)
        exact ⟨j + 1, hj, by rw [List.take_succ_cons, List.count_cons_self, hc]⟩
    · rw [List.count_cons_of_ne eq] at h
      obtain ⟨j, hj, hc⟩ := nth_of_lt h
      exact ⟨j + 1, hj, by rw [List.take_succ_cons, List.count_cons_of_ne eq, hc]⟩

/-- The host's termination has not come at the place in the order of host
effects that a host effect of a step takes. -/
theorem hostOpen (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (live : src ≠ .terminate) {i : Nat} (hi : i < ((stepEvents m n).filter Event.host).length) :
    terminatesBy env (m.hostDone + i) = false := by
  have counted := (stepCountsFromEvents C P c env m n src reach step).2.1
  obtain ⟨b, es, rfl, t, _, turn⟩ := StepOrders.stepTally (inv_reaches reach (inv_start c)).record step live
  have done : (commit b es).hostDone = m.hostDone + es.count .host := congrArg (· + es.count .host) t.host
  rw [← List.countP_eq_length_filter] at hi
  obtain ⟨j, hj, hc⟩ := nth_of_lt (x := .host) (es := es) (i := i) (by omega)
  unfold stepInTurn at turn
  rw [List.all_eq_true] at turn
  have here := turn j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hj).1)
  simp only [hj, inTurn, hc, Bool.and_eq_true, Bool.not_eq_true'] at here
  exact here.2

theorem terminates_mono {i k : Nat} (le : i ≤ k) (h : terminatesBy env k = false) : terminatesBy env i = false := by
  unfold terminatesBy at h ⊢
  split
  · rename_i z v e
    simp only [e, decide_eq_false_iff_not] at h ⊢
    omega
  · rfl

/-! ## Two steps that do not depend on each other -/

/-- Step `b` of a reached machine `p` leaves `p'`, and step `a` is taken from
one of the two machines, `u`, `n` being the other. The two concern different
strands; no two of their accesses overlap with a write or a consumption;
neither creates an object the other uses; `b` spares `a`
(`StepLabel.Spares`), and `a` neither joins the strand `b` concerns nor names
a binding of an activation `b` compares; and where one claims a word, the
other accesses no part of it. -/
structure Beside (c : C) (env : Env) (a b : StepSource) (p p' u u' n : Machine P) : Prop where
  reach : Reaches c env (Machine.start c) p
  other : stepAt c env p b = some p'
  sides : (u = p ∧ n = p') ∨ (u = p' ∧ n = p)
  step : stepAt c env u a = some u'
  live : a ≠ .terminate
  ne : a.concerns ≠ b.concerns
  apart : ∀ e ∈ stepEvents u u', ∀ e' ∈ stepEvents p p', ∀ (x y : Access),
    e.kind = .access x → e'.kind = .access y → x.overlaps y = true → x.writes = false ∧ y.writes = false
  births : ∀ e ∈ stepEvents u u', ∀ e' ∈ stepEvents p p', ∀ (o : ObjId) (v v' : Bool),
    e.kind.objectUse = some (o, v) → e'.kind.objectUse = some (o, v') → e.kind ≠ .create o ∧ e'.kind ≠ .create o
  spares : (stepLabelOf p p' b).Spares (stepLabelOf u u' a)
  joinsNot : ∀ e ∈ stepEvents u u', e.kind ≠ .join b.concerns
  names : ∀ e ∈ stepEvents u u', ∀ act ∈ p.stepActs p' b.concerns, ∀ name, ¬ e.names (.binding act name)
  words : ∀ e ∈ stepEvents u u', ∀ e' ∈ stepEvents p p', ∀ (x y : Access) (w : ObjId),
    e.kind = .access x → e'.kind = .access y → x.place.root = .word w → y.place.root = .word w →
      x.claim = false ∧ y.claim = false

/-- An event that only adds a handle to an object creates none. -/
theorem added_not_created {k : EvKind} {o : ObjId} (use : k.objectUse = some (o, true)) : k ≠ .create o := by
  rintro rfl
  cases use

namespace Beside

variable {a b : StepSource} {p p' u u' : Machine P}

/-- Two steps that do not depend on each other. -/
theorem of_independent (reach : Reaches c env (Machine.start c) p) (other : stepAt c env p b = some p')
    (sides : (u = p ∧ n = p') ∨ (u = p' ∧ n = p)) (step : stepAt c env u a = some u')
    (ind : (stepLabelOf u u' a).Independent (stepLabelOf p p' b)) : Beside c env a b p p' u u' n where
  reach := reach
  other := other
  sides := sides
  step := step
  live := by
    rintro rfl
    obtain ⟨e, he, q⟩ : ∃ e ∈ stepEvents u u', e.ending = true := by
      refine endingEvent ?_ step (going step) (stops step)
      rcases sides with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact reach
      · exact reach.tail other
    rw [(ind.2.2.2.2.1.2 e he).2.2.1] at q
    cases q
  ne := ind.1
  apart := ind.2.1
  births := fun e he e' he' o v v' k k' => by
    obtain ⟨rfl, rfl⟩ := ind.2.2.1 e he e' he' o v v' k k'
    exact ⟨added_not_created k, added_not_created k'⟩
  spares := ind.2.2.2.1
  joinsNot := fun e he => (ind.2.2.2.2.1.2 e he).2.1
  names := fun e he => (ind.2.2.2.2.1.2 e he).2.2.2.2.1
  words := ind.2.2.2.2.2

theorem reachU (h : Beside c env a b p p' u u' n) : Reaches c env (Machine.start c) u := by
  rcases h.sides with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact h.reach
  · exact h.reach.tail h.other

/-- What is the same at `p` and `p'` is the same at `u` and `n`. -/
theorem flip (h : Beside c env a b p p' u u' n) {α : Sort _} (f : Machine P → α) (same : f p' = f p) : f n = f u := by
  rcases h.sides with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact same
  · exact same.symm

/-- What is the same at `p` and `p'` is at `u` what it is at `p`. -/
theorem first (h : Beside c env a b p p' u u' n) {α : Sort _} (f : Machine P → α) (same : f p' = f p) : f u = f p := by
  rcases h.sides with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · rfl
  · exact same

/-- The execution goes on after the other step. -/
theorem still (h : Beside c env a b p p' u u' n) : p'.ended = none := by
  refine Classical.byContradiction fun d => ?_
  obtain ⟨e, he, q⟩ := endingEvent h.reach h.other (going h.other) d
  rw [(h.spares.2 e he).2.2.1] at q
  cases q

theorem lives (h : Beside c env a b p p' u u' n) : a ≠ .terminate ∧ b ≠ .terminate :=
  ⟨h.live, by rintro rfl; exact stops h.other h.still⟩

/-- The strand `a` concerns has one record. -/
theorem strand (h : Beside c env a b p p' u u' n) : p'.strand? a.concerns = p.strand? a.concerns :=
  Classical.byContradiction fun d =>
    have ⟨_, e, he, k⟩ := (frameRecords C P c env p p' b h.reach h.other).1 _ h.ne d
    (h.spares.2 e he).1 k

theorem record (h : Beside c env a b p p' u u' n) :
    ∃ x y, p.strand? a.concerns = some x ∧ u.strand? a.concerns = some x ∧ p.strand? b.concerns = some y := by
  have there : ∀ {m n : Machine P} {src : StepSource}, Reaches c env (Machine.start c) m →
      stepAt c env m src = some n → src ≠ .terminate → ∃ x, m.strand? src.concerns = some x := by
    intro m n src reach step live
    obtain ⟨x, _, hx, _⟩ := (moved (inv_reaches reach (inv_start c)) (everyone reach) step).resolve_left live
    exact ⟨x, hx⟩
  obtain ⟨x, hx⟩ := there h.reachU h.step h.lives.1
  obtain ⟨y, hy⟩ := there h.reach h.other h.lives.2
  exact ⟨x, y, (h.first (fun m => m.strand? a.concerns) h.strand).symm.trans hx, hx, hy⟩

theorem origin (h : Beside c env a b p p' u u' n) : p'.originOf a.concerns = p.originOf a.concerns := by
  unfold Machine.originOf
  rw [h.strand]

theorem counts (h : Beside c env a b p p' u u' n) :
    p'.counts (p.originOf a.concerns) = p.counts (p.originOf a.concerns) := by
  obtain ⟨x, y, hx, _, hy⟩ := h.record
  exact (frameRecords C P c env p p' b h.reach h.other).2.2.1 _
    fun one => h.ne (runningApart h.reach hx hy one)

/-- Neither strand joins the other. -/
theorem joinsApart (h : Beside c env a b p p' u u' n) {x y : Strand P} (hx : u.strand? a.concerns = some x)
    (hy : p.strand? b.concerns = some y) :
    (∀ i ∈ joined x.mode, i ≠ b.concerns) ∧ ∀ i ∈ joined y.mode, i ≠ a.concerns := by
  constructor
  · intro i hi eq
    cases hm : x.mode with
    | joining ids cells next =>
      rw [hm] at hi
      obtain ⟨e, he, k⟩ := joinEvents h.reachU h.step h.lives.1 hx hm hi
      exact (h.joinsNot e he) (k.trans (congrArg EvKind.join eq))
    | _ =>
      rw [hm] at hi
      cases hi
  · intro i hi eq
    cases hm : y.mode with
    | joining ids cells next =>
      rw [hm] at hi
      obtain ⟨e, he, k⟩ := joinEvents h.reach h.other h.lives.2 hy hm hi
      exact (h.spares.2 e he).2.1 (k.trans (congrArg EvKind.join eq))
    | _ =>
      rw [hm] at hi
      cases hi

/-- No activation is compared by both steps. -/
theorem acts (h : Beside c env a b p p' u u' n) (ha : act ∈ u.stepActs u' a.concerns) :
    act ∉ p.stepActs p' b.concerns := by
  intro hb
  obtain ⟨x, y, hx, hu, hy⟩ := h.record
  have cx := compares h.step hu ha
  have origin := h.first (fun m => m.originOf a.concerns) h.origin
  have counts := h.first (fun m => m.counts (p.originOf a.concerns)) h.counts
  unfold Compares at cx
  rw [origin, counts] at cx
  obtain ⟨js, jt⟩ := h.joinsApart hu hy
  exact actsApart h.reach hx hy h.ne js jt cx (compares h.other hy hb)

/-- A strand `a`'s strand joins is as it was. -/
theorem joins (h : Beside c env a b p p' u u' n) {x : Strand P} (hx : p.strand? a.concerns = some x)
    (hu : u.strand? a.concerns = some x) {t : StrandId} (ht : t ∈ joined x.mode) : p'.strand? t = p.strand? t := by
  obtain ⟨_, y, _, _, hy⟩ := h.record
  refine Classical.byContradiction fun d => ?_
  have absent := ((frameRecords C P c env p p' b h.reach h.other).1 t ((h.joinsApart hu hy).1 t ht) d).1
  obtain ⟨z, hz⟩ := (everyone h.reach _ x hx).kids t (List.mem_append_right _ ht)
  rw [absent] at hz
  cases hz

/-- A place an access of `a` names is as it was. -/
theorem place (h : Beside c env a b p p' u u' n) {e : Event} (he : e ∈ stepEvents u u') {x : Access}
    (k : e.kind = .access x) :
    p'.store.placeExists x.place = p.store.placeExists x.place ∧
      p'.store.selectsEntry x.place = p.store.selectsEntry x.place ∧
      ∀ q, x.place.covers q = true → p'.store.get? q = p.store.get? q := by
  refine untouched h.reach h.other (fun e' he' x' k' w => ?_) fun act name root mem => ?_
  · cases ov : x'.place.overlaps x.place with
    | false => rfl
    | true =>
      have back : x.place.overlaps x'.place = true := by
        unfold Place.overlaps at ov ⊢
        rw [Bool.or_comm]
        exact ov
      have := (h.apart e he e' he' x x' k k' back).2
      rw [w] at this
      cases this
  · refine h.names e he act mem name ?_
    unfold Event.names
    rw [k]
    exact root

/-- The count of claims of a word an access of `a` names is as it was. -/
theorem claims (h : Beside c env a b p p' u u' n) {e : Event} (he : e ∈ stepEvents u u') {x : Access} {w : ObjId}
    (k : e.kind = .access x) (root : x.place.root = .word w) :
    (p'.obj? w).map (·.claims) = (p.obj? w).map (·.claims) := by
  refine claimsKept h.reach h.other (fun e' he' x' k' root' => (h.words e he e' he' x x' w k k' root root').2)
    fun absent => Classical.byContradiction fun here => ?_
  obtain ⟨_, _, hx, _, hy⟩ := h.record
  have inv := inv_reaches h.reach (inv_start c)
  have facts := ObjectPlaces.reachedFacts (ObjectPlaces.stepLaw c) h.reach
  have none₀ := (ObjectPlaces.life_none p w).mpr absent
  have some₁ := (ObjectPlaces.life_ne p' w).mpr here
  -- The object is `b`'s strand's, so `a`'s creates none of its name.
  have mine : w.1 = p.originOf b.concerns := by
    rcases ObjectPlaces.stepCases (facts.2 w (.word w) (Or.inr rfl)) h.other with own | quiet
    · exact (ObjectPlaces.stepLaw c (facts.2 w (.word w) (Or.inr rfl)) own).born none₀ some₁
    · exact absurd (quiet.live.trans none₀) some₁
  have far : w.1 ≠ u.originOf a.concerns := fun eq => h.ne (runningApart h.reach hx hy
    ((eq.trans (h.first (fun m => m.originOf a.concerns) h.origin)).symm.trans mine))
  obtain ⟨eb, hb, made⟩ := ObjectBirths.created inv.record h.other (.inl ⟨absent, here⟩)
  have unused : ∀ e ∈ stepEvents u u', ∀ v, e.kind.objectUse ≠ some (w, v) := fun e he v q =>
    (h.births e he eb hb w v false q (by rw [made]; rfl)).2 made
  have alive : ObjectPlaces.life p' w = some true := by
    have life := (OtherStep.Inv.step (OtherStep.Inv.path h.reach (.start c)) h.other).life w
    rw [absent] at life
    unfold ObjectPlaces.life
    cases look : p'.obj? w with
    | none => exact absurd look here
    | some ob =>
      rw [look] at life
      exact congrArg some life
  have away : ∀ {l : Option Bool}, l = some true → l = some false → False := by
    rintro _ rfl q
    cases q
  rcases h.sides with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · rcases wordAccess h.reach h.step (facts.1 w none₀).2 he k root with ⟨_, eq⟩ | dead
    · exact far eq
    · obtain ⟨e', he', made'⟩ := ObjectBirths.created inv.record h.step
        (.inl ⟨absent, (ObjectPlaces.life_ne u' w).mp (by rw [dead]; exact fun q => by cases q)⟩)
      exact unused e' he' false (by rw [made']; rfl)
  · by_cases empty : u.store.root? (.word w) = none
    · rcases wordAccess h.reachU h.step empty he k root with ⟨_, eq⟩ | dead
      · exact far eq
      · have kept := congrArg (Option.map fun x : ObjKind × Bool × Nat => x.2.1)
          (recordKept h.reachU h.step unused).1
        rw [Option.map_map, Option.map_map] at kept
        exact away ((show ObjectPlaces.life u' w = ObjectPlaces.life u w from kept).trans alive) dead
    · have changed : u.store.get? ⟨.word w, []⟩ ≠ p.store.get? ⟨.word w, []⟩ := fun eq =>
        empty ((show u.store.root? (.word w) = p.store.root? (.word w) from eq).trans (facts.1 w none₀).2)
      rcases frameWrites C P c env p u b ⟨.word w, []⟩ h.reach h.other changed with
        ⟨e', he', x', k', writes, ov⟩ | ⟨act, name, eq, _⟩
      · have root' : x'.place.root = .word w := by
          have ov : (x'.place.covers ⟨.word w, []⟩ || Place.covers ⟨.word w, []⟩ x'.place) = true := ov
          rcases (Bool.or_eq_true _ _).mp ov with h | h
          · exact ((ov_covers_iff.mp h).1).symm
          · exact (ov_covers_iff.mp h).1
        rcases wordAccess h.reach h.other (facts.1 w none₀).2 he' k' root' with ⟨path, _⟩ | dead
        · have over : x.overlaps x' = true := by
            show (x.place.covers x'.place || x'.place.covers x.place) = true
            rw [Bool.or_eq_true]
            exact .inr (ov_covers_iff.mpr ⟨root.trans root'.symm, by rw [path]; exact List.nil_prefix⟩)
          have := (h.apart e he e' he' x x' k k' over).2
          rw [writes] at this
          cases this
        · exact away alive dead
      · cases eq

end Beside

/-! ## What the other step leaves in agreement -/

/-- The step of a strand that tests its guard shows the guard in its label. -/
theorem guarded (step : stepAt c env m src = some n) (live : src ≠ .terminate) {g : GuardReads}
    (h : m.guardReads src.concerns = some g) : (stepLabelOf m n src).guard = some g := by
  cases src with
  | strand s => exact h
  | terminate => exact absurd rfl live
  | host s =>
    have h : m.guardReads s = some g := h
    simp only [stepAt] at step
    split at step
    · unfold produceStep at step
      split at step
      · cases step
      · rename_i st look
        split at step
        · rename_i mode
          cases hp : st.pending <;> simp [Machine.guardReads, look, hp, mode] at h
        · cases step
    · cases step

theorem joins_mem {md : Mode P} {t : StrandId} (h : md.joins t = true) : t ∈ joined md := by
  cases md with
  | joining ids cells next => simpa [Mode.joins, joined] using h
  | _ => simp [Mode.joins] at h

/-- What `b` leaves in agreement of what `a` reads, but for the objects whose
handles, kind and life `a` uses: given of those, `n` agrees with `u` on all
that `a` reads, and with `u` where its objects are listed as `os`, with the
same claims, and `a` does there what it does at `u`. -/
theorem reads {a b : StepSource} {p p' u u' : Machine P} (h : Beside c env a b p p' u u' n)
    (os : List (ObjId × Obj)) (w' : Machine P)
    (events : stepEvents { u with objects := os } w' = stepEvents u u')
    (acts : Machine.stepActs { u with objects := os } w' a.concerns = u.stepActs u' a.concerns)
    (same : ∀ w, (({ u with objects := os } : Machine P).obj? w).map (·.claims) = (u.obj? w).map (·.claims))
    (added : ∀ e ∈ stepEvents u u', ∀ o, e.kind.objectUse = some (o, true) →
      (n.obj? o).map (·.handles == 0) = (({ u with objects := os } : Machine P).obj? o).map (·.handles == 0))
    (used : ∀ e ∈ stepEvents u u', ∀ o, e.kind.objectUse = some (o, false) →
      (n.obj? o).map (fun x => (x.kind, x.live, x.handles)) =
        (({ u with objects := os } : Machine P).obj? o).map (fun x => (x.kind, x.live, x.handles)) ∧
        n.walk? o = u.walk? o)
    (turns : ∀ i, i < ((stepEvents u u').filter Event.host).length →
      terminatesBy env (n.hostDone + i) = terminatesBy env (u.hostDone + i)) :
    ReadsAgree env { u with objects := os } n w' a.concerns := by
  obtain ⟨x, y, hx, hu, hy⟩ := h.record
  have reach' := h.reach.tail h.other
  have one : ∀ {st}, u.strand? a.concerns = some st → st = x := fun hs => Option.some.inj (hs.symm.trans hu)
  have counts : n.counts (u.originOf a.concerns) = u.counts (u.originOf a.concerns) := by
    rw [h.first (fun m => m.originOf a.concerns) h.origin]
    exact h.flip (fun m => m.counts (p.originOf a.concerns)) h.counts
  have joined : ∀ st, u.strand? a.concerns = some st → ∀ t, st.mode.joins t = true → n.strand? t = u.strand? t := by
    intro st hs t ht
    obtain rfl := one hs
    exact h.flip (fun m => m.strand? t) (h.joins hx hu (joins_mem ht))
  have children : ∀ st, u.strand? a.concerns = some st → ∀ f ∈ st.frames, ∀ t ∈ f.children,
      (n.strand? t).map (·.resultTo) = (u.strand? t).map (·.resultTo) := by
    intro st hs f hf t ht
    obtain rfl := one hs
    obtain ⟨z, hz⟩ := (everyone h.reach _ _ hx).kids t (List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, hf, ht⟩))
    exact h.flip (fun m => (m.strand? t).map (·.resultTo)) (resultKept h.reach h.other hz)
  have places : ∀ e ∈ stepEvents u u', ∀ x, e.kind = .access x →
      n.store.placeExists x.place = u.store.placeExists x.place ∧
        n.store.selectsEntry x.place = u.store.selectsEntry x.place ∧
        ∀ q, x.place.covers q = true → n.store.get? q = u.store.get? q := by
    intro e he x k
    obtain ⟨exists_, entry, shows_⟩ := h.place he k
    exact ⟨h.flip (fun m => m.store.placeExists x.place) exists_,
      h.flip (fun m => m.store.selectsEntry x.place) entry,
      fun q hq => h.flip (fun m => m.store.get? q) (shows_ q hq)⟩
  have activations : ∀ act ∈ u.stepActs u' a.concerns, (act ∈ n.store.acts ↔ act ∈ u.store.acts) ∧
      ∀ name, n.store.root? (.binding act name) = u.store.root? (.binding act name) ∧
        (Root.binding act name ∈ n.endedBindings ↔ Root.binding act name ∈ u.endedBindings) := by
    intro act ha
    obtain ⟨there, bindings⟩ := unbound h.reach h.other (h.acts ha)
      fun e he name => (h.spares.2 e he).2.2.2.2.1 act ha name
    exact ⟨iff_of_eq (h.flip (fun m => act ∈ m.store.acts) (propext there)), fun name =>
      ⟨h.flip (fun m => m.store.root? (.binding act name)) (bindings name).1,
        iff_of_eq (h.flip (fun m => Root.binding act name ∈ m.endedBindings) (propext (bindings name).2))⟩⟩
  have guard : ∀ g, u.guardReads a.concerns = some g →
      (∀ i ∈ g.objects, (∃ x ∈ n.strands, x.id ≠ a.concerns ∧ i ∈ x.holding) ↔
        (∃ x ∈ u.strands, x.id ≠ a.concerns ∧ i ∈ x.holding)) ∧
      (∀ q ∈ g.words, ∀ w, q.root = .word w → (n.obj? w).map (·.claims) = (u.obj? w).map (·.claims)) ∧
      ∀ r ∈ g.reads, n.store.placeExists r.place = u.store.placeExists r.place ∧
        ∀ q, r.place.covers q = true → n.store.get? q = u.store.get? q := by
    intro g hg
    have shown := guarded h.step h.lives.1 hg
    have keeps : ∀ e ∈ stepEvents p p', g.Keeps e := fun e he => (h.spares.2 e he).2.2.2.1 g shown
    obtain ⟨x', hs, read⟩ := guardRead hg
    obtain rfl := one hs
    refine ⟨fun i named => iff_of_eq (h.flip (fun m => ∃ x ∈ m.strands, x.id ≠ a.concerns ∧ i ∈ x.holding)
      (propext (holders h.reach h.other ?_))), fun q hq w root => ?_, fun r hr => ?_⟩
    · rintro ⟨e, he, ⟨point, k⟩ | k⟩
      · exact ((keeps e he).1 i named).1 point k
      · exact ((keeps e he).1 i named).2 k
    · refine h.flip (fun m => (m.obj? w).map (·.claims)) (claimsKept h.reach h.other (fun e he z k root' => ?_)
        fun absent => absurd absent (readExists h.reach hx (read q hq) root))
      cases claim : z.claim with
      | false => rfl
      | true => exact absurd (root.trans root'.symm) (((keeps e he).2 z k).1 claim q hq)
    · obtain ⟨exists_, _, shows_⟩ := untouched h.reach h.other (p := r.place)
        (fun e he z k writes => ((keeps e he).2 z k).2 writes r hr)
        fun act name root mem => h.spares.1 g shown r hr act mem name root
      exact ⟨h.flip (fun m => m.store.placeExists r.place) exists_,
        fun q hq => h.flip (fun m => m.store.get? q) (shows_ q hq)⟩
  exact {
    ended := h.flip (·.ended) (h.still.trans (going h.other).symm)
    record := h.flip (·.record) ((inv_reaches reach' (inv_start c)).record.trans
      (inv_reaches h.reach (inv_start c)).record.symm)
    strand := .of_eq (h.flip (fun m => m.strand? a.concerns) h.strand)
    counts := counts
    joined := fun st hs t ht => .of_eq (joined st hs t ht)
    children := children
    places := fun e he => places e (events ▸ he)
    activations := fun act ha => activations act (acts ▸ ha)
    claims := fun e he x w k root =>
      (h.flip (fun m => (m.obj? w).map (·.claims)) (h.claims (events ▸ he) k root)).trans (same w).symm
    added := fun e he => added e (events ▸ he)
    used := fun e he => used e (events ▸ he)
    guard := fun g hg =>
      have ⟨holding, words, tested⟩ := guard g hg
      ⟨holding, fun q hq w root => (words q hq w root).trans (same w).symm, tested⟩
    terminates := fun i hi => turns i (events ▸ hi) }

/-- Of two steps that do not depend on each other, one leaves in agreement
what the other reads, where the host's termination has come alike at each
place in the order of host effects the other takes. -/
theorem independentReads {a b : StepSource} {p p' u u' : Machine P} (h : Beside c env a b p p' u u' n)
    (use : ∀ e ∈ stepEvents u u', ∀ e' ∈ stepEvents p p', ∀ (o : ObjId) (v v' : Bool),
      e.kind.objectUse = some (o, v) → e'.kind.objectUse = some (o, v') → v = true ∧ v' = true)
    (turns : ∀ i, i < ((stepEvents u u').filter Event.host).length →
      terminatesBy env (n.hostDone + i) = terminatesBy env (u.hostDone + i)) :
    ReadsAgree env u n u' a.concerns := by
  refine reads h u.objects u' rfl rfl (fun _ => rfl) (fun e he o k => ?_) (fun e he o k => ?_) turns
  · refine h.flip (fun m => (m.obj? o).map (·.handles == 0)) (handlesKept h.reach h.other fun e' he' k' => ?_)
    have := (use e he e' he' o true false k k').2
    cases this
  · have kept := recordKept h.reach h.other (o := o) fun e' he' v k' => by
      have := (use e he e' he' o false v k k').1
      cases this
    exact ⟨h.flip (fun m => (m.obj? o).map fun x => (x.kind, x.live, x.handles)) kept.1,
      h.flip (fun m => m.walk? o) kept.2⟩

end Kernel.IndependentReads
