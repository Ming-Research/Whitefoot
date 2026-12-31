module

public import Whitefoot.ConcurrencyProof.Exchange
public import Whitefoot.ConcurrencyProof.HandleRoom

/-! # A step beside another that counts handles of the same objects (#1964)

Two steps that may be exchanged as drained steps may both use an object, one
of them only adding or ending a handle (`DrainedLabel.Apart`). Then the
machine the other step leaves counts the object's handles differently, and
`FrameRepeats` says nothing of a step that reads the count. `carry` takes the
step there all the same: first where it was taken, with the counts of the
other machine (`StepsIgnoreHandleCounts`), and from there to the other machine
by the frame of reads (`FrameRepeatsRecounted`). The two outcomes differ only
in the ends of life owed of the objects both steps use (`AlikeOwing`).

No execution reaches the machine with the other counts, so `FrameRepeats` does
not apply to it. The premise here is `FrameRepeatsRecounted` in its place,
which `frameRepeatsRecounted` proves (`FrameRepeated.lean`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel

/-- `FrameRepeats`, of a step taken from a machine an execution reaches but
for the handles it counts of its objects. -/
def FrameRepeatsRecounted : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m m' n : Machine P) (s : StepSource) (up down : ObjId → Nat),
    Reaches c env.unordered (Machine.start c) m → Reaches c env.unordered (Machine.start c) n →
    stepAt c env.unordered (m.recount up down) s = some m' →
    ReadsAgree env.unordered (m.recount up down) n m' s.concerns →
    ∃ n', stepAt c env.unordered n s = some n' ∧
      EventsAlike (stepEvents n n') (stepEvents (m.recount up down) m') ∧
      SameStrand (n'.strand? s.concerns) (m'.strand? s.concerns) ∧
      n'.counts (m.originOf s.concerns) = m'.counts (m.originOf s.concerns) ∧
      n'.ended = m'.ended ∧
      (∀ q, (∃ e ∈ stepEvents (m.recount up down) m', ∃ a, e.kind = .access a ∧ a.writes = true ∧
        a.place.covers q = true) → n'.store.get? q = m'.store.get? q) ∧
      (∀ act ∈ (m.recount up down).stepActs m' s.concerns, (act ∈ n'.store.acts ↔ act ∈ m'.store.acts) ∧
        ∀ name, n'.store.root? (.binding act name) = m'.store.root? (.binding act name) ∧
          (Root.binding act name ∈ n'.endedBindings ↔ Root.binding act name ∈ m'.endedBindings)) ∧
      (∀ e ∈ stepEvents (m.recount up down) m', ∀ o, e.kind = .create o →
        n'.obj? o = m'.obj? o ∧ n'.walk? o = m'.walk? o) ∧
      (∀ y, (y ∈ m'.members → y ∈ m.members ∨ y ∈ n'.members) ∧
        (y ∈ n'.members → y ∈ n.members ∨ y ∈ m'.members)) ∧
      ∀ e ∈ stepEvents (m.recount up down) m', ∀ t, e.kind = .start t → SameStrand (n'.strand? t) (m'.strand? t)

namespace RecountSide

open HandleCounts HandleRoom IndependentReads StepSquare

variable {C P : Type}

/-! ## Records alike but for the ends of life owed -/

/-- Whether an owed step is no end of life of an object `O` admits. -/
def keeps (O : ObjId → Bool) : Pending → Bool
  | .endOfLife o _ => !O o
  | _ => true

/-- A strand's record without the ends of life it owes of the objects `O`
admits and the window changes it carries. -/
def strip (O : ObjId → Bool) (st : Strand P) : Strand P :=
  { st with pending := st.pending.filter (keeps O), windows := [] }

/-- Two records alike but for the ends of life owed of the objects `O`
admits and the window changes they carry. -/
def AlikeOwing (O : ObjId → Bool) (x y : Option (Strand P)) : Prop := x.map (strip O) = y.map (strip O)

theorem strip_apart {O : ObjId → Bool} {up down count ends : ObjId → Nat} {ps qs : List Pending}
    (h : OwedApart up down count ends ps qs) (hO : ∀ o, up o ≠ down o → O o = true) :
    ps.filter (keeps O) = qs.filter (keeps O) := by
  have one : ∀ l : List Pending, l.filter (keeps O) = (l.filter (keepsOwed up down)).filter (keeps O) := by
    intro l
    rw [List.filter_filter]
    refine List.filter_congr fun x _ => ?_
    cases x with
    | endOfLife o r =>
      by_cases e : up o = down o
      · simp [keeps, keepsOwed, e]
      · simp [keeps, hO o e]
    | release | drop => rfl
  rw [one ps, h.others, ← one qs]

/-- What a recounted step leaves, beside what the step itself does. -/
structure Rests (O : ObjId → Bool) (up down : ObjId → Nat) (s : StrandId) (k w : Machine P) : Prop where
  trace : w.trace = k.trace
  store : w.store = k.store
  counts : ∀ x, w.counts x = k.counts x
  bindings : w.endedBindings = k.endedBindings
  members : w.members = k.members
  ended : w.ended = k.ended
  walks : ∀ o, w.walk? o = k.walk? o
  objects : ∀ o, w.obj? o = (k.obj? o).map (·.recount (up o) (down o))
  others : ∀ t, t ≠ s → w.strand? t = k.strand? t
  strand : AlikeOwing O (w.strand? s) (k.strand? s)

theorem Rests.of {O : ObjId → Bool} {up down count ends : ObjId → Nat} {s : StrandId} {k w : Machine P}
    (h : Recounted up down count ends s k w) (hO : ∀ o, up o ≠ down o → O o = true) : Rests O up down s k w := by
  cases h with
  | same eq _ =>
    subst eq
    exact ⟨rfl, rfl, fun _ => rfl, rfl, rfl, rfl, fun _ => rfl, recount_obj? k, fun _ _ => rfl, rfl⟩
  | queued m st ps qs rest id left right apart =>
    subst left right
    refine ⟨rfl, rfl, fun _ => rfl, rfl, rfl, rfl, fun _ => rfl, recount_obj? m, fun t ne => ?_, ?_⟩
    · have ne : t ≠ st.id := by rw [id]; exact ne
      rw [look_setStrand, look_setStrand]
      show (m.strand? t).map _ = _
      cases m.strand? t <;> simp [ne]
    · unfold AlikeOwing
      rw [look_setStrand, look_setStrand]
      show ((m.strand? s).map _).map _ = _
      cases m.strand? s with
      | none => rfl
      | some y =>
        simp only [Option.map_some, id, ↓reduceIte]
        unfold strip
        simp only [List.filter_append, strip_apart apart hO]

theorem AlikeOwing.frames {O : ObjId → Bool} {x y : Option (Strand P)} (h : AlikeOwing O x y) :
    x.map (·.frames) = y.map (·.frames) := by
  have := congrArg (Option.map Strand.frames) h
  rw [Option.map_map, Option.map_map] at this
  exact this

/-! ## The objects both steps use -/

/-- An event of each list uses object `o`. -/
def Both (l l' : List Event) (o : ObjId) : Prop :=
  (∃ e ∈ l, ∃ v, e.kind.objectUse = some (o, v)) ∧ ∃ e ∈ l', ∃ v, e.kind.objectUse = some (o, v)

/-- Of any two events of the two lists that use one object, one only adds or
ends a handle and neither bounds the object's life. -/
def UsedApart (l l' : List Event) : Prop :=
  ∀ e ∈ l, ∀ e' ∈ l', ∀ (o : ObjId) (v v' : Bool),
    e.kind.objectUse = some (o, v) → e'.kind.objectUse = some (o, v') → e.kind.useApart e'.kind = true

theorem useApart_symm {k k' : EvKind} (h : k.useApart k' = true) : k'.useApart k = true := by
  unfold EvKind.useApart at h ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h ⊢
  exact ⟨⟨h.1.1.symm, h.2⟩, h.1.2⟩

theorem UsedApart.symm {l l' : List Event} (h : UsedApart l l') : UsedApart l' l :=
  fun e he e' he' o v v' k k' => useApart_symm (h e' he' e he o v' v k' k)

theorem Both.symm {l l' : List Event} {o : ObjId} (h : Both l l' o) : Both l' l o := ⟨h.2, h.1⟩

/-- Neither step creates an object both use or ends its life. -/
theorem UsedApart.lives {l l' : List Event} {o : ObjId} (h : UsedApart l l') (both : Both l l' o) :
    ∀ e ∈ l, e.kind ≠ .create o ∧ ∀ b, e.kind ≠ .endOfLife o b := by
  obtain ⟨_, e', he', v', k'⟩ := both
  intro e he
  constructor
  · intro k
    have := h e he e' he' o false v' (by rw [k]; rfl) k'
    simp [EvKind.useApart, EvKind.boundsLife, k] at this
  · intro b k
    have := h e he e' he' o false v' (by rw [k]; rfl) k'
    simp [EvKind.useApart, EvKind.boundsLife, k] at this

open Classical in
/-- `k` of the objects both lists use, and nothing of any other. -/
noncomputable def shift (l l' : List Event) (k : ObjId → Nat) (o : ObjId) : Nat := if Both l l' o then k o else 0

theorem shift_both {l l' : List Event} {o : ObjId} (h : Both l l' o) (k : ObjId → Nat) : shift l l' k o = k o :=
  ite_eq_left h

theorem shift_none {l l' : List Event} {o : ObjId} (h : ¬ Both l l' o) (k : ObjId → Nat) : shift l l' k o = 0 :=
  ite_eq_right h

theorem stepActs_recount {u k w : Machine P} {s : StrandId} (up down : ObjId → Nat) (store : w.store = k.store)
    (ended : w.ended = k.ended) (frames : (w.strand? s).map (·.frames) = (k.strand? s).map (·.frames)) :
    (u.recount up down).stepActs w s = u.stepActs k s := by
  have live : StepActs.stays w s = StepActs.stays k s := by
    funext act
    unfold StepActs.stays
    rw [store, ended]
    congr 1
    cases hw : w.strand? s <;> cases hk : k.strand? s <;> rw [hw, hk] at frames <;> simp at frames
    simp only [frames]
  unfold Machine.stepActs
  refine congr (congrArg HAppend.hAppend (by rw [store]; rfl)) ?_
  rw [show (u.recount up down).strand? s = u.strand? s from rfl]
  cases u.strand? s with
  | none => rfl
  | some st =>
    obtain ⟨id, frames, mode, pending⟩ := st
    cases pending with
    | cons p ps => cases p <;> rfl
    | nil =>
      cases mode with
      | run =>
        cases frames with
        | nil => rfl
        | cons f fs =>
          show (if StepActs.stays w s f.act = true then [] else [f.act]) =
            if StepActs.stays k s f.act = true then [] else [f.act]
          rw [live]
      | _ => rfl

/-! ## The step taken beside the other -/

section
variable [Code C P] {c : C} {env : Env} {a b : StepSource} {p p' u u' n : Machine P}

/-- Two steps beside each other of which one only adds or ends a handle of
each object both use: the one is taken where the other was, and leaves alike
what it changes but for the ends of life owed of those objects. -/
theorem carry (frame : FrameRepeatsRecounted) (premises : HandlePremises c env)
    (h : Beside c env.unordered a b p p' u u' n) (use : UsedApart (stepEvents u u') (stepEvents p p'))
    {O : ObjId → Bool} (hO : ∀ o, Both (stepEvents u u') (stepEvents p p') o → O o = true)
    (turns : ∀ i, i < ((stepEvents u u').filter Event.host).length →
      terminatesBy env.unordered (n.hostDone + i) = terminatesBy env.unordered (u.hostDone + i)) :
    ∃ n', Side (AlikeOwing O) c env a u u' n n' := by
  have reachU := h.reachU
  have reachN := reachN h
  let up := shift (stepEvents u u') (stepEvents p p') n.outstanding
  let down := shift (stepEvents u u') (stepEvents p p') u.outstanding
  have differ : ∀ o, up o ≠ down o → Both (stepEvents u u') (stepEvents p p') o := by
    intro o ne
    refine Classical.byContradiction fun no => ne ?_
    rw [show up o = 0 from shift_none no _, show down o = 0 from shift_none no _]
  have pos : ∀ o, Both (stepEvents u u') (stepEvents p p') o →
      0 < u.outstanding o ∧ 0 < n.outstanding o ∧ stepEnds u u' o ≤ n.outstanding o := by
    intro o both
    have mine := use.lives both
    have theirs := use.symm.lives both.symm
    obtain ⟨⟨e, he, v, k⟩, _⟩ := both
    exact ⟨uses_here premises reachU h.step h.live mine he k, uses_handle premises h mine theirs he k⟩
  obtain ⟨w, stepW, rec⟩ := stepsIgnoreHandleCounts C P c env.unordered u u' a up down
    (FrameStep.inv_reaches reachU (FrameStep.inv_start c)).record
    (fun x hx => (Reachability.reached reachU).bound x.1 x.2 hx) h.step (fun o ne => by
      have both := differ o ne
      obtain ⟨one, two, three⟩ := pos o both
      have hu : up o = n.outstanding o := shift_both both _
      have hd : down o = u.outstanding o := shift_both both _
      omega)
  have rests := Rests.of rec fun o ne => hO o (differ o ne)
  have evs : stepEvents (u.recount up down) w = stepEvents u u' := by
    unfold stepEvents
    rw [rests.trace]
    rfl
  have acts : (u.recount up down).stepActs w a.concerns = u.stepActs u' a.concerns :=
    stepActs_recount up down rests.store rests.ended rests.strand.frames
  have claims : ∀ o, ((u.recount up down).obj? o).map (·.claims) = (u.obj? o).map (·.claims) := by
    intro o
    rw [recount_obj?, Option.map_map]
    rfl
  -- Of an object the step uses, the recounted machine has the record `n` has.
  have agree : ∀ e ∈ stepEvents u u', ∀ o v, e.kind.objectUse = some (o, v) →
      (n.obj? o).map (fun x => (x.kind, x.live, x.handles)) =
        ((u.recount up down).obj? o).map (fun x => (x.kind, x.live, x.handles)) ∧ n.walk? o = u.walk? o := by
    intro e he o v k
    rw [recount_obj?]
    by_cases both : Both (stepEvents u u') (stepEvents p p') o
    · have kept := lifeKept h.reach h.other (o := o) (use.symm.lives both.symm)
      have same := h.flip (fun m => (m.obj? o).map fun x => (x.kind, x.live)) kept.1
      refine ⟨?_, h.flip (fun m => m.walk? o) kept.2⟩
      obtain ⟨one, two, _⟩ := pos o both
      rw [show up o = n.outstanding o from shift_both both _, show down o = u.outstanding o from shift_both both _]
      cases hu : u.obj? o with
      | none => simp [Machine.outstanding, hu] at one
      | some x =>
        cases hn : n.obj? o with
        | none => simp [Machine.outstanding, hn] at two
        | some y =>
          rw [hu, hn] at same
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at same
          rw [outstanding_some hu, outstanding_some hn]
          simp only [Option.map_some, Obj.recount, Option.some.injEq, Prod.mk.injEq]
          exact ⟨same.1, same.2, by omega⟩
    · have kept := recordKept h.reach h.other (o := o)
        fun e' he' v' k' => both ⟨⟨e, he, v, k⟩, e', he', v', k'⟩
      refine ⟨?_, h.flip (fun m => m.walk? o) kept.2⟩
      rw [show up o = down o from (shift_none both _).trans (shift_none both _).symm]
      have whole : (u.obj? o).map (·.recount (down o) (down o)) = u.obj? o := by
        cases u.obj? o with
        | none => rfl
        | some x => exact congrArg some (recount_same rfl x)
      rw [whole]
      exact h.flip (fun m => (m.obj? o).map fun x => (x.kind, x.live, x.handles)) kept.1
  have ag : ReadsAgree env.unordered (u.recount up down) n w a.concerns :=
    reads h (u.recount up down).objects w evs acts claims
      (fun e he o k => by
        have := congrArg (Option.map fun x : ObjKind × Bool × Nat => x.2.2 == 0) (agree e he o true k).1
        rw [Option.map_map, Option.map_map] at this
        exact this)
      (fun e he o k => agree e he o false k) turns
  obtain ⟨n', stepN, events, strand, counts, ended, written, compared, created, members, started⟩ :=
    frame C P c env u w n a up down reachU reachN stepW ag
  rw [evs] at events written created started
  rw [acts] at compared
  have before : SameStrand (n.strand? a.concerns) (u.strand? a.concerns) := ag.strand
  have origin : n.originOf a.concerns = u.originOf a.concerns := before.origin
  have counts' := counts.trans (rests.counts _)
  have ended' := ended.trans rests.ended
  have frames : (n'.strand? a.concerns).map (·.frames) = (u'.strand? a.concerns).map (·.frames) :=
    (strand.map (·.frames) fun _ => rfl).trans rests.strand.frames
  refine ⟨n', {
    reach := reachU, reachN := reachN, step := h.step, stepN := stepN, before := before,
    activations := fun act ha => ag.activations act (by rw [acts]; exact ha)
    claims := fun e he x q k root => (ag.claims e (by rw [evs]; exact he) x q k root).trans (claims q)
    guard := ?_
    acts := fun act => ⟨StepActs.stepActs_sub reachU reachN h.step stepN before ag.counts frames counts' ended'
        act,
      StepActs.stepActs_sub reachN reachU stepN h.step before.symm (by rw [origin]; exact ag.counts.symm)
        frames.symm (by rw [origin]; exact counts'.symm) ended'.symm act⟩
    events := events
    strand := (strand.map (strip O) fun _ => rfl).trans rests.strand
    counts := counts'
    ended := ended'
    written := fun q wq => (written q wq).trans (by rw [rests.store])
    compared := by rw [rests.store, rests.bindings] at compared; exact compared
    created := fun e he o k => ?_
    members := by rw [rests.members] at members; exact members
    started := fun e he t k ne => (started e he t k).trans (.of_eq (rests.others t ne)) }⟩
  · rintro s rfl
    exact guard_same (m := u.recount up down) stepW ag
  · have no : ¬ Both (stepEvents u u') (stepEvents p p') o := fun both => (use.lives both e he).1 k
    obtain ⟨one, two⟩ := created e he o k
    refine ⟨one.trans ?_, two.trans (rests.walks o)⟩
    rw [rests.objects, show up o = down o from (shift_none no _).trans (shift_none no _).symm]
    cases u'.obj? o with
    | none => rfl
    | some x => exact congrArg some (recount_same rfl x)

end

/-! ## One record of an object after both steps -/

/-- Whether an event claims the word of object `o`. -/
def claimsWord (o : ObjId) (e : Event) : Bool :=
  match e.kind with
  | .access a => decide (a.claim = true ∧ a.place.root = .word o)
  | _ => false

/-- What an event makes of the parts of a record that are no count of
handles. -/
theorem after_parts (o : ObjId) (e : Event) (ob : Obj) :
    (Obj.after o ob e).kind = ob.kind ∧
      (Obj.after o ob e).claims = ob.claims + (if claimsWord o e then 1 else 0) ∧
      (Obj.after o ob e).ended = ob.ended + (if e.kind == .handleEnd o then 1 else 0) ∧
      ((∀ b, e.kind ≠ .endOfLife o b) → (Obj.after o ob e).live = ob.live) := by
  unfold Obj.after claimsWord
  cases e.kind with
  | share x => dsimp only; split <;> exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  | atomicBegin x => dsimp only; split <;> exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  | handleEnd x =>
    dsimp only
    by_cases q : x = o
    · subst q
      simp
    · have ne : (EvKind.handleEnd x == EvKind.handleEnd o) = false := by
        rw [beq_eq_false_iff_ne]
        exact fun e => q (EvKind.handleEnd.inj e)
      simp [q, ne]
  | endOfLife x b =>
    dsimp only
    split
    · rename_i q
      exact ⟨rfl, rfl, rfl, fun no => absurd (by rw [q]) (no b)⟩
    · exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  | access a =>
    dsimp only
    by_cases q : a.claim = true ∧ a.place.root = .word o
    · rw [ite_eq_left q, ite_eq_left (decide_eq_true q)]
      exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
    · rw [ite_eq_right q, ite_eq_right (by simpa using q)]
      exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  | _ => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem fold_parts (o : ObjId) : ∀ (es : List Event) (ob : Obj), (∀ e ∈ es, ∀ b, e.kind ≠ .endOfLife o b) →
    (es.foldl (Obj.after o) ob).kind = ob.kind ∧
      (es.foldl (Obj.after o) ob).claims = ob.claims + es.countP (claimsWord o) ∧
      (es.foldl (Obj.after o) ob).ended = ob.ended + es.countP (fun e => e.kind == .handleEnd o) ∧
      (es.foldl (Obj.after o) ob).live = ob.live
  | [], ob, _ => ⟨rfl, rfl, rfl, rfl⟩
  | e :: es, ob, no => by
    obtain ⟨k, cl, en, lv⟩ := after_parts o e ob
    obtain ⟨k', cl', en', lv'⟩ := fold_parts o es (Obj.after o ob e)
      fun e' he' => no e' (List.mem_cons_of_mem _ he')
    rw [List.foldl_cons, List.countP_cons, List.countP_cons]
    refine ⟨k'.trans k, ?_, ?_, lv'.trans (lv (no e List.mem_cons_self))⟩ <;> omega

section
variable [Code C P] {c : C} {env : Env} {a b : StepSource} {m ma mb mab mba : Machine P}

/-- The two steps make one record of an object that exists, in either order. -/
theorem either_order {E : Option (Strand P) → Option (Strand P) → Prop} (A : Side E c env a m ma mb mba)
    (B : Side E c env b m mb ma mab) (use : UsedApart (stepEvents m ma) (stepEvents m mb)) (o : ObjId) (ob : Obj)
    (look : m.obj? o = some ob) :
    (stepEvents m mb).foldl (Obj.after o) ((stepEvents m ma).foldl (Obj.after o) ob) =
      (stepEvents m ma).foldl (Obj.after o) ((stepEvents m mb).foldl (Obj.after o) ob) := by
  by_cases both : Both (stepEvents m ma) (stepEvents m mb) o
  · have mine := use.lives both
    have theirs := use.symm.lives both.symm
    have count : ∀ {l l' : List Event} {p : EvKind → Bool}, (∀ rs, p (.scopeEnd rs) = false) →
        (∀ k : EvKind, p k.clear = p k) → (∀ b, p (.window b) = false) →
        EventsAlike l l' → (l.map (·.kind)).countP p = (l'.map (·.kind)).countP p := by
      intro l l' p no clear window al
      rw [List.countP_map, List.countP_map]
      refine alike_count ⟨fun e rs k => ?_, fun e => clear e.kind, fun e some_ => ?_⟩ al
      · show p (.scopeEnd []) = p e.kind
        rw [k, no, no]
      · show p e.kind = false
        cases k : e.kind with
        | window b => exact window b
        | _ => rw [k] at some_; cases some_
    have endsClear : ∀ k : EvKind, Guards.ends o k.clear = Guards.ends o k := fun k => by cases k <;> rfl
    have gainsClear : ∀ k : EvKind, Guards.gains o k.clear = Guards.gains o k := fun k => by cases k <;> rfl
    obtain ⟨oa, la, _, ha⟩ := (Guards.stepLog A.reach A.step).2.2 o ob look
    obtain ⟨obb, lb, _, hb⟩ := (Guards.stepLog B.reach B.step).2.2 o ob look
    obtain ⟨x, lx, _, hx⟩ := (Guards.stepLog B.reachN B.stepN).2.2 o oa la
    obtain ⟨y, ly, _, hy⟩ := (Guards.stepLog A.reachN A.stepN).2.2 o obb lb
    rw [count (p := Guards.ends o) (fun _ => rfl) endsClear (fun _ => rfl) B.events, count (p := Guards.gains o) (fun _ => rfl) gainsClear (fun _ => rfl) B.events] at hx
    rw [count (p := Guards.ends o) (fun _ => rfl) endsClear (fun _ => rfl) A.events, count (p := Guards.gains o) (fun _ => rfl) gainsClear (fun _ => rfl) A.events] at hy
    have ea := ((frameFromEvents C P c _ m ma a A.reach A.step).1 o ob look).1
    have eb := ((frameFromEvents C P c _ m mb b B.reach B.step).1 o ob look).1
    have ex := ((frameFromEvents C P c _ ma mab b B.reachN B.stepN).1 o _ ea).1
    have ey := ((frameFromEvents C P c _ mb mba a A.reachN A.stepN).1 o _ eb).1
    rw [alike_fold after_alike after_skip B.events] at ex
    rw [alike_fold after_alike after_skip A.events] at ey
    have qx := Option.some.inj (lx.symm.trans ex)
    have qy := Option.some.inj (ly.symm.trans ey)
    rw [← qx, ← qy]
    have fa := fold_parts o (stepEvents m ma) ob fun e he => (mine e he).2
    have fb := fold_parts o (stepEvents m mb) ob fun e he => (theirs e he).2
    have fx := fold_parts o (stepEvents m mb) ((stepEvents m ma).foldl (Obj.after o) ob) fun e he => (theirs e he).2
    have fy := fold_parts o (stepEvents m ma) ((stepEvents m mb).foldl (Obj.after o) ob) fun e he => (mine e he).2
    rw [← qx] at fx
    rw [← qy] at fy
    obtain ⟨kx, cx, nx, vx⟩ := fx
    obtain ⟨ky, cy, ny, vy⟩ := fy
    have kind : x.kind = y.kind := (kx.trans fa.1).trans (ky.trans fb.1).symm
    have live : x.live = y.live := (vx.trans fa.2.2.2).trans (vy.trans fb.2.2.2).symm
    have claims : x.claims = y.claims := by
      have := fa.2.1
      have := fb.2.1
      omega
    have ended : x.ended = y.ended := by
      have := fa.2.2.1
      have := fb.2.2.1
      omega
    have handles : x.handles = y.handles := by omega
    cases x
    cases y
    simp only [Obj.mk.injEq]
    exact ⟨kind, handles, ended, live, claims⟩
  · refine folds (fun e he e' he' x => after_comm (fun v v' k k' => ?_) x) ob
    exact absurd ⟨⟨e, he, v, k⟩, e', he', v', k'⟩ both

end

end RecountSide
end Kernel
