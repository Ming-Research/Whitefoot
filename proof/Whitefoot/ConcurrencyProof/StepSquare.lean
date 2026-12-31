module

public import Whitefoot.ConcurrencyProof.NoticeOrder
public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.ConcurrencyProof.MemberPlaceFrame
public import Whitefoot.ConcurrencyProof.ObjectBirths
public import Whitefoot.ConcurrencyProof.StepActs
public import Whitefoot.ConcurrencyProof.StepCounts

/-!
# Two independent steps in either order (#1873)

Two steps of one machine that do not depend on each other are taken in either
order, each with a label alike its own, to alike machines (`commute`), where
each step reads alike after the other (`ReadsAgree`). `closes` is the square of
two steps that may also count the handles of one object (`Side`), as those of
drained steps do (`DrainedExchange.lean`).

Two steps of one machine that do not depend on each other write apart, so
taken in either order they leave one store. The places each writes hold what
it put there (`FrameRepeats`). A place no write covers may still stand above
a written one, as an array does whose elements the two steps write, and there
a step keeps the place's own shape (`PlaceFrame.Progress.observes`): with the
shapes equal at every place under a root, the root holds one value
(`PlaceFrame.lookup_of_shapes`).

Of the other parts of the machine, one that only one of the two steps changes
is what that step leaves of it, in either order (`square`): the activations,
the strands, the objects a step creates and the release walks. An object that
existed and the bindings out of scope are what the events of the two steps
make of them, one after the other, and those of independent steps commute
(`folds`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel.StepSquare

variable {C P : Type} [Code C P] {c : C} {env : Env} {m ma mb mab : Machine P} {a b : StepSource}

/-- Whether an event writes or consumes a place that covers `q`. -/
def Wrote (evs : List Event) (q : Place) : Prop :=
  ∃ e ∈ evs, ∃ x, e.kind = .access x ∧ x.writes = true ∧ x.place.covers q = true

theorem Wrote.alike {l l' : List Event} {q : Place} (h : EventsAlike l l') (w : Wrote l' q) : Wrote l q := by
  obtain ⟨e', he', x, k, wr, cv⟩ := w
  obtain ⟨e, he, al⟩ := h.mem he'
  exact ⟨e, he, x, al.kind k (by simp), wr, cv⟩

theorem overlaps_self (q : Place) : q.overlaps q = true := by
  simp [Place.overlaps, ov_covers_refl]

/-- What a step shows at a place that no write of it covers stays. -/
theorem observes {m m' : Machine P} {s : StepSource} {q : Place}
    (r : Reaches c env (Machine.start c) m) (h : stepAt c env m s = some m')
    (no : ¬ Wrote (stepEvents m m') q)
    (acts : ∀ act name, q.root = .binding act name → (act ∈ m.store.acts ↔ act ∈ m'.store.acts)) :
    m.store.observe q = m'.store.observe q :=
  (PlaceFrame.step (PlaceFrame.reached r) h).observes
    (fun e he x k w => by
      cases hc : x.place.covers q with
      | false => rfl
      | true => exact (no ⟨e, he, x, k, w, hc⟩).elim) acts

/-- An activation one machine alone holds is one the step compares. -/
theorem stepActs_of_changed {m m' : Machine P} {s : StrandId} {act : ActId}
    (h : ¬ (act ∈ m.store.acts ↔ act ∈ m'.store.acts)) : act ∈ m.stepActs m' s := by
  unfold Machine.stepActs
  refine List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_append.mpr ?_, contains_bne_iff.mpr h⟩)
  by_cases hm : act ∈ m.store.acts
  · exact .inl hm
  · exact .inr (Classical.byContradiction fun hn => h ⟨fun x => absurd x hm, fun x => absurd x hn⟩)

/-- A binding of an activation `a` compares and `b` does not keeps its value
at `b`'s step after `a`'s. -/
theorem kept (reach : Reaches c env (Machine.start c) ma) (hab : stepAt c env ma b = some mab)
    (al : EventsAlike (stepEvents ma mab) (stepEvents m mb))
    (acts : ∀ act, act ∈ ma.stepActs mab b.concerns → act ∈ m.stepActs mb b.concerns)
    (spares : (stepLabelOf m mb b).Spares (stepLabelOf m ma a)) {act : ActId} {name : String}
    (hA : act ∈ m.stepActs ma a.concerns) (hB : act ∉ m.stepActs mb b.concerns) :
    mab.store.root? (.binding act name) = ma.store.root? (.binding act name) := by
  refine Classical.byContradiction fun ne => ?_
  rcases frameWrites C P c env ma mab b ⟨.binding act name, []⟩ reach hab ne with
    ⟨e', he', x, k, _, ov⟩ | ⟨act', name', eq, diff⟩
  · obtain ⟨e, he, ale⟩ := al.symm.mem he'
    refine (spares.2 e he).2.2.2.2.1 act hA name ?_
    unfold Event.names
    rw [ale.kind k (by simp)]
    have ov : (x.place.covers ⟨.binding act name, []⟩ || Place.covers ⟨.binding act name, []⟩ x.place) = true := ov
    rcases Bool.or_eq_true _ _ ▸ ov with h | h
    · exact ((ov_covers_iff.mp h).1).symm
    · exact (ov_covers_iff.mp h).1
  · cases eq
    exact hB (acts act (stepActs_of_changed diff))

/-! ## What alike events make of a value -/

theorem alike_head {e e' : Event} {l l' : List Event} (h : EventsAlike (e :: l) (e' :: l')) :
    e.key = e'.key ∧ (∀ r, e.scopeRoots.count r = e'.scopeRoots.count r) ∧ EventsAlike l l' := by
  have keys := h.1
  rw [List.map_cons, List.map_cons, List.cons.injEq] at keys
  exact ⟨keys.1, fun r => by simpa using h.2 0 r, keys.2, fun i r => by simpa using h.2 (i + 1) r⟩

theorem alike_fold {β : Type} {f : β → Event → β} (same : ∀ x e e', Event.Alike e e' → f x e = f x e') :
    ∀ {l l' : List Event}, EventsAlike l l' → ∀ x, l.foldl f x = l'.foldl f x
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by have := h.1; simp at this
  | _ :: _, [], h, _ => by have := h.1; simp at this
  | e :: l, e' :: l', h, x => by
    obtain ⟨key, roots, rest⟩ := alike_head h
    have al : e.Alike e' := by
      obtain ⟨u, hu, al⟩ := (FrameReads.alike_cons key roots (.refl [])).mem (List.mem_singleton_self e')
      rw [List.mem_singleton.mp hu] at al
      exact al
    rw [List.foldl_cons, List.foldl_cons, same x e e' al]
    exact alike_fold same rest _

/-- What reads no root a scope's end names is one of two events with one
key. -/
theorem key_same {β : Type} (p : Event → β)
    (keep : ∀ (e : Event) (rs : List Root), e.kind = .scopeEnd rs → p { e with kind := .scopeEnd [] } = p e)
    {e e' : Event} (h : e.key = e'.key) : p e = p e' := by
  have k : ∀ e : Event, p e.key = p e := by
    intro e
    unfold Event.key
    split
    · rename_i rs hk
      exact keep e rs hk
    · rfl
  rw [← k e, h, k]

theorem alike_filter {p : Event → Bool} (same : ∀ {e e' : Event}, e.key = e'.key → p e = p e') :
    ∀ {l l' : List Event}, EventsAlike l l' → EventsAlike (l.filter p) (l'.filter p)
  | [], [], h => h
  | [], _ :: _, h => by have := h.1; simp at this
  | _ :: _, [], h => by have := h.1; simp at this
  | e :: l, e' :: l', h => by
    obtain ⟨key, roots, rest⟩ := alike_head h
    have ih := alike_filter same rest
    cases hp : p e' with
    | true =>
      rw [List.filter_cons_of_pos (by rw [same key, hp]), List.filter_cons_of_pos hp]
      exact FrameReads.alike_cons key roots ih
    | false =>
      rw [List.filter_cons_of_neg (by rw [same key, hp]; simp), List.filter_cons_of_neg (by rw [hp]; simp)]
      exact ih

theorem alike_count {p : Event → Bool} (same : ∀ {e e' : Event}, e.key = e'.key → p e = p e')
    {l l' : List Event} (h : EventsAlike l l') : l.countP p = l'.countP p := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  simpa using congrArg List.length (alike_filter same h).1

/-! ## Two lists of events whose effects commute -/

theorem fold_past {β : Type} {f : β → Event → β} {e : Event} : ∀ {k : List Event},
    (∀ e' ∈ k, ∀ x, f (f x e) e' = f (f x e') e) → ∀ x, k.foldl f (f x e) = f (k.foldl f x) e
  | [], _, _ => rfl
  | e' :: k, h, x => by
    rw [List.foldl_cons, List.foldl_cons, h e' List.mem_cons_self]
    exact fold_past (fun e'' hm => h e'' (List.mem_cons_of_mem _ hm)) _

theorem folds {β : Type} {f : β → Event → β} : ∀ {l k : List Event},
    (∀ e ∈ l, ∀ e' ∈ k, ∀ x, f (f x e) e' = f (f x e') e) →
      ∀ x, k.foldl f (l.foldl f x) = l.foldl f (k.foldl f x)
  | [], _, _, _ => rfl
  | e :: l, k, h, x => by
    show k.foldl f (l.foldl f (f x e)) = l.foldl f (f (k.foldl f x) e)
    rw [folds (fun e'' hm => h e'' (List.mem_cons_of_mem _ hm)) (f x e), fold_past (h e List.mem_cons_self)]

/-- What an event does to the record of an object: nothing; a handle more; a
claim more; or, of an event that reads the record, a change that no count of
claims shows in. -/
theorem after_forms (o : ObjId) (e : Event) :
    (∀ ob : Obj, Obj.after o ob e = ob) ∨
    (e.kind.objectUse = some (o, true) ∧ ∀ ob : Obj, Obj.after o ob e = { ob with handles := ob.handles + 1 }) ∨
    (∀ ob : Obj, Obj.after o ob e = { ob with claims := ob.claims + 1 }) ∨
    (e.kind.objectUse = some (o, false) ∧ ∀ ob : Obj, Obj.after o { ob with claims := ob.claims + 1 } e =
      { Obj.after o ob e with claims := (Obj.after o ob e).claims + 1 }) := by
  unfold Obj.after
  cases e.kind with
  | share x =>
    by_cases h : x = o
    · exact .inr (.inl ⟨by rw [h]; rfl, fun _ => ite_eq_left h⟩)
    · exact .inl fun _ => ite_eq_right h
  | atomicBegin x =>
    by_cases h : x = o
    · exact .inr (.inl ⟨by rw [h]; rfl, fun _ => ite_eq_left h⟩)
    · exact .inl fun _ => ite_eq_right h
  | handleEnd x =>
    by_cases h : x = o
    · exact .inr (.inr (.inr ⟨by rw [h]; rfl, fun _ => by simp [h]⟩))
    · exact .inl fun _ => ite_eq_right h
  | endOfLife x b =>
    by_cases h : x = o
    · exact .inr (.inr (.inr ⟨by rw [h]; rfl, fun _ => by simp [h]⟩))
    · exact .inl fun _ => ite_eq_right h
  | access a =>
    by_cases h : a.claim = true ∧ a.place.root = .word o
    · exact .inr (.inr (.inl fun _ => ite_eq_left h))
    · exact .inl fun _ => ite_eq_right h
  | _ => exact .inl fun _ => rfl

/-- Two events that do not both use an object, unless each only adds a handle
to it, change its record in either order. -/
theorem after_comm {o : ObjId} {e e' : Event}
    (use : ∀ b b', e.kind.objectUse = some (o, b) → e'.kind.objectUse = some (o, b') → b = true ∧ b' = true)
    (ob : Obj) : Obj.after o (Obj.after o ob e) e' = Obj.after o (Obj.after o ob e') e := by
  rcases after_forms o e with q | ⟨u, q⟩ | q | ⟨u, q⟩
  · rw [q, q]
  · rcases after_forms o e' with q' | ⟨u', q'⟩ | q' | ⟨u', q'⟩
    · rw [q', q']
    · simp only [q, q']
    · simp only [q, q']
    · exact absurd (use _ _ u u').2 (by simp)
  · rcases after_forms o e' with q' | ⟨u', q'⟩ | q' | ⟨u', q'⟩
    · rw [q', q']
    · simp only [q, q']
    · simp only [q, q']
    · exact (congrArg (Obj.after o · e') (q ob)).trans ((q' ob).trans (q (Obj.after o ob e')).symm)
  · rcases after_forms o e' with q' | ⟨u', q'⟩ | q' | ⟨u', q'⟩
    · rw [q', q']
    · exact absurd (use _ _ u u').1 (by simp)
    · exact (q' (Obj.after o ob e)).trans ((q ob).symm.trans (congrArg (Obj.after o · e) (q' ob)).symm)
    · exact absurd (use _ _ u u').1 (by simp)

theorem after_alike {o : ObjId} (ob : Obj) (e e' : Event) (h : e.Alike e') :
    Obj.after o ob e = Obj.after o ob e' := by
  rcases h with rfl | ⟨rs, rs', h, h', _⟩
  · rfl
  · simp [Obj.after, h, h']

/-! ## The bindings out of scope -/

/-- Whether an event puts a binding out of scope. -/
def Closes (r : Root) (e : Event) : Prop :=
  ∃ rs, e.kind = .scopeEnd rs ∧ r ∈ rs ∧ ∃ act name, r = .binding act name

/-- Whether a root is out of scope after an event, `x` saying whether it was
before. -/
def outAfter (r : Root) (x : Prop) (e : Event) : Prop := (x ∧ ¬ e.rebinds r) ∨ Closes r e

theorem noted (r : Root) (l : List Root) (e : Event) :
    r ∈ Machine.noteBindingEvent l e.kind ↔ outAfter r (r ∈ l) e := by
  unfold outAfter Closes Event.rebinds
  cases e.kind with
  | scopeEnd rs =>
    rw [FrameReads.mem_scopeEnd]
    constructor
    · rintro (h | h)
      · exact .inl ⟨h, fun f => f⟩
      · exact .inr ⟨rs, rfl, h⟩
    · rintro (⟨h, _⟩ | ⟨rs', eq, h⟩)
      · exact .inl h
      · cases eq
        exact .inr h
  | access a =>
    obtain ⟨kind, ⟨root, path⟩, claim, target, deferred⟩ := a
    have only : r ∈ Machine.noteBindingEvent l (.access ⟨kind, ⟨root, path⟩, claim, target, deferred⟩) ↔
        (r ∈ l ∧ ¬ (kind = .write ∧ (⟨root, path⟩ : Place) = ⟨r, []⟩)) := by
      by_cases hk : kind = .write
      · subst hk
        cases path with
        | nil =>
          show r ∈ l.filter (· != root) ↔ _
          rw [List.mem_filter]
          refine and_congr Iff.rfl ⟨fun h e => ?_, fun h => ?_⟩
          · have ne : r ≠ root := by simpa using h
            exact ne (congrArg Place.root e.2).symm
          · have ne : r ≠ root := fun e => h ⟨rfl, by rw [e]⟩
            simpa using ne
        | cons i is =>
          show r ∈ l ↔ _
          exact ⟨fun h => ⟨h, fun e => by cases congrArg Place.path e.2⟩, fun h => h.1⟩
      · have off : Machine.noteBindingEvent l (.access ⟨kind, ⟨root, path⟩, claim, target, deferred⟩) = l := by
          simp [Machine.noteBindingEvent, hk]
        rw [off]
        exact ⟨fun h => ⟨h, fun e => hk e.1⟩, fun h => h.1⟩
    refine only.trans ⟨.inl, ?_⟩
    rintro (h | ⟨_, eq, _⟩)
    · exact h
    · cases eq
  | refBind x ts b =>
    have only : r ∈ Machine.noteBindingEvent l (.refBind x ts b) ↔ (r ∈ l ∧ ¬ x = r) := by
      show r ∈ l.filter (· != x) ↔ _
      rw [List.mem_filter]
      refine and_congr Iff.rfl ⟨fun h e => ?_, fun h => ?_⟩
      · have ne : r ≠ x := by simpa using h
        exact ne e.symm
      · have ne : r ≠ x := fun e => h e.symm
        simpa using ne
    refine only.trans ⟨.inl, ?_⟩
    rintro (h | ⟨_, eq, _⟩)
    · exact h
    · cases eq
  | _ =>
    refine ⟨fun h => .inl ⟨h, fun f => f⟩, ?_⟩
    rintro (⟨h, _⟩ | ⟨_, eq, _⟩)
    · exact h
    · cases eq

theorem noted_all (r : Root) : ∀ (es : List Event) (l : List Root),
    r ∈ (es.map (·.kind)).foldl Machine.noteBindingEvent l ↔ es.foldl (outAfter r) (r ∈ l)
  | [], _ => Iff.rfl
  | e :: es, l => by
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, noted_all r es, propext (noted r l e)]

theorem Closes.alike {r : Root} {e e' : Event} (h : e.Alike e') (cl : Closes r e') : Closes r e := by
  rcases h with rfl | ⟨rs, rs', h, h', same⟩
  · exact cl
  · obtain ⟨ts, k, mem, b⟩ := cl
    obtain rfl : rs' = ts := EvKind.scopeEnd.inj (h'.symm.trans k)
    exact ⟨rs, h, (same r).mpr mem, b⟩

theorem outAfter_alike {r : Root} (x : Prop) (e e' : Event) (h : e.Alike e') : outAfter r x e = outAfter r x e' :=
  propext (or_congr (and_congr Iff.rfl (not_congr ⟨h.symm.rebinds, h.rebinds⟩)) ⟨.alike h.symm, .alike h⟩)

theorem reorder {x k k' n n' : Prop} (h : ¬ (k ∧ n')) (h' : ¬ (k' ∧ n)) :
    ((((x ∧ ¬ n) ∨ k) ∧ ¬ n') ∨ k') ↔ ((((x ∧ ¬ n') ∨ k') ∧ ¬ n) ∨ k) := by
  by_cases hx : x <;> by_cases hk : k <;> by_cases hk' : k' <;> by_cases hn : n <;> by_cases hn' : n' <;>
    simp_all

/-- Two events, neither of which rebinds a root whose scope the other ends,
decide in either order whether the root is out of scope. -/
theorem outAfter_comm {r : Root} {e e' : Event} (h : ¬ (Closes r e ∧ e'.rebinds r))
    (h' : ¬ (Closes r e' ∧ e.rebinds r)) (x : Prop) :
    outAfter r (outAfter r x e) e' = outAfter r (outAfter r x e') e := propext (reorder h h')

theorem names_of_rebinds {e : Event} {r : Root} : e.rebinds r → e.names r := by
  unfold Event.rebinds Event.names
  cases e.kind with
  | access a => exact fun h => congrArg Place.root h.2
  | refBind x ts b => exact id
  | _ => exact False.elim

theorem names_of_closes {e : Event} {r : Root} (h : Closes r e) : e.names r := by
  obtain ⟨rs, k, mem, _⟩ := h
  unfold Event.names
  rw [k]
  exact mem

/-- Events that do not name a root leave it in or out of scope. -/
theorem unnamed {r : Root} : ∀ {es : List Event}, (∀ e ∈ es, ¬ e.names r) → ∀ x, es.foldl (outAfter r) x = x
  | [], _, _ => rfl
  | e :: es, h, x => by
    have here := h e List.mem_cons_self
    have same : outAfter r x e = x := by
      refine propext ⟨?_, fun hx => .inl ⟨hx, fun n => here (names_of_rebinds n)⟩⟩
      rintro (⟨hx, _⟩ | k)
      · exact hx
      · exact (here (names_of_closes k)).elim
    rw [List.foldl_cons, same]
    exact unnamed (fun e' hm => h e' (List.mem_cons_of_mem _ hm)) x

/-- The bindings out of scope after a step, by its events. -/
theorem scopes {m m' : Machine P} {s : StepSource} {r : Root} (reach : Reaches c env (Machine.start c) m)
    (h : stepAt c env m s = some m') (no : ∀ act name, r = .binding act name → act ∉ m.stepActs m' s.concerns) :
    r ∈ m'.endedBindings ↔ (stepEvents m m').foldl (outAfter r) (r ∈ m.endedBindings) :=
  ((frameFromEvents C P c env m m' s reach h).2 r no).trans (noted_all r _ _)

/-! ## A step that goes on -/

theorem going {m m' : Machine P} {s : StepSource} (h : stepAt c env m s = some m') : m.ended = none := by
  have may : ∀ {m : Machine P}, m.hostMay env = true → m.ended = none := by
    intro m h
    simp only [Machine.hostMay, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    exact h.1
  cases s with
  | strand t =>
    obtain ⟨_, _, raw⟩ := stepBy_next (h : stepBy c env m t = some m')
    exact (stepStrand_next_shape raw).1
  | host t =>
    simp only [stepAt] at h
    split at h
    · rename_i ok
      exact may ok
    · cases h
  | terminate =>
    simp only [stepAt] at h
    split at h
    · rename_i ok
      exact may ok
    · cases h

theorem stops {m m' : Machine P} (h : stepAt c env m .terminate = some m') : m'.ended ≠ none := by
  simp only [stepAt] at h
  split at h
  · unfold terminateStep at h
    split at h
    · split at h
      · cases h
        intro e
        cases e
      · cases h
    · cases h
  · cases h

theorem traced {m m' : Machine P} {s : StepSource} (reach : Reaches c env (Machine.start c) m)
    (h : stepAt c env m s = some m') : m'.trace.toList = m.trace.toList ++ stepEvents m m' := by
  obtain ⟨es, e⟩ := (FrameStep.stepAt_rel (FrameStep.inv_reaches reach (FrameStep.inv_start c)) h).trace
  unfold stepEvents
  rw [← e, ← Array.length_toList, List.drop_left]

/-! ## The test of a guard -/

theorem test_read {hs : List ObjId} {p : Place} {k : Held → Test} {t : Store} {acc out : List Access} {v : Bool}
    (ok : evalTest hs (.read p k) t acc = .ok (v, out)) :
    (∀ w, p.root ≠ .word w) ∧ ({ kind := .read, place := p } : Access).defined t hs = true ∧
      ∃ h, t.get? p = some h ∧ evalTest hs (k h) t (acc ++ [{ kind := .read, place := p }]) = .ok (v, out) := by
  cases hr : p.root <;> cases hd : ({ kind := .read, place := p } : Access).defined t hs <;>
    cases hg : t.get? p <;> simp only [evalTest, hr, hd, hg] at ok <;>
    first
      | (cases ok; done)
      | exact ⟨fun w h => (by cases h), rfl, _, rfl, ok⟩

theorem test_grows {hs : List ObjId} (t : Test) : ∀ {s : Store} {acc out : List Access} {v : Bool},
    evalTest hs t s acc = .ok (v, out) → ∀ x ∈ acc, x ∈ out := by
  induction t with
  | read p k ih =>
    intro s acc out v ok x hx
    obtain ⟨_, _, h, _, ok⟩ := test_read ok
    exact ih h ok x (List.mem_append_left _ hx)
  | result b =>
    intro s acc out v ok x hx
    simp only [evalTest, Except.ok.injEq, Prod.mk.injEq] at ok
    rw [← ok.2]
    exact hx
  | outside why =>
    intro s acc out v ok
    simp only [evalTest] at ok
    cases ok

/-- A test gives the same at a store that agrees on what it reads. -/
theorem test_alike {hs : List ObjId} (t : Test) : ∀ {s u : Store} {acc out : List Access} {v : Bool},
    evalTest hs t s acc = .ok (v, out) →
    (∀ x ∈ out, u.placeExists x.place = s.placeExists x.place ∧
      ∀ q, x.place.covers q = true → u.get? q = s.get? q) →
    evalTest hs t u acc = .ok (v, out) := by
  induction t with
  | read p k ih =>
    intro s u acc out v ok same
    obtain ⟨plain, hd, h, hg, ok⟩ := test_read ok
    have here := same _ (test_grows _ ok _ (List.mem_append_right _ (List.mem_singleton_self _)))
    have ex : u.placeExists p = s.placeExists p := here.1
    have get : u.get? p = s.get? p := here.2 p (ov_covers_refl p)
    have hd' : ({ kind := .read, place := p } : Access).defined u hs = true := by
      simp only [Access.defined, Store.holds] at hd ⊢
      rw [get, ex]
      exact hd
    have hg' := get.trans hg
    have step : evalTest hs (.read p k) u acc =
        evalTest hs (k h) u (acc ++ [{ kind := .read, place := p }]) := by
      cases hr : p.root with
      | word w => exact absurd hr (plain w)
      | _ => simp only [evalTest, hr, hd', hg']
    rw [step]
    exact ih h ok same
  | result b =>
    intro s u acc out v ok _
    simp only [evalTest] at ok ⊢
    exact ok
  | outside why =>
    intro s u acc out v ok
    simp only [evalTest] at ok
    cases ok

/-- A step that tests its guard has a test that is defined. -/
theorem tested {m m' : Machine P} {s : StrandId} {st : Strand P} {o : ObjId} {hd : Atomic}
    {seen : List (Held × Nat)} {next : P} (h : stepAt c env m (.strand s) = some m') (hs : m.strand? s = some st)
    (hp : st.pending = []) (hm : st.mode = .atomic o hd seen next) (full : hd.words.length ≤ seen.length) :
    ∃ v reads, evalTest (hd.held o) (hd.test (seen.map (·.1))) m.store [] = .ok (v, reads) := by
  obtain ⟨n, es, step⟩ := stepBy_next (h : stepBy c env m s = some m')
  obtain ⟨hend, ⟨x, hx, hc⟩, hex⟩ := stepStrand_next_shape step
  obtain rfl : x = st := Option.some.inj (hx.symm.trans hs)
  cases hv : evalTest (hd.held o) (hd.test (seen.map (·.1))) m.store [] with
  | ok r => exact ⟨r.1, r.2, rfl⟩
  | error why =>
    simp only [stepStrand, hend, hs, hc, hex, hp, hm, Bool.false_eq_true, ↓reduceIte, atomicStep,
      List.getElem?_eq_none full, hv] at step
    split at step <;> cases step

/-- What a guard's test reads is the same at a machine that agrees on it. -/
theorem guard_same {m m' n : Machine P} {s : StrandId} (h : stepAt c env m (.strand s) = some m')
    (ag : ReadsAgree env m n m' s) : n.guardReads s = m.guardReads s := by
  have read := ag.guard
  unfold Machine.guardReads at read ⊢
  rw [ag.strand]
  cases hs : m.strand? s with
  | none => rfl
  | some st =>
    rw [hs] at read
    cases hp : st.pending with
    | cons p ps => cases hm : st.mode <;> simp only [hp, hm]
    | nil =>
      cases hm : st.mode with
      | atomic o hd seen next =>
        simp only [hp, hm] at read ⊢
        by_cases full : hd.words.length ≤ seen.length
        · simp only [full, ↓reduceIte] at read ⊢
          obtain ⟨v, reads, ok⟩ := tested h hs hp hm full
          rw [ok] at read ⊢
          rw [test_alike _ ok (read _ rfl).2.2]
        · simp only [full, ↓reduceIte]
      | _ => simp only [hp, hm]

/-! ## One step taken from two machines -/

/-- The step of source `a` from `m` to `m'` taken alike from `n`, to `n'`:
what `FrameRepeats` and `StepActs.stepActs_same` say of the two. The records
the step leaves of its strand are related by `E`: they are equal where the two
machines agree on all the step reads, and may differ in the ends of objects'
lives owed where the machines count an object's handles differently. -/
structure Side (E : Option (Strand P) → Option (Strand P) → Prop) (c : C) (env : Env) (a : StepSource)
    (m m' n n' : Machine P) : Prop where
  reach : Reaches c env.unordered (Machine.start c) m
  reachN : Reaches c env.unordered (Machine.start c) n
  step : stepAt c env.unordered m a = some m'
  stepN : stepAt c env.unordered n a = some n'
  before : n.strand? a.concerns = m.strand? a.concerns
  activations : ∀ act ∈ m.stepActs m' a.concerns, (act ∈ n.store.acts ↔ act ∈ m.store.acts) ∧
    ∀ name, n.store.root? (.binding act name) = m.store.root? (.binding act name) ∧
      (Root.binding act name ∈ n.endedBindings ↔ Root.binding act name ∈ m.endedBindings)
  claims : ∀ e ∈ stepEvents m m', ∀ x w, e.kind = .access x → x.place.root = .word w →
    (n.obj? w).map (·.claims) = (m.obj? w).map (·.claims)
  guard : ∀ s, a = .strand s → n.guardReads s = m.guardReads s
  acts : ∀ act, act ∈ n.stepActs n' a.concerns ↔ act ∈ m.stepActs m' a.concerns
  events : EventsAlike (stepEvents n n') (stepEvents m m')
  strand : E (n'.strand? a.concerns) (m'.strand? a.concerns)
  counts : n'.counts (m.originOf a.concerns) = m'.counts (m.originOf a.concerns)
  ended : n'.ended = m'.ended
  written : ∀ q, Wrote (stepEvents m m') q → n'.store.get? q = m'.store.get? q
  compared : ∀ act ∈ m.stepActs m' a.concerns, (act ∈ n'.store.acts ↔ act ∈ m'.store.acts) ∧
    ∀ name, n'.store.root? (.binding act name) = m'.store.root? (.binding act name) ∧
      (Root.binding act name ∈ n'.endedBindings ↔ Root.binding act name ∈ m'.endedBindings)
  created : ∀ e ∈ stepEvents m m', ∀ o, e.kind = .create o → n'.obj? o = m'.obj? o ∧ n'.walk? o = m'.walk? o
  members : ∀ y, (y ∈ m'.members → y ∈ m.members ∨ y ∈ n'.members) ∧
    (y ∈ n'.members → y ∈ n.members ∨ y ∈ m'.members)
  started : ∀ e ∈ stepEvents m m', ∀ t, e.kind = .start t → t ≠ a.concerns → n'.strand? t = m'.strand? t

theorem side (frame : FrameRepeats) {m m' n : Machine P} {a : StepSource}
    (reach : Reaches c env.unordered (Machine.start c) m) (reachN : Reaches c env.unordered (Machine.start c) n)
    (step : stepAt c env.unordered m a = some m') (agree : ReadsAgree env.unordered m n m' a.concerns) :
    ∃ n', Side Eq c env a m m' n n' := by
  obtain ⟨n', stepN, events, strand, counts, ended, written, compared, created, members, started⟩ :=
    frame C P c env m m' n a reach reachN trivial step agree
  refine ⟨n', reach, reachN, step, stepN, agree.strand, agree.activations, agree.claims, ?_,
    StepActs.stepActs_same frame reach reachN step agree stepN, events, strand, counts, ended, written, compared,
    created, members, fun e he t k _ => started e he t k⟩
  rintro s rfl
  exact guard_same step agree

namespace Side

variable {E : Option (Strand P) → Option (Strand P) → Prop}
  {m m' n n' : Machine P} {o : ObjId} {t : StrandId} {r : Root}

/-- An event of the step from `n` is alike one of the step from `m`. -/
theorem event (A : Side E c env a m m' n n') {k : EvKind} (no : ∀ rs, k ≠ .scopeEnd rs)
    (h : ∃ e ∈ stepEvents n n', e.kind = k) : ∃ e ∈ stepEvents m m', e.kind = k := by
  obtain ⟨e, he, hk⟩ := h
  obtain ⟨e', he', al⟩ := A.events.symm.mem he
  exact ⟨e', he', al.kind hk no⟩

theorem origin (A : Side E c env a m m' n n') : n.originOf a.concerns = m.originOf a.concerns := by
  unfold Machine.originOf
  rw [A.before]

theorem label (A : Side E c env a m m' n n') : (stepLabelOf n n' a).Alike (stepLabelOf m m' a) := by
  refine ⟨rfl, A.events, ?_, A.acts⟩
  cases a with
  | strand s => exact A.guard s rfl
  | host s => rfl
  | terminate => rfl

theorem starts (A : Side E c env a m m' n n') (ne : t ≠ a.concerns) (d : n'.strand? t ≠ n.strand? t) :
    ∃ e ∈ stepEvents m m', e.kind = .start t :=
  A.event (by simp) ((frameRecords C P c _ n n' a A.reachN A.stepN).1 t ne d).2

/-- A strand the step adds at either machine is one its running origin
started. -/
theorem from_origin (A : Side E c env a m m' n n') (live : a ≠ .terminate) (ne : t ≠ a.concerns)
    (d : m'.strand? t ≠ m.strand? t ∨ n'.strand? t ≠ n.strand? t) : ∃ j, t = m.originOf a.concerns ++ [j] := by
  have one : ∀ {u u' : Machine P}, Reaches c env.unordered (Machine.start c) u →
      stepAt c env.unordered u a = some u' → u'.strand? t ≠ u.strand? t →
      ∃ j, t = u.originOf a.concerns ++ [j] := by
    intro u u' reach step d
    have absent := ((frameRecords C P c _ u u' a reach step).1 t ne d).1
    cases here : u'.strand? t with
    | none => exact absurd (here.trans absent.symm) d
    | some y => exact StrandOrigins.started reach step live ne absent here
  rcases d with d | d
  · exact one A.reach A.step d
  · rw [← A.origin]
    exact one A.reachN A.stepN d

theorem record (A : Side E c env a m m' n n') : m.record = true ∧ n.record = true ∧ n'.record = true :=
  have inv := fun {u : Machine P} (h : Reaches c env.unordered (Machine.start c) u) =>
    (FrameStep.inv_reaches h (FrameStep.inv_start c)).record
  ⟨inv A.reach, inv A.reachN, inv (A.reachN.tail A.stepN)⟩

theorem creates (A : Side E c env a m m' n n')
    (new : (n.obj? o = none ∧ n'.obj? o ≠ none) ∨ n'.walk? o ≠ n.walk? o) :
    ∃ e ∈ stepEvents m m', e.kind = .create o :=
  A.event (by simp) (ObjectBirths.created A.record.2.1 A.stepN new)

/-- An object that `m` does not have changes over the step from `n` only
where the step creates it, given that the step uses none that `n` has. -/
theorem creates_only (A : Side E c env a m m' n n') (absent : m.obj? o = none)
    (unused : n.obj? o ≠ none → ∀ e ∈ stepEvents m m', ∀ u, e.kind.objectUse ≠ some (o, u))
    (d : n'.obj? o ≠ n.obj? o) : ∃ e ∈ stepEvents m m', e.kind = .create o := by
  cases here : n.obj? o with
  | none => exact A.creates (.inl ⟨here, fun h => d (h.trans here.symm)⟩)
  | some v =>
    exfalso
    have unused := unused (by rw [here]; simp)
    obtain ⟨e, he, mem⟩ := (frameRecords C P c _ n n' a A.reachN A.stepN).2.1 o d
    obtain ⟨e', he', al⟩ := A.events.symm.mem he
    unfold Event.objects at mem
    rcases List.mem_append.mp mem with mem | mem
    · split at mem
      · rename_i x u hu
        rw [← List.mem_singleton.mp mem] at hu
        have same : e'.kind.objectUse = some (o, u) := by
          rcases al with rfl | ⟨_, _, _, k, _⟩
          · exact hu
          · rw [k] at hu
            cases hu
        exact unused e' he' u same
      · cases mem
    · split at mem
      · rename_i x hx
        split at mem
        · rename_i w hw
          rw [← List.mem_singleton.mp mem] at hw
          have := A.claims e' he' x o (al.kind hx (by simp)) hw
          rw [here, absent] at this
          cases this
        · cases mem
      · cases mem

theorem scope (A : Side E c env a m m' n n') (no : ∀ act name, r = .binding act name → act ∉ m.stepActs m' a.concerns) :
    r ∈ n'.endedBindings ↔ (stepEvents m m').foldl (outAfter r) (r ∈ n.endedBindings) := by
  rw [← alike_fold outAfter_alike A.events]
  exact scopes A.reachN A.stepN fun act name e h => no act name e ((A.acts act).mp h)

theorem keeps (A : Side E c env a m m' n n') {y : StrandId × MemberKey} :
    (y ∈ m.members → y ∈ m'.members) ∧ (y ∈ n.members → y ∈ n'.members) :=
  ⟨(frameRecords C P c _ m m' a A.reach A.step).2.2.2 y, (frameRecords C P c _ n n' a A.reachN A.stepN).2.2.2 y⟩

end Side

/-! ## The two steps in either order -/

/-- A part of the machine that each step changes only where its condition
holds, and then to what the step gives it from either machine, is the same
in either order. -/
theorem square {α : Type} {x xa xb xab xba : α} {A B : Prop}
    (a₁ : xa ≠ x → A) (a₂ : xba ≠ xb → A) (a₃ : A → xba = xa)
    (b₁ : xb ≠ x → B) (b₂ : xab ≠ xa → B) (b₃ : B → xab = xb)
    (both : A → B → xab = xba) : xab = xba := by
  have stay : ∀ {u v : α} {Q : Prop}, (u ≠ v → Q) → ¬ Q → u = v :=
    fun h no => Classical.byContradiction fun d => no (h d)
  by_cases hA : A
  · by_cases hB : B
    · exact both hA hB
    · exact (stay b₂ hB).trans (a₃ hA).symm
  · by_cases hB : B
    · exact (b₃ hB).trans (stay a₂ hA).symm
    · exact (stay b₂ hB).trans ((stay a₁ hA).trans ((stay b₁ hB).symm.trans (stay a₂ hA).symm))

variable {E : Option (Strand P) → Option (Strand P) → Prop} {mba : Machine P}

/-- Two steps that write no place both, and neither of which names a binding
of an activation the other compares, leave one store in either order. -/
theorem sameStore (A : Side E c env a m ma mb mba) (B : Side E c env b m mb ma mab)
    (apart : ∀ e ∈ stepEvents m ma, ∀ e' ∈ stepEvents m mb, ∀ (x y : Access),
      e.kind = .access x → e'.kind = .access y → x.overlaps y = true → x.writes = false ∧ y.writes = false)
    (spB : (stepLabelOf m mb b).Spares (stepLabelOf m ma a))
    (spA : (stepLabelOf m ma a).Spares (stepLabelOf m mb b)) : SameStore mab.store mba.store := by
  have r := A.reach
  have reachA := B.reachN
  have reachB := A.reachN
  have ha := A.step
  have hb := B.step
  have hab := B.stepN
  have hba := A.stepN
  have ea := A.events
  have eb := B.events
  have wa := A.written
  have wb := B.written
  have actsA := fun act => (A.acts act).mp
  have actsB := fun act => (B.acts act).mp
  refine fun root => ?_
  by_cases hA : ∃ act name, root = .binding act name ∧ act ∈ m.stepActs ma a.concerns
  · obtain ⟨act, name, rfl, hA⟩ := hA
    rw [((A.compared act hA).2 name).1]
    by_cases hB : act ∈ m.stepActs mb b.concerns
    · rw [((B.compared act hB).2 name).1, ((A.activations act hA).2 name).1, ((B.activations act hB).2 name).1]
    · exact kept reachA hab eb actsB spB hA hB
  by_cases hB : ∃ act name, root = .binding act name ∧ act ∈ m.stepActs mb b.concerns
  · obtain ⟨act, name, rfl, hB⟩ := hB
    rw [((B.compared act hB).2 name).1]
    exact (kept reachB hba ea actsA spA hB fun h => hA ⟨act, name, rfl, h⟩).symm
  show mab.store.get? ⟨root, []⟩ = mba.store.get? ⟨root, []⟩
  refine PlaceFrame.lookup_of_shapes fun q hq => ?_
  have hr : q.root = root := (ov_covers_iff.mp hq).1
  have same : ∀ {x y : Machine P} {s : StrandId}, (∀ act name, q.root = .binding act name → act ∉ x.stepActs y s) →
      ∀ act name, q.root = .binding act name → (act ∈ x.store.acts ↔ act ∈ y.store.acts) :=
    fun no act name e => Classical.byContradiction fun d => no act name e (stepActs_of_changed d)
  have noA : ∀ act name, q.root = .binding act name → act ∉ m.stepActs ma a.concerns :=
    fun act name e h => hA ⟨act, name, hr ▸ e, h⟩
  have noB : ∀ act name, q.root = .binding act name → act ∉ m.stepActs mb b.concerns :=
    fun act name e h => hB ⟨act, name, hr ▸ e, h⟩
  have shape : ∀ {s t : Store}, s.observe q = t.observe q → (s.get? q).map Held.shape = (t.get? q).map Held.shape :=
    fun h => congrArg Prod.snd h
  have after_b : ¬ Wrote (stepEvents m mb) q → ma.store.observe q = mab.store.observe q := fun no =>
    observes reachA hab (fun w => no (w.alike eb.symm)) (same fun act name e h => noB act name e (actsB act h))
  have after_a : ¬ Wrote (stepEvents m ma) q → mb.store.observe q = mba.store.observe q := fun no =>
    observes reachB hba (fun w => no (w.alike ea.symm)) (same fun act name e h => noA act name e (actsA act h))
  by_cases wA : Wrote (stepEvents m ma) q
  · have nB : ¬ Wrote (stepEvents m mb) q := by
      rintro ⟨e', he', y, k', _, cy⟩
      obtain ⟨e, he, x, k, wx, cx⟩ := wA
      cases ov : x.place.overlaps y.place with
      | true =>
        have := (apart e he e' he' x y k k' ov).1
        rw [wx] at this
        cases this
      | false =>
        have := ov_apart_of_covers ov cx cy
        rw [overlaps_self] at this
        cases this
    rw [wa q wA]
    exact (shape (after_b nB)).symm
  by_cases wB : Wrote (stepEvents m mb) q
  · rw [wb q wB]
    exact shape (after_a wA)
  exact shape ((after_b wB).symm.trans (((observes r ha wA (same noA)).symm.trans
    (observes r hb wB (same noB))).trans (after_a wA)))

theorem acts (A : Side E c env a m ma mb mba) (B : Side E c env b m mb ma mab) (act : ActId) :
    act ∈ mab.store.acts ↔ act ∈ mba.store.acts := by
  have changed : ∀ {u u' : Machine P} {s : StrandId}, (act ∈ u'.store.acts) ≠ (act ∈ u.store.acts) →
      act ∈ u.stepActs u' s := fun d => stepActs_of_changed fun i => d (propext i.symm)
  refine iff_of_eq (square (x := act ∈ m.store.acts) (A := act ∈ m.stepActs ma a.concerns)
    (B := act ∈ m.stepActs mb b.concerns) changed (fun d => (A.acts act).mp (changed d))
    (fun h => propext (A.compared act h).1) changed (fun d => (B.acts act).mp (changed d))
    (fun h => propext (B.compared act h).1) fun hA hB => propext ?_)
  rw [(A.compared act hA).1, (B.compared act hB).1, (A.activations act hA).1, (B.activations act hB).1]

theorem strands (A : Side E c env a m ma mb mba) (B : Side E c env b m mb ma mab)
    (refl : ∀ x, E x x) (symm : ∀ x y, E x y → E y x) (ne : a.concerns ≠ b.concerns)
    (spB : (stepLabelOf m mb b).Spares (stepLabelOf m ma a))
    (spA : (stepLabelOf m ma a).Spares (stepLabelOf m mb b)) (la : a ≠ .terminate) (lb : b ≠ .terminate)
    (origins : m.originOf a.concerns ≠ m.originOf b.concerns) (t : StrandId) :
    E (mab.strand? t) (mba.strand? t) := by
  by_cases ta : t = a.concerns
  · have same : mab.strand? a.concerns = ma.strand? a.concerns := by
      exact Classical.byContradiction fun d =>
        have ⟨e, he, k⟩ := B.starts ne d
        (spB.2 e he).1 k
    rw [ta, same]
    exact symm _ _ A.strand
  by_cases tb : t = b.concerns
  · have same : mba.strand? b.concerns = mb.strand? b.concerns :=
      Classical.byContradiction fun d =>
        have ⟨e, he, k⟩ := A.starts (Ne.symm ne) d
        (spA.2 e he).1 k
    rw [tb, same]
    exact B.strand
  suffices same : mab.strand? t = mba.strand? t by
    rw [same]
    exact refl _
  refine square (x := m.strand? t) (A := ma.strand? t ≠ m.strand? t ∨ mba.strand? t ≠ mb.strand? t)
    (B := mb.strand? t ≠ m.strand? t ∨ mab.strand? t ≠ ma.strand? t) .inl .inr ?_ .inl .inr ?_ fun hA hB => ?_
  · intro d
    obtain ⟨e, he, k⟩ : ∃ e ∈ stepEvents m ma, e.kind = .start t :=
      d.elim (fun d => ((frameRecords C P c _ m ma a A.reach A.step).1 t ta d).2) (A.starts ta)
    exact A.started e he t k ta
  · intro d
    obtain ⟨e, he, k⟩ : ∃ e ∈ stepEvents m mb, e.kind = .start t :=
      d.elim (fun d => ((frameRecords C P c _ m mb b B.reach B.step).1 t tb d).2) (B.starts tb)
    exact B.started e he t k tb
  · obtain ⟨i, e⟩ := A.from_origin la ta hA
    obtain ⟨j, e'⟩ := B.from_origin lb tb hB
    exact absurd (Lineage.sameEdge (e.symm.trans e')).1 origins

section Objects

variable (A : Side E c env a m ma mb mba) (B : Side E c env b m mb ma mab)
  (use : ∀ e ∈ stepEvents m ma, ∀ e' ∈ stepEvents m mb, ∀ (o : ObjId) (u u' : Bool),
    e.kind.objectUse = some (o, u) → e'.kind.objectUse = some (o, u') → e.kind ≠ .create o ∧ e'.kind ≠ .create o)
include A B use

omit [Code C P] A B in
theorem created_apart {o : ObjId} (h : ∃ e ∈ stepEvents m ma, e.kind = .create o)
    (h' : ∃ e ∈ stepEvents m mb, e.kind = .create o) : False := by
  obtain ⟨e, he, k⟩ := h
  obtain ⟨e', he', k'⟩ := h'
  exact (use e he e' he' o false false (by rw [k]; rfl) (by rw [k']; rfl)).1 k

theorem walks (o : ObjId) : mab.walk? o = mba.walk? o :=
  square (x := m.walk? o) (A := ∃ e ∈ stepEvents m ma, e.kind = .create o)
    (B := ∃ e ∈ stepEvents m mb, e.kind = .create o)
    (fun d => ObjectBirths.created A.record.1 A.step (.inr d)) (fun d => A.creates (.inr d))
    (fun ⟨e, he, k⟩ => (A.created e he o k).2)
    (fun d => ObjectBirths.created B.record.1 B.step (.inr d)) (fun d => B.creates (.inr d))
    (fun ⟨e, he, k⟩ => (B.created e he o k).2) fun hA hB => (created_apart use hA hB).elim

theorem objects (old : ∀ o ob, m.obj? o = some ob →
      (stepEvents m mb).foldl (Obj.after o) ((stepEvents m ma).foldl (Obj.after o) ob) =
        (stepEvents m ma).foldl (Obj.after o) ((stepEvents m mb).foldl (Obj.after o) ob)) (o : ObjId) :
    mab.obj? o = mba.obj? o := by
  cases ho : m.obj? o with
  | some ob =>
    have ea := ((frameFromEvents C P c _ m ma a A.reach A.step).1 o ob ho).1
    have eb := ((frameFromEvents C P c _ m mb b B.reach B.step).1 o ob ho).1
    rw [((frameFromEvents C P c _ ma mab b B.reachN B.stepN).1 o _ ea).1,
      ((frameFromEvents C P c _ mb mba a A.reachN A.stepN).1 o _ eb).1, alike_fold after_alike B.events,
      alike_fold after_alike A.events]
    exact congrArg some (old o ob ho)
  | none =>
    have madeA : ma.obj? o ≠ none → ∃ e ∈ stepEvents m ma, e.kind = .create o :=
      fun d => ObjectBirths.created A.record.1 A.step (.inl ⟨ho, d⟩)
    have madeB : mb.obj? o ≠ none → ∃ e ∈ stepEvents m mb, e.kind = .create o :=
      fun d => ObjectBirths.created B.record.1 B.step (.inl ⟨ho, d⟩)
    refine square (x := m.obj? o) (A := ∃ e ∈ stepEvents m ma, e.kind = .create o)
      (B := ∃ e ∈ stepEvents m mb, e.kind = .create o) (fun d => madeA (by rwa [ho] at d))
      (A.creates_only ho fun here e he u k => ?_) (fun ⟨e, he, k⟩ => (A.created e he o k).1)
      (fun d => madeB (by rwa [ho] at d)) (B.creates_only ho fun here e he u k => ?_)
      (fun ⟨e, he, k⟩ => (B.created e he o k).1) fun hA hB => (created_apart use hA hB).elim
    · obtain ⟨e', he', k'⟩ := madeB here
      exact (use e he e' he' o u false k (by rw [k']; rfl)).2 k'
    · obtain ⟨e', he', k'⟩ := madeA here
      exact (use e' he' e he o false u (by rw [k']; rfl) k).1 k'

end Objects

theorem bindingEnds (A : Side E c env a m ma mb mba) (B : Side E c env b m mb ma mab)
    (spB : (stepLabelOf m mb b).Spares (stepLabelOf m ma a))
    (spA : (stepLabelOf m ma a).Spares (stepLabelOf m mb b)) (r : Root) :
    r ∈ mab.endedBindings ↔ r ∈ mba.endedBindings := by
  by_cases hA : ∃ act name, r = .binding act name ∧ act ∈ m.stepActs ma a.concerns
  · obtain ⟨act, name, rfl, hA⟩ := hA
    rw [((A.compared act hA).2 name).2]
    by_cases hB : act ∈ m.stepActs mb b.concerns
    · rw [((B.compared act hB).2 name).2, ((A.activations act hA).2 name).2,
        ((B.activations act hB).2 name).2]
    · rw [B.scope (fun act' name' e h => hB (by cases e; exact h)),
        unnamed (es := stepEvents m mb) fun e he => (spB.2 e he).2.2.2.2.1 act hA name]
  by_cases hB : ∃ act name, r = .binding act name ∧ act ∈ m.stepActs mb b.concerns
  · obtain ⟨act, name, rfl, hB⟩ := hB
    rw [((B.compared act hB).2 name).2,
      A.scope (fun act' name' e h => hA ⟨act', name', e, h⟩),
      unnamed (es := stepEvents m ma) fun e he => (spA.2 e he).2.2.2.2.1 act hB name]
  have noA := fun act name e h => hA ⟨act, name, e, h⟩
  have noB := fun act name e h => hB ⟨act, name, e, h⟩
  rw [B.scope noB, A.scope noA, propext (scopes A.reach A.step noA), propext (scopes B.reach B.step noB)]
  refine iff_of_eq (folds (fun e he e' he' x => outAfter_comm ?_ ?_ x) _)
  · rintro ⟨⟨rs, k, mem, _⟩, n⟩
    exact (spB.2 e' he').2.2.2.2.2 e he rs k r mem n
  · rintro ⟨⟨rs, k, mem, _⟩, n⟩
    exact (spA.2 e he).2.2.2.2.2 e' he' rs k r mem n

def windowAfter (keys : List (ActId × Place)) (e : Event) :=
  Machine.noteMemberWindow keys e.kind

private theorem windowAfter_alike (keys : List (ActId × Place)) (e e' : Event)
    (h : Event.Alike e e') : windowAfter keys e = windowAfter keys e' := by
  rcases h with rfl | ⟨rs, rs', k, k', _⟩
  · rfl
  · unfold windowAfter
    rw [k, k']
    rfl

private theorem windowsOfStep {x y : Machine P} {src : StepSource}
    (reach : Reaches c env (Machine.start c) x) (step : stepAt c env x src = some y) :
    y.memberWindows = (stepEvents x y).foldl windowAfter x.memberWindows := by
  rw [(stepTold reach step).windows, List.foldl_map]
  rfl

/-- Reduce the two executions to pairs of actual window boundaries.
Scope permutations and all other events leave this calculation unchanged. -/
theorem memberWindows_of_pairs (A : Side E c env a m ma mb mba) (B : Side E c env b m mb ma mab)
    (pairs : ∀ e ∈ stepEvents m ma, ∀ e' ∈ stepEvents m mb, ∀ u v,
      e.kind = .window u → e'.kind = .window v → ∀ keys,
      Machine.noteMemberWindow (Machine.noteMemberWindow keys (.window u)) (.window v) =
        Machine.noteMemberWindow (Machine.noteMemberWindow keys (.window v)) (.window u)) :
    mab.memberWindows = mba.memberWindows := by
  rw [windowsOfStep B.reachN B.stepN, windowsOfStep A.reachN A.stepN,
      windowsOfStep A.reach A.step, windowsOfStep B.reach B.step,
      alike_fold windowAfter_alike B.events, alike_fold windowAfter_alike A.events]
  apply folds
  intro e he e' he' keys
  unfold windowAfter
  cases k : e.kind <;> try rfl
  cases k' : e'.kind <;> try rfl
  exact pairs e he e' he' _ _ k k' keys

/-- A returning caller cannot also be suspended above a notifying member.
Only the launch and return relation is needed here, even for two notices
of the same physical base. -/
theorem memberWindows_of_waiting (A : Side E c env a m ma mb mba) (B : Side E c env b m mb ma mab)
    (apart : ∀ e ∈ stepEvents m ma, ∀ e' ∈ stepEvents m mb, ∀ u v : WindowBoundary,
      e.kind = .window u → e'.kind = .window v →
        (v.delivered = true → v.caller ∉ u.receivers) ∧
        (u.delivered = true → u.caller ∉ v.receivers)) :
    mab.memberWindows = mba.memberWindows := by
  apply memberWindows_of_pairs A B
  intro e he e' he' u v hu hv
  obtain ⟨uv, vu⟩ := apart e he e' he' u v hu hv
  exact Machine.Notices.exchange_of_waiting u v uv vu

/-- At a serial launch the suspended caller remains on the same strand.
At a taken launch its strand is joining. This distinction is needed even
when several consecutive launches use different execution orders. -/
def WindowFrames (m n : Machine P) (s : StrandId) : Prop :=
  ∀ e ∈ stepEvents m n, ∀ b, e.kind = .window b →
    WindowLocated m s (.window b)

theorem stepWindowFrames {x y : Machine P} {src : StepSource}
    (reach : Reaches c env (Machine.start c) x) (step : stepAt c env x src = some y) :
    WindowFrames x y src.concerns := by
  intro e he b hb
  have h := (stepTold reach step).located e.kind (List.mem_map_of_mem he)
  rw [hb] at h
  exact h

theorem waitingNotDelivered {x y : Machine P} {s t : StrandId}
    (reach : Reaches c env (Machine.start c) m) (ne : s ≠ t)
    (notifying : WindowFrames m x s) (returning : WindowFrames m y t)
    {e e' : Event} {u v : WindowBoundary}
    (he : e ∈ stepEvents m x) (hu : e.kind = .window u)
    (he' : e' ∈ stepEvents m y) (hv : e'.kind = .window v)
    (delivered : v.delivered = true) : v.caller ∉ u.receivers := by
  intro mem
  obtain ⟨z, parent, hp, frame, serial | ⟨ids, cells, next, joining⟩⟩ :=
    (notifying e he u hu).2 _ mem
  all_goals
    obtain ⟨runner, hr, mode, caller⟩ := (returning e' he' v hv).1 delivered
    have first := (StrandOrigins.everyone reach z parent hp).owner v.caller
      (List.mem_append_left _ frame)
    have second := (StrandOrigins.everyone reach t runner hr).owner v.caller
      (List.mem_append_left _ caller)
    have eq : z = t := first.unique second ⟨parent, hp⟩ ⟨runner, hr⟩
  · exact ne (serial.symm.trans eq)
  · subst z
    cases Option.some.inj (hp.symm.trans hr)
    rw [joining] at mode
    cases mode

theorem memberWindows_of_frames (A : Side E c env a m ma mb mba) (B : Side E c env b m mb ma mab)
    (ne : a.concerns ≠ b.concerns) (left : WindowFrames m ma a.concerns)
    (right : WindowFrames m mb b.concerns) : mab.memberWindows = mba.memberWindows := by
  apply memberWindows_of_waiting A B
  intro e he e' he' u v hu hv
  exact ⟨waitingNotDelivered A.reach ne left right he hu he' hv,
    waitingNotDelivered B.reach ne.symm right left he' hv he hu⟩

theorem counts (A : Side E c env a m ma mb mba) (B : Side E c env b m mb ma mab)
    (origins : m.originOf a.concerns ≠ m.originOf b.concerns) (o : StrandId) : mab.counts o = mba.counts o := by
  have fa := (frameRecords C P c _ m ma a A.reach A.step).2.2.1
  have fb := (frameRecords C P c _ m mb b B.reach B.step).2.2.1
  have fba := (frameRecords C P c _ mb mba a A.reachN A.stepN).2.2.1
  have fab := (frameRecords C P c _ ma mab b B.reachN B.stepN).2.2.1
  rw [A.origin] at fba
  rw [B.origin] at fab
  by_cases oa : o = m.originOf a.concerns
  · rw [oa, A.counts]
    exact fab _ origins
  by_cases ob : o = m.originOf b.concerns
  · rw [ob, B.counts]
    exact (fba _ (Ne.symm origins)).symm
  rw [fab o ob, fa o oa, fba o oa, fb o ob]

theorem members (A : Side E c env a m ma mb mba) (B : Side E c env b m mb ma mab) {y : StrandId × MemberKey}
    (h : y ∈ mab.members) : y ∈ mba.members := by
  rcases (B.members y).2 h with h | h
  · rcases (A.members y).1 h with h | h
    · exact A.keeps.2 (B.keeps.1 h)
    · exact h
  · exact A.keeps.2 h

theorem histories (stay : EventsStayWithTheirStrand) (A : Side E c env a m ma mb mba) (B : Side E c env b m mb ma mab)
    (ne : a.concerns ≠ b.concerns) (s : StrandId) :
    EventsAlike (strandEvents mab.trace s) (strandEvents mba.trace s) := by
  have still : ∀ {u u' : Machine P} {d : StepSource}, stepAt c env.unordered u d = some u' →
      StepSource.strand s ≠ d → strandEvents u'.trace s = strandEvents u.trace s :=
    fun h => (stay C P c _ _ _ _ s h).2
  have grown : ∀ {u u' : Machine P} {d : StepSource}, Reaches c env.unordered (Machine.start c) u →
      stepAt c env.unordered u d = some u' →
      strandEvents u'.trace s = strandEvents u.trace s ++ (stepEvents u u').filter (·.source == .strand s) := by
    intro u u' d reach h
    unfold strandEvents
    rw [traced reach h, List.filter_append]
  have own : ∀ {l l' : List Event}, EventsAlike l l' →
      EventsAlike (l.filter (·.source == .strand s)) (l'.filter (·.source == .strand s)) :=
    alike_filter fun h => by
      rw [key_same Event.source (fun e rs k => by simp [Event.source, k]) h]
  by_cases ha : StepSource.strand s = a
  · have hb : StepSource.strand s ≠ b := fun h => ne (by rw [← ha, ← h])
    rw [still B.stepN hb, grown A.reach A.step, grown A.reachN A.stepN, still B.step hb]
    exact FrameReads.alike_append (.refl _) (own A.events.symm)
  by_cases hb : StepSource.strand s = b
  · rw [grown B.reachN B.stepN, still A.step ha, still A.stepN ha, grown B.reach B.step]
    exact FrameReads.alike_append (.refl _) (own B.events)
  · rw [still B.stepN hb, still A.step ha, still A.stepN ha, still B.step hb]
    exact .refl _

/-- Two machines alike (`Machine.Alike`) but that the records of each strand
are related by `E`. -/
structure AlikeBut (E : Option (Strand P) → Option (Strand P) → Prop) (m n : Machine P) : Prop where
  store : SameStore m.store n.store
  acts : ∀ a, a ∈ m.store.acts ↔ a ∈ n.store.acts
  bindingEnds : ∀ r, r ∈ m.endedBindings ↔ r ∈ n.endedBindings
  memberWindows : m.memberWindows = n.memberWindows
  objects : ∀ o, m.obj? o = n.obj? o
  walks : ∀ o, m.walk? o = n.walk? o
  strands : ∀ s, E (m.strand? s) (n.strand? s)
  counts : ∀ o, m.counts o = n.counts o
  members : ∀ x, x ∈ m.members ↔ x ∈ n.members
  record : m.record = n.record
  ended : m.ended = n.ended
  shared : m.shared = n.shared
  hostDone : m.hostDone = n.hostDone
  ends : m.ends = n.ends
  events : ∀ s, EventsAlike (strandEvents m.trace s) (strandEvents n.trace s)

/-- Two steps of one machine, each taken alike after the other, that write no
place both, neither of which creates an object the other uses, that change the
objects there are to one record in either order and that spare each other
(`StepLabel.Spares`), lead to alike machines in either order. -/
theorem closes (stay : EventsStayWithTheirStrand) (A : Side E c env a m ma mb mba) (B : Side E c env b m mb ma mab)
    (refl : ∀ x, E x x) (symm : ∀ x y, E x y → E y x) (ne : a.concerns ≠ b.concerns)
    (apart : ∀ e ∈ stepEvents m ma, ∀ e' ∈ stepEvents m mb, ∀ (x y : Access),
      e.kind = .access x → e'.kind = .access y → x.overlaps y = true → x.writes = false ∧ y.writes = false)
    (use : ∀ e ∈ stepEvents m ma, ∀ e' ∈ stepEvents m mb, ∀ (o : ObjId) (u u' : Bool),
      e.kind.objectUse = some (o, u) → e'.kind.objectUse = some (o, u') → e.kind ≠ .create o ∧ e'.kind ≠ .create o)
    (old : ∀ o ob, m.obj? o = some ob →
      (stepEvents m mb).foldl (Obj.after o) ((stepEvents m ma).foldl (Obj.after o) ob) =
        (stepEvents m ma).foldl (Obj.after o) ((stepEvents m mb).foldl (Obj.after o) ob))
    (spB : (stepLabelOf m mb b).Spares (stepLabelOf m ma a))
    (spA : (stepLabelOf m ma a).Spares (stepLabelOf m mb b)) : AlikeBut E mab mba := by
  have r := A.reach
  have ha := A.step
  have hb := B.step
  have la : a ≠ .terminate := by
    rintro rfl
    exact stops ha (going B.stepN)
  have lb : b ≠ .terminate := by
    rintro rfl
    exact stops hb (going A.stepN)
  have there : ∀ {s : StepSource} {n : Machine P}, stepAt c env.unordered m s = some n → s ≠ .terminate →
      ∃ x, m.strand? s.concerns = some x := by
    intro s n h live
    obtain ⟨x, _, hx, _⟩ := (StrandOrigins.moved (FrameStep.inv_reaches r (FrameStep.inv_start c))
      (StrandOrigins.everyone r) h).resolve_left live
    exact ⟨x, hx⟩
  obtain ⟨x, hx⟩ := there ha la
  obtain ⟨y, hy⟩ := there hb lb
  have origins : m.originOf a.concerns ≠ m.originOf b.concerns :=
    fun one => ne (StrandOrigins.runningApart r hx hy one)
  have ca := stepCountsFromEvents C P c _ m ma a A.reach A.step
  have cb := stepCountsFromEvents C P c _ m mb b B.reach B.step
  have cba := stepCountsFromEvents C P c _ mb mba a A.reachN A.stepN
  have cab := stepCountsFromEvents C P c _ ma mab b B.reachN B.stepN
  have total : ∀ {p : Event → Bool},
      (∀ (e : Event) (rs : List Root), e.kind = .scopeEnd rs → p { e with kind := .scopeEnd [] } = p e) →
      (stepEvents mb mba).countP p = (stepEvents m ma).countP p ∧
        (stepEvents ma mab).countP p = (stepEvents m mb).countP p :=
    fun keep => ⟨alike_count (key_same _ keep) A.events, alike_count (key_same _ keep) B.events⟩
  have ts := total (p := Event.shared) fun e rs k => by simp [Event.shared, k]
  have th := total (p := Event.host) fun e rs k => by simp [Event.host, k]
  have te := total (p := Event.ending) fun e rs k => by simp [Event.ending, k]
  exact {
    store := sameStore A B apart spB spA
    acts := acts A B
    bindingEnds := bindingEnds A B spB spA
    memberWindows := memberWindows_of_frames A B ne
      (stepWindowFrames A.reach A.step) (stepWindowFrames B.reach B.step)
    objects := objects A B use old
    walks := walks A B use
    strands := strands A B refl symm ne spB spA la lb origins
    counts := counts A B origins
    members := fun _ => ⟨members A B, members B A⟩
    record := B.record.2.2.trans A.record.2.2.symm
    ended := (B.ended.trans (going A.stepN)).trans (A.ended.trans (going B.stepN)).symm
    shared := by omega
    hostDone := by omega
    ends := by omega
    events := histories stay A B ne }

/-- Two steps of one machine that do not depend on each other, each of which
reads alike after the other, are taken in either order, each with a label
alike its own, to alike machines. -/
theorem commute (frame : FrameRepeats) (stay : EventsStayWithTheirStrand)
    (r : Reaches c env.unordered (Machine.start c) m)
    (ha : stepAt c env.unordered m a = some ma) (hb : stepAt c env.unordered m b = some mb)
    (ind : (stepLabelOf m ma a).Independent (stepLabelOf m mb b))
    (ra : ReadsAgree env.unordered m mb ma a.concerns) (rb : ReadsAgree env.unordered m ma mb b.concerns) :
    ∃ mab mba, stepAt c env.unordered ma b = some mab ∧ stepAt c env.unordered mb a = some mba ∧
      (stepLabelOf ma mab b).Alike (stepLabelOf m mb b) ∧ (stepLabelOf mb mba a).Alike (stepLabelOf m ma a) ∧
      Machine.Alike mab mba := by
  obtain ⟨mba, A⟩ := side frame r (r.tail hb) ha ra
  obtain ⟨mab, B⟩ := side frame r (r.tail ha) hb rb
  obtain ⟨ne, places, use, spB, spA, _⟩ := ind
  have al := closes stay A B (fun _ => rfl) (fun _ _ h => h.symm) ne places
    (fun e he e' he' o u u' k k' => by
      obtain ⟨rfl, rfl⟩ := use e he e' he' o u u' k k'
      constructor
      · intro q
        rw [q] at k
        exact absurd k (by simp [EvKind.objectUse])
      · intro q
        rw [q] at k'
        exact absurd k' (by simp [EvKind.objectUse]))
    (fun o ob _ => folds (fun e he e' he' x => after_comm (use e he e' he' o) x) ob) spB spA
  exact ⟨mab, mba, B.stepN, A.stepN, B.label, A.label,
    ⟨al.store, al.acts, al.bindingEnds, al.memberWindows, al.objects, al.walks, al.strands, al.counts, al.members, al.record,
      al.ended, al.shared, al.hostDone, al.ends, al.events⟩⟩

end Kernel.StepSquare
