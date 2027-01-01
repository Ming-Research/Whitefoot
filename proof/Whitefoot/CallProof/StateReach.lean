module

public import Whitefoot.CallProof.StepValues

/-! # What an activation reaches of the states of objects outside it

A row uses the state of an object that an atomic statement of its own frame
opened, or one under a place that a reference held by a binding of its frame
selects (`RowsTakeStates`). It names no state otherwise: a member's copy is a
binding, a creation makes the state it writes, and a release that the machine
owes is of an object with no handle left. From this one step, `borrowed` gives
each access of an installed member in the state of an object it was passed the
binding that borrowed the place as the member began.

Nothing here formalizes a sentence of the specification: it is proof machinery
for the operands of installed members.
-/

@[expose] public section


namespace Kernel.CallProof.InputReach

variable {T C P : Type} [Code C P] {c : C} {env : Env} {r : Realization T P} {ms : Nat → Machine P}
  {j p t : Nat} {A : ActId}

/-! ## The one step -/

/-- An atomic statement of frame `f` has opened the state of object `o`: one of
the frame's bindings for it refers to the state in the store of machine `m`, or
in one that the frame's row leaves. -/
def OpensHere (c : C) (r : Realization T P) (m : Machine P) (st : Strand P) (f : Frame P) (o : ObjId) : Prop :=
  ∃ fn i S, r.site f.point = some (fn, i) ∧ (S = m.store ∨ ∃ n, rowStoreBefore c m st f n = some S) ∧
    OpensState (r.states fn i).openedNames S f.act o

/-- A reference that a binding of activation `a` holds names a place over `q`. -/
def HeldBy (s : Store) (a : ActId) (q : Place) : Prop :=
  ∃ name h, s.root? (.binding a name) = some h ∧ ∃ z ∈ h.places, z.covers q = true

/-- Where frame `f` takes a place in the state of an object from. A place with
another root is no concern here. -/
def TakesState (c : C) (r : Realization T P) (m : Machine P) (st : Strand P) (f : Frame P) (q : Place) : Prop :=
  ∀ o, q.root = .state o → OpensHere c r m st f o ∨ HeldBy m.store f.act q

/-- **One step.** Each step the execution reaching `m` took uses a state that
its frame opened, or one under a place that a reference held by a binding of
its frame selects [REF-1, SHARE-2]. A row checks the places `RowSources` does:
its accesses, the places a reference it writes selects, those its control names
and the sources of the values it passes on. A reference that it stores in
another activation's binding names a state only under a place that activation
holds [REF-3]. The test of a guard checks its reads. -/
def RowsTakeStates (c : C) (env : Env) (r : Realization T P) (m : Machine P) : Prop :=
  (∀ (m₀ : Machine P) (st : Strand P) (f : Frame P) (callers : List (Frame P)) (s' : Store)
      (evs : List RowEvent) (ctl : Control P),
    StepTaken c env m m₀ st.id → st ∈ m₀.strands → st.mode = .run → st.pending = [] → st.frames = f :: callers →
    execRow st.reach (Code.rowAt c f.point f.act) m₀.store [] = .ok s' evs ctl →
    (∀ q ∈ RowEvent.places evs ++ ctl.places ++
        ctl.passes.flatMap (Held.sources m₀.store (ctl.argumentReads m₀ f evs)), TakesState c r m₀ st f q) ∧
    ∀ a n ts b, RowEvent.refBind (.binding a n) ts b ∈ evs → a ≠ f.act → ∀ q ∈ ts ++ b.places, ∀ o,
      q.root = .state o → HeldBy m₀.store a q) ∧
  ∀ (m₀ : Machine P) (st : Strand P) (f : Frame P) (callers : List (Frame P)) (o : ObjId) (h : Atomic)
      (seen : List (Held × Nat)) (next : P) (reads : List Access),
    StepTaken c env m m₀ st.id → st ∈ m₀.strands → st.mode = .atomic o h seen next → st.pending = [] →
    st.frames = f :: callers → seen.length = h.words.length →
    evalTest (h.held o) (h.test (seen.map (·.1))) m₀.store [] = .ok (true, reads) →
    ∀ a ∈ reads, TakesState c r m₀ st f a.place

/-- It holds of the steps on the way to an earlier machine too. -/
theorem takes_before {m n : Machine P} (rows : RowsTakeStates c env r n) (path : Reaches c env m n) :
    RowsTakeStates c env r m := by
  have on : ∀ {a : Machine P} {s : StrandId}, StepTaken c env m a s → StepTaken c env n a s :=
    fun ⟨reach, b, step, rest⟩ => ⟨reach, b, step, reaches_append rest path⟩
  exact ⟨fun a x f fs u evs ctl taken => rows.1 a x f fs u evs ctl (on taken),
    fun a x f fs o h seen nx reads taken => rows.2 a x f fs o h seen nx reads (on taken)⟩

/-! ## Every step -/

/-- A state that an atomic statement under `A` opened before turn `p`. -/
def Opened (c : C) (env : Env) (r : Realization T P) (ms : Nat → Machine P) (p : Nat) (A : ActId) (o : ObjId) : Prop :=
  ∃ t y f, t < p ∧ y ∈ (ms t).strands ∧ f ∈ y.frames ∧ BegunFrom c env ms p A f.act ∧ OpensHere c r (ms t) y f o

/-- A state that `A` or an activation begun from it reaches was opened by one
of them, or is under a lent place. -/
def Came (c : C) (env : Env) (r : Realization T P) (ms : Nat → Machine P) (j p : Nat) (A : ActId) (q : Place) : Prop :=
  ∀ o, q.root = .state o → Opened c env r ms p A o ∨ Lent ms j p A q

theorem Came.less {z q : Place} (h : Came c env r ms j p A z) (over : z.covers q = true) :
    Came c env r ms j p A q := by
  intro o root
  exact (h o ((ov_covers_iff.mp over).1.symm.trans root)).imp id fun lent => lent.less over

/-- Each state that a reference held under `A` at turn `t` names came so. -/
def StatesHeld (c : C) (env : Env) (r : Realization T P) (ms : Nat → Machine P) (j p : Nat) (A : ActId) (t : Nat) :
    Prop :=
  ∀ b i h, BegunFrom c env ms p A b → (ms t).store.root? (.binding b i) = some h →
    ∀ q ∈ h.places, Came c env r ms j p A q

theorem StatesHeld.under (H : StatesHeld c env r ms j p A t) {a : ActId} (below : BegunFrom c env ms p A a) {q : Place}
    (held : HeldBy (ms t).store a q) : Came c env r ms j p A q := by
  obtain ⟨name, h, found, z, mem, over⟩ := held
  exact (H a name h below found z mem).less over

theorem StatesHeld.near (H : StatesHeld c env r ms j p A t) (lt : t < p) {y : Strand P} {f : Frame P}
    (hy : y ∈ (ms t).strands) (hf : f ∈ y.frames) (below : BegunFrom c env ms p A f.act) {q : Place}
    (takes : TakesState c r (ms t) y f q) : Came c env r ms j p A q := by
  intro o root
  rcases takes o root with opened | held
  · exact .inl ⟨t, y, f, lt, hy, hf, below, opened⟩
  · exact H.under below held o root

/-- A passed value names its own places, or is what a binding read whole holds. -/
theorem sources_of {s : Store} {reads : List Access} (v : Held) : v.sources s reads = v.places ∨
    ∃ z b n, v.sources s reads = [z] ∧ z.root = .binding b n ∧ s.root? (.binding b n) = some v := by
  unfold Held.sources
  cases hx : reads.find? (forwardsRead s reads v) with
  | none => exact .inl rfl
  | some a =>
    have read := List.find?_some hx
    unfold forwardsRead at read
    simp only [Bool.and_eq_true] at read
    obtain ⟨⟨⟨_, bound⟩, _⟩, eq⟩ := read
    cases hr : a.place.root with
    | binding b n => exact .inr ⟨a.place, b, n, rfl, hr, hr ▸ beq_iff_eq.mp eq⟩
    | _ => rw [hr] at bound; cases bound

theorem StatesHeld.first (run : RunTo c env ms p) {z : StrandId} {st : Strand P} {g : Frame P}
    (begins : BeginsAt c env (ms j) z st g (ms (j + 1)) A) (jp : j < p) : StatesHeld c env r ms j p A (j + 1) := by
  intro b i h below found q hq
  obtain rfl := first_holder run begins jp below found
  exact fun _ _ => .inr ⟨i, .given found hq (ov_covers_refl q)⟩

theorem StatesHeld.step (run : RunTo c env ms p) (stay : RowsStayLocalIn c env (ms p)) (copies : CopiesHoldNone ms p)
    (rows : RowsTakeStates c env r (ms p)) (after : j < t) (lt : t < p) (al : FrameStep.Allocated (ms t) A)
    (B : Holds c env ms j p A t) (H : StatesHeld c env r ms j p A t) : StatesHeld c env r ms j p A (t + 1) := by
  intro b i h below found q hq
  have ne : h.places ≠ [] := fun none_ => by rw [none_] at hq; cases hq
  have reach := run.started (Nat.le_of_lt lt)
  have rest := run.reaches lt (Nat.le_refl p)
  have w := FrameReach.struct_reaches reach
  obtain ⟨src, step⟩ := run.2 t lt
  rcases StepValues.fed stay reach step rest found ne with
    old | ⟨s, st, f, callers, s', evs, ctl, rfl, look, mode, owes, frames, row, how⟩
  · exact H b i h below old q hq
  have mem : st ∈ (ms t).strands := List.mem_of_find?_eq_some look
  have hf : f ∈ st.frames := by rw [frames]; exact List.mem_cons_self
  have id : st.id = s := Lineage.foundId look
  subst id
  have taken : StepTaken c env (ms p) (ms t) st.id := ⟨reach, _, step, rest⟩
  obtain ⟨all, other⟩ := rows.1 (ms t) st f callers s' evs ctl taken mem mode owes frames row
  rcases how with ⟨ts, rs, bound, names⟩ | ⟨passed, b', i', root, fresh⟩
  · rw [names] at hq
    by_cases same : b = f.act
    · refine H.near lt mem hf (same ▸ below) (all q ?_)
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, bound, hq⟩))
    · exact fun o root => H.under below (other b i ts rs bound same q hq o root) o root
  cases root
  -- The activation that a row passes a value to is begun by the row's frame.
  have mine : BegunFrom c env ms p A f.act := by
    rcases FrameReach.taken w.inv w.nd w.org step with ⟨_, same⟩ | ⟨x, X, new, gone, L, look', moved, _⟩
    · rw [same] at found
      exact absurd (w.inv.acts b (w.inv.bound b i (by rw [found]; rfl))) fresh
    · obtain rfl : st = x := Option.some.inj (look.symm.trans look')
      have w' := FrameReach.struct_reaches (run.started lt)
      have top : FrameReach.keys st = (f.act, f.children) :: callers.map FrameReach.key := by
        unfold FrameReach.keys
        rw [frames]
        rfl
      exact begun_running run lt al step look' moved top owes fresh (w'.inv.bound b i (by rw [found]; rfl)) below
  have source : ∀ z ∈ h.sources (ms t).store (ctl.argumentReads (ms t) f evs), z ∈ RowEvent.places evs ++ ctl.places ++
      ctl.passes.flatMap (Held.sources (ms t).store (ctl.argumentReads (ms t) f evs)) :=
    fun z hz => List.mem_append_right _ (List.mem_flatMap.mpr ⟨h, passed, hz⟩)
  rcases sources_of (s := (ms t).store) (reads := ctl.argumentReads (ms t) f evs) h with
    direct | ⟨z, d, k, whole, root, held⟩
  · exact H.near lt mem hf mine (all q (source q (by rw [direct]; exact hq)))
  · obtain ⟨_, _, _, _, near⟩ := stay.1 (ms t) st f callers s' evs ctl taken mem mode owes frames row
    have near := near z (source z (by rw [whole]; exact List.mem_singleton.mpr rfl))
    rw [Lineage.reachRedirect] at near
    rcases B.near mine (redirects_members reach st mem) near d k root with under | copy | ⟨key, via⟩
    · exact H d k h under held q hq
    · rw [root] at copy
      rw [copies t _ h lt copy held] at hq
      cases hq
    · exact fun _ _ => .inr ⟨key, .through via root after lt held hq (ov_covers_refl q)⟩

namespace Setting

variable (S : Setting c env ms j p A) (rows : RowsTakeStates c env r (ms p))
include S rows

theorem states (after : j < t) (upto : t ≤ p) : StatesHeld c env r ms j p A t := by
  obtain ⟨_, _, _, begins⟩ := S.begun
  have first : FrameStep.Allocated (ms (j + 1)) A := by
    obtain ⟨_, y, hy, mem, _⟩ := begun_fresh begins
    exact frame_allocated (S.run.started S.before) hy mem
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ t from after)
  induction k with
  | zero => exact StatesHeld.first S.run begins S.before
  | succ k ih =>
    have less : j + 1 + k < p := upto
    have since : j < j + 1 + k := Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.le_add_right _ _)
    refine StatesHeld.step S.run S.stay S.copies rows since less ?_ (S.held since (Nat.le_of_lt less))
      (ih since (Nat.le_of_lt less))
    exact allocated_along (S.run.started S.before) (S.run.reaches (Nat.le_add_right _ _) (Nat.le_of_lt less)) first

/-- Every state that a step under `A` names came so. -/
theorem stateNames : Names c env ms p A (Came c env r ms j p A) where
  mine := fun _ root _ eq => by cases root.symm.trans eq
  named := by
    intro i lt s st fr ctl mine row below z q mem over
    obtain ⟨running, store, evs, ran⟩ := row
    have reach := running.1
    have after := S.later below (Nat.le_of_lt lt) (running_allocated running)
    have H := S.states rows after (Nat.le_of_lt lt)
    obtain ⟨hy, hf⟩ := running_mem running
    rcases reached_or_member reach hy q with same | ⟨_, _, _, copy⟩
    · rw [same]
      obtain ⟨_, _, look, owes, mode, callers, frames⟩ := running
      have id : st.id = s := Lineage.foundId look
      subst id
      have all := (rows.1 _ st fr callers store evs ctl ⟨reach, _, mine, S.run.reaches lt (Nat.le_refl p)⟩ hy mode owes
        frames ran).1
      exact (H.near lt hy hf below (all z (List.mem_append_left _ (List.mem_append_right _ mem)))).less over
    · exact fun _ eq => by cases copy.symm.trans eq
  used := by
    intro i lt s st fr store evs ctl mine running ran below a mem
    have reach := running.1
    have after := S.later below (Nat.le_of_lt lt) (running_allocated running)
    have H := S.states rows after (Nat.le_of_lt lt)
    obtain ⟨hy, hf⟩ := running_mem running
    obtain ⟨_, _, look, owes, mode, callers, frames⟩ := running
    have id : st.id = s := Lineage.foundId look
    subst id
    have all := (rows.1 _ st fr callers store evs ctl ⟨reach, _, mine, S.run.reaches lt (Nat.le_refl p)⟩ hy mode owes
      frames ran).1
    exact H.near lt hy hf below (all a.place (List.mem_append_left _ (List.mem_append_left _ (accesses_places mem))))
  tested := by
    intro i lt y f rest o h seen next reads mine hy owes mode frames len ran below a mem
    have le := Nat.le_of_lt lt
    have reach := S.run.started le
    have hf : f ∈ y.frames := by rw [frames]; exact List.mem_cons_self
    have after := S.later below le (frame_allocated reach hy (head_framed frames))
    exact (S.states rows after le).near lt hy hf below (rows.2 _ y f rest o h seen next reads
      ⟨reach, _, mine, S.run.reaches lt (Nat.le_refl p)⟩ hy mode owes frames len ran a mem)

end Setting

private theorem state_of_kind {k : ObjKind} {o w : ObjId} (h : k.root o = .state w) : o = w := by
  cases k <;> cases h
  rfl

/-- **An installed member borrowed each state it was passed.** The member and
those it began opened no such state and created none, so a binding of the
member held the reference as it began. -/
theorem borrowed (S : Setting c env ms j (t + 1) A) (rows : RowsTakeStates c env r (ms (t + 1))) {n : Nat} {s : StrandId}
    {x : ActId} {a : Access} {o : ObjId} (made : MadeAt ms t n s x a) (named : ¬ OwnRelease (ms t) s a)
    (below : BegunFrom c env ms (t + 1) A x) (root : a.place.root = .state o)
    (opened : ¬ OpenedUnder c env r ms (t + 1) A t o) (created : ¬ CreatedUnder c env ms (t + 1) A t o)
    (result : ¬ InResult (ms (j + 1)) A a.place) : Lent ms j (t + 1) A a.place := by
  rcases S.accessAt (S.stateNames rows) (Nat.lt_succ_self t) made below with
    came | ⟨_, _, copy⟩ | own | ⟨_, word⟩ | release | ⟨k, w, eq, new⟩
  · rcases came o root with ⟨u, y, f, lt, hy, hf, under, fn, i, st, site, store, opens⟩ | lent
    · exact (opened ⟨u, y, f, fn, i, st, Nat.le_of_lt_succ lt, hy, hf, under, site, store, opens⟩).elim
    · exact lent
  · cases copy.symm.trans root
  · exact (result own).elim
  · cases word.symm.trans root
  · exact (named release).elim
  · cases state_of_kind (eq.symm.trans root)
    exact (created new).elim

#print axioms borrowed

end Kernel.CallProof.InputReach
