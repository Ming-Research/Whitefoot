module

public import Whitefoot.CallProof.StrandTurns
public import Whitefoot.CallProof.Standing
public import Whitefoot.ConcurrencyProof.HeldLive
public import Whitefoot.ConcurrencyProof.LateSteps
public import Whitefoot.ConcurrencyProof.MemberStands

/-! # Where a strand's later steps write and release was named by an earlier control (#2158)

A result goes to a place that the call named, a host's outcome where its call
did, a join's write where the start did, and an owed release where the exit or
the transfer did. `kept` follows these places (`Kept`) through the steps of an
execution, each with the turn at which a frame of the same activation ran the
control that named it (`NamedAt`). `result_named` says what named the
destinations of an activation that a step begins.

Nothing here formalizes a sentence of the specification: it is proof machinery
for the statements of `RowCover.lean`.
-/

@[expose] public section


namespace Kernel.CallProof

variable {C P : Type} [Code C P] {c : C} {env : Env} {ms : Nat → Machine P} {p : Nat}

/-- The row of running frame `fr` at machine `m` ends with control `ctl`. -/
def RowAt (c : C) (env : Env) (m : Machine P) (s : StrandId) (st : Strand P) (fr : Frame P) (ctl : Control P) : Prop :=
  RunningFrame c env m s st fr ∧
    ∃ store evs, execRow st.reach (Code.rowAt c fr.point fr.act) m.store [] = .ok store evs ctl

/-- Before turn `t`, a step ran a row of activation `a` that ended with a
control that names place `d` among the places `names` gives. -/
def NamedAt (names : Control P → List Place) (c : C) (env : Env) (ms : Nat → Machine P) (t : Nat) (a : ActId)
    (d : Place) : Prop :=
  ∃ j s st fr ctl, j < t ∧ stepBy c env (ms j) s = some (ms (j + 1)) ∧ RowAt c env (ms j) s st fr ctl ∧
    fr.act = a ∧ ∃ q ∈ names ctl, d = st.reached q

theorem NamedAt.mono {names : Control P → List Place} {t u : Nat} {a : ActId} {d : Place}
    (h : NamedAt names c env ms t a d) (le : t ≤ u) : NamedAt names c env ms u a d := by
  obtain ⟨j, s, st, fr, ctl, lt, rest⟩ := h
  exact ⟨j, s, st, fr, ctl, Nat.lt_of_lt_of_le lt le, rest⟩

/-- Each result that the strand numbered `i` will give strand `y` goes to a
place that a row of activation `a` named. -/
def KidNamed (c : C) (env : Env) (ms : Nat → Machine P) (t : Nat) (y : Strand P) (a : ActId) (i : StrandId) : Prop :=
  ∀ z ∈ (ms t).strands, z.id = i → ∀ d, z.resultTo = some d →
    NamedAt Control.callWrites c env ms t a (y.reached d)

/-- Where an owed step releases or writes. -/
def OwedNamed (c : C) (env : Env) (ms : Nat → Machine P) (t : Nat) (y : Strand P) : Pending → Prop
  | .release d _ => EndedWhole (ms t) d ∨ ∃ a, y.actor = some a ∧
      (NamedAt Control.ownPlaces c env ms t a d ∨ d = discardedResultPlace a)
  | .endOfLife _ (some d) => ∃ a, y.actor = some a ∧ NamedAt Control.ownPlaces c env ms t a d
  | _ => True

/-- An object with no handle left has none after a step. -/
theorem _root_.Kernel.EndedWhole.next {m n : Machine P} {src : StepSource} (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some n) {q : Place} (h : EndedWhole m q) : EndedWhole n q := by
  obtain ⟨k, o, eq, zero⟩ := h
  exact ⟨k, o, eq, MemberStands.zeroStep reach step zero⟩

/-- An object whose end of life a strand owes next has no handle. -/
theorem ended_soon {m : Machine P} (reach : Reaches c env (Machine.start c) m) {y : Strand P} (hy : y ∈ m.strands)
    {o : ObjId} {q : Option Place} {rest : List Pending} (owes : y.pending = .endOfLife o q :: rest) :
    ∃ ob, m.obj? o = some ob ∧ ob.handles = 0 :=
  (MemberObjects.inv reach).owes y hy (.endOfLife o q) (by rw [owes]; exact List.mem_cons_self)

/-- What the steps before turn `t` make of the places a strand of the machine
there has still to write, join or release. -/
structure Kept (c : C) (env : Env) (ms : Nat → Machine P) (t : Nat) (y : Strand P) : Prop where
  dests : ∀ h ∈ y.frames, ∀ q ∈ h.dests, ∀ j s st g, j < t → BeginsAt c env (ms j) s st g (ms (j + 1)) h.act →
    ResultOf (ms (j + 1)) h.act (y.reached q)
  kids : ∀ h ∈ y.frames, ∀ i ∈ h.children, KidNamed c env ms t y h.act i
  joins : ∀ ids cells k, y.mode = .joining ids cells k →
    ∃ f rest, y.frames = f :: rest ∧ ∀ i ∈ ids, KidNamed c env ms t y f.act i
  hosts : ∀ k d ts next v, y.mode = .host k d ts next v →
    ∃ f rest, y.frames = f :: rest ∧ ∀ q ∈ d :: ts, NamedAt Control.callWrites c env ms t f.act (y.reached q)
  owed : ∀ o ∈ y.pending, OwedNamed c env ms t y o
  drops : ∀ pre a post, y.pending = pre ++ .drop a :: post → post = []

theorem reached_same {x X : Strand P} (h : X.redirect = x.redirect) (d : Place) : X.reached d = x.reached d := by
  have r : ∀ y : Strand P, y.reach.redirect = y.redirect := fun y => by
    unfold Strand.reach
    split <;> rfl
  unfold Strand.reached
  rw [r, r, h]

theorem ran_row {m n : Machine P} {src : StepSource} (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some n) {x : Strand P} (look : m.strand? src.concerns = some x) {f : Frame P}
    {fs : List (Frame P)} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (ran : StepUses.Ran c m x f fs store evs ctl) : RowAt c env m src.concerns x f ctl :=
  ⟨⟨reach, LateSteps.goingBefore step, look, ran.owes, ran.mode, fs, ran.frames⟩, store, evs, ran.row⟩

/-- A step whose strand runs a row is that strand's own. -/
theorem ran_step {m n : Machine P} {src : StepSource} (step : stepAt c env m src = some n) (live : src ≠ .terminate)
    {x : Strand P} (look : m.strand? src.concerns = some x) (mode : x.mode = .run) :
    stepBy c env m src.concerns = some n := by
  cases src with
  | strand s => exact step
  | host s =>
    exfalso
    obtain ⟨x₀, _, _, _, _, _, _, _, here, _, _, _, _, _, _, _, _, host⟩ := StepQueue.host_shape step
    obtain rfl := Option.some.inj (look.symm.trans here)
    rw [mode] at host
    cases host
  | terminate => exact absurd rfl live

/-- An activation with a number before turn `t` was begun by an earlier step
than that from it. -/
theorem begun_before (run : RunTo c env ms p) {t j : Nat} (le : t ≤ p) {a : ActId} (al : FrameStep.Allocated (ms t) a)
    {s : StrandId} {st : Strand P} {g : Frame P} (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) a) (lt : j < p) :
    j < t :=
  Nat.lt_of_not_le fun back =>
    (begun_fresh begins).1 (allocated_along (run.started le) (run.reaches back (Nat.le_of_lt lt)) al)

theorem kept (run : RunTo c env ms p) : ∀ t, t ≤ p → ∀ y ∈ (ms t).strands, Kept c env ms t y := by
  intro t
  induction t with
  | zero =>
    intro _ y mem
    rw [run.1] at mem
    obtain rfl := List.mem_singleton.mp mem
    refine ⟨fun h hh q hq => ?_, fun h hh i hi => ?_, fun _ _ _ e => (by cases e), fun _ _ _ _ _ e => (by cases e),
      fun _ h => (by cases h), fun pre a post e => (by simp at e)⟩
    · rw [List.mem_singleton.mp hh] at hq
      cases hq
    · rw [List.mem_singleton.mp hh] at hi
      cases hi
  | succ t ih =>
    intro upto y mem
    have less : t < p := upto
    have reach := run.started (Nat.le_of_lt less)
    have old := ih (Nat.le_of_lt less)
    have w := FrameReach.struct_reaches reach
    obtain ⟨src, step⟩ := run.2 t less
    -- What a strand of the machine before the step keeps of a child of a frame.
    have grown : ∀ {z : Strand P}, z ∈ (ms t).strands → ∀ {u : Strand P}, u.redirect = z.redirect → ∀ {a : ActId}
        {i : StrandId}, (∃ v ∈ (ms t).strands, v.id = i) → KidNamed c env ms t z a i →
        KidNamed c env ms (t + 1) u a i := by
      intro z _ u same a i there named v hv id d to
      rw [reached_same same]
      obtain ⟨v₀, hv₀, id₀⟩ := there
      have was : ∃ v' ∈ (ms t).strands, v'.id = i ∧ v'.resultTo = some d := by
        rcases step_turn reach step with keep | ⟨x, look, keep | ⟨X, eid, _, eto, _, all⟩⟩
        · exact ⟨v, keep v hv, id, to⟩
        · exact ⟨v, keep v hv, id, to⟩
        · rcases all v hv with rfl | ⟨here, _⟩ | ⟨no, _⟩
          · exact ⟨x, List.mem_of_find?_eq_some look, eid.symm.trans id, eto.symm.trans to⟩
          · exact ⟨v, here, id, to⟩
          · exact absurd (id ▸ id₀ ▸ w.inv.ids v₀ hv₀) no
      obtain ⟨v', hv', id', to'⟩ := was
      exact (named v' hv' id' d to').mono (Nat.le_succ t)
    have owes : ∀ {z u : Strand P} {o : Pending}, u.actor = z.actor → OwedNamed c env ms t z o →
        OwedNamed c env ms (t + 1) u o := by
      intro z u o same h
      cases o with
      | release d walk =>
        refine h.imp (fun w => w.next reach step) fun ⟨a, act, how⟩ => ⟨a, same.trans act, how.imp (fun n => n.mono (Nat.le_succ t)) id⟩
      | endOfLife o r =>
        cases r with
        | none => trivial
        | some d =>
          obtain ⟨a, act, n⟩ := h
          exact ⟨a, same.trans act, n.mono (Nat.le_succ t)⟩
      | drop => trivial
    have present : ∀ {z : Strand P}, z ∈ (ms t).strands → ∀ {i : StrandId},
        (z.mode.joins i = true ∨ ∃ h ∈ z.frames, i ∈ h.children) → ∃ v ∈ (ms t).strands, v.id = i := by
      intro z hz i how
      refine w.kids z hz i (how.imp id fun ⟨h, hh, hi⟩ => ⟨FrameReach.key h, List.mem_map.mpr ⟨h, hh, rfl⟩, hi⟩)
    have joined : ∀ {ids : List StrandId} {cells : List Cell} {k : P} {i : StrandId}, i ∈ ids →
        (Mode.joining ids cells k : Mode P).joins i = true := by
      intro ids cells k i hi
      simpa [Mode.joins] using hi
    -- A strand the step left as it was.
    have stays : y ∈ (ms t).strands → Kept c env ms (t + 1) y := by
      intro was
      have K := old y was
      refine ⟨fun h hh q hq j s st g lt begins => ?_, fun h hh i hi => ?_, fun ids cells k mode => ?_,
        fun k d ts next v mode => ?_, fun o ho => owes rfl (K.owed o ho), K.drops⟩
      · exact K.dests h hh q hq j s st g (begun_before run (Nat.le_of_lt less)
          (frame_allocated reach was (mem_framed.mpr ⟨h, hh, rfl⟩)) begins (Nat.lt_of_lt_of_le lt upto)) begins
      · exact grown was rfl (present was (.inr ⟨h, hh, hi⟩)) (K.kids h hh i hi)
      · obtain ⟨f, rest, frames, each⟩ := K.joins ids cells k mode
        exact ⟨f, rest, frames, fun i hi => grown was rfl (present was (.inl (mode ▸ joined hi))) (each i hi)⟩
      · obtain ⟨f, rest, frames, each⟩ := K.hosts k d ts next v mode
        exact ⟨f, rest, frames, fun q hq => (each q hq).mono (Nat.le_succ t)⟩
    by_cases live : src = .terminate
    · subst live
      rw [HeldLive.terminateStrands step] at mem
      exact stays mem
    rcases step_turn reach step with keep | ⟨x, look, keep | ⟨X, eid, ered, _, turn, all⟩⟩
    · exact stays (keep y mem)
    · exact stays (keep y mem)
    rcases all y mem with rfl | ⟨was, _⟩ | ⟨_, mode, none_, g, frames, dests, kids, _⟩
    · have hx := List.mem_of_find?_eq_some look
      have K := old x hx
      -- A frame the step began is one its own machine shows the results of.
      have fresh : ∀ h ∈ y.frames, ∀ q ∈ h.dests, ∀ j s st g, j < t + 1 →
          BeginsAt c env (ms j) s st g (ms (j + 1)) h.act → ¬ FrameStep.Allocated (ms t) h.act →
          ResultOf (ms (j + 1)) h.act (y.reached q) := by
        intro h hh q hq j s st g lt begins no
        have eq : j = t := by
          refine Nat.le_antisymm (Nat.le_of_lt_succ lt) (Nat.le_of_not_lt fun early => no ?_)
          obtain ⟨_, z, hz, ha, _⟩ := begun_fresh begins
          exact allocated_along (run.started (Nat.le_trans early (Nat.le_of_lt less)))
            (run.reaches early (Nat.le_of_lt less))
            (frame_allocated (run.started (Nat.le_trans early (Nat.le_of_lt less))) hz ha)
        subst eq
        exact ⟨y, mem, h, hh, rfl, q, hq, rfl⟩
      have before : ∀ h ∈ x.frames, ∀ q ∈ h.dests, ∀ j s st g, j < t + 1 →
          BeginsAt c env (ms j) s st g (ms (j + 1)) h.act → ResultOf (ms (j + 1)) h.act (y.reached q) := by
        intro h hh q hq j s st g lt begins
        rw [reached_same ered]
        exact K.dests h hh q hq j s st g (begun_before run (Nat.le_of_lt less)
          (frame_allocated reach hx (mem_framed.mpr ⟨h, hh, rfl⟩)) begins (Nat.lt_of_lt_of_le lt upto)) begins
      have kidsOld : ∀ h ∈ x.frames, ∀ i ∈ h.children, KidNamed c env ms (t + 1) y h.act i := fun h hh i hi =>
        grown hx ered (present hx (.inr ⟨h, hh, hi⟩)) (K.kids h hh i hi)
      rcases turn with ⟨f, fs, store, evs, ctl, ran, turn⟩ | turn
      · have row : RowAt c env (ms t) src.concerns x f ctl := ran_row reach step look ran
        have named : ∀ {names : Control P → List Place} {q : Place}, q ∈ names ctl →
            NamedAt names c env ms (t + 1) f.act (y.reached q) := by
          intro names q hq
          rw [reached_same ered]
          exact ⟨t, _, x, f, ctl, Nat.lt_succ_self t, ran_step step live look ran.mode, row, rfl, q, hq, rfl⟩
        have top : f ∈ x.frames := by rw [ran.frames]; exact List.mem_cons_self
        have below : ∀ h ∈ fs, h ∈ x.frames := fun h hh => by rw [ran.frames]; exact List.mem_cons_of_mem _ hh
        have kid : ∀ i, i ∈ f.children ∨ Kid ctl (ms (t + 1)) i → KidNamed c env ms (t + 1) y f.act i := by
          rintro i (hi | hi)
          · exact kidsOld f top i hi
          · exact fun z hz id d to => named (hi z hz id d to)
        have shape : ∀ h ∈ y.frames, (∃ h₀ ∈ x.frames, h.act = h₀.act ∧ h.dests = h₀.dests ∧
            ∀ i ∈ h.children, KidNamed c env ms (t + 1) y h.act i) ∨
            (¬ FrameStep.Allocated (ms t) h.act ∧ h.children = []) := by
          have base : ∀ h ∈ fs, (∃ h₀ ∈ x.frames, h.act = h₀.act ∧ h.dests = h₀.dests ∧
              ∀ i ∈ h.children, KidNamed c env ms (t + 1) y h.act i) := fun h hh =>
            ⟨h, below h hh, rfl, rfl, kidsOld h (below h hh)⟩
          intro h hh
          have R := turn.frames
          generalize y.frames = L at hh R
          cases R with
          | goes pt kids sub =>
            rcases List.mem_cons.mp hh with rfl | hh
            · exact .inl ⟨f, top, rfl, rfl, fun i hi => kid i (sub i hi)⟩
            · exact .inl (base h hh)
          | called g pt act _ none_ =>
            rcases List.mem_cons.mp hh with rfl | hh
            · exact .inr ⟨act, none_⟩
            · rcases List.mem_cons.mp hh with rfl | hh
              · exact .inl ⟨f, top, rfl, rfl, fun i hi => kid i (.inl hi)⟩
              · exact .inl (base h hh)
          | members gs pt each =>
            rcases List.mem_append.mp hh with hh | hh
            · exact .inr ⟨(each h hh).1, (each h hh).2.2⟩
            · rcases List.mem_cons.mp hh with rfl | hh
              · exact .inl ⟨f, top, rfl, rfl, fun i hi => kid i (.inl hi)⟩
              · exact .inl (base h hh)
          | returned _ => exact .inl (base h hh)
          | replaced g act _ none_ =>
            rcases List.mem_cons.mp hh with rfl | hh
            · exact .inr ⟨act, none_⟩
            · exact .inl (base h hh)
        refine ⟨fun h hh q hq j s st g lt begins => ?_, fun h hh i hi => ?_, fun ids cells k mode => ?_,
          fun k d ts next v mode => ?_, fun o ho => ?_, turn.drops⟩
        · rcases shape h hh with ⟨h₀, hh₀, act, ds, _⟩ | ⟨no, _⟩
          · rw [act] at begins ⊢
            exact before h₀ hh₀ q (ds ▸ hq) j s st g lt begins
          · exact fresh h hh q hq j s st g lt begins no
        · rcases shape h hh with ⟨_, _, _, _, each⟩ | ⟨_, none_⟩
          · exact each i hi
          · rw [none_] at hi
            cases hi
        · obtain ⟨⟨g, frames, act⟩, each⟩ := turn.joins ids cells k mode
          exact ⟨g, fs, frames, fun i hi => act ▸ kid i (each i hi)⟩
        · obtain ⟨⟨g, frames, act⟩, each⟩ := turn.hosts k d ts next v mode
          exact ⟨g, fs, frames, fun q hq => act ▸ named (each q hq)⟩
        · have act := turn.actor (List.ne_nil_of_mem ho)
          cases turn.owed o ho with
          | life => trivial
          | given o q mem => exact ⟨f.act, act, reached_same ered q ▸ named mem⟩
          | release q walk mem => exact .inr ⟨f.act, act, .inl (reached_same ered q ▸ named mem)⟩
          | discarded walk => exact .inr ⟨f.act, act, .inr rfl⟩
          | drop => trivial
      · have shape : ∀ h ∈ y.frames, ∃ h₀ ∈ x.frames, h.act = h₀.act ∧ h.dests = h₀.dests ∧ h.children = h₀.children := by
          intro h hh
          rcases turn.frames with same | ⟨f, fs, pt, was, now⟩
          · exact ⟨h, same ▸ hh, rfl, rfl, rfl⟩
          · rw [now] at hh
            rcases List.mem_cons.mp hh with rfl | hh
            · exact ⟨f, by rw [was]; exact List.mem_cons_self, rfl, rfl, rfl⟩
            · exact ⟨h, by rw [was]; exact List.mem_cons_of_mem _ hh, rfl, rfl, rfl⟩
        refine ⟨fun h hh q hq j s st g lt begins => ?_, fun h hh i hi => ?_, fun ids cells k mode => ?_,
          fun k d ts next v mode => ?_, fun o ho => ?_, turn.drops K.drops⟩
        · obtain ⟨h₀, hh₀, act, ds, _⟩ := shape h hh
          rw [act] at begins ⊢
          exact before h₀ hh₀ q (ds ▸ hq) j s st g lt begins
        · obtain ⟨h₀, hh₀, act, _, cs⟩ := shape h hh
          rw [act]
          exact kidsOld h₀ hh₀ i (cs ▸ hi)
        · obtain ⟨mode', frames⟩ := turn.joins ids cells k mode
          obtain ⟨f, rest, was, each⟩ := K.joins ids cells k mode'
          exact ⟨f, rest, frames.trans was, fun i hi =>
            grown hx ered (present hx (.inl (mode' ▸ joined hi))) (each i hi)⟩
        · obtain ⟨⟨v', mode'⟩, frames⟩ := turn.hosts k d ts next v mode
          obtain ⟨f, rest, was, each⟩ := K.hosts k d ts next v' mode'
          refine ⟨f, rest, frames.trans was, fun q hq => ?_⟩
          rw [reached_same ered]
          exact (each q hq).mono (Nat.le_succ t)
        · rcases turn.owed o ho with was | ⟨i, rfl⟩ | ⟨kind, i, walk, rfl, owed⟩
          · refine owes ?_ (K.owed o was)
            exact (turn.actor K.drops).resolve_left (List.ne_nil_of_mem ho)
          · trivial
          · exact .inl ⟨kind, i, rfl, MemberStands.zeroStep reach step ((MemberObjects.inv reach).owes x hx _ owed)⟩
    · exact stays was
    · refine ⟨fun h hh q hq => ?_, fun h hh i hi => ?_, fun _ _ _ e => ?_, fun _ _ _ _ _ e => ?_, fun o ho => ?_,
        fun pre a post e => ?_⟩
      · rw [frames] at hh
        rw [List.mem_singleton.mp hh, dests] at hq
        cases hq
      · rw [frames] at hh
        rw [List.mem_singleton.mp hh, kids] at hi
        cases hi
      · rw [mode] at e
        cases e
      · rw [mode] at e
        cases e
      · rw [none_] at ho
        cases ho
      · rw [none_] at e
        simp at e

/-- A destination of the results of an activation that a step begins is one the
control of the frame that began it names, or, where that control is a tail
transfer, one of the destinations of that frame's own results. -/
theorem result_named (run : RunTo c env ms p) {j : Nat} (lt : j < p) {s : StrandId} {st : Strand P} {g : Frame P}
    {act : ActId} (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) act) {d : Place}
    (h : ResultOf (ms (j + 1)) act d) :
    (∃ ctl, RowAt c env (ms j) s st g ctl ∧ ∃ q ∈ ctl.callWrites, d = st.reached q) ∨
      (∃ entry args rel, RowAt c env (ms j) s st g (.tail entry args rel)) ∧ ∃ q ∈ g.dests, d = st.reached q := by
  have reach := run.started (Nat.le_of_lt lt)
  have step : stepAt c env (ms j) (.strand s) = some (ms (j + 1)) := begins.step
  obtain ⟨no, _⟩ := begun_fresh begins
  obtain ⟨y, hy, h, hh, act_, q, hq, rfl⟩ := h
  have old : y ∈ (ms j).strands → False := fun was =>
    no (frame_allocated reach was (mem_framed.mpr ⟨h, hh, act_⟩))
  rcases step_turn reach step with keep | ⟨x, look, keep | ⟨X, _, ered, _, turn, all⟩⟩
  · exact (old (keep y hy)).elim
  · exact (old (keep y hy)).elim
  have look : (ms j).strand? s = some x := look
  obtain rfl := Option.some.inj (look.symm.trans begins.running.2.2.1)
  have gone : ∀ h₀ ∈ x.frames, h.act = h₀.act → False := fun h₀ hh₀ e =>
    no (frame_allocated reach (List.mem_of_find?_eq_some look) (mem_framed.mpr ⟨h₀, hh₀, e.symm.trans act_⟩))
  rcases all y hy with rfl | ⟨was, _⟩ | ⟨_, _, _, g', frames, dests, _, _⟩
  · rw [reached_same ered]
    rcases turn with ⟨f, fs, store, evs, ctl, ran, turn⟩ | turn
    · have row : RowAt c env (ms j) s x f ctl := ran_row reach step look ran
      obtain ⟨_, _, _, _, _, rest, frames⟩ := begins.running
      obtain ⟨rfl, _⟩ := List.cons.inj (ran.frames.symm.trans frames)
      have below : ∀ h₀ ∈ fs, h₀ ∈ x.frames := fun h hh => by rw [ran.frames]; exact List.mem_cons_of_mem _ hh
      have top : f ∈ x.frames := by rw [ran.frames]; exact List.mem_cons_self
      have R := turn.frames
      generalize y.frames = L at hh R
      cases R with
      | goes pt kids sub =>
        rcases List.mem_cons.mp hh with rfl | hh
        · exact (gone f top rfl).elim
        · exact (gone h (below h hh) rfl).elim
      | called g pt act dests none_ =>
        rcases List.mem_cons.mp hh with rfl | hh
        · exact .inl ⟨ctl, row, q, dests q hq, rfl⟩
        · rcases List.mem_cons.mp hh with rfl | hh
          · exact (gone f top rfl).elim
          · exact (gone h (below h hh) rfl).elim
      | members gs pt each =>
        rcases List.mem_append.mp hh with hh | hh
        · rw [(each h hh).2.1] at hq
          cases hq
        · rcases List.mem_cons.mp hh with rfl | hh
          · exact (gone f top rfl).elim
          · exact (gone h (below h hh) rfl).elim
      | returned _ => exact (gone h (below h hh) rfl).elim
      | replaced g act dests none_ is =>
        rcases List.mem_cons.mp hh with rfl | hh
        · obtain ⟨entry, args, rel, rfl⟩ := is
          exact .inr ⟨⟨entry, args, rel, row⟩, q, dests ▸ hq, rfl⟩
        · exact (gone h (below h hh) rfl).elim
    · rcases turn.frames with same | ⟨f, fs, pt, was, now⟩
      · exact (gone h (same ▸ hh) rfl).elim
      · rw [now] at hh
        rcases List.mem_cons.mp hh with rfl | hh
        · exact (gone f (by rw [was]; exact List.mem_cons_self) rfl).elim
        · exact (gone h (by rw [was]; exact List.mem_cons_of_mem _ hh) rfl).elim
  · exact (old was).elim
  · rw [frames] at hh
    rw [List.mem_singleton.mp hh, dests] at hq
    cases hq

end Kernel.CallProof
