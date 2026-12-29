import Whitefoot.DescribeProof.CallerRecords
import Whitefoot.DescribeProof.Others
import Whitefoot.OwnProofs.CallWaits
import Whitefoot.OwnProofs.Receivers
import Whitefoot.OwnProofs.RowNext

/-!
# What a strand's owed steps leave (part L8)

The way to an arrival counts references as valid as the trace of a moment does
(`Moment`, `ValidIn`), and the machine at the arrival has a longer trace. From
that moment on the strand runs in the activation without coming to a row of it,
so it makes only steps it owes (`own_step`), and the other steps are of other
strands (`source_elsewhere`): none puts a reference into a binding of the
activation (`runs_since`). What the moment of a row that ends scopes adds to the
trace, the ends of the scopes and the consumptions the strand owed then, is in
the machine's trace too, since the strand owes nothing when it comes to a row.

The same way back holds of what a binding of the activation holds. A step the
strand owes takes a place out of the store and puts nothing in, but for the
delivery of a close, which puts an owned value where one is (`RootSince`),
and the other strands leave the binding alone. `Moments` puts both together.
-/

namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof

open Others OtherSteps

/-! ## What a root holds after a place is taken out -/

section Roots

/-- Two roots hold the same, or an owned value each. -/
def RootAlike (x y : Option Held) : Prop := x = y ∨ (∃ v, x = some (.owned v)) ∧ ∃ v, y = some (.owned v)

theorem RootAlike.symm {x y : Option Held} (h : RootAlike x y) : RootAlike y x :=
  h.elim (fun e => .inl e.symm) fun e => .inr ⟨e.2, e.1⟩

theorem RootAlike.trans {x y z : Option Held} (h : RootAlike x y) (h' : RootAlike y z) : RootAlike x z := by
  rcases h with rfl | ⟨x', y'⟩
  · exact h'
  · rcases h' with rfl | ⟨_, z'⟩
    · exact .inr ⟨x', y'⟩
    · exact .inr ⟨x', z'⟩

theorem RootAlike.empty {y : Option Held} (h : RootAlike none y) : y = none := by
  rcases h with rfl | ⟨⟨v, e⟩, _⟩
  · rfl
  · cases e

/-- Taking a place out of the store empties a root where the place is the whole
root, and else leaves it alike. -/
theorem put_alike {s s' : Store} {p : Place} (put : s.put p none = some s') (r : Root) :
    (p = ⟨r, []⟩ ∧ s'.root? r = none) ∨ RootAlike (s.root? r) (s'.root? r) := by
  obtain ⟨q, path⟩ := p
  cases path with
  | nil =>
    rw [Store.put_root] at put
    cases put
    by_cases same : r = q
    · subst same
      exact .inl ⟨rfl, Store.root?_setRoot_self s r none⟩
    · exact .inr (.inl (Store.root?_setRoot_other s none same).symm)
  | cons i path =>
    refine .inr ?_
    cases at_ : s.root? q with
    | none => simp [Store.put, at_] at put
    | some held =>
      cases held with
      | ref _ _ => simp [Store.put, at_] at put
      | range _ _ _ => simp [Store.put, at_] at put
      | owned v =>
        simp only [Store.put, at_, Option.map_eq_some_iff] at put
        obtain ⟨v', _, rfl⟩ := put
        by_cases same : r = q
        · subst same
          exact .inr ⟨⟨v, at_⟩, ⟨v', Store.root?_setRoot_self s r _⟩⟩
        · exact .inl (Store.root?_setRoot_other s _ same).symm

/-- Emptying places that are not the whole root leaves it alike. -/
theorem emptied_alike {r : Root} : ∀ (ps : List Place) (s : Store), (∀ p ∈ ps, p ≠ ⟨r, []⟩) →
    RootAlike (s.root? r) ((s.emptied ps).root? r)
  | [], _, _ => .inl rfl
  | p :: ps, s, apart => by
    have rest := emptied_alike ps ((s.put p none).getD s) fun q hq => apart q (List.mem_cons_of_mem _ hq)
    refine RootAlike.trans ?_ rest
    cases put : s.put p none with
    | none => exact .inl rfl
    | some s' => exact (put_alike put r).resolve_left fun whole => apart p List.mem_cons_self whole.1

/-- From the store `s` and the steps `pending` a strand owes there to a later
store: the root `r` is empty, or holds what it did, an owned value perhaps
another; and a release of the whole root is made or owed still. -/
structure RootSince (r : Root) (pending pending' : List Pending) (s s' : Store) : Prop where
  held : s'.root? r = none ∨ RootAlike (s.root? r) (s'.root? r)
  released : ∀ walk, Pending.release ⟨r, []⟩ walk ∈ pending →
    Pending.release ⟨r, []⟩ walk ∈ pending' ∨ s'.root? r = none

theorem RootSince.refl (r : Root) (pending : List Pending) (s : Store) : RootSince r pending pending s s :=
  ⟨.inr (.inl rfl), fun _ due => .inl due⟩

theorem RootSince.trans {r : Root} {p0 p1 p2 : List Pending} {s0 s1 s2 : Store} (h : RootSince r p0 p1 s0 s1)
    (h' : RootSince r p1 p2 s1 s2) : RootSince r p0 p2 s0 s2 := by
  have empty : s1.root? r = none → s2.root? r = none := fun none_ => h'.held.elim id fun alike => by
    rw [none_] at alike
    exact alike.empty
  refine ⟨?_, fun walk due => ?_⟩
  · rcases h.held with none_ | alike
    · exact .inl (empty none_)
    · exact h'.held.imp_right alike.trans
  · rcases h.released walk due with due | none_
    · exact h'.released walk due
    · exact .inr (empty none_)

/-- A step that keeps the root and what is owed. -/
theorem RootSince.kept {r : Root} {pending : List Pending} {s s' : Store} (same : s'.root? r = s.root? r) :
    RootSince r pending pending s s' :=
  ⟨.inr (.inl same.symm), fun _ due => .inl due⟩

end Roots

/-! ## The events of a step the strand owes -/

section Steps

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P} {s : StrandId}
  {st : Strand P}

/-- A release consumes its place, and its other events end no reference. -/
theorem release_events {walk : Owned → List ObjId} {m1 : Machine P} {p : Place} {pend : List Pending}
    (h : release walk m s p = .ok (m1, pend)) (recording : m.record = true) :
    ∃ (e : Event) (rest : List Event), m1.trace = m.trace ++ (e :: rest).toArray ∧
      e.kind = .access { kind := .consume, place := p } ∧ ∀ x ∈ rest, Unbinding x := by
  cases hg : m.store.get? p with
  | none => simp [release, hg] at h
  | some hd =>
    cases hp : m.store.put p none with
    | none => simp [release, hg, hp] at h
    | some store =>
      have first : (({ m with store := store } : Machine P).emit s
            [.access { kind := .consume, place := p }]).trace =
          m.trace ++ [(⟨s, .access { kind := .consume, place := p },
            ({ m with store := store } : Machine P).originOf s, false⟩ : Event)].toArray := by
        unfold Machine.emit
        simp [recording]
      suffices follows : ConsumeKeeps.Extends ConsumeKeeps.InertKind (({ m with store := store } : Machine P).emit s
          [.access { kind := .consume, place := p }]) m1 by
        obtain ⟨rest, trace, kinds⟩ := follows.trace ((Machine.emit_record _ s _).trans recording)
        refine ⟨⟨s, .access { kind := .consume, place := p },
          ({ m with store := store } : Machine P).originOf s, false⟩, rest, ?_, rfl,
          fun x hx => unbinding_of_inert (kinds x hx)⟩
        rw [trace, first, Array.append_assoc]
        simp
      cases hd with
      | ref q =>
        simp only [release, hg, hp, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .refl _ _
      | range b es =>
        simp only [release, hg, hp, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .refl _ _
      | owned v =>
        simp only [release, hg, hp] at h
        split at h
        · exact (ConsumeKeeps.endHandles_extends h).1
        · refine (ConsumeKeeps.Extends.emit _ _ _ ?_).trans (ConsumeKeeps.endHandles_extends h).1
          intro k hk
          rw [List.mem_singleton] at hk
          subst hk
          exact trivial

/-- The release of the place `p` is owed still, or its consumption is among
the events. -/
def OwedOrMade (pending : List Pending) (new : List Event) (p : Place) (walk : Owned → List ObjId) : Prop :=
  Pending.release p walk ∈ pending ∨ ∃ e ∈ new, e.kind = .access { kind := .consume, place := p }

/-- Only the destination and the value actually delivered are needed. -/
def DeliveryAt (m : Machine P) (st : Strand P) : Prop :=
  m.ended = none → st ∈ m.strands → st.mode = .run →
  ∀ {o d tail}, st.pending = .endOfLife o (some d) :: tail →
  ∀ {ob : Obj}, m.obj? o = some ob → ∀ {state}, m.store.get? ⟨ob.kind.root o, []⟩ = some state →
    ∃ v w, m.store.root? d.root = some (.owned v) ∧ state = .owned w

/-- An object's end of life leaves each root empty or alike: its delivery, where
it owes one, takes the state out of the object's root and writes an owned value
over an owned value at its result binding. -/
theorem life_alike (delivery : DeliveryAt m st) (live : m.ended = none) (mem : st ∈ m.strands)
    (mode : st.mode = .run) {o : ObjId}
    {receiver : Option Place} {tail : List Pending} (due : st.pending = .endOfLife o receiver :: tail)
    {m1 : Machine P} {pend : List Pending} (ends : endOfLife m s o receiver = .ok (m1, pend)) (r : Root) :
    m1.store.root? r = none ∨ RootAlike (m.store.root? r) (m1.store.root? r) := by
  cases receiver with
  | none =>
    rw [(ConsumeKeeps.endOfLife_shape ends).1.store]
    exact .inr (.inl rfl)
  | some d =>
    obtain ⟨ob, state, look, _, _, get, put, _⟩ := life_put ends
    obtain ⟨_, _, held, rfl⟩ := delivery live mem mode due look get
    obtain ⟨w, stored, parts⟩ := RowShares.put_shape put
    by_cases at_ : r = d.root
    · subst at_
      refine .inr (.inr ⟨⟨_, held⟩, ?_⟩)
      rw [stored, Store.root?_setRoot_self]
      by_cases whole : d.path = []
      · obtain ⟨root, path⟩ := d
        cases whole
        rw [Store.put_root] at put
        have eq := congrArg (·.root? root) (Option.some.inj put)
        simp only [stored, Store.root?_setRoot_self] at eq
        exact ⟨_, eq.symm⟩
      · obtain ⟨v1, eq⟩ := (parts whole).2
        exact ⟨v1, eq⟩
    · rw [stored, Store.root?_setRoot_other _ _ at_]
      by_cases object : r = ob.kind.root o
      · subst object
        exact .inl (Store.root?_setRoot_self _ _ _)
      · rw [Store.root?_setRoot_other _ _ object]
        exact .inr (.inl rfl)

/-- A step of a strand that runs in an activation and does not come to a row
next is one it owes: the strand runs there still, the step puts no reference into
a root, each release it owed is made or owed still, and each root is empty or
holds what it did, an owned value perhaps another. -/
theorem own_step_at {c : C} {env : Env} (record : m.record = true) (delivery : DeliveryAt m st) (found : m.strand? s = some st) (mode : st.mode = .run) {g : Frame P}
    {callers : List (Frame P)} (frames : st.frames = g :: callers) (waits : ¬ Ready m s g)
    (step : stepBy c env m s = some m') :
    ∃ st', m'.strand? s = some st' ∧ st'.mode = .run ∧ st'.frames = g :: callers ∧
      (∀ r, RootSince r st.pending st'.pending m.store m'.store) ∧
      ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ (∀ e ∈ new, Unbinding e) ∧
        ∀ p walk, Pending.release p walk ∈ st.pending → OwedOrMade st'.pending new p walk := by
  obtain ⟨_, _, next, _⟩ := ConsumeKeeps.stepBy_commit step
  obtain ⟨live, ⟨z, hz, running⟩, _⟩ := stepStrand_next_shape next
  obtain rfl := Option.some.inj (found.symm.trans hz)
  have sid : st.id = s := ExitOthers.strand_id found
  have set : ∀ (M : Machine P) (X : Strand P) (e : List Effect), M.strands = m.strands → X.id = s →
      (commit (M.setStrand X) e).strand? s = some X := by
    intro M X e same id_
    rw [ExitOthers.commit_strand?]
    refine FrameStep.strand?_setStrand_self M (y := st) id_ ?_
    unfold Machine.strand?
    rw [same]
    exact found
  cases due : st.pending with
  | nil => exact absurd ⟨live, st, found, running, due, mode, callers, frames⟩ waits
  | cons head tail =>
    cases head with
    | endOfLife o receiver =>
      obtain ⟨m₁, pend, ends, after⟩ := ConsumeKeeps.endOfLife_step_shape step found due
      obtain ⟨strands, new, trace, kinds⟩ := ConsumeKeeps.life_unbinding ends record
      refine ⟨{ st with steps := st.steps + 1, pending := pend ++ tail }, ?_, mode, frames, fun r => ?_, new, ?_,
        kinds, fun p walk mem => .inl ?_⟩
      · rw [after]
        exact set _ _ _ strands sid
      · refine ⟨?_, fun walk mem => .inl ?_⟩
        · have same : m'.store = m₁.store := by
            rw [after]
            rfl
          rw [same]
          exact life_alike delivery live (List.mem_of_find?_eq_some found) mode due ends r
        · rcases List.mem_cons.mp mem with eq | mem
          · cases eq
          · exact List.mem_append_right _ mem
      · rw [after]
        exact trace
      · rcases List.mem_cons.mp mem with eq | mem
        · cases eq
        · exact List.mem_append_right _ mem
    | release q w =>
      obtain ⟨m₁, pend, e, released, after⟩ := ConsumeKeeps.release_step_shape step found due
      obtain ⟨store, put, extends', _⟩ := ConsumeKeeps.release_shape released
      obtain ⟨first, rest, trace, consumes, quiet⟩ := release_events released record
      refine ⟨{ st with steps := st.steps + 1, pending := pend ++ tail }, ?_, mode, frames, fun r => ?_,
        first :: rest, ?_, fun x hx => ?_, fun p walk mem => ?_⟩
      · rw [after]
        exact set _ _ _ extends'.strands sid
      · have same : m'.store = store := by
          rw [after]
          exact extends'.store
        rw [same]
        refine ⟨(put_alike put r).imp_left And.right, fun walk mem => ?_⟩
        rcases List.mem_cons.mp mem with eq | mem
        · cases eq
          refine .inr ?_
          rw [← Option.some.inj ((Store.put_root m.store r none).symm.trans put)]
          exact Store.root?_setRoot_self m.store r none
        · exact .inl (List.mem_append_right _ mem)
      · rw [after]
        exact trace
      · rcases List.mem_cons.mp hx with rfl | hx
        · intro r ts b kind
          rw [consumes] at kind
          cases kind
        · exact quiet x hx
      · rcases List.mem_cons.mp mem with eq | mem
        · cases eq
          exact .inr ⟨first, List.mem_cons_self, consumes⟩
        · exact .inl (List.mem_append_right _ mem)
    | drop a =>
      -- the activation a self-tail transfer replaced: the strand runs on in the one it entered
      obtain ⟨X, e, same, stack, ⟨pend, mode'⟩, after⟩ := OwedRetire.drop_step_shape step found due
      obtain ⟨new, trace, kinds⟩ := OtherSteps.emit_appends m s (activationEnd m a)
      have dropped : m'.store = m.store.dropActivation a := by
        rw [after]
        show (m.emit s (activationEnd m a)).store.dropActivation a = _
        rw [Machine.emit_store]
      refine ⟨X, ?_, mode'.trans mode, stack.trans frames, fun r => ⟨?_, fun walk mem => .inl ?_⟩, new, ?_,
        fun x hx q ts b kind => ?_, fun p walk mem => ?_⟩
      · rw [after]
        exact set _ _ _ (by rw [Machine.dropActivation_strands, Machine.emit_strands]) same
      · rw [dropped]
        cases now : (m.store.dropActivation a).root? r with
        | none => exact .inl rfl
        | some x => exact .inr (.inl (Store.root?_of_dropActivation now))
      · rw [pend]
        exact (List.mem_cons.mp mem).resolve_left nofun
      · rw [after]
        exact trace
      · obtain ⟨roots, eq⟩ := activationEnd_scope (kinds x hx)
        rw [kind] at eq
        cases eq
      · rcases List.mem_cons.mp mem with eq | mem
        · cases eq
        · exact .inl (by rw [pend]; exact mem)

theorem delivery_of_reached (reach : R.Reached m) (history : R.AgreedRun m) : DeliveryAt m st := by
  intro _ mem _ o d tail due ob _ state get
  obtain ⟨_, held, _⟩ := Receivers.delivery_held reach history st mem o d (by rw [due]; exact List.mem_cons_self)
  have owned := StackOrder.object_owned reach get
  cases state with
  | owned v => exact ⟨_, v, held, rfl⟩
  | ref | range => cases owned

theorem own_step (reach : R.Reached m) (history : R.AgreedRun m) (found : m.strand? s = some st) (mode : st.mode = .run) {g : Frame P}
    {callers : List (Frame P)} (frames : st.frames = g :: callers) (waits : ¬ Ready m s g)
    (step : stepBy R.code R.env m s = some m') :
    ∃ st', m'.strand? s = some st' ∧ st'.mode = .run ∧ st'.frames = g :: callers ∧
      (∀ r, RootSince r st.pending st'.pending m.store m'.store) ∧
      ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ (∀ e ∈ new, Unbinding e) ∧
        ∀ p walk, Pending.release p walk ∈ st.pending → OwedOrMade st'.pending new p walk := by
  exact own_step_at (ExitHistory.recording reach) (delivery_of_reached reach history) found mode frames waits step

omit [DecidableEq Ty] in
/-- The host gives an outcome only to a strand that waits for one. -/
theorem not_supplied (found : m.strand? s = some st) (quiet : ¬ st.atHost) {from_ : StepSource}
    (step : stepAt R.code R.env m from_ = some m') : from_ ≠ .host s := by
  rintro rfl
  obtain ⟨z, _, _, _, _, _, hz, _, _, _, mode, _⟩ := HostCalls.produced_strands step
  obtain rfl := Option.some.inj (found.symm.trans hz)
  exact quiet ⟨_, _, _, _, _, mode⟩

omit [Code C P] [DecidableEq Ty] in
theorem not_at_host (run : st.mode = .run) : ¬ st.atHost := fun ⟨_, _, _, _, _, mode⟩ => by
  cases run.symm.trans mode

omit [Code C P] [DecidableEq Ty] in
/-- A strand that comes to a row does not wait for the host. -/
theorem ready_away {f : Frame P} (ready : Ready m s f) (found : m.strand? s = some st) : ¬ st.atHost := by
  obtain ⟨_, _, found', _, _, mode, _⟩ := ready
  obtain rfl := Option.some.inj (found.symm.trans found')
  exact not_at_host mode

omit [DecidableEq Ty] in
/-- The step of another source leaves a strand's record as it was, but where the
host gives the strand an outcome. -/
theorem record_kept_at (reach : Reaches R.code R.env (Machine.start R.code) m) (found : m.strand? s = some st) {from_ : StepSource}
    (other : from_ ≠ .strand s) (away : from_ ≠ .host s) (step : stepAt R.code R.env m from_ = some m') (live : m'.ended = none) :
    m'.strand? s = m.strand? s := by
  apply Classical.byContradiction
  intro changed
  have ne : s ≠ from_.concerns := by
    intro eq
    cases from_ with
    | strand t => exact other (by rw [show s = t from eq])
    | host t => exact away (by rw [show s = t from eq])
    | terminate =>
      have ended := terminate_ended step
      rw [live] at ended
      cases ended
  have gone := ((frameRecords C P R.code R.env m m' from_ reach step).1 s ne changed).1
  rw [found] at gone
  cases gone

theorem record_kept (reach : R.Reached m) (found : m.strand? s = some st) {from_ : StepSource}
    (other : from_ ≠ .strand s) (away : from_ ≠ .host s) (step : stepAt R.code R.env m from_ = some m') (live : m'.ended = none) :
    m'.strand? s = m.strand? s :=
  record_kept_at (R := R) reach.2.2.1 found other away step live

/-- The two effects needed from a step of another strand while this
strand is running. The host cannot supply a running strand. -/
structure OtherEffects (m m' : Machine P) (src : StepSource) : Prop where
  elsewhere : ∀ {s st}, src ≠ .strand s → m.strand? s = some st → st.mode = .run → st.frames ≠ [] →
    ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, ∀ a : ActId, a.1 = s → Elsewhere a e
  keeps : ∀ {s st}, src ≠ .strand s → src ≠ .host s → m.strand? s = some st → st.mode = .run → st.frames ≠ [] →
    StrandLocal.SameOn (StrandLocal.Readable s st.holding) m.store m'.store

/-- An edge together with the source facts used between rows. -/
structure SinceEdge (c : C) (env : Env) (m m' : Machine P) (src : StepSource) : Prop where
  step : stepAt c env m src = some m'
  record : m.record = true
  ids : ∀ st ∈ m.strands, ∀ g ∈ st.frames, g.act.1 = st.id
  delivery : ∀ st, DeliveryAt m st
  others : OtherEffects m m' src

omit [DecidableEq Ty] in
/-- From the machine `x`, at which the strand runs in an activation, to a later
one before which it came to no row of it. -/
theorem runs_since_by {lands : Machine P → List (Machine P) → Prop}
    (back : ∀ a b xs, Execution R.code R.env (b :: a :: xs) → lands b (a :: xs) →
      lands a xs ∧ ∃ src, SinceEdge R.code R.env a b src)
    {x : Machine P} {later : List (Machine P)} {act : ActId} (found0 : x.strand? s = some st) (mode0 : st.mode = .run)
    {g : Frame P} {callers : List (Frame P)} (frames0 : st.frames = g :: callers) (own : g.act = act) :
    ∀ (before : List (Machine P)) (y : Machine P), Execution R.code R.env (y :: before) → lands y before →
      (x :: later) <:+ (y :: before) → y.ended = none →
      (∀ n rest, (n :: rest) <:+ before → later.length ≤ rest.length → ∀ h, h.act = act → ¬ Ready n s h) →
      ∃ st', y.strand? s = some st' ∧ st'.mode = .run ∧ st'.frames = g :: callers ∧
        (∀ b, RootSince (.binding act b) st.pending st'.pending x.store y.store) ∧
        ∃ new : List Event, y.trace = x.trace ++ new.toArray ∧ (∀ e ∈ new, Elsewhere act e) ∧
          ∀ p walk, Pending.release p walk ∈ st.pending → OwedOrMade st'.pending new p walk := by
  have here : ∃ st', x.strand? s = some st' ∧ st'.mode = .run ∧ st'.frames = g :: callers ∧
      (∀ b, RootSince (.binding act b) st.pending st'.pending x.store x.store) ∧
      ∃ new : List Event, x.trace = x.trace ++ new.toArray ∧ (∀ e ∈ new, Elsewhere act e) ∧
        ∀ p walk, Pending.release p walk ∈ st.pending → OwedOrMade st'.pending new p walk :=
    ⟨st, found0, mode0, frames0, fun _ => .refl _ _ _, [], by simp, fun _ h => (by cases h), fun _ _ h => .inl h⟩
  intro before
  induction before with
  | nil =>
    intro y _ _ sub _ _
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same _
      rw [← same]
      exact here
    · exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)
  | cons y0 before ih =>
    intro y ex lands sub live none_
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same _
      rw [← same]
      exact here
    obtain ⟨lands0, from_, edge⟩ := back y0 y before ex lands
    have step := edge.step
    have earlier := (execution_tail ex).2
    have live0 := running_of_stepAt step
    obtain ⟨st1, found, mode, frames, since, new, trace, quiet, owed⟩ :=
      ih y0 earlier lands0 shorter live0 fun n rest sub' => none_ n rest (sub'.trans (List.suffix_cons _ _))
    have waits : ¬ Ready y0 s g := by
      refine none_ y0 before (List.suffix_refl _) ?_ g own
      have := shorter.length_le
      simp only [List.length_cons] at this
      omega
    have strand : act.1 = s := by
      rw [← own]
      refine (edge.ids st1 (List.mem_of_find?_eq_some found) g ?_).trans
        (ExitOthers.strand_id found)
      rw [frames]
      exact List.mem_cons_self
    have busy : st1.frames ≠ [] := by
      rw [frames]
      exact List.cons_ne_nil _ _
    by_cases mine : from_ = .strand s
    · subst mine
      obtain ⟨st2, found', mode', frames', since', more, trace', quiet', owed'⟩ :=
        own_step_at edge.record (edge.delivery st1) found mode frames waits step
      refine ⟨st2, found', mode', frames', fun b => (since b).trans (since' _), new ++ more, ?_, fun e he => ?_,
        fun p walk mem => ?_⟩
      · rw [trace', trace, Array.append_assoc]
        simp
      · rcases List.mem_append.mp he with he | he
        · exact quiet e he
        · exact elsewhere_of_unbinding (quiet' e he)
      · rcases owed p walk mem with due | ⟨e, he, kind⟩
        · rcases owed' p walk due with due | ⟨e, he, kind⟩
          · exact .inl due
          · exact .inr ⟨e, List.mem_append_right _ he, kind⟩
        · exact .inr ⟨e, List.mem_append_left _ he, kind⟩
    · obtain ⟨more, trace', quiet'⟩ := edge.others.elsewhere mine found mode busy
      have away := not_supplied (R := R) found (not_at_host mode) step
      have same : y.strand? s = y0.strand? s := record_kept_at (R := R) (newest_reached earlier) found mine away step live
      have kept := edge.others.keeps mine away found mode busy
      refine ⟨st1, same.trans found, mode, frames, fun b => (since b).trans (.kept (kept.root _ strand)),
        new ++ more, ?_, fun e he => ?_, fun p walk mem => ?_⟩
      · rw [trace', trace, Array.append_assoc]
        simp
      · rcases List.mem_append.mp he with he | he
        · exact quiet e he
        · exact quiet' e he act strand
      · rcases owed p walk mem with due | ⟨e, he, kind⟩
        · exact .inl due
        · exact .inr ⟨e, List.mem_append_left _ he, kind⟩

theorem runs_since {x : Machine P} {later : List (Machine P)} {act : ActId} (found0 : x.strand? s = some st) (mode0 : st.mode = .run)
    {g : Frame P} {callers : List (Frame P)} (frames0 : st.frames = g :: callers) (own : g.act = act) :
    ∀ (before : List (Machine P)) (y : Machine P), Execution R.code R.env (y :: before) → R.Landed y →
      (x :: later) <:+ (y :: before) → y.ended = none →
      (∀ n rest, (n :: rest) <:+ before → later.length ≤ rest.length → ∀ h, h.act = act → ¬ Ready n s h) →
      ∃ st', y.strand? s = some st' ∧ st'.mode = .run ∧ st'.frames = g :: callers ∧
        (∀ b, RootSince (.binding act b) st.pending st'.pending x.store y.store) ∧
        ∃ new : List Event, y.trace = x.trace ++ new.toArray ∧ (∀ e ∈ new, Elsewhere act e) ∧
          ∀ p walk, Pending.release p walk ∈ st.pending → OwedOrMade st'.pending new p walk := by
  refine runs_since_by (R := R) (lands := fun y _ => R.Landed y) ?_ found0 mode0 frames0 own
  intro a b xs ex landed
  obtain ⟨⟨src, step⟩, earlier⟩ := execution_tail ex
  obtain ⟨lands0, reach, run, next⟩ := landed.back (newest_reached earlier) step
  exact ⟨lands0, src, step, ExitHistory.recording reach,
    fun _ mem => ExitHistory.frame_ids reach (running_of_stepAt step) mem,
    fun _ => delivery_of_reached reach run,
    fun other found _ busy => source_elsewhere reach run next step other found busy,
    fun other away found _ busy => source_keeps reach run next step other away found busy⟩

end Steps

/-! ## Events that end no more -/

section Spared

variable {r : Root} {ts : List Place} {base : RefSupport}

theorem spares_kind {e e' : Event} (same : e.kind = e'.kind) (h : Spares r ts base e) : Spares r ts base e' := by
  unfold Spares invEvOf at h ⊢
  rw [← same]
  exact h

private theorem any_less {α : Type} {p : α → Bool} {xs ys : List α} (sub : ∀ x ∈ xs, x ∈ ys)
    (h : ys.any p = false) : xs.any p = false :=
  List.any_eq_false.mpr fun x hx => List.any_eq_false.mp h x (sub x hx)

/-- The end of some of the scopes ends no reference that the end of all of them
spares. -/
theorem spares_scopes {e e' : Event} {rs rs' : List Root} (kind : e.kind = .scopeEnd rs)
    (kind' : e'.kind = .scopeEnd rs') (sub : ∀ x ∈ rs', x ∈ rs) (h : Spares r ts base e) : Spares r ts base e' := by
  obtain ⟨places, support, self⟩ := h (.scopeEnd rs) (by simp [invEvOf, kind])
  have fewer : ∀ (rel : PlaceRel Place Root) (q : Place), invalidates rel (.scopeEnd rs) q = false →
      invalidates rel (.scopeEnd rs') q = false := by
    intro rel q hq
    show rs'.any (rel.rootIs q) = false
    exact any_less sub hq
  intro ev hev
  have eq : some (InvEv.scopeEnd rs') = some ev := by
    rw [← hev]
    simp [invEvOf, kind']
  cases eq
  refine ⟨?_, ?_, ?_⟩
  · exact List.any_eq_false.mpr fun q hq =>
      Bool.eq_false_iff.mp (fewer _ q (Bool.eq_false_iff.mpr (List.any_eq_false.mp places q hq)))
  · have support : base.places.any (rangePathEnds (.scopeEnd rs)) = false := support
    show base.places.any (rangePathEnds (.scopeEnd rs')) = false
    exact List.any_eq_false.mpr fun q hq =>
      Bool.eq_false_iff.mp (fewer rangePathRel q (Bool.eq_false_iff.mpr (List.any_eq_false.mp support q hq)))
  · have self : rs.contains r = false := self
    show rs'.contains r = false
    refine Bool.eq_false_iff.mpr fun hit => ?_
    rw [List.contains_iff_mem.mpr (sub r (List.contains_iff_mem.mp hit))] at self
    cases self

/-- The end of no scope ends no reference. -/
theorem spares_none {e : Event} (kind : e.kind = .scopeEnd []) : Spares r ts base e := by
  intro ev hev
  have eq : some (InvEv.scopeEnd []) = some ev := by
    rw [← hev]
    simp [invEvOf, kind]
  cases eq
  refine ⟨?_, ?_, rfl⟩
  · exact List.any_eq_false.mpr fun q _ hit => by cases hit
  · show base.places.any (rangePathEnds (.scopeEnd [])) = false
    exact List.any_eq_false.mpr fun q _ hit => by cases hit

end Spared

/-! ## From the moment to the arrival -/

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- The records a row makes after others are the last events of its trace. -/
theorem afterRow_more {P : Type} {n : Machine P} (recording : n.record = true) (s : StrandId) (store : Store)
    (events more : List RowEvent) :
    (n.afterRow s store (events ++ more)).trace = (n.afterRow s store events).trace ++
      (more.map fun x => (⟨s, x.toEvKind,
        ({ n with store := store } : Machine P).originOf s, false⟩ : Event)).toArray := by
  unfold Machine.afterRow
  rw [ExitSeparate.noteClaims_trace, ExitSeparate.noteClaims_trace]
  unfold Machine.emit
  apply Array.ext'
  simp [recording, Function.comp_def]

private theorem noteClaims_record {P : Type} (as : List Access) (m : Machine P) :
    (m.noteClaims as).record = m.record := by
  induction as generalizing m with
  | nil => rfl
  | cons a as ih =>
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, ih]
    split <;> (try split) <;> rfl

/-- The step that executes a row is what the row's control does in the machine
that has the row's store and records. -/
theorem row_step {C P : Type} [Code C P] {c : C} {n n1 : Machine P} {s : StrandId} {g : Frame P}
    {strand : Strand P} {store : Store} {events : List RowEvent} {control : Control P} (ready : Ready n s g)
    (running : n.strand? s = some strand)
    (row : execRow strand.reach (Code.rowAt c g.point g.act) n.store [] = .ok store events control)
    (step : stepBy c env n s = some n1) :
    strand.id = s ∧ strand.mode = .run ∧ strand.pending = [] ∧
      ∃ callers eff N es, applyControl env (n.afterRow s store events) { strand with steps := strand.steps + 1 } g
        callers control (RowEvent.accesses events) eff = .next N es ∧ n1 = commit N es := by
  obtain ⟨live, z, hz, going, pending, mode, callers, frames⟩ := ready
  obtain rfl := Option.some.inj (running.symm.trans hz)
  have sid : strand.id = s := ExitOthers.strand_id running
  obtain ⟨N, es, raw, rfl⟩ := ConsumeKeeps.stepBy_commit step
  obtain ⟨_, _, room⟩ := stepStrand_next_shape raw
  rw [stepStrand_row live running going room pending mode] at raw
  unfold rowStep at raw
  rw [show ({ strand with steps := strand.steps + 1 } : Strand P).reach = strand.reach from rfl] at raw
  simp only [frames, row] at raw
  rw [← frames] at raw
  subst sid
  exact ⟨rfl, mode, pending, callers, _, N, es, raw, rfl⟩

/-- After a row that goes on at a point the strand runs there and owes nothing,
and the machine has the row's store and records. -/
theorem goto_step {C P : Type} [Code C P] {c : C} {n n1 : Machine P} {s : StrandId} {g : Frame P}
    {strand : Strand P} {store : Store} {events : List RowEvent} {next : P} (ready : Ready n s g)
    (running : n.strand? s = some strand)
    (row : execRow strand.reach (Code.rowAt c g.point g.act) n.store [] = .ok store events (.goto next))
    (step : stepBy c env n s = some n1) :
    ∃ st1 callers, n1.strand? s = some st1 ∧ st1.mode = .run ∧ st1.frames = { g with point := next } :: callers ∧
      st1.pending = [] ∧ n1.store = store ∧ n1.trace = (n.afterRow s store events).trace := by
  obtain ⟨sid, mode, pending, callers, eff, N, es, raw, rfl⟩ := row_step ready running row step
  simp only [applyControl] at raw
  injection raw with raw _
  subst raw
  have kept : (n.afterRow s store events).strand? s = some strand := by
    unfold Machine.strand?
    rw [Machine.afterRow_strands]
    exact running
  refine ⟨{ strand with steps := strand.steps + 1, frames := { g with point := next } :: callers }, callers, ?_, mode,
    rfl, pending, Machine.afterRow_store n s store events, rfl⟩
  rw [ExitOthers.commit_strand?]
  exact FrameStep.strand?_setStrand_self _ (y := strand) sid kept

/-- After a row that goes on at a point the strand is ready there. -/
theorem goto_ready {C P : Type} [Code C P] {c : C} {n n1 : Machine P} {s : StrandId} {g : Frame P}
    {strand : Strand P} {store : Store} {events : List RowEvent} {next : P} (ready : Ready n s g)
    (running : n.strand? s = some strand)
    (row : execRow strand.reach (Code.rowAt c g.point g.act) n.store [] = .ok store events (.goto next))
    (step : stepBy c env n s = some n1) : Ready n1 s { g with point := next } := by
  obtain ⟨live, z, found, going, _⟩ := id ready
  obtain rfl := Option.some.inj (running.symm.trans found)
  obtain ⟨sid, mode, pending, callers, eff, N, es, raw, rfl⟩ := row_step ready running row step
  simp only [applyControl] at raw
  injection raw with raw _
  subst raw
  have kept : (n.afterRow s store events).strand? s = some strand := by
    unfold Machine.strand?
    rw [Machine.afterRow_strands]
    exact running
  refine ⟨?_, { strand with steps := strand.steps + 1, frames := { g with point := next } :: callers }, ?_, going,
    pending, mode, callers, rfl⟩
  · change (n.afterRow s store events).ended = none
    rw [Machine.afterRow, noteClaims_ended, emit_ended]
    exact live
  · rw [ExitOthers.commit_strand?]
    exact FrameStep.strand?_setStrand_self _ (y := strand) sid kept

/-- After a row that joins the contexts its activation started the strand waits
for them, to go on at a point, and owes nothing; the machine has the row's store
and records. -/
theorem join_step {C P : Type} [Code C P] {c : C} {n n1 : Machine P} {s : StrandId} {g : Frame P}
    {strand : Strand P} {store : Store} {events : List RowEvent} {next : P} (ready : Ready n s g)
    (running : n.strand? s = some strand)
    (row : execRow strand.reach (Code.rowAt c g.point g.act) n.store [] = .ok store events (.join next))
    (step : stepBy c env n s = some n1) :
    ∃ st1 callers, n1.strand? s = some st1 ∧ st1.mode = .joining g.children [] next ∧
      st1.frames = { g with children := [] } :: callers ∧ st1.pending = [] ∧ n1.store = store ∧
      n1.trace = (n.afterRow s store events).trace := by
  obtain ⟨sid, mode, pending, callers, eff, N, es, raw, rfl⟩ := row_step ready running row step
  simp only [applyControl] at raw
  injection raw with raw _
  subst raw
  have kept : (n.afterRow s store events).strand? s = some strand := by
    unfold Machine.strand?
    rw [Machine.afterRow_strands]
    exact running
  refine ⟨{ strand with
      steps := strand.steps + 1, mode := .joining g.children [] next, frames := { g with children := [] } :: callers },
    callers, ?_, rfl, rfl, pending, Machine.afterRow_store n s store events, rfl⟩
  rw [ExitOthers.commit_strand?]
  exact FrameStep.strand?_setStrand_self _ (y := strand) sid kept

/-- The first machine after a row that ends scopes or leaves releases: the
strand runs in the activation still, its store is the row's, its trace has the
row's events and then the end of the scopes, and it owes the releases. -/
theorem exit_step {C P : Type} [Code C P] {c : C} {n n1 : Machine P} {s : StrandId} {g : Frame P}
    {strand : Strand P} {store : Store} {events : List RowEvent} {gone : List String}
    {rel : List (Place × (Owned → List ObjId))} {next : P} (recording : n.record = true) (ready : Ready n s g)
    (running : n.strand? s = some strand)
    (row : execRow strand.reach (Code.rowAt c g.point g.act) n.store [] = .ok store events (.scopeExit gone rel next))
    (step : stepBy c env n s = some n1) :
    ∃ st1 callers, n1.strand? s = some st1 ∧ st1.mode = .run ∧ st1.frames = { g with point := next } :: callers ∧
      st1.pending = (rel.map fun x => Pending.release (x.1.redirectBy strand.reach.redirect) x.2) ∧
      n1.store = store ∧
      ∃ new : List Event, n1.trace = (n.afterRow s store events).trace ++ new.toArray ∧
        (∀ e ∈ new, Unbinding e) ∧
        (gone ≠ [] → ∃ e ∈ new, e.kind = .scopeEnd (gone.map (Root.binding g.act))) := by
  obtain ⟨sid, mode, pending, callers, eff, N, es, raw, rfl⟩ := row_step ready running row step
  have strands : ∀ M : Machine P, M.strands = n.strands → M.strand? s = some strand := by
    intro M same
    unfold Machine.strand?
    rw [same]
    exact running
  have kept : (n.afterRow s store events).strands = n.strands := Machine.afterRow_strands n s store events
  have record : (n.afterRow s store events).record = true := by
    unfold Machine.afterRow
    rw [noteClaims_record]
    exact (Machine.emit_record _ s _).trans recording
  simp only [applyControl] at raw
  split at raw
  · injection raw with raw _
    subst raw
    obtain ⟨X, hX⟩ : ∃ X : Strand P, X = { strand with
        steps := strand.steps + 1
        frames := { g with point := next } :: callers
        pending := strand.pending ++ (rel.map fun (p, w) =>
          (({ strand with steps := strand.steps + 1 } : Strand P).reached p, w)).map fun (p, w) =>
            Pending.release p w } := ⟨_, rfl⟩
    have owes : X.pending = rel.map fun x => Pending.release (x.1.redirectBy strand.reach.redirect) x.2 := by
      rw [hX]
      show strand.pending ++ _ = _
      rw [pending, List.nil_append, List.map_map]
      rfl
    have run : X.mode = .run := by
      rw [hX]
      exact mode
    have at_ : X.frames = { g with point := next } :: callers := by rw [hX]
    cases gone with
    | nil =>
      refine ⟨X, callers, ?_, run, at_, owes, Machine.afterRow_store n s store events, [], ?_,
        fun _ h => (by cases h), fun h => absurd rfl h⟩
      · rw [ExitOthers.commit_strand?, hX]
        exact FrameStep.strand?_setStrand_self _ (y := strand) sid (strands _ kept)
      · show (n.afterRow s store events).trace = _
        simp
    | cons x xs =>
      have kept' : ((n.afterRow s store events).emit strand.id
          [.scopeEnd ((x :: xs).map (Root.binding g.act))]).store = store := by
        rw [Machine.emit_store, Machine.afterRow_store]
      refine ⟨X, callers, ?_, run, at_, owes, kept', [⟨s, .scopeEnd ((x :: xs).map (Root.binding g.act)),
        (n.afterRow s store events).originOf s, false⟩], ?_, fun e he => ?_,
        fun _ => ⟨_, List.mem_singleton.mpr rfl, rfl⟩⟩
      · rw [ExitOthers.commit_strand?, hX]
        exact FrameStep.strand?_setStrand_self _ (y := strand) sid
          (strands _ ((Machine.emit_strands _ _ _).trans kept))
      · show ((n.afterRow s store events).emit strand.id [.scopeEnd ((x :: xs).map (Root.binding g.act))]).trace = _
        rw [sid]
        unfold Machine.emit
        simp [record]
      · rw [List.mem_singleton.mp he]
        intro r ts b kind
        cases kind
  · cases raw

/-- The places a strand's consumptions after a row empty are places the row
left it the releases of. -/
theorem owed_places {r : StrandReach} {gone : List Root} {rel : List (Place × (Owned → List ObjId))} {p : Place}
    (mem : p ∈ (RowEvent.accesses (owedConsumes r gone rel)).map (·.place)) :
    ∃ z ∈ rel, p = z.1.redirectBy r.redirect := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mem
  obtain ⟨e, he, eq⟩ := List.mem_filterMap.mp ha
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp he
  obtain rfl := Option.some.inj eq
  exact ⟨z, (List.mem_filter.mp hz).1, rfl⟩

end DescribeProof
end Kernel
