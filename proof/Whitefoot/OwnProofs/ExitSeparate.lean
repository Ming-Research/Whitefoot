import Whitefoot.OwnProofs.StrandLocal
import Whitefoot.OwnProofs.ExitHistory
import Whitefoot.OwnProofs.Cover
import Whitefoot.OwnProofs.RowSteps

/-!
# What a scope exit step writes (#1586)

A step of strand `s` that leaves scope executes the running frame's row and
then emits the scope's end. The row writes only places under bindings of
activations of `s` and under the state of objects `s` holds: a write to a
binding of another activation lies under a place a `writes` entry selects
below a reference parameter's entry target (`WritesUnderRow`), and the roots
that target selects are the activation's accessible roots; a write to a
shared object's state is admitted only for an object the strand holds
[SHARE-2, SHARE-3]. So the store and the trace after the step differ from
those before it only at roots another strand `t` reads (`StrandLocal.Readable`)
where `t` holds none of what `s` holds.
-/

namespace Kernel
namespace ExitSeparate

open StrandLocal

variable {P : Type}

theorem accesses_append (xs ys : List RowEvent) :
    RowEvent.accesses (xs ++ ys) = RowEvent.accesses xs ++ RowEvent.accesses ys := by
  simp [RowEvent.accesses]

/-! ## Every write a row makes is admitted -/

theorem row_admitted {r : StrandReach} {row : Row P} {initial final : Store} {evs : List RowEvent}
    {ctl : Control P} (ok : execRow r row initial [] = .ok final evs ctl) :
    ∀ a ∈ RowEvent.accesses evs, a.kind ≠ .read → a.admitted r.writeHolding = true := by
  refine execRow_induction r row initial final evs ctl ok
    (fun _ acc => ∀ a ∈ RowEvent.accesses acc, a.kind ≠ .read → a.admitted r.writeHolding = true)
    ?_ ?_
  · intro a ha
    simp [RowEvent.accesses] at ha
  · intro row' s acc a added next t _ adv _ q0
    intro a' ha' hk
    rw [accesses_append, adv.one_access] at ha'
    rcases List.mem_append.mp ha' with h | h
    · exact q0 a' h hk
    · have e : a' = a := List.mem_singleton.mp h
      rw [e] at hk ⊢
      cases adv with
      | read ha _ _ => exact absurd (by rw [ha]) hk
      | consume ha hd _ _ =>
        unfold Access.defined at hd
        simp only [Bool.and_eq_true] at hd
        exact hd.2
      | write ha hd _ =>
        unfold Access.defined at hd
        simp only [Bool.and_eq_true] at hd
        exact hd.2
      | claim ha hd _ _ _ =>
        unfold Access.defined at hd
        simp only [Bool.and_eq_true] at hd
        exact hd.2

theorem writeHolding_mem {st : Strand P} (hw : st.within = []) {o : ObjId}
    (h : o ∈ st.reach.writeHolding) : o ∈ st.holding := by
  cases hh : st.holding.isEmpty with
  | true => simp [Strand.reach, StrandReach.writeHolding, hh, hw] at h
  | false =>
    unfold Strand.reach at h
    rw [hh] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    unfold StrandReach.writeHolding at h
    split at h
    · cases h
    · exact h

/-! ## A row writes only roots a strand does not read -/

/-- A row's event that names no root `Z` names: an access that writes or
consumes elsewhere, a reference bound elsewhere. -/
def RowApart (Z : Root → Prop) : RowEvent → Prop
  | .access a _ => a.kind ≠ .read → ¬ Z a.place.root
  | .refBind r _ _ => ¬ Z r

theorem put_setRoot {s t : Store} {p : Place} {w : Option Held} (h : s.put p w = some t) :
    ∃ v, t = s.setRoot p.root v := by
  obtain ⟨r, path⟩ := p
  cases path with
  | nil =>
    rw [Store.put_root] at h
    exact ⟨w, (Option.some.inj h).symm⟩
  | cons i path =>
    simp only [Store.put] at h
    split at h <;> try contradiction
    all_goals
      obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨_, rfl⟩

variable {Z : Root → Prop}

theorem put_sameOn {s t : Store} {p : Place} {w : Option Held} (h : s.put p w = some t)
    (hz : ¬ Z p.root) : SameOn Z s t := by
  obtain ⟨v, rfl⟩ := put_setRoot h
  refine ⟨fun r hr => Store.root?_setRoot_other s v (fun e => hz (e ▸ hr)), fun a n _ => ?_⟩
  cases v <;> exact Iff.rfl

/-- The records one instruction adds are its access and, for a write of a
reference to a whole root, the binding of that root. -/
theorem added_shape {r : StrandReach} {row next : Row P} {s t : Store} {a : Access}
    {added : List RowEvent} (adv : RowAdvance r row s a added next t) :
    ∀ e ∈ added, (∃ v, e = RowEvent.access a v) ∨
      (a.kind ≠ .read ∧ ∃ ts base, e = RowEvent.refBind a.place.root ts base) := by
  cases adv with
  | read ha _ _ =>
    intro e he
    simp only [List.mem_singleton] at he
    exact .inl ⟨_, he⟩
  | consume ha _ _ _ =>
    intro e he
    simp only [List.mem_singleton] at he
    exact .inl ⟨_, he⟩
  | write ha hd hp =>
    intro e he
    unfold RowEvent.ofWrite at he
    split at he
    · rcases List.mem_cons.mp he with rfl | he'
      · exact .inl ⟨_, rfl⟩
      · simp only [List.mem_singleton] at he'
        refine .inr ⟨?_, _, _, he'⟩
        intro hk
        rw [ha] at hk
        cases hk
    · simp only [List.mem_singleton] at he
      exact .inl ⟨_, he⟩
  | claim ha _ _ _ _ =>
    intro e he
    simp only [List.mem_singleton] at he
    exact .inl ⟨_, he⟩

/-- A row whose every write lies outside the roots `Z` names leaves the store
as it was at those roots and names no such root in its records. -/
theorem row_apart {r : StrandReach} {row : Row P} {initial final : Store} {evs : List RowEvent}
    {ctl : Control P} (ok : execRow r row initial [] = .ok final evs ctl)
    (hall : ∀ a ∈ RowEvent.accesses evs, a.kind ≠ .read → ¬ Z a.place.root) :
    SameOn Z initial final ∧ ∀ e ∈ evs, RowApart Z e := by
  refine execRow_induction r row initial final evs ctl ok
    (fun s acc => SameOn Z initial s ∧ ∀ e ∈ acc, RowApart Z e)
    ⟨SameOn.refl _, fun e he => by cases he⟩ ?_
  intro row' s acc a added next t _ adv exec q0
  obtain ⟨more, hm⟩ := own_execRow_extends r next t (acc ++ added) final evs ctl exec
  have hacc : a ∈ RowEvent.accesses evs := by
    rw [hm, accesses_append, accesses_append, adv.one_access]
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_singleton_self a))))
  have hz : a.kind ≠ .read → ¬ Z a.place.root := hall a hacc
  have hstore : SameOn Z s t := by
    rcases adv.storeEffect with ⟨e, _⟩ | ⟨v, hp, hk, _⟩
    · rw [e]
      exact SameOn.refl _
    · exact put_sameOn hp (hz hk)
  refine ⟨q0.1.trans hstore, ?_⟩
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact q0.2 e h
  · rcases added_shape adv e h with ⟨v, rfl⟩ | ⟨hk, ts, base, rfl⟩
    · exact hz
    · exact hz hk

/-! ## The step of a scope exit -/

theorem noteClaims_trace : ∀ (accs : List Access) (m : Machine P), (m.noteClaims accs).trace = m.trace
  | [], _ => rfl
  | a :: as, m => by
    have ih := noteClaims_trace as
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, ih]
    split <;> (try split) <;> rfl

theorem emit_new (m : Machine P) (y : StrandId) (ks : List EvKind) (hr : m.record = true) :
    ∃ new : List Event, (m.emit y ks).trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, e.kind ∈ ks := by
  refine ⟨ks.map fun k => ({ strand := y, kind := k, origin := m.originOf y } : Event), ?_, ?_⟩
  · unfold Machine.emit
    simp [hr]
  · intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    exact hk

theorem afterRow_new (m : Machine P) (y : StrandId) (store : Store) (evs : List RowEvent)
    (hr : m.record = true) :
    ∃ new : List Event, (m.afterRow y store evs).trace = m.trace ++ new.toArray ∧
      ∀ e ∈ new, ∃ ev ∈ evs, e.kind = ev.toEvKind := by
  obtain ⟨new, h1, h2⟩ := emit_new ({ m with store } : Machine P) y (evs.map RowEvent.toEvKind) hr
  refine ⟨new, ?_, ?_⟩
  · unfold Machine.afterRow
    rw [noteClaims_trace, h1]
  · intro e he
    obtain ⟨ev, hev, hk⟩ := List.mem_map.mp (h2 e he)
    exact ⟨ev, hev, hk.symm⟩

theorem afterRow_record (m : Machine P) (y : StrandId) (store : Store) (evs : List RowEvent)
    (hr : m.record = true) : (m.afterRow y store evs).record = true := by
  unfold Machine.afterRow
  rw [Machine.noteClaims_record, Machine.emit_record]
  exact hr

/-- The machine after a scope exit step: the store the row left, the trace the row's
events and the scope's end extend, and the other strands as they were. -/
theorem exit_step {C : Type} [Code C P] {c : C} {env : Env} {m m' : Machine P} {s : StrandId}
    {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}
    {es : List Root} {rs : List (Place × (Owned → List ObjId))} {n : P}
    (hend : m.ended = none) (hs : m.strand? s = some st) (hp : st.pending = [])
    (hmode : st.mode = .run) (hfr : st.frames = f :: callers) (hrec : m.record = true)
    (res : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs (.scopeExit es rs n))
    (step : stepBy c env m s = some m') :
    m'.store = store ∧ ∃ new : List Event,
      m'.trace = (m.afterRow st.id store evs).trace ++ new.toArray ∧ ∀ e ∈ new, e.kind = .scopeEnd es := by
  obtain ⟨u, e, hu⟩ := stepBy_next step
  have eq : m' = commit u e := by
    unfold stepBy at step
    simp only [hu] at step
    split at step
    · exact (Option.some.inj step).symm
    · cases step
  subst eq
  obtain ⟨_, ⟨st0, hs0, hc⟩, hex⟩ := stepStrand_next_shape hu
  have e0 : st = st0 := Option.some.inj (hs.symm.trans hs0)
  subst e0
  rw [stepStrand_row hend hs hc hex hp hmode] at hu
  unfold rowStep at hu
  have hreach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
  rw [hreach] at hu
  simp only [hfr, res] at hu
  simp only [applyControl] at hu
  split at hu
  · cases hu
    have hrec1 := afterRow_record m st.id store evs hrec
    split
    · refine ⟨?_, [], ?_, fun e he => by cases he⟩
      · simp only [commit, Machine.setStrand]
        rw [Machine.noteClaims_store, Machine.emit_store]
      · simp only [commit, Machine.setStrand]
        change (m.afterRow st.id store evs).trace = (m.afterRow st.id store evs).trace ++ #[]
        simp
    · obtain ⟨new, h1, h2⟩ := emit_new (m.afterRow st.id store evs) st.id [.scopeEnd es] hrec1
      refine ⟨?_, new, ?_, fun e he => ?_⟩
      · simp only [commit, Machine.setStrand]
        change (Machine.emit (m.afterRow st.id store evs) st.id [.scopeEnd es]).store = store
        rw [Machine.emit_store]
        unfold Machine.afterRow
        rw [Machine.noteClaims_store, Machine.emit_store]
      · simp only [commit, Machine.setStrand]
        exact h1
      · have := h2 e he
        simpa using this
  · cases hu


/-- Every write the row of a scope exit step makes lies outside the roots another
strand `t`, which holds none of the objects the stepping strand holds, reads. -/
theorem exit_writes_apart {C Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
    {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {store : Store}
    {evs : List RowEvent} {ctl : Control P} {t : StrandId} {held : List ObjId}
    (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok store evs ctl)
    (agrees : ∃ fn j b a, R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧
      R.stateAt fn j = some a ∧
      frameAgrees R.tc (R.val m f) m.store m.trace (R.rootTy st.frames m.store) b f.act [] [] a = true)
    (fid : f.act.1 = s) (within : st.within = []) (hne : t ≠ s)
    (hex : ∀ o ∈ st.holding, o ∉ held) :
    ∀ a ∈ RowEvent.accesses evs, a.kind ≠ .read → ¬ Readable t held a.place.root := by
  intro a ha hk
  have res' : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store evs ctl := res
  have hadm := row_admitted res' a ha hk
  cases hr : a.place.root with
  | state o =>
    have hmem : o ∈ st.reach.writeHolding := by
      simp only [Access.admitted, hr] at hadm
      exact List.contains_iff_mem.mp hadm
    exact fun hz => hex o (writeHolding_mem within hmem) hz
  | constant c =>
    exfalso
    simp only [Access.admitted, hr, beq_iff_eq] at hadm
    exact hk hadm
  | frozen o => exact fun hz => hz
  | word o => exact fun hz => hz
  | binding a' x =>
    have own : a'.1 = s → ¬ Readable t held (.binding a' x) :=
      fun h (hz : a'.1 = t) => hne (hz.symm.trans h)
    by_cases hact : a' = f.act
    · exact own (by rw [hact]; exact fid)
    · have hw : a.writes = true := by
        unfold Access.writes
        simpa using hk
      have hout : OutsideActivation f.act a.place := ⟨a', x, hr, hact⟩
      obtain ⟨fn, j, b, st', hn, hb, hstate, hag⟩ := agrees
      obtain ⟨e, he, hcat, q, hq, hqc⟩ :=
        writesUnderRow C P Ty R m s st f fn j b st' store evs ctl reach run hn hb hstate hag res a ha hw hout
      cases hroot : m.store.root? (.binding f.act (entryName e.path.param)) with
      | none =>
        rw [hroot] at hq
        simp at hq
      | some v =>
        rw [hroot] at hq
        obtain ⟨x0, hx0, rfl⟩ := heldRowPlaces_target hq
        cases ht : v.targets with
        | none =>
          rw [ht] at hx0
          simp at hx0
        | some ts =>
          rw [ht] at hx0
          have hx0' : x0 ∈ ts := hx0
          have acc' := (StackOrder.targetsAt reach hroot ht).1 x0 hx0'
          have hcov : a.place.root = x0.root := (ov_covers_iff.mp hqc).1
          have e1 : x0.root = .binding a' x := hcov.symm.trans hr
          rw [e1] at acc'
          have acc'' : a'.1 = f.act.1 ∧ a'.2 ≤ f.act.2 := acc'
          exact own (acc''.1.trans fid)

end ExitSeparate
end Kernel
