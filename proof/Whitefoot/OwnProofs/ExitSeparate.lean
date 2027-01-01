module

public import Whitefoot.OwnProofs.StrandLocal
public import Whitefoot.OwnProofs.ExitHistory
public import Whitefoot.OwnProofs.Cover
public import Whitefoot.OwnProofs.RowSteps

/-!
# What a row writes, for the other strands (#1586)

A row of strand `s` writes only places under bindings of activations of `s`
and under the state of objects `s` holds: a write to a binding of another
activation lies under a place a `writes` entry selects below a reference
parameter's entry target (`WritesUnderRow`), and the roots that target selects
are the activation's accessible roots; a write to a shared object's state is
admitted only for an object the strand holds [SHARE-2, SHARE-3]. So the row
changes the store and the trace only at roots that another strand `t`, which
holds none of what `s` holds, does not read (`StrandLocal.Readable`).
-/

@[expose] public section


namespace Kernel
namespace ExitSeparate

open StrandLocal

variable {P : Type}

/-! ## What a strand's write holdings are -/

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
    · exact List.mem_of_mem_take h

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
    rw [hm, RowEvent.accesses_append, RowEvent.accesses_append, adv.one_access]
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

/-! ## The events a row adds, and the roots it writes -/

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

/-- Every write a row makes lies outside the roots another strand `t`, which
holds none of the objects the stepping strand holds, reads, where each write
outside the activation is under a place a reference it was passed selects. -/
theorem writes_apart_under {C Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}
    {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {store : Store}
    {evs : List RowEvent} {ctl : Control P} {t : StrandId} {held : List ObjId}
    (reach : R.Reached m) (res : R.result m st f = .ok store evs ctl)
    (under : ∀ a ∈ RowEvent.accesses evs, a.kind ≠ .read → OutsideActivation f.act a.place →
      ∃ e : RowEntry, ∃ q ∈ heldRowPlaces e.path (m.store.root? (.binding f.act (entryName e.path.param))),
        q.covers a.place = true)
    (fid : R.order.home f.act.1 = s) (within : st.within = []) (hne : t ≠ s)
    (hex : ∀ o ∈ st.holding, o ∉ held) :
    ∀ a ∈ RowEvent.accesses evs, a.kind ≠ .read → ¬ Readable R.order.home t held a.place.root := by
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
    have own : R.order.home a'.1 = s → ¬ Readable R.order.home t held (.binding a' x) :=
      fun h (hz : R.order.home a'.1 = t) => hne (hz.symm.trans h)
    by_cases hact : a' = f.act
    · exact own (by rw [hact]; exact fid)
    · have hout : OutsideActivation f.act a.place := ⟨a', x, hr, hact⟩
      obtain ⟨e, q, hq, hqc⟩ := under a ha hk hout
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
          have near : R.order.home a'.1 = R.order.home f.act.1 := acc'.1
          exact own (near.trans fid)

/-- Every write a row makes lies outside the roots another
strand `t`, which holds none of the objects the stepping strand holds, reads. -/
theorem exit_writes_apart {C Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}
    {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {store : Store}
    {evs : List RowEvent} {ctl : Control P} {t : StrandId} {held : List ObjId}
    (reach : R.Reached m) (run : R.Running m s st f)
    (res : R.result m st f = .ok store evs ctl)
    (agrees : ∃ fn j b a, R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧
      R.stateAt fn j = some a ∧
      frameAgrees R.lent R.tc (R.val m f) m.store m.trace (R.rootTy st.frames m.store) b f.act [] [] a = true)
    (fid : R.order.home f.act.1 = s) (within : st.within = []) (hne : t ≠ s)
    (hex : ∀ o ∈ st.holding, o ∉ held) :
    ∀ a ∈ RowEvent.accesses evs, a.kind ≠ .read → ¬ Readable R.order.home t held a.place.root := by
  refine writes_apart_under reach res (fun a ha hk hout => ?_) fid within hne hex
  have hw : a.writes = true := by
    unfold Access.writes
    simpa using hk
  obtain ⟨fn, j, b, st', hn, hb, hstate, hag⟩ := agrees
  obtain ⟨e, _, _, q, hq, hqc⟩ :=
    writesUnderRow C P Ty R m s st f fn j b st' store evs ctl reach run hn hb hstate hag res a ha hw hout
  exact ⟨e, q, hq, hqc⟩

/-- The same of a row of a library body. -/
theorem library_writes_apart {C Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}
    {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {store : Store}
    {evs : List RowEvent} {ctl : Control P} {t : StrandId} {held : List ObjId}
    (reach : R.Reached m) (library : R.SuppliedRow m st f) (res : R.result m st f = .ok store evs ctl)
    (fid : R.order.home f.act.1 = s) (within : st.within = []) (hne : t ≠ s)
    (hex : ∀ o ∈ st.holding, o ∉ held) :
    ∀ a ∈ RowEvent.accesses evs, a.kind ≠ .read → ¬ Readable R.order.home t held a.place.root := by
  refine writes_apart_under reach res (fun a ha hk hout => ?_) fid within hne hex
  rcases library.under res ha hk with ⟨x, own⟩ | ⟨_, b, _, _, q, hq, cover⟩
  · obtain ⟨_, _, root, ne⟩ := hout
    exact (ne (Root.binding.inj (root.symm.trans own)).1).elim
  · obtain ⟨e, _, mem⟩ := List.mem_flatMap.mp hq
    by_cases writes : e.cat = .writes
    · simp only [writes, beq_self_eq_true, ↓reduceIte] at mem
      exact ⟨e, q, mem, cover⟩
    · simp [writes] at mem

end ExitSeparate
end Kernel

namespace Kernel

namespace OtherSteps

section Order

variable {e : Event}

/-- An emission appends events of its kinds, or nothing where the machine
keeps no trace. -/
theorem emit_appends {P : Type} (m : Machine P) (s : StrandId) (ks : List EvKind) :
    ∃ new : List Event, (m.emit s ks).trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, e.kind ∈ ks := by
  cases record : m.record with
  | true => exact ExitSeparate.emit_new m s ks record
  | false =>
    refine ⟨[], ?_, fun _ h => by cases h⟩
    unfold Machine.emit
    simp [record]

end Order

end OtherSteps

end Kernel
