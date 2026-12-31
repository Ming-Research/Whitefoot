module

public import Whitefoot.ConcurrencyProof.HandleOrder
public import Whitefoot.OwnProofs.HandleCount

/-! # The steps that end handles (#1949)

A strand ends handles in a step only by a release it owes or a row whose
control closes a handle or completes a statement (`StepUses.Ending`). Such a
step makes every access before the first end, and each end takes one handle
from the count of its object (`ending_split`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel
namespace HandleSteps

open StepUses HandleCount

variable {P : Type} {m u n : Machine P} {y : StrandId} {o : ObjId}

/-- An event that ends no handle, closes none and completes no statement. -/
def Placid (k : EvKind) : Prop := ∀ o, k ≠ .handleEnd o ∧ k ≠ .close o ∧ k ≠ .atomicEnd o

/-- An event of the end of a handle to one of `os`. -/
def Finishes (os : List ObjId) (k : EvKind) : Prop :=
  ∃ o ∈ os, k = .handleEnd o ∨ k = .close o ∨ k = .atomicEnd o

/-- `n` appends placid events and leaves each object's count. -/
def Calm (m n : Machine P) : Prop :=
  m.record = true → n.record = true ∧ ∃ es : List Event, n.trace.toList = m.trace.toList ++ es ∧
    (∀ e ∈ es, Placid e.kind) ∧ ∀ o, n.outstanding o = m.outstanding o

/-- `n` appends the ends of handles, one for each taken from a count. -/
def Drained (m n : Machine P) : Prop :=
  m.record = true → n.record = true ∧ ∃ (fs : List Event) (os : List ObjId),
    n.trace.toList = m.trace.toList ++ fs ∧ (∀ e ∈ fs, Finishes os e.kind) ∧
      ∀ o, n.outstanding o + os.count o = m.outstanding o

/-- `n` appends placid events and then ends of handles. -/
def Split (m n : Machine P) : Prop :=
  m.record = true → ∃ (es fs : List Event) (os : List ObjId),
    n.trace.toList = m.trace.toList ++ (es ++ fs) ∧ (∀ e ∈ es, Placid e.kind) ∧
      (∀ e ∈ fs, Finishes os e.kind) ∧ ∀ o, n.outstanding o + os.count o = m.outstanding o

theorem placid_of_idle {k : EvKind} (h : Idle k) : Placid k := by
  intro o
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rintro rfl
    have := h o
    simp [EvKind.usesObject, EvKind.objectUse] at this

theorem placid_access (a : Access) : Placid (.access a) := fun _ => ⟨nofun, nofun, nofun⟩

theorem Calm.trans (h : Calm m u) (g : Calm u n) : Calm m n := by
  intro r
  obtain ⟨r', es, tr, calm, count⟩ := h r
  obtain ⟨r'', fs, tr', calm', count'⟩ := g r'
  refine ⟨r'', es ++ fs, by rw [tr', tr, List.append_assoc], fun e he => ?_, fun o => (count' o).trans (count o)⟩
  exact (List.mem_append.mp he).elim (calm e) (calm' e)

theorem Calm.emit (m : Machine P) (y : StrandId) (ks : List EvKind) (h : ∀ k ∈ ks, Placid k) :
    Calm m (m.emit y ks) := by
  intro r
  refine ⟨by rw [Machine.emit_record]; exact r, _, ChildEvents.emit_trace m y ks r, fun e he => ?_,
    outstanding_emit m y ks⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
  exact h k hk

/-- A change of the machine's store alone. -/
theorem Calm.same (tr : n.trace = m.trace) (rc : n.record = m.record)
    (count : ∀ o, n.outstanding o = m.outstanding o) : Calm m n :=
  fun r => ⟨rc.trans r, [], by rw [tr, List.append_nil], fun _ h => (by cases h), count⟩

theorem Drained.refl (m : Machine P) : Drained m m :=
  fun r => ⟨r, [], [], by simp, fun _ h => (by cases h), fun _ => rfl⟩

theorem Drained.trans (h : Drained m u) (g : Drained u n) : Drained m n := by
  intro r
  obtain ⟨r', es, os, tr, ends, count⟩ := h r
  obtain ⟨r'', fs, qs, tr', ends', count'⟩ := g r'
  refine ⟨r'', es ++ fs, os ++ qs, by rw [tr', tr, List.append_assoc], fun e he => ?_, fun o => ?_⟩
  · rcases List.mem_append.mp he with he | he
    · obtain ⟨o, ho, k⟩ := ends e he
      exact ⟨o, List.mem_append_left _ ho, k⟩
    · obtain ⟨o, ho, k⟩ := ends' e he
      exact ⟨o, List.mem_append_right _ ho, k⟩
  · have a := count o
    have b := count' o
    rw [List.count_append]
    omega

theorem Calm.then (h : Calm m u) (g : Drained u n) : Split m n := by
  intro r
  obtain ⟨r', es, tr, calm, count⟩ := h r
  obtain ⟨_, fs, os, tr', ends, count'⟩ := g r'
  exact ⟨es, fs, os, by rw [tr', tr, List.append_assoc], calm, ends, fun o => (count' o).trans (count o)⟩

theorem Calm.before (h : Calm m u) (g : Split u n) : Split m n := by
  intro r
  obtain ⟨r', es, tr, calm, count⟩ := h r
  obtain ⟨gs, fs, os, tr', calm', ends, count'⟩ := g r'
  refine ⟨es ++ gs, fs, os, by rw [tr', tr]; simp only [List.append_assoc], fun e he => ?_, ends,
    fun o => (count' o).trans (count o)⟩
  exact (List.mem_append.mp he).elim (calm e) (calm' e)

theorem Split.same (h : Split m u) (tr : n.trace = u.trace)
    (count : ∀ o, n.outstanding o = u.outstanding o) : Split m n := by
  intro r
  obtain ⟨es, fs, os, tr', calm, ends, count'⟩ := h r
  exact ⟨es, fs, os, by rw [tr, tr'], calm, ends, fun o => by rw [count o]; exact count' o⟩

/-- The end of one handle, after the event `ks` names of it. -/
theorem ended_one {ks : List EvKind} {r : Option Place} {ps : List Pending}
    (named : ∀ k ∈ ks, Finishes [o] k) (ok : endHandle (m.emit y ks) y o r = .ok (n, ps)) : Drained m n := by
  intro rec
  have rec' : (m.emit y ks).record = true := by
    rw [Machine.emit_record]
    exact rec
  have tr := ChildEvents.emit_trace m y ks rec
  have before := outstanding_emit m y ks
  generalize m.emit y ks = u at ok rec' tr before
  simp only [endHandle] at ok
  split at ok
  · cases ok
  rename_i ob found
  split at ok
  · cases ok
  rename_i more
  have pos : ob.handles ≠ 0 := by simpa using more
  have done : Drained m ((u.setObj o { ob with handles := ob.handles - 1, ended := ob.ended + 1 }).emit y
      [.handleEnd o]) := by
    intro _
    have lists := ChildEvents.emit_trace (u.setObj o { ob with handles := ob.handles - 1, ended := ob.ended + 1 })
      y [.handleEnd o] rec'
    rw [show (u.setObj o { ob with handles := ob.handles - 1, ended := ob.ended + 1 }).trace = u.trace from rfl,
      tr, List.append_assoc] at lists
    refine ⟨by rw [Machine.emit_record]; exact rec', _, [o], lists, fun e he => ?_, fun q => ?_⟩
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
        exact named k hk
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
        exact ⟨o, List.mem_singleton.mpr rfl, .inl (List.mem_singleton.mp hk)⟩
    · rw [← before q, outstanding_emit, ReleaseTrace.outstanding_set found]
      by_cases e : q = o
      · subst e
        simp only [↓reduceIte, Machine.outstanding, found, Option.map_some, Option.getD_some,
          List.count_cons_self, List.count_nil]
        omega
      · rw [ite_eq_right e, List.count_eq_zero.mpr (by simpa using e)]
        rfl
  split at ok <;>
  · cases ok
    exact done rec

theorem ended_all : ∀ {os : List ObjId} {m : Machine P} {ps : List Pending},
    endHandles m y os = .ok (n, ps) → Drained m n
  | [], _, _, ok => by
    cases ok
    exact .refl _
  | o :: os, m, ps, ok => by
    rw [endHandles] at ok
    split at ok <;> try contradiction
    rename_i first
    split at ok <;> try contradiction
    rename_i rest
    cases ok
    exact (ended_one (ks := []) (fun _ h => (by cases h))
      ((congrArg (fun z => endHandle z y o none) (FrameReads.emit_nil m y)).trans first)).trans (ended_all rest)

theorem ended_statement : ∀ {os : List ObjId} {m : Machine P} {ps : List Pending},
    completeStatement m y os = .ok (n, ps) → Drained m n
  | [], _, _, ok => by
    cases ok
    exact .refl _
  | o :: os, m, ps, ok => by
    rw [completeStatement] at ok
    split at ok <;> try contradiction
    rename_i first
    split at ok <;> try contradiction
    rename_i rest
    cases ok
    refine (ended_one (fun k hk => ?_) first).trans (ended_statement rest)
    exact ⟨o, List.mem_singleton.mpr rfl, .inr (.inr (List.mem_singleton.mp hk))⟩

theorem closed_split {hs : List ObjId} {q d : Place} {ps : List Pending}
    (ok : Kernel.close m y hs q d = .ok (n, ps)) : Split m n := by
  simp only [Kernel.close] at ok
  split at ok <;> try contradiction
  rename_i x t _ _ _ _
  have parts : ∀ z : Machine P, z.record = true →
      (z.emit y [.access { kind := .consume, place := q }, .close x]) =
      (z.emit y [.access { kind := .consume, place := q }]).emit y [.close x] := by
    intro z r
    unfold Machine.emit
    simp [r, Machine.originOf, Machine.strand?, Machine.noteBindings]
    exact Array.ext' (by simp)
  intro rec
  rw [parts { m with store := t } rec] at ok
  refine (((Calm.same (n := { m with store := t }) rfl rfl fun _ => rfl).trans
    (.emit _ y _ fun k hk => ?_)).then (ended_one (fun k hk => ?_) ok)) rec
  · rw [List.mem_singleton.mp hk]
    exact placid_access _
  · exact ⟨x, List.mem_singleton.mpr rfl, .inr (.inl (List.mem_singleton.mp hk))⟩

theorem released_split {walk : Owned → List ObjId} {p : Place} {ps : List Pending}
    (ok : Kernel.release walk m y p = .ok (n, ps)) : Split m n := by
  unfold Kernel.release at ok
  split at ok <;> try contradiction
  rename_i w t _ _
  have changed : Calm m
      (({ m with store := t } : Machine P).emit y [.access { kind := .consume, place := p }]) :=
    (Calm.same (n := { m with store := t }) rfl rfl fun _ => rfl).trans (.emit _ y _ fun k hk => by
      rw [List.mem_singleton.mp hk]
      exact placid_access _)
  repeat' split at ok
  all_goals first
    | (cases ok; exact changed.then (.refl _))
    | exact changed.then (ended_all ok)
    | exact (changed.trans (.emit _ y _ fun k hk => by
        rw [List.mem_singleton.mp hk]
        exact fun _ => ⟨nofun, nofun, nofun⟩)).then (ended_all ok)

theorem row_calm (store : Store) (evs : List RowEvent) (accs : List Access) :
    Calm m ((({ m with store } : Machine P).emit y (evs.map RowEvent.toEvKind)).noteClaims accs) := by
  refine (Calm.same (n := { m with store := store }) rfl rfl fun _ => rfl).trans
    ((Calm.emit _ y (evs.map RowEvent.toEvKind) fun k hk => ?_).trans
      (.same (PlaceFrame.trace_note _ _) (Machine.noteClaims_record _ _) fun o => ?_))
  · obtain ⟨ev, _, rfl⟩ := List.mem_map.mp hk
    cases ev <;> exact fun _ => ⟨nofun, nofun, nofun⟩
  · unfold Machine.outstanding
    rw [HeldLive.handles_noteClaims]

section
variable {C : Type} [Code C P] {c : C} {env : Env} {s : StrandId} {x : Strand P}

/-- A step that ends handles makes its accesses before the ends, and each end
takes one from the count of its object. -/
theorem ending_split (step : stepAt c env m (.strand s) = some n) (look : m.strand? s = some x)
    (ends : StepUses.Ending c m x) : Split m n := by
  obtain ⟨b, es, raw⟩ := stepBy_next (step : stepBy c env m s = some n)
  obtain ⟨hend, ⟨x', look', active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl : x = x' := Option.some.inj (look.symm.trans look')
  rw [ReplaySteps.commitOf step raw]
  suffices Split m b from this.same rfl fun _ => rfl
  rcases ends with ⟨p, walk, rest, owes⟩ | ⟨f, callers, store, evs, ctl, ran, ends⟩
  · simp only [stepStrand, hend, look, active, room, owes, Bool.false_eq_true, ↓reduceIte, pendingStep] at raw
    split at raw <;> try contradiction
    rename_i done
    cases raw
    exact (released_split done).same rfl fun _ => rfl
  · simp only [stepStrand, hend, look, active, room, ran.owes, ran.mode, Bool.false_eq_true,
      ↓reduceIte] at raw
    unfold rowStep at raw
    split at raw
    · cases raw
    rename_i f' callers' frames
    obtain ⟨rfl, rfl⟩ := List.cons.inj (ran.frames.symm.trans frames)
    split at raw
    · cases raw
    rename_i store' evs' ctl' row
    have same := ran.row.symm.trans row
    injection same with _ _ same
    subst same
    have plain : ctl'.endsWindow = false := by cases ctl' <;> first | rfl | cases ends
    dsimp only at raw
    rw [rowStamp_plain c m store' x f callers plain, windowStrand_plain _ callers _ plain,
      WindowStamp.kinds_none] at raw
    have base := row_calm (m := m) (y := x.id) store' evs' (RowEvent.accesses evs')
    cases ctl with
    | close h d next =>
      simp only [applyControl] at raw
      split at raw <;> try contradiction
      rename_i done
      cases raw
      exact (base.before (closed_split done)).same rfl fun _ => rfl
    | atomicEnd next =>
      simp only [applyControl] at raw
      split at raw <;> try contradiction
      rename_i done
      cases raw
      exact (base.then (ended_statement done)).same rfl fun _ => rfl
    | _ => cases ends

end

end HandleSteps
end Kernel
