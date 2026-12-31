module

public import Whitefoot.OwnProofs.ExitPending
public import Whitefoot.OwnProofs.ExitScopeOwn
public import Whitefoot.ConcurrencyProof.MemberOtherSteps
public import Whitefoot.OwnProofs.RecordlessRuns

/-!
# Part L4, block E (#1605): a queued release of an object's root follows its end of life

A release of the root of a shared object, a frozen value or a one-word cell is
queued in one place: the end of life of that object, which has ended its life
first (`Kernel.endOfLife`). A scope exit queues the releases of bindings, as
does the retirement of an activation, and the release of a value queues only
ends of life (`OtherStep.release_ended`). So at every machine an execution
reaches, each such release in any strand's queue names an object whose life
has ended, and no step brings a dead object back (`OtherStep.DeadStays`).
-/

@[expose] public section


namespace Kernel.ExitHistory

open Strands

section Entries

variable {P : Type}

/-- The life of object `o` has ended at `u`. -/
def EndedAt (u : Machine P) (o : ObjId) : Prop :=
  ∃ b, u.obj? o = some b ∧ b.live = false

/-- Each release in `ps` of the root of an object names one with `D`. -/
def QueueEnded (D : ObjId → Prop) (ps : List Pending) : Prop :=
  ∀ (p : Place) (w : Owned → List ObjId) (k : ObjKind) (o : ObjId),
    Pending.release p w ∈ ps → p = ⟨k.root o, []⟩ → D o

/-- The queues of `xs` satisfy `QueueEnded D`. -/
def Dead (D : ObjId → Prop) (xs : List (Strand P)) : Prop :=
  ∀ x ∈ xs, QueueEnded D x.pending

/-- The roots of two objects are equal only for the same object. -/
theorem root_obj_eq {k k' : ObjKind} {o o' : ObjId} (h : k.root o = k'.root o') : o = o' := by
  cases k <;> cases k' <;> simp [ObjKind.root] at h <;> exact h

/-- The root of an object is no binding. -/
theorem root_ne_binding (k : ObjKind) (o : ObjId) (a : ActId) (x : String) :
    k.root o ≠ Root.binding a x := by
  cases k <;> simp [ObjKind.root]

variable {D : ObjId → Prop} {xs : List (Strand P)} {x : Strand P} {ps qs : List Pending}

theorem QueueEnded.nil : QueueEnded D [] := by
  intro p w k o hm
  exact absurd hm (by simp)

theorem QueueEnded.append (hx : QueueEnded D ps) (hy : QueueEnded D qs) : QueueEnded D (ps ++ qs) := by
  intro p w k o hm hp
  rcases List.mem_append.mp hm with h | h
  · exact hx p w k o h hp
  · exact hy p w k o h hp

theorem QueueEnded.tail {q : Pending} (h : QueueEnded D (q :: ps)) : QueueEnded D ps :=
  fun p w k o hm hp => h p w k o (List.mem_cons_of_mem _ hm) hp

/-- An object whose life has ended stays so. -/
theorem QueueEnded.lift {m n : Machine P} (h : QueueEnded (EndedAt m) ps)
    (d : OtherStep.DeadStays m n) : QueueEnded (EndedAt n) ps := by
  intro p w k o hm hp
  obtain ⟨b, hb, hd⟩ := h p w k o hm hp
  exact d o b hb hd

/-- Releases of bindings are of no object's root. -/
theorem QueueEnded.of_binding
    (h : ∀ p w, Pending.release p w ∈ ps → ∃ a x, p.root = Root.binding a x) : QueueEnded D ps := by
  intro p w k o hm hp
  obtain ⟨a, x, hr⟩ := h p w hm
  rw [hp] at hr
  exact (root_ne_binding k o a x hr).elim

/-- The releases a scope exit queues are of bindings. -/
theorem QueueEnded.of_exit {rs : List (Place × (Owned → List ObjId))}
    (h : ∀ pw ∈ rs, ∃ a x, pw.1.root = Root.binding a x) : QueueEnded D (queued rs) := by
  apply QueueEnded.of_binding
  intro p w hm
  unfold queued at hm
  obtain ⟨⟨q, wq⟩, hq, he⟩ := List.mem_map.mp hm
  cases he
  exact h _ hq

/-- The release of a spawned result and the retirement of its activation. -/
theorem QueueEnded.discarded {a : ActId} {walk : Owned → List ObjId} :
    QueueEnded D [Pending.release (discardedResultPlace a) walk, Pending.drop a] := by
  apply QueueEnded.of_binding
  intro p w hm
  simp only [List.mem_cons, List.mem_nil_iff, or_false, reduceCtorEq, Pending.release.injEq] at hm
  obtain ⟨rfl, _⟩ := hm
  exact ⟨a, "%spawn-result", rfl⟩

/-- Entries that name only objects whose life has ended at `u`. -/
theorem QueueEnded.of_entries {u : Machine P} (hD : ∀ o, EndedAt u o → D o)
    (h : ∀ e ∈ ps, OtherStep.EndedEntry u e) : QueueEnded D ps := by
  intro p w k o hm hp
  obtain ⟨o', b, hb, d, e⟩ := h _ hm
  have h1 : b.kind.root o' = k.root o := congrArg Place.root (e.symm.trans hp)
  have h2 := root_obj_eq h1
  subst h2
  exact hD _ ⟨b, hb, d⟩

theorem Dead.set (h : Dead D xs) (new : QueueEnded D x.pending) : Dead D (setL xs x) := by
  intro y hy
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  let y := if z.id == x.id then x else z
  change QueueEnded D y.pending
  unfold y
  split
  · exact new
  · exact h z hz

theorem Dead.empty (h : Dead D xs) (none : x.pending = []) : Dead D (setL xs x) :=
  h.set (by rw [none]; exact QueueEnded.nil)

theorem Dead.start (h : Dead D xs) (none : x.pending = []) : Dead D (xs ++ [x]) := by
  intro y hy
  rcases List.mem_append.mp hy with old | new
  · exact h y old
  · obtain rfl := List.mem_singleton.mp new
    rw [none]
    exact QueueEnded.nil

end Entries

variable {C P Ty : Type} {D : ObjId → Prop} {s : StrandId} {p : Pending}
  {m n : Machine P} {st : Strand P} {e : List Effect}

/-- The strand's pending step keeps what is queued. -/
theorem Dead.pending (inv : OtherStep.Inv m) {x : Strand P} (hx : x ∈ m.strands)
    (hxp : x.pending = p :: st.pending)
    (hD : ∀ y : Machine P, y.objects = n.objects → ∀ o, EndedAt y o → D o)
    (h : Dead D m.strands) (rest : QueueEnded D st.pending)
    (step : pendingStep m st p = .next n e) : Dead D n.strands := by
  cases p with
  | release q walk =>
    simp only [pendingStep] at step
    split at step
    · rename_i y ys hy
      cases step
      rw [setStrand_strands, release_strands hy]
      apply h.set
      exact QueueEnded.append
        (QueueEnded.of_entries (hD y rfl) (OtherStep.release_ended hy).2) rest
    · cases step
  | endOfLife o recv =>
    simp only [pendingStep] at step
    split at step
    · rename_i y ys hy
      cases step
      rw [setStrand_strands, endOfLife_strands hy]
      apply h.set
      exact QueueEnded.append
        (QueueEnded.of_entries (hD y rfl) (OtherStep.endOfLife_ended inv hx hxp hy).2) rest
    · cases step
  | drop act =>
    simp only [pendingStep] at step
    split at step
    · cases step
    · cases step
      simp only [setStrand_strands, Machine.dropActivation, Machine.dropActivations, Machine.emit_strands]
      apply h.set
      exact rest

theorem Dead.returned (h : Dead D m.strands) {env : Env} {f : Frame P}
    {callers : List (Frame P)} {r : List Owned} {accs : List Access} {eff : List Effect}
    (empty : st.pending = [])
    (hc : applyControl env m st f callers (.ret r) accs eff = .next n e) :
    Dead D n.strands := by
  cases callers <;> simp only [applyControl] at hc
  all_goals
    repeat' split at hc
    all_goals first
      | (cases hc; done)
      | (cases hc; rw [Machine.emit_strands]; exact h)
      | (cases hc; rw [setStrand_strands]; apply h.empty; exact empty)
      | (cases hc; rw [setStrand_strands, Machine.lastReturn_strands]; apply h.empty; exact empty)
      | (rename_i hw; have same := lifecycleWrite_strands hw
         cases hc
         rw [setStrand_strands, same]
         apply h.set
         exact QueueEnded.discarded)
      | (rename_i hw; have same := writePairs_strands hw
         cases hc
         simp only [setStrand_strands, same, Machine.dropActivation, Machine.dropActivations,
           Machine.emit_strands]
         apply h.empty
         exact empty)

theorem Dead.control (hD : ∀ y : Machine P, y.objects = n.objects → ∀ o, EndedAt y o → D o)
    (h : Dead D m.strands) {env : Env} {f : Frame P}
    {callers : List (Frame P)} {ctl : Control P} {accs : List Access} {eff : List Effect}
    (empty : st.pending = []) (red : st.redirect = [])
    (ok : (ctl.realizable || ctl.concurrent) = true)
    (exit : ∀ ends rs next, ctl = .scopeExit ends rs next →
      QueueEnded D (queued rs))
    (tail : ∀ entry args rs, ctl = .tail entry args rs →
      QueueEnded D (queued rs ++ [.drop f.act]))
    (hc : applyControl env m st f callers ctl accs eff = .next n e) : Dead D n.strands := by
  cases ctl
  case goto => rw [goto_strands hc]; apply h.empty; exact empty
  case scopeExit ends rel next =>
    simp only [applyControl] at hc
    split at hc
    · cases hc
      rw [setStrand_strands]
      have same : (if (ends.map (Root.binding f.act)).isEmpty then m
        else m.emit st.id [.scopeEnd (ends.map (Root.binding f.act))]).strands = m.strands := by
        split
        · rfl
        · exact Machine.emit_strands ..
      rw [same]
      apply h.set
      simp only [empty, List.nil_append, List.map_map, Function.comp_def, Strand.reached_nil red]
      exact exit ends rel next rfl
    · cases hc
  case call => rw [call_strands hc]; apply h.empty; exact empty
  case ret => exact h.returned empty hc
  case create => rw [ctlCreate_strands hc]; apply h.empty; exact empty
  case start =>
    simp only [applyControl] at hc
    cases hc
    simp only [setStrand_strands, Machine.emit_strands, setCounts_strands]
    apply Dead.empty
    · apply h.start; rfl
    · exact empty
  case join => rw [join_strands hc]; apply h.empty; exact empty
  case joinOne =>
    obtain ⟨_, _, _, _, _, same⟩ := joinOne_strands hc
    rw [same]
    apply h.empty
    exact empty
  case share => rw [ctlShare_strands hc]; apply h.empty; exact empty
  case atomicBegin => rw [(ctlAtomicBegin_strands hc).2]; apply h.empty; exact empty
  case atomicEnd next =>
    simp only [applyControl] at hc
    split at hc
    · rename_i y ys he
      cases hc
      rw [setStrand_strands, OwnStep.complete_strands _ he]
      apply h.set
      have base : QueueEnded D st.pending := by
        rw [empty]
        exact QueueEnded.nil
      exact QueueEnded.append
        (QueueEnded.of_entries (hD y rfl) (OtherStep.complete_ended he).2) base
    · cases hc
  case close handle dest next =>
    simp only [applyControl] at hc
    split at hc
    · rename_i y ys he
      cases hc
      rw [setStrand_strands, OwnStep.close_strands he]
      apply h.set
      have base : QueueEnded D st.pending := by
        rw [empty]
        exact QueueEnded.nil
      exact QueueEnded.append
        (QueueEnded.of_entries (hD y rfl) (OtherStep.close_ended he).2) base
    · cases hc
  case input => rw [ctlInput_strands hc]; apply h.empty; exact empty
  case host =>
    obtain ⟨_, same, _⟩ := ctlHost_strands hc
    rw [same]
    apply h.empty
    exact empty
  case endExecution => rw [ctlEnd_strands hc]; exact h
  case tail entry args rel =>
    rw [tail_strands hc]
    apply h.set
    simp only [empty, List.nil_append, List.map_map, Function.comp_def, Strand.reached_nil red]
    exact tail entry args rel rfl
  all_goals simp [Control.realizable, Control.concurrent] at ok

variable [Code C P]

/-- A step of one strand keeps what is queued: it queues the release of an
object's root only at its end of life. -/
theorem Dead.strand [DecidableEq Ty] {R : SeqRun C P Ty} {K : Machine P → Prop} (h : Dead D m.strands)
    (reach : R.ReachedWith K m)
    (hD : ∀ y : Machine P, y.objects = n.objects → ∀ o, EndedAt y o → D o)
    (step : stepStrand R.code R.env m s = .next n e) : Dead D n.strands := by
  obtain ⟨hend, ⟨st, hs, hc⟩, hex⟩ := stepStrand_next_shape step
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have shape := (reached_strands reach.1 reach.2.2.1).2.2 st mem
  cases hp : st.pending with
  | cons p ps =>
    have old := h st mem
    rw [hp] at old
    rw [stepStrand_pending hend hs hc hex hp] at step
    exact Dead.pending reach.2.2.1.owes mem
      (st := { st with steps := st.steps + 1, pending := ps }) hp hD h old.tail step
  | nil =>
    rcases shape.mode with mode | ⟨g, rest, ids, next, hfr, mode, _⟩ |
        ⟨g, rest, o, hd, seen, next, hfr, mode, _, _⟩ |
        ⟨g, rest, k, dest, writes, produced, hfr, mode⟩
    · rw [stepStrand_row hend hs hc hex hp mode] at step
      unfold rowStep at step
      have hr : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
      rw [hr] at step
      cases hfr : st.frames with
      | nil => simp [hfr] at step
      | cons f callers =>
        cases res : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck why => simp [hfr, res] at step
        | ok store es ctl =>
          have run : R.Running m s st f :=
            ⟨⟨reach.2.2.1, reach.2.2.1.busy_row res, reach.2.2.1.calm hex⟩, hend, hs, hp, mode, callers, hfr⟩
          simp only [hfr, res] at step
          replace step := reach.plain run hfr step
          obtain ⟨_, _, _, hz⟩ := realizes_at reach.1 run
          rw [res] at hz
          obtain ⟨_, _, _, _, acts, _⟩ := stepRealizes_ok hz
          simp only [stepActs, Bool.and_eq_true] at acts
          have post : Dead D (m.afterRow st.id store es).strands := by
            rw [Machine.afterRow_strands]
            exact h
          refine Dead.control hD post (st := { st with steps := st.steps + 1, frames := f :: callers })
            hp shape.redirect (controlMatches_realizable acts.2) ?_ ?_ step
          · intro ends rs next eq
            subst ctl
            refine QueueEnded.of_exit fun pw hpw => ?_
            obtain ⟨x, hx⟩ := ScopeOwn.exit_places reach run res rfl pw hpw
            exact ⟨f.act, x, hx⟩
          · intro entry args rs eq
            subst ctl
            refine QueueEnded.append (QueueEnded.of_exit fun pw hpw => ?_) (QueueEnded.of_binding ?_)
            · obtain ⟨x, hx⟩ := ScopeOwn.exit_places reach run res rfl pw hpw
              exact ⟨f.act, x, hx⟩
            · intro p w mem
              cases List.mem_singleton.mp mem
    · simp only [stepStrand, hend, hs, hc, hex, hp, mode, Bool.false_eq_true, ↓reduceIte] at step
      split at step
      · cases step
      split at step
      · rename_i m₃ h₃
        split at step
        · rename_i m₄ h₄
          cases step
          simp only [setStrand_strands, Machine.dropActivations, Machine.emit_strands,
            joinResults_strands _ _ _ h₄, reduceCells_strands _ _ _ _ h₃]
          apply h.empty
          simp [Strand.goto, hfr]
        · cases step
      · cases step
    · simp only [stepStrand, hend, hs, hc, hex, hp, mode, Bool.false_eq_true, ↓reduceIte,
        atomicStep] at step
      repeat' split at step
      all_goals first
        | (cases step; done)
        | (cases step
           simp only [setStrand_strands, Machine.emit_strands]
           apply h.empty
           simp [Strand.goto, hfr])
    · rw [resumed_strands hend hs hc hex hp hfr mode step]
      apply h.empty
      exact hp

/-- The release of the root of an object that a strand's queue holds, at a
machine an execution reaches, is of one whose life has ended. -/
def PendingObjectsEnded (m : Machine P) : Prop := Dead (EndedAt m) m.strands

/-- At each machine an execution of a realized program reaches, a release of
the root of an object in any strand's queue names an object whose life has
ended. A scope exit queues only releases of bindings, and an end of life ends
the life of its object before it queues the release of its root. -/
theorem pendingObjectsEnded [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P} {now : Prop}
    {K : Machine P → Prop} (reach : R.ReachedOver now K m) : PendingObjectsEnded m := by
  refine reach.invariant (fun m => PendingObjectsEnded m) ?_ ?_
  · intro x hx p w k o hm
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at hx
    subst hx
    simp at hm
  intro x y src hr _ h step
  have path := hr.2.2.1
  have ds := path.deadStays step
  have lifted : Dead (EndedAt y) x.strands := fun t ht => QueueEnded.lift (h t ht) ds
  have hD : ∀ z : Machine P, z.objects = y.objects → ∀ o, EndedAt z o → EndedAt y o := by
    intro z hz o ⟨b, hb, hd⟩
    refine ⟨b, ?_, hd⟩
    unfold Machine.obj? at hb ⊢
    rw [← hz]
    exact hb
  cases path.steps step with
  | shift sh =>
    unfold PendingObjectsEnded
    rw [sh.strands, setStrand_strands]
    refine lifted.set (QueueEnded.of_binding fun _ _ mem => ?_)
    cases mem
  | honest step => ?_
  cases src with
  | host =>
    obtain ⟨_, _, _, _, _, _, _, mem, _, _, mode, same⟩ := HostCalls.produced_strands step
    have idle := HostCalls.idle hr.1 path mem ⟨_, _, _, _, _, mode⟩
    unfold PendingObjectsEnded
    rw [same]
    exact Dead.empty lifted idle
  | terminate =>
    obtain ⟨_, _, _, same, _⟩ := stepAt_terminate step
    unfold PendingObjectsEnded
    rw [same]
    exact lifted
  | strand id =>
    change stepBy R.code R.env x id = some y at step
    obtain ⟨z, eff, hs⟩ := stepBy_next step
    unfold stepBy at step
    simp only [hs] at step
    split at step
    · obtain rfl := Option.some.inj step
      exact Dead.strand (R := R) (n := z) lifted hr hD hs
    · cases step

end Kernel.ExitHistory
