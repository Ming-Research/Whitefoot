module

public import Whitefoot.CallProof.CallWritten
public import Whitefoot.DescribeProof.Returns.EntryCopies
public import Whitefoot.DescribeProof.Returns.Restore
public import Whitefoot.OwnProofs.CountSteps
public import Whitefoot.OwnProofs.ExitHolding
public import Whitefoot.OwnProofs.FitEdit
public import Whitefoot.OwnProofs.OtherRoots

/-!
# From the roots of a running call to all the caller's readable roots

The effect argument follows older, active bindings and states held by
waiting frames. At return these suffice. A younger activation on this
strand has gone away, and any state still held is open in a caller.
Constants are preserved even by a step on another strand.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open CallProof CallWrites

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
  {w : Ongoing R.run} {m : Machine P} {st : Strand P} {f : Frame P}
  {store : Store} {evs : List RowEvent} {rs : List Owned}

omit [DecidableEq Ty] in
private theorem open_below {fs : List (Frame P)} {held : List ObjId}
    (stack : ExitFacts.stackHolding R.run store fs held) {o : ObjId} (mem : o ∈ held) :
    ∃ g ∈ fs, StateHeld.Opened R.run g := by
  induction fs with
  | nil =>
    have empty : held = [] := stack
    rw [empty] at mem
    cases mem
  | cons g gs ih =>
    rcases HoldingChanges.stackHolding_cons stack with ⟨_, tail⟩ | ⟨fn, j, b, point, body, portion⟩
    · obtain ⟨k, hk, active⟩ := ih tail
      exact ⟨k, List.mem_cons_of_mem _ hk, active⟩
    rcases portion with ⟨_, tail⟩ | ⟨_, _, tail⟩ | ⟨x, _, opened, _⟩
    · obtain ⟨k, hk, active⟩ := ih tail
      exact ⟨k, List.mem_cons_of_mem _ hk, active⟩
    · obtain ⟨k, hk, active⟩ := ih tail
      exact ⟨k, List.mem_cons_of_mem _ hk, active⟩
    · exact ⟨g, List.mem_cons_self, fn, j, b, x, point, body, opened⟩

/-- The return row cannot run inside an atomic statement. Every state
still held belongs to a frame that waited throughout the call. -/
theorem held_at_return (last : w.At m) (reach : R.run.Reached m)
    (run : RunningFrame R.code R.env m w.call.strand st f) (act : f.act = w.call.act)
    (ran : R.result m st f = .ok store evs (.ret rs)) {o : ObjId} (mem : o ∈ st.holding) :
    w.Old (.state o) := by
  obtain ⟨rest, frames⟩ := run.2.2.2.2.2
  obtain ⟨above, g, splitAt, same, _, _, kept⟩ := last.parts run.2.2.1
  have order := StackOrder.activationOrder reach (List.mem_of_find?_eq_some run.2.2.1)
  rw [frames] at order splitAt
  obtain ⟨empty, _⟩ := (front_order splitAt order).2.2.2 (act.trans same.symm)
  rw [empty, List.nil_append] at splitAt
  have stack := (atomicStackHolds C P Ty R.run m w.call.strand st reach run.2.1 run.2.2.1).1
  rw [frames, (List.cons.inj splitAt).2] at stack
  obtain ⟨_, _, _, _, facts⟩ := Hold.row_facts reach (Realized.run_running.mpr run) ran
  obtain ⟨_, s, r, ret⟩ := facts.edge
  have below : ExitFacts.stackHolding R.run m.store w.below st.holding := by
    refine Pr.sh_pop stack ?_
    intro x there
    obtain ⟨_, t, label, _⟩ := Hold.openAt_node facts.point facts.body there
    exact (facts.quiet t label (.ret s r) (Ev.mem_of_getLast? ret)).2 s r rfl
  have opened := open_below below mem
  exact ⟨kept opened ▸ mem, opened⟩

/-- If the callee is on top and owes no drops, any other activation
of its strand still in the store predates even the first activation. This also counts the
entry's separate caller when the program starts with lent arguments. -/
private theorem older (handles : R.run.RowsKeepHandles) (quiet : R.run.HostValuesHoldNoHandle)
    (walks : R.run.ExitsWalkTheirType) (starts : R.run.StartsWalkTheirType)
    (reach : R.run.Reached m) (run : RunningFrame R.code R.env m w.call.strand st f)
    (top : st.frames = f :: w.below) (positive : 0 < w.call.act.2)
    (prior : ∀ g ∈ w.below, g.act.2 < w.call.act.2)
    {a : ActId} (own : a.1 = w.call.strand) (ne : a ≠ f.act)
    (active : a ∈ m.store.acts) : a.2 < w.call.act.2 := by
  have here := run.2.2.1
  have mem := List.mem_of_find?_eq_some here
  have counted := CountSteps.counted handles quiet walks starts reach (allAgree_of_agreeing returnAgrees R.run m reach)
  rcases counted with count | ended
  · rcases count.cover a active with caller | aside | ⟨y, hy, id, cover⟩
    · have zero : a.2 = 0 := congrArg Prod.snd caller.1
      rw [zero]
      exact positive
    · exact (aside.2 rfl).elim
    · change a.1 = y.id at id
      have look := OtherRoots.strand_of reach hy
      rw [← id, own, here] at look
      have eqy := Option.some.inj look
      subst y
      rcases cover with ⟨g, hg, eq⟩ | drop | ⟨done, _⟩
      · rw [top] at hg
        rcases List.mem_cons.mp hg with same | below
        · exact (ne (eq.symm.trans (congrArg Frame.act same))).elim
        · rw [← eq]
          exact prior g below
      · rw [run.2.2.2.1] at drop
        cases drop
      · have empty := ((reached_inv1 reach.1 reach.2.2.1).1.2.2 st mem).done done
        rw [top] at empty
        cases empty
  · have some_ := ended.1
    rw [run.2.1] at some_
    cases some_

private theorem root_absent {s : Store} {b : ActId} (bound : FrameStep.Bound s)
    (off : b ∉ s.acts) (x : String) : s.root? (.binding b x) = none := by
  cases h : s.root? (.binding b x) with
  | none => rfl
  | some v => exact (off (bound b x (by rw [h]; rfl))).elim

/-- An edit at an old root can be replayed on the caller's side. The
callee's own entry copies are readable but belong to its activation. -/
theorem caller_root (last : w.At m) (reach : R.run.Reached m)
    (run : RunningFrame R.code R.env m w.call.strand st f) {root : Root} (old : w.Old root) :
    KeptRoot w.call.strand st.holding w.call.act root := by
  refine ⟨kept_readable last reach run.2.1 run.2.2.1 (.inl old), ?_⟩
  intro x eq
  subst root
  exact Ongoing.young (w := w) (a := w.call.act) (x := x) (Nat.le_refl _) old

/-- Every strict ancestor of the selected place was present at entry. -/
def ParentsThere (s : Store) (d : Place) : Prop :=
  ∀ (c : Place) (l : Path), l ≠ [] → (c.below l).covers d = true → (ownedAt s c).isSome = true

/-- A write below a newly created value can use the cover of the earlier
write that created it. Thus the covers we actually need have parents in
the entry store, even after appending elements and writing their fields. -/
theorem keep_with_parents {Z : Root → Prop} {D : Place → Prop} {s t : Store}
    (kept : KeptOutside Z D s t) : KeptOutside Z (fun q => D q ∧ ParentsThere s q) s t := by
  intro r hr
  have edits := kept r hr
  clear kept
  induction edits with
  | refl => exact .refl
  | same _ eq ih => exact .same ih eq
  | @put a b p w _ under root put ih =>
    obtain ⟨d, hd, cover⟩ := under
    refine .put ih ?_ root put
    by_cases earlier : ∃ q, (D q ∧ ParentsThere s q) ∧ q.covers p = true
    · exact earlier
    refine ⟨d, ⟨hd, ?_⟩, cover⟩
    intro c l ne below
    have sub := ov_covers_trans below cover
    have above := ov_covers_trans (ov_covers_below c l) sub
    have onRoot : c.root = r := (ov_covers_iff.mp above).1.symm.trans root
    have prev : KeptOutside (fun k => k = r) (fun q => D q ∧ ParentsThere s q) s a := by
      rintro _ rfl
      exact ih
    have head := prev.head (q := c) onRoot fun q hq =>
      Bool.eq_false_iff.mpr fun hit => earlier ⟨q, hq, ov_covers_trans hit above⟩
    obtain ⟨rp, tail, path⟩ := ov_covers_iff.mp sub
    have eq : p = c.below (l ++ tail) := by
      cases p
      simp only [Place.below, Place.mk.injEq] at rp path ⊢
      exact ⟨rp, by rw [← List.append_assoc]; exact path.symm⟩
    rw [eq] at put
    obtain ⟨v, _, _, atC, _⟩ := FitEdit.put_below (by simp [ne]) put
    obtain ⟨_, was⟩ := head.owned.mpr ⟨v, atC⟩
    unfold ownedAt
    rw [was]
    rfl

/-- The frame just above a surviving waiting caller is the one tracked
at this depth, even if its activation number has changed. -/
theorem waiting_top (last : w.At m) (reach : R.run.Reached m)
    (run : RunningFrame R.code R.env m w.call.strand st f)
    (waits : ∃ y rest, st.frames = f :: y :: rest ∧ ∃ g ∈ w.below, y.act = g.act) :
    f.act = w.call.act ∧ st.frames = f :: w.below ∧
      ∃ j, R.nodeOf f.point = some (w.call.fn, j) := by
  obtain ⟨y, rest, frames, caller, mem, waitsFor⟩ := waits
  obtain ⟨above, g, shape, number, node, _⟩ := last.parts run.2.2.1
  have order := StackOrder.activationOrder reach (List.mem_of_find?_eq_some run.2.2.1)
  rw [frames] at shape order
  cases above with
  | nil =>
    rw [List.nil_append] at shape
    obtain ⟨rfl, tail⟩ := List.cons.inj shape
    exact ⟨number, frames.trans (congrArg (List.cons _) tail), node⟩
  | cons z above =>
    have tail := (List.cons.inj shape).2
    have inside := (front_order (above := above) (g := g) tail order.tail).1 caller mem
    have lt := ((List.pairwise_cons.mp order.tail).1 caller inside).2
    rw [waitsFor] at lt
    exact (Nat.lt_irrefl _ lt).elim

/-- From the caller's store with the vacated destinations removed to
the end of the callee's last row, all edits at readable roots are under
the callee's row as selected when the call began. This includes changes
made by nested calls. The destination writes themselves come later. -/
theorem caller_roots {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {prog : Prog T K} {r : Realization T P} {ms : Nat → Machine P} {p j e : Nat}
    {before a : Store} {args : List (String × Held)} {entry resume : SourcePt} {dests : List Place} {events : List RowEvent}
    (handles : R.run.RowsKeepHandles) (quiet : R.run.HostValuesHoldNoHandle)
    (walks : R.run.ExitsWalkTheirType) (starts : R.run.StartsWalkTheirType)
    (F : CallTurns w prog r ms p j (j + 1) e) (begun : CallWrites.Begun w (ms (j + 1)) before args)
    (path : ReachesAbove R.code R.env w.call.strand w.call.depth (ms (j + 1)) (ms e))
    (run : RunningFrame R.code R.env (ms e) w.call.strand st f)
    (waits : ∃ y rest, st.frames = f :: y :: rest ∧ ∃ g ∈ w.below, y.act = g.act)
    (boundBefore : FrameStep.Bound before)
    (allocated : ∀ b ∈ before.acts, b.1 = w.call.strand → b.2 < w.call.act.2)
    (step : stepBy R.code R.env (ms e) w.call.strand = some (ms (e + 1)))
    (ran : R.result (ms e) st f = .ok store evs (.ret rs))
    (agree : ArgumentStoresAgree a before events (.call entry args dests resume)) :
    let D := fun q => (F.Covered q ∧ ParentsThere (ms (j + 1)).store q) ∧ F.Kept q.root
    (∀ d, D d → KeptRoot w.call.strand st.holding f.act d.root) ∧
    (∀ d, D d → ∀ x, d.root ≠ .constant x) ∧
    KeptOutside (KeptRoot w.call.strand st.holding f.act) D
      (a.emptied ((Control.call entry args dests resume).vacated before)) store := by
  have same := emptied_same (a := a) (t := before) (Z := KeptRoot w.call.strand st.holding f.act)
    (ps := (Control.call entry args dests resume).vacated before)
    (fun d hd => Option.isNone_iff_eq_none.mp (List.mem_filter.mp hd).2)
    (fun q _ free => agree.2.2 q fun d hd gone =>
      Bool.eq_false_iff.mp (free d (List.mem_filter.mpr ⟨hd, by rw [gone]; rfl⟩)))
    (fun _ _ _ => by rw [agree.2.1])
  have reach : R.run.Reached (ms e) :=
    F.reached.earlier (Realized.run_at.mpr run.1) (Realized.run_passes.mpr (F.run.reaches (Nat.le_of_lt F.last) (Nat.le_refl p)))
  obtain ⟨⟨k, le, last, _⟩, _⟩ := F.progress e F.after (Nat.le_refl _)
  have current := waiting_top last reach run waits
  obtain ⟨act, stack, _⟩ := current
  have prior : ∀ g ∈ w.below, g.act.2 < w.call.act.2 := by
    obtain ⟨_, _, ready, is⟩ := begun.running
    obtain ⟨_, _, shape, _⟩ := begun.under.parts ready.2.2.1
    obtain ⟨_, frames⟩ := ready.2.2.2.2.2
    have order := StackOrder.activationOrder begun.reached (List.mem_of_find?_eq_some ready.2.2.1)
    rw [frames] at shape order
    intro g mem
    rw [← is]
    exact ((List.pairwise_cons.mp order).1 g ((front_order shape order).1 g mem)).2
  have positive : 0 < w.call.act.2 := by
    obtain ⟨_, _, _, g, mem, _⟩ := waits
    exact Nat.zero_lt_of_lt (prior g mem)
  refine ⟨fun _ hd => ?_, fun _ hd => hd.2.2.1, ?_⟩
  · rw [act]
    exact caller_root last reach run hd.2.1
  have edits := (keep_with_parents (F.keeps_outside run step ran)).widen
    (B := fun q => (F.Covered q ∧ ParentsThere (ms (j + 1)).store q) ∧ F.Kept q.root)
    fun q covered kept => ⟨q, ⟨covered, kept⟩, ov_covers_refl q⟩
  intro root hr
  refine FrameStep.Edits.trans (t := before) (.same .refl (same.root root hr).symm) ?_
  have fromEntry (old : w.Old root) : (ms (j + 1)).store.root? root = before.root? root := by
    rw [begun.stored]
    apply bindArgs_other
    rintro x rfl
    exact Ongoing.young (w := w) (a := w.call.act) (x := x) (Nat.le_refl _) old
  cases root with
  | frozen _ | word _ => exact False.elim hr.1
  | state o =>
    have old : w.Old (.state o) := held_at_return last reach run act ran (o := o) hr.1
    refine FrameStep.Edits.trans (t := (ms (j + 1)).store) (.same .refl (fromEntry old)) ?_
    exact edits (.state o) ⟨old,
      ⟨(fun _ eq => by cases eq), fun _ _ eq => by cases eq⟩⟩
  | constant k =>
    refine FrameStep.Edits.trans (t := (ms (j + 1)).store) (.same .refl (fromEntry trivial)) ?_
    have firstC := (reaches_keeps_constants (Realized.run_at.mp begun.reached.2.2.1)).1 k
    have endC := (reaches_keeps_constants run.1).1 k
    have rowC := ConstantsKept.execRow_consts st.reach (Code.rowAt R.code f.point f.act) ran k
    exact .same .refl (rowC.trans (endC.trans firstC.symm))
  | binding b x =>
    have own : b.1 = w.call.strand := hr.1
    have ne : b ≠ f.act := fun eq => hr.2 x (congrArg (fun c => Root.binding c x) eq)
    have strand : w.call.act.1 = w.call.strand := last.callee_strand reach run.2.1
    have start := begun.reached.2.2.1.inv
    have finish := FrameStep.inv_reaches run.1 (FrameStep.inv_start R.code)
    by_cases old : b.2 < w.call.act.2
    · have was : w.Old (.binding b x) := ⟨own.trans strand.symm, by rw [begun.first]; exact old⟩
      refine FrameStep.Edits.trans (t := (ms (j + 1)).store) (.same .refl (fromEntry was)) ?_
      have steps := StepHeads.reaches_path path.reaches start
      have steps := steps.row start finish ran w.call.strand
      have active : w.call.act ∈ (ms (j + 1)).store.acts := by
        rw [begun.stored, (FrameStep.bindArgs_roots _ _ _).1]
        exact List.mem_cons_self
      rcases alive_or_absent begun.under begun.reached active path reach run ran steps (z := ⟨.binding b x, []⟩) was
          (ov_covers_refl _) with live | ⟨empty, gone⟩
      · exact edits (.binding b x) ⟨was, ⟨(fun _ eq => by cases eq), fun u y eq => (live u y eq).1⟩⟩
      · exact .same .refl (gone.trans empty.symm)
    · have away : b ∉ before.acts := fun active => old (allocated b active own)
      have out : b ∉ (ms e).store.acts := fun active =>
        old (older (w := w) handles quiet walks starts reach run stack positive prior own ne active)
      obtain ⟨bound, acts', _⟩ := FrameStep.execRow_frame (Code.rowAt R.code f.point f.act)
        (ms e).store [] store evs (.ret rs) ran finish.bound
      have out' : b ∉ store.acts := by rwa [acts']
      exact .same .refl ((root_absent bound out' x).trans (root_absent boundBefore away x).symm)

/-- From the store a transfer's arguments were evaluated in to the end of the
last row, the edits at the roots older than the activation replaced lie under
the new activation's row as it selected when it first ran. The cleanup between
leaves those roots alone (`cleaned`). Nothing is
delivered here, so nothing is vacated. -/
theorem transfer_roots {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {prog : Prog T K} {r : Realization T P} {ms : Nat → Machine P} {p j a₀ e : Nat}
    {before : Store} {args : List (String × Held)} {ctl : Control P}
    (F : CallTurns w prog r ms p j a₀ e) (stored : (ms (j + 1)).store = bindArgs before w.call.act args)
    (cleaned : ∀ q, w.Old q → (ms a₀).store.root? q = before.root? q)
    (path : ReachesAbove R.code R.env w.call.strand w.call.depth (ms (j + 1)) (ms e))
    (run : RunningFrame R.code R.env (ms e) w.call.strand st f)
    (step : stepBy R.code R.env (ms e) w.call.strand = some (ms (e + 1)))
    (ran : R.result (ms e) st f = .ok store evs ctl) :
    KeptOutside w.Old (fun q => (F.Covered q ∧ ParentsThere (ms a₀).store q) ∧ F.Kept q.root) before store := by
  have jp : j + 1 ≤ p := Nat.le_trans F.after (Nat.le_of_lt F.last)
  have first : R.run.Reached (ms (j + 1)) := F.reached.earlier (Realized.run_at.mpr (F.run.started jp))
    (Realized.run_passes.mpr (F.run.reaches jp (Nat.le_refl p)))
  have reach : R.run.Reached (ms e) := F.reached.earlier (Realized.run_at.mpr run.1)
    (Realized.run_passes.mpr (F.run.reaches (Nat.le_of_lt F.last) (Nat.le_refl p)))
  have active : w.call.act ∈ (ms (j + 1)).store.acts := by
    rw [stored, (FrameStep.bindArgs_roots _ _ _).1]
    exact List.mem_cons_self
  have edits := (keep_with_parents (F.keeps_outside run step ran)).widen
    (B := fun q => (F.Covered q ∧ ParentsThere (ms a₀).store q) ∧ F.Kept q.root)
    fun q covered kept => ⟨q, ⟨covered, kept⟩, ov_covers_refl q⟩
  intro root old
  have entry : (ms (j + 1)).store.root? root = before.root? root := by
    rw [stored]
    apply bindArgs_other
    rintro x rfl
    exact Ongoing.young (w := w) (a := w.call.act) (x := x) (Nat.le_refl _) old
  refine FrameStep.Edits.trans (t := (ms a₀).store) (.same .refl (cleaned root old)) ?_
  have between : (ms a₀).store.root? root = (ms (j + 1)).store.root? root := (cleaned root old).trans entry.symm
  cases root with
  | frozen _ | word _ => exact False.elim old
  | state o =>
    exact edits (.state o) ⟨old, ⟨(fun _ eq => by cases eq), fun _ _ eq => by cases eq⟩⟩
  | constant k =>
    have firstC := (reaches_keeps_constants (Realized.run_at.mp first.2.2.1)).1 k
    have endC := (reaches_keeps_constants run.1).1 k
    have rowC := ConstantsKept.execRow_consts st.reach (Code.rowAt R.code f.point f.act) ran k
    exact .same .refl (rowC.trans (endC.trans (firstC.symm.trans between.symm)))
  | binding b x =>
    have start := first.2.2.1.inv
    have finish := FrameStep.inv_reaches run.1 (FrameStep.inv_start R.code)
    have steps := (StepHeads.reaches_path path.reaches start).row start finish ran w.call.strand
    rcases alive_or_absent F.initial first active path reach run ran steps (z := ⟨.binding b x, []⟩) old
        (ov_covers_refl _) with live | ⟨empty, gone⟩
    · exact edits (.binding b x) ⟨old, ⟨(fun _ eq => by cases eq), fun u y eq => (live u y eq).1⟩⟩
    · exact .same .refl (gone.trans (empty.symm.trans between.symm))

end Kernel.DescribeProof.Returns
