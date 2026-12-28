import Whitefoot.CallProof.CallWritten
import Whitefoot.DescribeProof.Returns.EntryCopies
import Whitefoot.DescribeProof.Returns.Restore
import Whitefoot.OwnProofs.CountSteps
import Whitefoot.OwnProofs.ExitHolding
import Whitefoot.OwnProofs.ExitStoreSame
import Whitefoot.OwnProofs.FitEdit
import Whitefoot.OwnProofs.OtherRoots
import Whitefoot.OwnProofs.PassedFits

/-!
# From the roots of a running call to all the caller's readable roots

The effect argument follows older, active bindings and states held by
waiting frames. At return these suffice. A younger activation on this
strand has gone away, and any state still held is open in a caller.
Constants are preserved even by a step on another strand.
-/

namespace Kernel.DescribeProof.Returns

open CallProof CallWrites

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
  {w : Ongoing R} {m : Machine P} {st : Strand P} {f : Frame P}
  {store : Store} {evs : List RowEvent} {rs : List Owned}

omit [Code C P] [DecidableEq Ty] in
private theorem open_below {fs : List (Frame P)} {held : List ObjId}
    (stack : ExitFacts.stackHolding R store fs held) {o : ObjId} (mem : o ∈ held) :
    ∃ g ∈ fs, StateHeld.Opened R g := by
  induction fs with
  | nil =>
    have empty : held = [] := stack
    rw [empty] at mem
    cases mem
  | cons g gs ih =>
    obtain ⟨fn, j, b, point, body, portion⟩ := HoldingChanges.stackHolding_cons stack
    rcases portion with ⟨_, tail⟩ | ⟨_, _, tail⟩ | ⟨x, _, opened, _⟩
    · obtain ⟨k, hk, active⟩ := ih tail
      exact ⟨k, List.mem_cons_of_mem _ hk, active⟩
    · obtain ⟨k, hk, active⟩ := ih tail
      exact ⟨k, List.mem_cons_of_mem _ hk, active⟩
    · exact ⟨g, List.mem_cons_self, fn, j, b, x, point, body, opened⟩

/-- The return row cannot run inside an atomic statement. Every state
still held belongs to a frame that waited throughout the call. -/
theorem held_at_return (last : w.At m) (reach : R.Reached m)
    (run : RunningFrame R.code R.env m w.call.strand st f) (act : f.act = w.call.act)
    (ran : R.result m st f = .ok store evs (.ret rs)) {o : ObjId} (mem : o ∈ st.holding) :
    w.Old (.state o) := by
  obtain ⟨rest, frames⟩ := run.2.2.2.2.2
  obtain ⟨above, g, splitAt, same, _, _, kept⟩ := last.parts run.2.2.1
  have order := StackOrder.activationOrder reach (List.mem_of_find?_eq_some run.2.2.1)
  rw [frames] at order splitAt
  obtain ⟨empty, _⟩ := (front_order splitAt order).2.2.2 (act.trans same.symm)
  rw [empty, List.nil_append] at splitAt
  have stack := (atomicStackHolds C P Ty R m w.call.strand st reach run.2.1 run.2.2.1).1
  rw [frames, (List.cons.inj splitAt).2] at stack
  obtain ⟨_, _, _, _, facts⟩ := Hold.row_facts reach run ran
  obtain ⟨_, s, r, ret⟩ := facts.edge
  have below : ExitFacts.stackHolding R m.store w.below st.holding := by
    refine Pr.sh_pop stack ?_
    intro x there
    obtain ⟨_, t, label, _⟩ := Hold.openAt_node facts.point facts.body there
    exact (facts.quiet t label (.ret s r) (Ev.mem_of_getLast? ret)).2 s r rfl
  have opened := open_below below mem
  exact ⟨kept opened ▸ mem, opened⟩

/-- If the callee is on top and owes no drops, any other activation
of its strand still in the store is older. This also counts the
entry's separate caller when the program starts with lent arguments. -/
private theorem older (handles : RowsKeepHandles R) (quiet : HostValuesHoldNoHandle R)
    (walks : ExitsWalkTheirType R) (starts : StartsWalkTheirType R)
    (reach : R.Reached m) (run : RunningFrame R.code R.env m w.call.strand st f)
    (act : f.act = w.call.act) (strand : w.call.act.1 = w.call.strand) {a : ActId} (own : a.1 = w.call.strand) (ne : a ≠ w.call.act)
    (active : a ∈ m.store.acts) : a.2 < w.call.act.2 := by
  have here := run.2.2.1
  have mem := List.mem_of_find?_eq_some here
  obtain ⟨rest, frames⟩ := run.2.2.2.2.2
  have counted := CountSteps.counted handles quiet walks starts reach (allAgree_of_agreeing returnAgrees R m reach)
  rcases counted with count | ended
  · rcases count.cover a active with caller | ⟨y, hy, id, cover⟩
    · have zero : a.2 = 0 := congrArg Prod.snd caller.1
      have diff : a.2 ≠ w.call.act.2 := by
        intro eq
        exact ne (Prod.ext (own.trans strand.symm) eq)
      omega
    · have look := OtherRoots.strand_of reach hy
      rw [← id, own, here] at look
      have eqy := Option.some.inj look
      subst y
      rcases cover with ⟨g, hg, eq⟩ | drop | ⟨done, _⟩
      · have order := StackOrder.activationOrder reach mem
        rw [frames] at hg order
        rcases List.mem_cons.mp hg with same | below
        · exact (ne (eq.symm.trans ((congrArg Frame.act same).trans act))).elim
        · rw [← eq, ← act]
          exact ((List.pairwise_cons.mp order).1 g below).2
      · rw [run.2.2.2.1] at drop
        cases drop
      · have empty := ((reached_inv1 reach.1 run.1).1.2.2 st mem).done done
        rw [frames] at empty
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
theorem caller_root (last : w.At m) (reach : R.Reached m)
    (run : RunningFrame R.code R.env m w.call.strand st f) {root : Root} (old : w.Old root) :
    KeptRoot w.call.strand st.holding w.call.act root := by
  refine ⟨kept_readable last reach run.2.1 run.2.2.1 (.inl old), ?_⟩
  intro x eq
  subst root
  have earlier : w.call.act.2 < w.call.act.2 := old.2
  exact Nat.lt_irrefl _ earlier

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

/-- From the caller's store with the vacated destinations removed to
the end of the callee's last row, all edits at readable roots are under
the callee's row as selected when the call began. This includes changes
made by nested calls. The destination writes themselves come later. -/
theorem caller_roots {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {prog : Prog T K} {r : Realization T P} {ms : Nat → Machine P} {p j e : Nat}
    {before a : Store} {args : List (String × Held)} {entry resume : SourcePt} {dests : List Place} {events : List RowEvent}
    (handles : RowsKeepHandles R) (quiet : HostValuesHoldNoHandle R)
    (walks : ExitsWalkTheirType R) (starts : StartsWalkTheirType R)
    (F : CallTurns w prog r ms p j e) (begun : Begun w (ms (j + 1)) before args)
    (path : DirectPath R.code R.env w.call.strand w.call.depth (ms (j + 1)) (ms e))
    (run : RunningFrame R.code R.env (ms e) w.call.strand st f) (act : f.act = w.call.act)
    (step : stepBy R.code R.env (ms e) w.call.strand = some (ms (e + 1)))
    (ran : R.result (ms e) st f = .ok store evs (.ret rs))
    (agree : ArgumentStoresAgree a before events (.call entry args dests resume)) :
    let D := fun q => (F.Covered q ∧ ParentsThere (ms (j + 1)).store q) ∧ F.Kept q.root
    (∀ d, D d → KeptRoot w.call.strand st.holding w.call.act d.root) ∧
    (∀ d, D d → ∀ x, d.root ≠ .constant x) ∧
    KeptOutside (KeptRoot w.call.strand st.holding w.call.act) D
      (a.emptied ((Control.call entry args dests resume).vacated before)) store := by
  have same := after_arguments (s := w.call.strand) (held := st.holding) (act := w.call.act)
    (entry := entry) (resume := resume) (args := args) (dests := dests) (a := a) (t := before)
    (fun q free => agree.2.2 q fun d hd gone => Bool.eq_false_iff.mp (free d hd gone))
    (fun x => by rw [agree.2.1])
  rw [← begun.stored] at same
  have reach : R.Reached (ms e) :=
    F.reached.earlier run.1 (F.run.reaches (Nat.le_of_lt F.last) (Nat.le_refl p))
  have last := F.under e F.after (Nat.le_refl e)
  refine ⟨fun _ hd => caller_root last reach run hd.2.1, fun _ hd => hd.2.2.1, ?_⟩
  have edits := (keep_with_parents (F.keeps_outside run act step ran)).widen
    (B := fun q => (F.Covered q ∧ ParentsThere (ms (j + 1)).store q) ∧ F.Kept q.root)
    fun q covered kept => ⟨q, ⟨covered, kept⟩, ov_covers_refl q⟩
  intro root hr
  refine FrameStep.Edits.trans (t := (ms (j + 1)).store) (.same .refl (same.root root hr).symm) ?_
  cases root with
  | frozen _ | word _ => exact False.elim hr.1
  | state o =>
    exact edits (.state o) ⟨held_at_return last reach run act ran (o := o) hr.1,
      ⟨(fun _ eq => by cases eq), fun _ _ eq => by cases eq⟩⟩
  | constant k =>
    have firstC := (reaches_keeps_constants begun.reached.2.2.1).1 k
    have endC := (reaches_keeps_constants run.1).1 k
    have rowC := ConstantsKept.execRow_consts st.reach (Code.rowAt R.code f.point f.act) ran k
    exact .same .refl (rowC.trans (endC.trans firstC.symm))
  | binding b x =>
    have own : b.1 = w.call.strand := hr.1
    have ne : b ≠ w.call.act := fun eq => hr.2 x (congrArg (fun c => Root.binding c x) eq)
    have strand := last.callee_strand reach run.2.1
    have start := FrameStep.inv_reaches begun.reached.2.2.1 (FrameStep.inv_start R.code)
    have finish := FrameStep.inv_reaches run.1 (FrameStep.inv_start R.code)
    by_cases old : b.2 < w.call.act.2
    · have was : w.Old (.binding b x) := ⟨own.trans strand.symm, old⟩
      have steps := StepHeads.reaches_path (CallScope.reaches_of_above path.above) start
      have steps := steps.row start finish ran w.call.strand
      rcases alive_or_absent begun path reach run ran steps (z := ⟨.binding b x, []⟩) was
          (ov_covers_refl _) with live | ⟨empty, gone⟩
      · exact edits (.binding b x) ⟨was, ⟨(fun _ eq => by cases eq), fun u y eq => (live u y eq).1⟩⟩
      · exact .same .refl (gone.trans empty.symm)
    · obtain ⟨_, _, ready, is⟩ := begun.running
      have away : b ∉ (ms (j + 1)).store.acts := fun active =>
        old (older (w := w) handles quiet walks starts begun.reached ready is strand own ne active)
      have out : b ∉ (ms e).store.acts := fun active =>
        old (older (w := w) handles quiet walks starts reach run act strand own ne active)
      obtain ⟨bound, acts', _⟩ := FrameStep.execRow_frame (Code.rowAt R.code f.point f.act)
        (ms e).store [] store evs (.ret rs) ran finish.bound
      have out' : b ∉ store.acts := by rwa [acts']
      exact .same .refl ((root_absent bound out' x).trans (root_absent start.bound away x).symm)

/-- A written path starts at a target of the reference in the entry
copy. The machine's reserved list slots cannot be such targets, even
when the slot belongs to a caller further up the stack. -/
theorem chosen_away_listSlot {before : Store} {args : List (String × Held)} {rt : Root → Option Ty}
    (begun : Begun w m before args) (checked : Checked w before args rt)
    (plain : StorePlain m.store) (caller : ActId) (j : Nat) :
    ∀ d, w.chosen d → d.overlaps (listSlot caller j) = false := by
  intro d chosen
  obtain ⟨e, _, _, h, given, mem⟩ := checked.writes d chosen
  obtain ⟨z, hz, rfl⟩ := heldRowPlaces_target mem
  have root := begun.root given
  have opened := plain _ _ root z (List.mem_append_left _ hz)
  apply ov_overlaps_of_root
  intro eq
  have name := opened.named caller ("#list" ++ toString j) eq
  apply name.apart "#list" (by decide)
  rw [String.toList_append]
  exact List.prefix_append _ _

/-- From the store after argument evaluation up to the end of the
return row, without symbolic transfers. The root may be absent. -/
theorem caller_get_at_end {n : Machine P} {before : Store} {args : List (String × Held)} {q : Place}
    (begun : Begun w m before args)
    (path : DirectPath R.code R.env w.call.strand w.call.depth m n)
    (reach : R.Reached n) (history : R.AgreedRun n)
    (run : RunningFrame R.code R.env n w.call.strand st f)
    (ran : R.result n st f = .ok store evs (.ret rs)) (act : f.act = w.call.act)
    (old : w.Old q.root) (stands : CallWrites.Standing q.root m.store)
    (away : ∀ d, w.chosen d → d.overlaps q = false) :
    (n.afterRow w.call.strand store evs).store.get? q = before.get? q := by
  have other : ∀ x, q.root ≠ .binding w.call.act x := by
    intro x eq
    rw [eq] at old
    exact Nat.lt_irrefl _ old.2
  have last := (begun.under.steps begun.reached.2.2.1 path reach (fun _ => run.2.1)).1
  have edits := (begun.under.moves begun.reached.2.2.1 path reach (fun _ => run.2.1) old stands).2.1
  have final := (last.last reach history run ran act old).1
  have kept : KeptOutside (fun r => r = q.root) w.chosen m.store store := by
    rintro _ rfl
    exact edits.trans final
  rw [Machine.afterRow_store, kept.apart (q := q) rfl away, begun.stored]
  simp only [Store.get?, bindArgs_other before w.call.act args q.root other]

omit [Code C P] [DecidableEq Ty] in
/-- The control after the return row drops the callee and writes the
results. In a result list, the earlier slots are roots of the caller
distinct from the reached destination of the current result. -/
theorem caller_get_writeback {q : Place} {s : StrandId} {held : List ObjId}
    {pairs : List (Place × Held)} {u : Machine P}
    (other : ∀ x, q.root ≠ .binding f.act x)
    (away : ∀ pair ∈ pairs, pair.1.root ≠ q.root)
    (written : writePairs ((m.emit s (activationEnd m f.act)).dropActivation f.act) s held pairs = .ok u) :
    u.store.get? q = m.store.get? q := by
  have writes := StoreSame.writePairs_same pairs _ _ written fun pair mem => StoreSame.Spares.other (away pair mem)
  rw [Machine.dropActivation_store, Machine.emit_store] at writes
  have same := (RootKept.dropActivation_same m.store f.act other).trans writes
  unfold RootKept.Same at same
  simp only [Store.get?, same]

end Kernel.DescribeProof.Returns
