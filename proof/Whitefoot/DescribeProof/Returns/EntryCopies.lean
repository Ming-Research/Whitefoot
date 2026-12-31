module

public import Whitefoot.OwnProofs.DirectRuns
public import Whitefoot.DescribeProof.WaysKept.Paths
public import Whitefoot.EntryReturnStatements
public import Whitefoot.OwnProofs.OtherSteps
public import Whitefoot.OwnProofs.PassedFits
public import Whitefoot.OwnProofs.RowFormedStep

/-!
# The paths of the callee's entry copies

The entry copy, including that of a temporary argument, is bound before
the first row. Its last binding at return is still that one. Apply REF-2
to the intervening events up to and including the returning row.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open CallWrites FrameStep

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
  {w : Ongoing R.run} {first n : Machine P} {before store : Store} {args : List (String × Held)}
  {evs : List RowEvent} {ctl : Control P} {st : Strand P} {f : Frame P}

private theorem absent {m : Machine P} (h : Inv m) {p : Place} {a : ActId} {x : String}
    (root : p.root = .binding a x) (gone : a ∉ m.store.acts) : m.store.get? p = none := by
  apply get?_of_root?_none
  rw [root]
  exact Option.isNone_iff_eq_none.mp (by
    cases look : m.store.root? (.binding a x) with
    | none => rfl
    | some v => exact (gone (h.bound a x (by rw [look]; rfl))).elim)

/-- A binding in an older activation either belongs to the store at both
ends or is absent at both. An activation number is never reused. -/
theorem alive_or_absent (begun : CallWrites.Begun w first before args)
    (path : DirectPath R.code R.env w.call.strand w.call.depth first n)
    (reach : R.run.Reached n) (run : RunningFrame R.code R.env n w.call.strand st f)
    (ran : R.result n st f = .ok store evs ctl)
    (steps : StepHeads.Path first (n.afterRow w.call.strand store evs))
    {z d : Place} (old : w.Old z.root) (above : d.covers z = true) :
    StepHeads.Alive first (n.afterRow w.call.strand store evs) z ∨
      (first.store.get? d = none ∧ store.get? d = none) := by
  have start := begun.reached.2.2.1.inv
  have last := inv_reaches run.1 (inv_start R.code)
  by_cases stands : Standing z.root first.store
  · have stays := (begun.under.moves begun.reached.2.2.1 (path.onRun R) reach (fun _ => run.2.1) old stands).1
    refine .inl fun a x eq => ⟨stands a x eq, ?_⟩
    rw [Machine.afterRow_store, RowFormedStep.row_acts ran]
    exact stays a x eq
  · right
    obtain ⟨a, x, root, gone⟩ : ∃ a x, z.root = .binding a x ∧ a ∉ first.store.acts := by
      apply Classical.byContradiction
      exact fun no => stands fun a x eq => Classical.byContradiction fun ne => no ⟨a, x, eq, ne⟩
    have here := (ov_covers_iff.mp above).1.symm.trans root
    rw [root] at old
    obtain ⟨same, lt⟩ : a.1 = w.call.act.1 ∧ a.2 < w.call.act.2 := old
    have active : w.call.act ∈ first.store.acts := by
      rw [begun.stored, (FrameStep.bindArgs_roots _ _ _).1]
      exact List.mem_cons_self
    obtain ⟨count, reserved⟩ := start.acts _ active
    have used : Allocated first a := by
      unfold Allocated
      rw [same]
      exact ⟨Nat.lt_trans lt count, reserved⟩
    have ended : a ∉ (n.afterRow w.call.strand store evs).store.acts :=
      fun mem => (steps.numbered a mem).elim gone (fun fresh => fresh used)
    have final : Inv (n.afterRow w.call.strand store evs) :=
      ((FrameStep.Rel.refl (s := w.call.strand) last).row (y := w.call.strand) ran).now
    exact ⟨absent start here gone, by simpa only [Machine.afterRow_store] using absent final here ended⟩

/-- A passed reference has an entry copy even when no return clause
reads it. The copy need only exist at entry to locate the older root. -/
theorem passed_roots (begun : CallWrites.Begun w first before args)
    {rt : Root → Option Ty} (checked : Checked w before args rt)
    (path : DirectPath R.code R.env w.call.strand w.call.depth first n)
    (reach : R.run.Reached n) (live : n.ended = none) (found : n.strand? w.call.strand = some st)
    {dests : List Place}
    (clear : ∀ x t, (x, t, BindMode.ref) ∈ w.body.params → ∀ v ts, (entryName x, v) ∈ args →
      v.targets = some ts → ∀ dest ∈ dests, before.get? dest = none → ∀ q ∈ ts, dest.overlaps q = false)
    {x : String} {v : Held} (given : (x, v) ∈ args) :
    ∀ q ∈ heldPlaces v, KeptRoot w.call.strand st.holding w.call.act q.root ∧
      ∀ dest ∈ dests, before.get? dest = none → dest.overlaps q = false := by
  intro q hq
  have name : x ∈ w.body.boundNames := by
    rw [← checked.bind.names]
    exact List.mem_map_of_mem given
  rcases bound_name_cases name with ⟨t, param⟩ | ⟨y, t, param, which⟩
  · obtain ⟨a, arg, _⟩ := checked.values.owned x t param
    have eq := Option.some.inj ((checked.bind.lookup given).symm.trans (checked.bind.lookup arg))
    rw [eq] at hq
    cases hq
  · obtain ⟨u, orig, copy, targets⟩ := entry_pair checked.bind.names checked.bind.copies param
    have arg : (x, u) ∈ args := which.elim (fun e => e.symm ▸ orig) (fun e => e.symm ▸ copy)
    have eq := Option.some.inj ((checked.bind.lookup given).symm.trans (checked.bind.lookup arg))
    rw [eq] at hq
    obtain ⟨ts, ht⟩ := Option.isSome_iff_exists.mp targets
    have places : heldPlaces u = ts := by
      cases hu : u <;> rw [hu] at ht <;> cases ht <;> rfl
    obtain ⟨_, _, ready, act⟩ := begun.running
    have old := (begun.under.passed_old begun.reached ready act (begun.root copy) ht).1 q (places ▸ hq)
    have last := (begun.under.steps begun.reached.2.2.1 (path.onRun R) reach fun _ => live).1
    refine ⟨⟨kept_readable last reach live found (.inl old), ?_⟩,
      fun dest mem gone => clear y t param u ts copy ht dest mem gone q (places ▸ hq)⟩
    intro z same
    rw [same] at old
    exact Ongoing.young (w := w) (a := w.call.act) (x := z) (Nat.le_refl _) old

/-- The last binding after the return row already belonged to the
first machine of the callee. This also applies to temporary arguments. -/
theorem copy_bound (begun : Begun w first before args)
    (path : DirectPath R.code R.env w.call.strand w.call.depth first n)
    (reach : R.Reached n) (run : RunningFrame R.code R.env n w.call.strand st f)
    (ran : R.result n st f = .ok store evs ctl)
    {x : String} {v : Held} {ts : List Place} (given : (entryName x, v) ∈ args) (ht : v.targets = some ts) :
    w.At n ∧ ∃ i, i < first.trace.size ∧
      lastBind (n.afterRow w.call.strand store evs).trace (.binding w.call.act (entryName x)) =
        some (i, ts, v.support) := by
  obtain ⟨last, new, trace, spared⟩ := begun.under.through begun.reached path reach run ran
  obtain ⟨i, _, bound, _⟩ := ExitHistory.recordedAt begun.reached _ v ts (begun.root given) ht
  have kept : lastBind (n.afterRow w.call.strand store evs).trace (.binding w.call.act (entryName x)) =
      some (i, ts, v.support) := by
    rw [trace]
    exact Ongoing.bound_through (w := w) (.inr ⟨x, rfl⟩) new bound spared
  exact ⟨last, i, OtherSteps.last_below bound, kept⟩

/-- An entry copy's targets and support are at roots the caller can
read. Their paths keep their heads, with a strict bound only for targets. -/
theorem copy_heads (begun : CallWrites.Begun w first before args)
    (path : DirectPath R.code R.env w.call.strand w.call.depth first n)
    (reach : R.run.Reached n) (run : RunningFrame R.code R.env n w.call.strand st f)
    (ran : R.result n st f = .ok store evs ctl)
    {x : String} {v : Held} {ts : List Place} (given : (entryName x, v) ∈ args) (ht : v.targets = some ts)
    (valid : refValid (n.afterRow w.call.strand store evs).trace (.binding w.call.act (entryName x)) = true) :
    ∀ under, (n.afterRow w.call.strand store evs).strand? w.call.strand = some under →
      (∀ q ∈ ts ++ v.support.places, KeptRoot w.call.strand under.holding w.call.act q.root) ∧
      WaysKept.HeadsKept before store v := by
  obtain ⟨_, _, ready, act⟩ := begun.running
  have roots := begun.under.passed_old begun.reached ready act (begun.root given) ht
  have old : ∀ z ∈ ts ++ v.support.places, w.Old z.root := fun z hz =>
    (List.mem_append.mp hz).elim (roots.1 z) (roots.2 z)
<<<<<<< HEAD
  obtain ⟨last, i, early, kept⟩ := copy_bound begun path reach run ran given ht
  have start := inv_reaches begun.reached.2.2.1 (inv_start R.code)
  have steps := StepHeads.reaches_path (CallScope.reaches_of_above path.above) start
=======
  obtain ⟨last, new, trace, spared⟩ := begun.under.through begun.reached (path.onRun R) reach (Realized.run_running.mpr run) ran
  obtain ⟨i, _, bound, _⟩ := ExitHistory.recordedAt begun.reached _ v ts (begun.root given) ht
  have kept : lastBind (n.afterRow w.call.strand store evs).trace (.binding w.call.act (entryName x)) =
      some (i, ts, v.support) := by
    rw [trace]
    exact Ongoing.bound_through (w := w) (.inr ⟨x, rfl⟩) new bound spared
  have start := begun.reached.2.2.1.inv
  have steps := StepHeads.reaches_path path.reaches start
>>>>>>> de7dcff8b2
  have steps := steps.row start (inv_reaches run.1 (inv_start R.code)) ran w.call.strand
  intro under found
  rw [ExitOthers.afterRow_strand?] at found
  have readable : ∀ q ∈ ts ++ v.support.places, KeptRoot w.call.strand under.holding w.call.act q.root := by
    intro q hq
    refine ⟨kept_readable last reach run.2.1 found (.inl (old q hq)), ?_⟩
    intro y eq
    have older := old q hq
    rw [eq] at older
    exact Ongoing.young (w := w) (a := w.call.act) (x := y) (Nat.le_refl _) older
  refine ⟨readable, ?_⟩
  intro z d above part
  have targets : heldPlaces v = ts := by
    cases hv : v <;> rw [hv] at ht <;> cases ht <;> rfl
  rw [targets] at part
  have mem := List.mem_append.mpr (part.imp_left And.left)
  have same : first.store.root? d.root = before.root? d.root := by
    rw [begun.stored]
    exact bindArgs_other _ _ _ _ fun y eq => (readable z mem).2 y ((ov_covers_iff.mp above).1.trans eq)
  rw [← get?_of_root (q := d) same]
  rcases alive_or_absent begun path reach run ran steps (old z mem) above with live | ⟨a, b⟩
  · rcases part with ⟨target, ne⟩ | support
    · have lt : d.path.length < z.path.length := Nat.lt_of_not_ge fun le => ne (FitEdit.same_of_cover above le)
      simpa only [Machine.afterRow_store] using steps.valid valid kept early target live above lt
    · simpa only [Machine.afterRow_store] using steps.support valid kept early support live above
  · rw [a, b]
    exact .same _

end Kernel.DescribeProof.Returns
