module

public import Whitefoot.OwnProofs.WholeRuns
public import Whitefoot.DescribeProof.WaysKept.Paths
public import Whitefoot.EntryReturnStatements
public import Whitefoot.ConcurrencyProof.StepCounts
public import Whitefoot.OwnProofs.PassedFits
public import Whitefoot.OwnProofs.RowFormedStep

/-!
# The paths of the callee's entry copies

The entry copy, including that of a temporary argument, is bound before
the first row. The holder may disappear during a transfer. Apply REF-2
to the selection through the returning row, using the original binding.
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
theorem alive_or_absent (under : w.At first) (arrived : R.run.Reached first)
    (active : w.call.act ∈ first.store.acts)
    (path : ReachesAbove R.code R.env w.call.strand w.call.depth first n)
    (reach : R.run.Reached n) (run : RunningFrame R.code R.env n w.call.strand st f)
    (ran : R.result n st f = .ok store evs ctl)
    (steps : StepHeads.Path first (n.afterRow w.call.strand store evs))
    {z d : Place} (old : w.Old z.root) (above : d.covers z = true) :
    StepHeads.Alive first (n.afterRow w.call.strand store evs) z ∨
      (first.store.get? d = none ∧ store.get? d = none) := by
  have start := arrived.2.2.1.inv
  have last := inv_reaches run.1 (inv_start R.code)
  by_cases stands : Standing z.root first.store
  · have stays := (under.moves arrived.2.2.1 (Realized.run_passesAbove.mpr path) reach (fun _ => run.2.1) old stands).1
    refine .inl fun a x eq => ⟨stands a x eq, ?_⟩
    rw [Machine.afterRow_store, RowFormedStep.row_acts ran]
    exact stays a x eq
  · right
    obtain ⟨a, x, root, gone⟩ : ∃ a x, z.root = .binding a x ∧ a ∉ first.store.acts := by
      apply Classical.byContradiction
      exact fun no => stands fun a x eq => Classical.byContradiction fun ne => no ⟨a, x, eq, ne⟩
    have here := (ov_covers_iff.mp above).1.symm.trans root
    rw [root] at old
    obtain ⟨same, lt⟩ : a.1 = w.call.act.1 ∧ a.2 < w.first.val := old
    have upto : w.first.val ≤ w.call.act.2 := w.first.property
    obtain ⟨count, reserved⟩ := start.acts _ active
    have used : Allocated first a := by
      unfold Allocated
      rw [same]
      exact ⟨Nat.lt_trans (Nat.lt_of_lt_of_le lt upto) count, reserved⟩
    have ended : a ∉ (n.afterRow w.call.strand store evs).store.acts :=
      fun mem => (steps.numbered a mem).elim gone (fun fresh => fresh used)
    have final : Inv (n.afterRow w.call.strand store evs) :=
      ((FrameStep.Rel.refl (s := w.call.strand) last).plainRow (y := w.call.strand) ran).now
    exact ⟨absent start here gone, by simpa only [Machine.afterRow_store] using absent final here ended⟩

/-- A passed reference has an entry copy even when no return clause
reads it. The copy need only exist at entry to locate the older root. -/
theorem passed_roots (begun : CallWrites.Begun w first before args)
    {rt : Root → Option Ty} (checked : Checked w before args rt)
    (path : ReachesAbove R.code R.env w.call.strand w.call.depth first n)
    (reach : R.run.Reached n) (live : n.ended = none) (found : n.strand? w.call.strand = some st)
    {dests : List Place}
    (clear : ∀ x t, (x, t, BindMode.ref) ∈ w.body.params → ∀ v ts, (entryName x, v) ∈ args →
      v.targets = some ts → ∀ dest ∈ dests, before.get? dest = none → ∀ q ∈ ts, dest.overlaps q = false)
    {returning : ActId} (later : w.call.act.2 ≤ returning.2)
    (plain : ReferencesOrdinary first.store) {x : String} {v : Held} (given : (x, v) ∈ args) :
    ∀ q ∈ heldPlaces v, KeptRoot w.call.strand st.holding returning q.root ∧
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
    have old := ((begun.under.passed_old begun.first begun.reached ready act (begun.root copy) ht).1 q
      (places ▸ hq)).resolve_left
      (by rw [(plain.roots (begun.root copy) ht).1 q (places ▸ hq)]; exact Bool.false_ne_true)
    obtain ⟨_, _, last, _⟩ := begun.under.steps_across begun.reached.2.2.1 (Realized.run_passesAbove.mpr path) reach fun _ => live
    refine ⟨⟨kept_readable last reach live found (.inl old), ?_⟩,
      fun dest mem gone => clear y t param u ts copy ht dest mem gone q (places ▸ hq)⟩
    intro z same
    rw [same] at old
    exact Ongoing.young (w := w) (a := returning) (x := z) later old

/-- An entry copy's targets and support are at roots older than the activation.
Their paths keep their heads, with a strict bound only for targets, from a store
`before` that has those roots as the activation's first machine. -/
theorem ready_heads (begun : ReadyArgs w first before args)
    (path : ReachesAbove R.code R.env w.call.strand w.call.depth first n)
    (reach : R.run.Reached n) (run : RunningFrame R.code R.env n w.call.strand st f)
    (ran : R.result n st f = .ok store evs ctl)
    (plain : ReferencesOrdinary first.store) {x : String} {v : Held} {ts : List Place}
    (given : (entryName x, v) ∈ args) (ht : v.targets = some ts)
    (stored : ∀ q ∈ ts ++ v.support.places, first.store.root? q.root = before.root? q.root)
    (selection : ContractSelection first.trace (n.afterRow w.call.strand store evs).trace
      (.binding w.call.act (entryName x)) ts v.support) :
    ∀ under, (n.afterRow w.call.strand store evs).strand? w.call.strand = some under →
      (∀ q ∈ ts ++ v.support.places, KeptRoot w.call.strand under.holding f.act q.root) ∧
      WaysKept.HeadsKept before store v := by
  obtain ⟨_, _, ready, act⟩ := begun.running
  have roots := begun.under.passed_old begun.first begun.reached ready act (begun.root given) ht
  have ordinary := plain.roots (begun.root given) ht
  have old : ∀ z ∈ ts ++ v.support.places, w.Old z.root := fun z hz =>
    (List.mem_append.mp hz).elim
      (fun hz => (roots.1 z hz).resolve_left (by rw [ordinary.1 z hz]; exact Bool.false_ne_true))
      fun hz => (roots.2 z hz).resolve_left (by rw [ordinary.2 z hz]; exact Bool.false_ne_true)
  obtain ⟨k, le, last, _⟩ := begun.under.steps_across begun.reached.2.2.1 (Realized.run_passesAbove.mpr path) reach fun _ => run.2.1
  obtain ⟨events, trace, safe⟩ := selection.kept
  have added : stepEvents first (n.afterRow w.call.strand store evs) = events :=
    StepCounts.stepEvents_append (by rw [trace]; simp)
  have start := begun.reached.2.2.1.inv
  have steps := StepHeads.reaches_path path.reaches start
  have steps := steps.row start (inv_reaches run.1 (inv_start R.code)) ran w.call.strand
  intro under found
  rw [ExitOthers.afterRow_strand?] at found
  have later : w.call.act.2 ≤ f.act.2 := by
    obtain ⟨above, g, shape, number, _⟩ := last.parts found
    have mem : g ∈ under.frames := by rw [shape]; exact List.mem_append_right _ List.mem_cons_self
    have order := StackOrder.activationOrder reach (List.mem_of_find?_eq_some found)
    obtain ⟨_, _, running, _, _, rest, stack⟩ := run
    obtain rfl := Option.some.inj (running.symm.trans found)
    rw [stack] at mem order
    have lower : w.call.act.2 ≤ g.act.2 := by rw [number]; exact le
    rcases List.mem_cons.mp mem with eq | inside
    · exact eq ▸ lower
    · exact Nat.le_trans lower (Nat.le_of_lt ((List.pairwise_cons.mp order).1 g inside).2)
  have readable : ∀ q ∈ ts ++ v.support.places, KeptRoot w.call.strand under.holding f.act q.root := by
    intro q hq
    refine ⟨kept_readable last reach run.2.1 found (.inl (old q hq)), ?_⟩
    intro y eq
    have older := old q hq
    rw [eq] at older
    exact Ongoing.young (w := w) (a := f.act) (x := y) later older
  refine ⟨readable, ?_⟩
  intro z d above part
  have targets : heldPlaces v = ts := by
    cases hv : v <;> rw [hv] at ht <;> cases ht <;> rfl
  rw [targets] at part
  have mem := List.mem_append.mpr (part.imp_left And.left)
  have same : first.store.root? d.root = before.root? d.root := by
    rw [← (ov_covers_iff.mp above).1]
    exact stored z mem
  rw [← get?_of_root (q := d) same]
  rcases alive_or_absent begun.under begun.reached (start.bound _ (entryName x) (by rw [begun.root given]; rfl)) path reach run ran steps (old z mem) above with live | ⟨a, b⟩
  · rcases part with ⟨target, ne⟩ | support
    · have lt : d.path.length < z.path.length := Nat.lt_of_not_ge fun le => ne (FitEdit.same_of_cover above le)
      rw [← Machine.afterRow_store n w.call.strand store evs]
      refine steps.above (binding := none) live ?_ above lt
      intro e he ev is
      rw [added] at he
      have survives := safe e he
      simp only [selectionSurvives, is, Bool.and_eq_true, Bool.not_eq_true'] at survives
      exact Bool.eq_false_iff.2 (List.any_eq_false.1 survives.2.1 z target)
    · have root := (ov_covers_iff.mp above).1
      rcases steps.heads d (fun a x eq => live a x (root.trans eq)) with
        sameHead | ⟨e, he, access, kind, writes, covers⟩
      · simpa only [Machine.afterRow_store] using sameHead
      obtain ⟨ev, is, hit⟩ := StepHeads.support_hit support kind writes (ov_covers_trans covers above)
      rw [added] at he
      have survives := safe e he
      simp [selectionSurvives, is, hit] at survives
  · rw [a, b]
    exact .same _

/-- `ready_heads` where a call bound the arguments. -/
theorem copy_heads (begun : CallWrites.Begun w first before args)
    (path : ReachesAbove R.code R.env w.call.strand w.call.depth first n)
    (reach : R.run.Reached n) (run : RunningFrame R.code R.env n w.call.strand st f)
    (ran : R.result n st f = .ok store evs ctl)
    (plain : ReferencesOrdinary first.store) {x : String} {v : Held} {ts : List Place}
    (given : (entryName x, v) ∈ args) (ht : v.targets = some ts)
    (selection : ContractSelection first.trace (n.afterRow w.call.strand store evs).trace
      (.binding w.call.act (entryName x)) ts v.support) :
    ∀ under, (n.afterRow w.call.strand store evs).strand? w.call.strand = some under →
      (∀ q ∈ ts ++ v.support.places, KeptRoot w.call.strand under.holding f.act q.root) ∧
      WaysKept.HeadsKept before store v := by
  obtain ⟨_, _, ready, act⟩ := begun.running
  have roots := begun.under.passed_old begun.first begun.reached ready act (begun.root given) ht
  have ordinary := plain.roots (begun.root given) ht
  refine ready_heads begun.ready path reach run ran plain given ht (fun q hq => ?_) selection
  have older : w.Old q.root :=
    (List.mem_append.mp hq).elim
      (fun hq => (roots.1 q hq).resolve_left (by rw [ordinary.1 q hq]; exact Bool.false_ne_true))
      fun hq => (roots.2 q hq).resolve_left (by rw [ordinary.2 q hq]; exact Bool.false_ne_true)
  rw [begun.stored]
  apply bindArgs_other
  intro y eq
  rw [eq] at older
  exact Ongoing.young (w := w) (a := w.call.act) (x := y) (Nat.le_refl _) older

end Kernel.DescribeProof.Returns
