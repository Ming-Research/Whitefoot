module

public import Whitefoot.OwnProofs.SharedStateSteps
public import Whitefoot.OwnProofs.WholeSharedStates

/-!
# The contents of live shared objects along one creation history

An existing object unheld after a step either retained its state or was
handed back by that step. In the latter case the row and the binding's
creation type are both read at the strict predecessor.
-/

@[expose] public section


namespace Kernel.WholeSharedStates

open HandleTypes Hold CountSteps

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}
  {H : List (ObjId × ObjKind × Ty)} {m u : Machine P} {o : ObjId} {t : Ty}

/-- A successful creation installs the checked value. Its handle goes to a
binding, so writing the handle cannot change that value. -/
theorem fresh {s : StrandId} (reach : R.Reached m) (made : Creates R m s o (.shared, t))
    (goes : R.Goes m (.strand s) u) :
    holdsFitExcept R.tc u.store t ⟨.state o, []⟩ [] = true := by
  obtain ⟨st, f, store, es, w, v, d, n, run, res, origin, rfl⟩ := made
  dsimp only at res origin
  obtain ⟨fn, j, b, node, a, J⟩ := CountRows.judged reach run res
  have control := J.control
  unfold controlMatches at control
  generalize nodeReleases _ a node.evs = pair at control
  obtain ⟨rels, ends⟩ := pair
  have check := (Bool.and_eq_true_iff.mp control).2
  split at check <;> try contradiction
  rename_i x src ty last
  have sameType := NodeMap.creationType_of_share J.point J.body J.atNode last .shared
  obtain rfl := Option.some.inj (origin.symm.trans sameType)
  simp only [Bool.and_eq_true, beq_iff_eq] at check
  have fit : fitsTy R.tc t v = true := check.1.1.2
  have dest : d = Place.binding f.act x := check.1.2
  obtain ⟨M, e, taken, rfl⟩ := ConsumeKeeps.stepBy_commit (s := s) (SeqRun.At.ran run goes)
  obtain ⟨live, ⟨st', found, active⟩, room⟩ := stepStrand_next_shape taken
  obtain rfl := Option.some.inj (run.2.2.1.symm.trans found)
  obtain ⟨callers, frames⟩ := run.2.2.2.2.2
  have red := ((reached_inv1 reach.1 reach.2.2.1).1.2.2 st (List.mem_of_find?_eq_some found)).redirect
  rw [stepStrand_row live found active room run.2.2.2.1 run.2.2.2.2.1] at taken
  have same : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
  unfold rowStep at taken
  rw [same] at taken
  simp only [frames, res] at taken
  replace taken := reach.plain run frames taken
  simp only [applyControl] at taken
  split at taken
  · rename_i N created
    have created : Kernel.create (m.afterRow st.id store es) st.id
        ({ st with frames := f :: callers, steps := st.steps + 1 } : Strand P).writes
        (f.origin, ((m.afterRow st.id store es).counts f.origin).creations) .shared w v
        (({ st with frames := f :: callers, steps := st.steps + 1 } : Strand P).reached d) = .ok N := created
    rw [Machine.afterRow_counts, Strand.reached_nil (st := { st with frames := f :: callers, steps := st.steps + 1 }) red,
      dest] at created
    have kept := RootKept.put_same (create_ok_store created)
      (r := .state (f.origin, (m.counts f.origin).creations)) (fun h => nomatch h)
    cases taken
    refine FitEdit.fit_of_get (v := v) (m := v.size + 1) ?_ fit
    unfold RootKept.Same at kept
    exact kept.trans (Store.root?_setRoot_self ..)
  · cases taken

/-- Only the completing row can release the last hold on a state. -/
theorem handback {src : StepSource} (trail : Trail R m H) (source : SourceEvidence R m)
    (typedAt : m.ended = none → Typed R H m) (listed : (o, .shared, t) ∈ H)
    (step : stepAt R.code R.env m src = some u) {y : Strand P} (mem : y ∈ m.strands)
    (held : o ∈ y.holding) (free : ∀ z ∈ u.strands, o ∉ z.holding) :
    holdsFitExcept R.tc u.store t ⟨.state o, []⟩ [] = true := by
  obtain ⟨s, st, f, store, evs, n, _, owns, running, row, after⟩ :=
    HoldingEnds.run_ends_at source.reached step mem held free
  obtain ⟨callers, frames⟩ := running.2.2.2.2.2
  obtain ⟨fn, j, b, node, rf⟩ := row_facts source.reached running row
  obtain ⟨⟨k, _, edge⟩, x, last⟩ := rf.edge
  have stack := (hold_inv source.reached).sh st (List.mem_of_find?_eq_some running.2.2.1)
  rw [frames] at stack
  have atomic := hasAtomic_of_end rf.hn last
  obtain ⟨label, open_⟩ := label_of_sh stack rf.point rf.body atomic
  rw [(end_labels rf.closed rf.edges atomic rf.hn open_ rf.steps last edge).1] at open_
  obtain ⟨ty, named, fit⟩ := OpenStates.row_fit source.reached source.agreed source.agreed.fits running frames row
    [] f callers (by rw [frames]; rfl) ⟨b, x, fn, j, rf.point, rf.body, atomic, open_⟩ o owns
  obtain ⟨ty', same, creation⟩ := (typedAt running.2.1).binders o _ named.names
  obtain rfl := (Prod.mk.inj (Option.some.inj same)).1
  obtain rfl := (Prod.mk.inj (trail.once source.reached.1 o _ _ listed creation)).2
  rw [after]
  exact fit

omit [DecidableEq Ty] in
/-- If a shift leaves the object unheld, it was unheld already. -/
private theorem free_before {s : StrandId} (here : R.At m) (sh : R.Shift m s u)
    (free : ∀ z ∈ u.strands, o ∉ z.holding) : ∀ z ∈ m.strands, o ∉ z.holding := by
  intro z mem held
  have found := strand?_of_nodup here.strandIds_nodup mem
  by_cases eq : z.id = s
  · rw [eq, sh.found] at found
    obtain rfl := Option.some.inj found
    exact free _ (List.mem_of_find?_eq_some sh.now) held
  · exact free _ (List.mem_of_find?_eq_some ((sh.others eq).trans found)) held

private theorem retained {src : StepSource} (trail : Trail R m H) (source : SourceEvidence R m)
    (old : Whole R m H) (goes : R.Goes m src u)
    (count : m.ended = none → StrandCount.Count R (fun _ => 0) m (some H))
    (listed : (o, .shared, t) ∈ H) (live : HeldLive.Alive u o)
    (free : ∀ z ∈ u.strands, o ∉ z.holding) :
    holdsFitExcept R.tc u.store t ⟨.state o, []⟩ [] = true := by
  have here := trail.reaches
  obtain ⟨ob, look, _⟩ := listed_kind source.reached.1 trail o _ listed
  have keep : HeldLive.Alive m o → (∀ z ∈ m.strands, o ∉ z.holding) →
      RootKept.Same (.state o) m.store u.store →
      holdsFitExcept R.tc u.store t ⟨.state o, []⟩ [] = true :=
    fun alive unheld same => FitEdit.fit_of_same (q := ⟨.state o, []⟩) same (old o t listed alive unheld)
  cases here.steps goes with
  | shift sh =>
    have alive : HeldLive.Alive m o := by
      unfold HeldLive.Alive Machine.obj? at live ⊢
      rw [sh.same.1] at live
      exact live
    exact keep alive (free_before here sh free) (sh.root fun _ _ _ e => by cases e)
  | honest step =>
    have notDead : ¬ ∃ b, u.obj? o = some b ∧ b.live = false := by
      obtain ⟨b, found, alive⟩ := live
      rintro ⟨c, recorded, dead⟩
      obtain rfl := Option.some.inj (found.symm.trans recorded)
      simp [alive] at dead
    have alive : ob.live = true := by
      cases h : ob.live with
      | true => rfl
      | false => exact (notDead ((here.owes.step step).life.deadStays o ob look h)).elim
    by_cases unheld : ∀ z ∈ m.strands, o ∉ z.holding
    · refine keep ⟨ob, look, alive⟩ unheld ?_
      rcases UnheldStates.run_left source.reached step unheld (by simp [look]) with same | ⟨_, b, found, dead⟩ | ⟨_, gone⟩
      · exact same
      · obtain rfl := Option.some.inj (look.symm.trans found)
        simp [alive] at dead
      · exact (notDead gone).elim
    · apply Classical.byContradiction
      intro bad
      exact unheld fun y mem held =>
        bad (handback trail source (fun alive => (count alive).typed H rfl) listed step mem held free)

/-- The state type and all binding types are read on the same history.
Only the sources of the edges need complete facts. -/
theorem along (entry : R.EntryChecks) (plain : literalsWithoutHandles R.prog = true) (trail : Trail R m H) :
    R.Arrived m → EvidenceBefore R m → R.Before R.RowsKeepHandleTypesAt m → Whole R m H := by
  induction trail with
  | start _ => exact fun _ _ _ => initial entry
  | @made m u H s q k before made goes ih =>
    intro _ past rows o t listed live free
    have source := past.here before.reaches goes
    rcases List.mem_cons.mp listed with eq | prior
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact fresh source.reached made goes
    · have first : R.Before R.RowsKeepHandleTypesAt m := fun a b src h step rest =>
        rows a b src h step (rest.tail goes)
      have priorArrival := SeqRun.ReachedOver.arrived source.reached
      exact retained before source (ih priorArrival (past.source goes) first) goes
        (trailed plain before priorArrival (past.source goes) first) prior live free
  | @kept m u H src before _ goes ih =>
    intro _ past rows
    have source := past.here before.reaches goes
    have first : R.Before R.RowsKeepHandleTypesAt m := fun a b s h step rest =>
      rows a b s h step (rest.tail goes)
    have priorArrival := SeqRun.ReachedOver.arrived source.reached
    exact fun o t => retained (o := o) (t := t) before source (ih priorArrival (past.source goes) first) goes
      (trailed plain before priorArrival (past.source goes) first)

end Kernel.WholeSharedStates
