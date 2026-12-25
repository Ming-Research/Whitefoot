import Whitefoot.ConcurrencyProof.SerialMemberTwin
import Whitefoot.ConcurrencyProof.SerialEffects

/-!
# The row of the running member, below

`memberRowLowers`: the run `LevelSite.varied` runs the member's row and the
starter below runs it beside the run (`MemberSite.Beside`). Each place the row
accesses holds the same in both before it (`SerialMemberPlaces.same_at`), which
`SerialMemberRow.rowBesideAt` takes to its end, with any other places that hold
the same before it (`row_lowers`). The starter's row is not stuck, since no
strand of an execution is. `RowTwins` keeps the step of the two runs alone that
the row belongs to, for what its control does.
-/

namespace Kernel.SerialMemberStep

open SerialSites SerialMember SerialMemberStart SerialMemberPlaces SerialMemberTwin

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : Place → Owned → Prop} {L : Nat}
  {m n : Machine P} {os : List (LevelSite P)} {o : LevelSite P} {x y st : Strand P} {later : List (Strand P)}
  {k : MemberKey}

/-- A strand that runs a member's owed steps alone owes nothing where the
member owes nothing. -/
theorem none_owed {u : Machine P} {t : Strand P} (control : MemberControl n u x t) (empty : x.pending = []) :
    t.pending = [] := by
  obtain ⟨_, _, _, same, head, _⟩ := control
  cases h : t.pending with
  | nil => rfl
  | cons p rest =>
    have keep := head p (by simp [h])
    simp [empty, h, keep] at same

/-- No execution of a faithful choice is exhausted. -/
theorem room (faithful : ChoiceFaithful (P := P) c env J T) {l : Nat} {w : Machine P}
    (path : Reaches c (env.below l) (Machine.start c) w) : w.exhausted (env.below l) = false := by
  obtain ⟨_, _, facts⟩ := everywhere (P := P) faithful l w path
  simp only [Machine.exhausted, List.any_eq_false]
  intro t _
  simp [facts.inexhaustible t.id t.steps]

/-- A strand of the level below that runs has a row that is defined. -/
theorem row_runs (faithful : ChoiceFaithful (P := P) c env J T)
    (path : Reaches c (env.below L) (Machine.start c) m) (live : m.ended = none) {s : StrandId}
    (look : m.strand? s = some y) (active : y.completed = false) (empty : y.pending = []) (mode : y.mode = .run)
    {f : Frame P} {fs : List (Frame P)} (frames : y.frames = f :: fs) :
    ∃ store evs ctl, execRow y.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl := by
  cases row : execRow y.reach (Code.rowAt c f.point f.act) m.store [] with
  | ok store evs ctl => exact ⟨store, evs, ctl, rfl⟩
  | stuck why =>
    exfalso
    apply (faithful (env.below L) m (env.below_within L) path).2 s why
    rw [stepStrand_row live look active (room faithful path) empty mode]
    simp only [rowStep, frames, Strand.reach] at row ⊢
    rw [row]

/-- The step of a strand whose row is defined is the row's control, applied
after the row. -/
theorem row_step {env' : Env} {s : StrandId} (live : m.ended = none) (look : m.strand? s = some y)
    (active : y.completed = false) (full : m.exhausted env' = false) (empty : y.pending = [])
    (mode : y.mode = .run) {f : Frame P} {fs : List (Frame P)} (frames : y.frames = f :: fs) {store : Store}
    {evs : List RowEvent} {ctl : Control P}
    (row : execRow y.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl) :
    stepStrand c env' m s = applyControl env' (ReplaySteps.rowMachine m y.id store evs)
      { y with steps := y.steps + 1 } f fs ctl (RowEvent.accesses evs) (SerialEffects.ofRow evs) := by
  rw [stepStrand_row live look active full empty mode]
  unfold rowStep
  split
  · rename_i none_
    have none_ : y.frames = [] := none_
    rw [frames] at none_
    cases none_
  · rename_i g gs frames'
    have frames' : y.frames = g :: gs := frames'
    rw [frames] at frames'
    obtain ⟨rfl, rfl⟩ := List.cons.inj frames'
    split
    · rename_i why row'
      have row' : execRow y.reach (Code.rowAt c f.point f.act) m.store [] = .stuck why := row'
      rw [row] at row'
      cases row'
    · rename_i s es ct row'
      have row' : execRow y.reach (Code.rowAt c f.point f.act) m.store [] = .ok s es ct := row'
      rw [row] at row'
      cases row'
      rfl

/-- A place a row of the member names is, for the starter, the one the
member's place stands for. -/
theorem names_below (h : Runner c env J T L n os o x st k)
    (layer : x.redirect = (((List.range o.site.cells.length).zip o.site.cells).map fun (i, cl) =>
      (cl.cell, copyPlace (x.id, 0) i)) ++ o.site.starter.reach.redirect)
    (below : y.reach.redirect = o.site.starter.reach.redirect) {p : Place} (plain : p.outsideCopies = true) :
    p.redirectBy y.reach.redirect = o.site.onStack x.id (p.redirectBy x.reach.redirect) := by
  obtain ⟨_, _, mf⟩ := SerialMemberStart.facts h
  exact (ReplayPlaces.onStack_reached o.site x.id (t := x) (s := y) plain layer
    ((ReplayPlaces.redirectOf y).symm.trans below) (ReplayPlaces.layerCells o.site x.id)
    (JoinProtection.starterRedirectsApart mf h.stage.live h.site.launch h.starts)).symm

/-- The step of the two runs alone, from `u` and `w`, that begins with a row:
`u`'s ends in `ctl` with the events `evs`, `w`'s in `ctl'` with `evs'`, leaving
the store `alone`. Each control is applied, and the runs are compared again
after it. -/
def RowTwins (c : C) (env : Env) (z : StrandId) (u w : Machine P) (t : Strand P) (f : Frame P)
    (fs : List (Frame P)) (alone : Store) (evs evs' : List RowEvent) (ctl ctl' : Control P) : Prop :=
  ∃ (store : Store) (u₁ w₁ uc wc : Machine P) (e e' : List Effect),
    stepBy c env u z = some u₁ ∧ stepBy c env w z = some w₁ ∧
    applyControl env (ReplaySteps.rowMachine u t.id store evs) { t with steps := t.steps + 1 } f fs ctl
      (RowEvent.accesses evs) (SerialEffects.ofRow evs) = .next uc e ∧ u₁ = commit uc e ∧
    applyControl env (ReplaySteps.rowMachine w t.id alone evs') { t with steps := t.steps + 1 } f fs ctl'
      (RowEvent.accesses evs') (SerialEffects.ofRow evs') = .next wc e' ∧ w₁ = commit wc e' ∧
    Twin z u₁ w₁

/-- What a member's next step is, where it owes nothing: the rows of the two
runs and of the member are of one kind, and each place the row of `varied`
accesses holds in the starter's store what it holds in the run's. The control of
the member's row neither waits nor ends an atomic statement, and where that of
`varied`'s ends none the two rows take the same ordered effects and claim each
word as often. The row of the run from the launch is the member's. -/
theorem row_known (h : Runner c env J T L n os o x st k) (b : Between c env J T L m n n os) (mem : o ∈ os)
    (first : (o.split n).2 = x :: later)
    (layer : x.redirect = (((List.range o.site.cells.length).zip o.site.cells).map fun (i, cl) =>
      (cl.cell, copyPlace (x.id, 0) i)) ++ o.site.starter.reach.redirect)
    {f : Frame P} {fs : List (Frame P)} (empty : x.pending = []) (frames : x.frames = f :: fs)
    {above : Store} {evs : List RowEvent} {ctl : Control P}
    (row : execRow x.reach (Code.rowAt c f.point f.act) n.store [] = .ok above evs ctl) :
    ∃ (v : Strand P) (alone : Store) (evs' : List RowEvent) (ctl' : Control P),
      o.varied.strand? x.id = some v ∧ v.pending = [] ∧ v.frames = x.frames ∧ v.reach = x.reach ∧
      execRow v.reach (Code.rowAt c f.point f.act) o.varied.store [] = .ok alone evs' ctl' ∧
      execRow v.reach (Code.rowAt c f.point f.act).checkCopyNames o.varied.store [] = .ok alone evs' ctl' ∧
      ctl'.serialKind = ctl.serialKind ∧
      ((∀ i, ctl' ≠ .atomicEnd i) → (∀ a b i, ctl' ≠ .close a b i) ∧ (∀ fn args s, ctl' ≠ .endExecution fn args s) ∧
        SerialEffects.ofRow evs' ++ SerialEffects.added ctl' =
          SerialEffects.ofRow evs ++ SerialEffects.added ctl ∧
        ∀ i, SerialEffects.claimed (RowEvent.accesses evs') i = SerialEffects.claimed (RowEvent.accesses evs) i) ∧
      (ctl.waits = false ∧ ∀ i, ctl ≠ .atomicEnd i) ∧
      (∀ a ∈ RowEvent.accesses evs', ReplayKeep.OnSite o.site x.id a.place ∧
        PlaceProjects m.store (o.site.onStack x.id a.place) o.varied.store a.place) ∧
      RowTwins c (env.below (L + 1)).solo x.id o.actual o.varied v f fs alone evs evs' ctl ctl' := by
  obtain ⟨_, _, mf⟩ := SerialMemberStart.facts h
  obtain ⟨t, lookA, control, _⟩ := h.position.control
  obtain ⟨valid, unended, _, _, safe, rows⟩ := Launch.pause mf h.position h.stage.live
  obtain ⟨framesE, completed, reach, _, _, _, modeT, _, _, memberT, _⟩ := id control
  have emptyT := none_owed control empty
  have framesT : t.frames = f :: fs := framesE.symm.trans frames
  have active : t.completed = false := completed.symm.trans h.live
  obtain ⟨storeA, evsA, ctlA, a₁, goes, step, needs⟩ :=
    Launch.soloStep valid unended lookA active emptyT modeT framesT safe rows
  have rowA := goes.row
  have solo := ReplaySides.soloFacts mf h.position.birth h.stage.live h.position.alone
  have ne := solo.nonroot
  obtain ⟨v₁, stepV, tw, access, invV, names⟩ := twin_step h first step
  have lookV : o.varied.strand? x.id = some t := h.twin.strand.trans lookA
  obtain ⟨_, _, _, mA, eA, rowA', ctlTA, doneA, seenA⟩ := row_events solo.frame step lookA active emptyT modeT framesT
  rw [rowA] at rowA'
  injection rowA' with eqS eqE eqC
  subst eqS eqE eqC
  obtain ⟨storeV, evsV, ctlV, mV, eV, rowV, ctlTV, doneV, seenV⟩ :=
    row_events invV stepV lookV active emptyT modeT framesT
  have checkedV := names t f fs storeV evsV ctlV lookV modeT emptyT framesT rowV
  have checkedA := solo.names t f fs storeA evsA ctlA lookA modeT emptyT framesT rowA
  have facts : ∀ {S S' : Store} {es : List RowEvent} {ct : Control P},
      execRow t.reach (Code.rowAt c f.point f.act) S [] = .ok S' es ct →
      (∀ a ∈ RowEvent.accesses es, ∃ i ev, o.actual.trace.size ≤ i ∧ a₁.trace[i]? = some ev ∧
        ev.kind = .access a) → ∀ a ∈ RowEvent.accesses es,
      ReplayKeep.OnSite o.site x.id a.place ∧ Ordinary.Local n x.id a.place ∧
        (∀ act name, a.place.root = .binding act name → ¬ x.id <+: act.1 → ∀ z ∈ o.ids, ¬ z <+: act.1) ∧
        PlaceAgrees n.store o.actual.store a.place := by
    intro S S' es ct ran seen a ha
    obtain ⟨i, ev, le, found, kind⟩ := seen a ha
    obtain ⟨_, _, defined, _⟩ := row_defined ran a ha
    have shape := kind_shape defined
    exact event_facts h frames lookA control step access rowA needs le found kind shape.1 shape.2
      fun j root => by rw [reach]; exact SerialSites.row_held ran a ha j root
  have knownA := facts rowA seenA
  have knownV := facts rowV fun a ha => by
    obtain ⟨i, ev, le, found, kind⟩ := seenV a ha
    exact ⟨i, ev, by rw [← h.twin.trace]; exact le, by rw [← tw.trace]; exact found, kind⟩
  obtain ⟨ctlN, evsN⟩ := row_same o.site checkedA (by rw [← reach]; exact row) fun a ha =>
    StorePut.agrees_symm (knownA a ha).2.2.2
  obtain ⟨t', lookA', _, _, _⟩ := one_step ne solo.frame lookA
    (PendingStep.soloRecord h.position.birth h.position.alone lookA) step
  have kindA := row_kind lookA ne memberT modeT framesT ctlTA doneA lookA'
  have kindV := row_kind lookV ne memberT modeT framesT ctlTV doneV (tw.strand.trans lookA')
  have counts : ∀ {u w : Machine P}, u.origins = w.origins → u.counts f.origin = w.counts f.origin := by
    intro u w eq
    unfold Machine.counts
    rw [eq]
  obtain ⟨quiet, _, _, stays⟩ := rows t f fs storeA evsA ctlA lookA modeT emptyT framesT rowA
  have named : t.id.isEmpty = false := by
    rw [ReplaySteps.foundId lookA]
    exact List.isEmpty_eq_false_iff.mpr ne
  have after : mV.trace = mA.trace := by
    have eq := tw.trace
    rw [doneV, doneA] at eq
    exact eq
  have effects := SerialEffects.same_rows (st := { t with steps := t.steps + 1 }) (w := mA) (w' := mV) ctlTA ctlTV
    solo.frame.record invV.record h.twin.trace after memberT named quiet stays
  rw [ctlN, evsN] at effects ctlTA
  rw [ctlN] at quiet stays
  refine ⟨t, storeV, evsV, ctlV, lookV, emptyT, framesE.symm, reach.symm, rowV, checkedV, ?_, effects,
    ⟨quiet, stays⟩, fun a ha => ?_, storeA, a₁, v₁, mA, mV, eA, eV, step, stepV, ctlTA, doneA, ctlTV, doneV, tw⟩
  · rw [← ctlN, kindV, kindA]
    exact SerialControl.kind_same (counts h.twin.origins) (counts tw.origins)
  · obtain ⟨site, loc, apart, agree⟩ := knownV a ha
    obtain ⟨p, plain, eq⟩ := row_plain _ _ _ _ _ _ checkedV (fun a ha => by simp [RowEvent.accesses] at ha) a ha
    obtain ⟨s₀, _, defined, acts⟩ := row_defined rowV a ha
    refine ⟨site, same_at h b mem first site ?_ ?_ loc
      (fun j root => by rw [reach]; exact SerialSites.row_held rowV a ha j root) apart (fun _ => agree)⟩
    · rw [eq, ← reach]
      exact copy_under h layer plain
    · intro act name root
      have live := ((PlaceFrame.exists_iff _ _).mp (ReplayRows.defined_exists defined)).1
      rw [root] at live
      rw [← acts]
      exact List.contains_iff_mem.mp live

/-- The row of the running member's next step as the run `varied` makes it, and
the starter's row beside it. Each place of `more` holds the same below as in the
run before the row, and after it. -/
theorem row_lowers (faithful : ChoiceFaithful (P := P) c env J T) (run : m.Running c env T L n os o x later y)
    {f : Frame P} {fs : List (Frame P)} (empty : x.pending = []) (mode : x.mode = .run) (frames : x.frames = f :: fs)
    {above : Store} {evs : List RowEvent} {ctl : Control P}
    (row : execRow x.reach (Code.rowAt c f.point f.act) n.store [] = .ok above evs ctl) {more : Place → Prop}
    (named : ∀ p, more p → ReplayKeep.OnSite o.site x.id p ∧
      PlaceProjects m.store (o.site.onStack x.id p) o.varied.store p) :
    ∃ (v : Strand P) (alone below : Store) (evs' : List RowEvent) (ctl' : Control P),
      (o.varied.strand? x.id = some v ∧ v.pending = [] ∧ v.frames = x.frames ∧ v.reach = x.reach) ∧
      execRow v.reach (Code.rowAt c f.point f.act) o.varied.store [] = .ok alone evs' ctl' ∧
      execRow v.reach (Code.rowAt c f.point f.act).checkCopyNames o.varied.store [] = .ok alone evs' ctl' ∧
      execRow y.reach (Code.rowAt c f.point f.act) m.store [] =
        .ok below (evs'.map (RowEvent.onStack o.site x.id)) ctl' ∧
      ctl'.serialKind = ctl.serialKind ∧
      o.site.Beside x.id m.store (· ∈ x.activations) (RowEvent.accesses evs') (fun _ => False) below alone ∧
      (∀ a ∈ RowEvent.accesses evs', ReplayKeep.OnSite o.site x.id a.place) ∧
      ((∀ i, ctl' ≠ .atomicEnd i) →
        ∀ i, SerialEffects.claimed (RowEvent.accesses evs') i = SerialEffects.claimed (RowEvent.accesses evs) i) ∧
      RowTwins c (env.below (L + 1)).solo x.id o.actual o.varied v f fs alone evs evs' ctl ctl' ∧
      ∀ p, more p → PlaceProjects below (o.site.onStack x.id p) alone p := by
  obtain ⟨st, k, h⟩ := runner faithful run
  have b := running_between faithful run
  obtain ⟨⟨_, _, _, _, layer⟩, framesY, ⟨modeY, pendingY, liveY⟩, ⟨_, _, redirectY⟩, _⟩ :=
    memberStands C P Q c env J T L m n os o x later y faithful run
  obtain ⟨v, alone, evs', ctl', lookV, emptyV, framesV, reachV, rowV, checked, kind, same, _, known, twins⟩ :=
    row_known h b run.listed run.first layer empty frames row
  have live : m.ended = none := run.pair.related.1.ended.1.trans run.unended
  obtain ⟨below, evs₂, ctl₂, rowM⟩ := row_runs faithful run.pair.inside.reaches live run.starter liveY
    (by rw [pendingY, empty]; rfl) (modeY.trans mode)
    (f := f) (fs := fs ++ later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames)
    (by rw [framesY, frames]; rfl)
  obtain ⟨eqC, beside, eqE, after⟩ := SerialMemberRow.rowBesideAt (near h)
    (fun p plain => by rw [reachV]; exact names_below h layer redirectY plain) (fun a ha => (known a ha).1)
    (fun p plain copy => by rw [reachV] at copy ⊢; exact copy_under h layer plain copy)
    (fun a ha => (known a ha).2) named (beside_start h b run.listed run.first) checked rowM
  subst eqC eqE
  exact ⟨v, alone, below, evs', ctl', ⟨lookV, emptyV, framesV, reachV⟩, rowV, checked, rowM, kind, beside,
    fun a ha => (known a ha).1, fun stays => (same stays).2.2.2, twins, after⟩

end Kernel.SerialMemberStep

namespace Kernel

open SerialMemberStep in
theorem memberRowLowers : MemberRowLowers := by
  intro C P Q _ c env J T L m n os o x later y f fs above evs ctl faithful run empty mode frames row
  obtain ⟨v, alone, below, evs', ctl', ⟨lookV, emptyV, framesV, reachV⟩, rowV, _, rowM, kind, beside, _⟩ :=
    row_lowers faithful run empty mode frames row (more := fun _ => False) fun _ h => h.elim
  exact ⟨v, alone, below, evs', ctl', lookV, emptyV, framesV, reachV, rowV, rowM, kind, beside⟩

end Kernel
