module

public import Whitefoot.ConcurrencyProof.ReplayTurn
public import Whitefoot.ConcurrencyProof.ReplayMatch

/-! # The starter's row beside the child's (#1615)

`memberReplayAccess` proves `MemberReplayAccess` of `ConcurrencyLemmas.lean`.
A step of the child that owes nothing is a row and a control. The starter,
which owes nothing either, has a step that is not stuck
(`ReplaySides.starterStep`), with the frame the child has on top. The two rows
end with one control and stores in the relation (`ReplayMatch.rowMatched`), and
the control keeps the storage relation: a control that stays in the child by
`ReplayTurn.control`, a return to a caller within it by `ReplayTurn.returned`
and its last return by `ReplayTurn.lastReturned`.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's replay.
-/

@[expose] public section


namespace Kernel
namespace ReplayAccess

open ReplayRows ReplayKeep ReplayTurn ReplayMatch

variable {C P : Type} [Code C P] {c : C} {env : Env}

/-- The run of a strand that has completed goes no further. -/
theorem completed_stays {s : StrandId} {inside : Machine P → Prop} {a d : Machine P} {X : Strand P}
    (path : StepsAlone c env s inside a d) (look : a.strand? s = some X) (over : X.completed = true) :
    d = a := by
  cases path with
  | refl => rfl
  | step _ _ _ _ move _ =>
    have active := ReplayControl.active_of_step move look
    rw [over] at active
    cases active

/-- Each physical access appears with its deferred holders at the row cut. -/
theorem stampedSeen {u d : Machine P} {s : StrandId} {store : Store} {evs : List RowEvent}
    (stamp : WindowStamp) (record : u.record = true)
    (later : (u.afterStampedRow s store evs stamp).trace.toList <+: d.trace.toList) :
    ∀ x ∈ RowEvent.accesses evs, ∃ i e, u.trace.size ≤ i ∧ d.trace[i]? = some e ∧ e.kind = .access (stamp.access x) := by
  intro x mem
  have tr : (u.afterStampedRow s store evs stamp).trace.toList = u.trace.toList ++
      (stamp.kinds evs).map fun k =>
        ({ strand := s, kind := k, origin := ({ u with store } : Machine P).originOf s } : Event) := by
    rw [Machine.afterStampedRow_eq]
    rw [PlaceFrame.trace_note]
    exact ChildEvents.emit_trace ({ u with store } : Machine P) s (stamp.kinds evs) record
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ((stamp.mem (evs := evs) (a := stamp.access x)).mpr ⟨x, mem, rfl⟩)
  have found : (u.afterStampedRow s store evs stamp).trace[u.trace.size + j]? =
      some ({ strand := s, kind := .access (stamp.access x), origin := ({ u with store } : Machine P).originOf s } : Event) := by
    rw [← Array.getElem?_toList, tr, ← Array.length_toList, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_map, hj]
    rfl
  exact ⟨_, _, Nat.le_add_right _ _, trace_prefix later found, rfl⟩

/-- Follow the events emitted by a successful row through control and commit. -/
theorem rowSeen {u u' : Machine P} {z : StrandId} {t : Strand P} {f : Frame P}
    {fs : List (Frame P)} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (inv : FrameStep.Inv u) (step : stepBy c env u z = some u')
    (look : u.strand? z = some t) (active : t.completed = false) (hp : t.pending = [])
    (modeT : t.mode = .run) (hfr : t.frames = f :: fs)
    (rowT : execRow t.reach (Code.rowAt c f.point f.act) u.store [] = .ok store evs ctl) :
    ∀ x ∈ RowEvent.accesses evs, ∃ i e, u.trace.size ≤ i ∧ u'.trace[i]? = some e ∧
      e.kind = .access ((rowStamp c u store t f fs ctl).access x) := by
  obtain ⟨m₂, e, ctlT, eqU⟩ := ReplaySteps.rowNextOf step look hp modeT hfr rowT
  let stampU := rowStamp c u store t f fs ctl
  have relU : FrameStep.Rel z u (u.afterStampedRow t.id store evs stampU) := by
    rw [Machine.afterStampedRow_eq]
    exact FrameStep.Rel.row (stamp := stampU) (FrameStep.Rel.refl inv) rowT
  have tid : t.id = z := ReplaySteps.foundId look
  have toEnd : (u.afterStampedRow t.id store evs stampU).trace.toList <+: u'.trace.toList := by
    have lookM : (u.afterStampedRow t.id store evs stampU).strand? z = some t :=
      (ReplayControl.strand?_congr (ReplaySteps.stamped_strands u t.id store evs stampU) z).trans look
    have originM : (u.afterStampedRow t.id store evs stampU).originOf z = f.origin := by
      rw [ChildWrites.found_origin lookM]
      unfold Strand.origin
      rw [hfr]
    have R := (FrameStep.frameWalk c env z).controls (FrameStep.Rel.refl relU.now) lookM hfr ctlT tid
      hp rfl originM rfl modeT rfl (fun _ hall => own_execRow_finishes _ hall rowT) active rfl rfl
      (fun _ => rfl) hp modeT rfl
    rw [eqU]
    exact R.trace
  exact stampedSeen stampU inv.record toEnd

end ReplayAccess

open ReplayRows ReplayKeep ReplayTurn ReplayMatch in
theorem memberReplayAccess : MemberReplayAccess := by
  intro frk C P Q _ c env J V den T m y k st b ids n start after z varied v q current rest given
    u w u' t s path pos look active hp lookS idle step
  have idY := given.paused.id
  subst idY
  have crec := ReplayAdvance.recordAt given pos look
  have run := ReplayAdvance.runningAt pos look active
  obtain ⟨s₀, lookS₀, hs₀, holdS₀, _, _⟩ := run.stack
  have sameS : s₀ = s := Option.some.inj (lookS₀.symm.trans lookS)
  rw [sameS] at hs₀ holdS₀
  obtain ⟨s₂, lookS₂, modeS, holdC, roC⟩ := ReplayControl.keepsAt given path
  have sameS₂ : s₂ = s := Option.some.inj (lookS₂.symm.trans lookS)
  rw [sameS₂] at modeS holdC roC
  have modeT : t.mode = .run := by
    have h := congrArg Strand.mode hs₀
    exact h.symm.trans modeS
  have activeS : s.completed = false := by
    have h := congrArg Strand.completed hs₀
    exact h.trans given.input.running.2.2.2.1
  obtain ⟨f, fs, hfr⟩ : ∃ f fs, t.frames = f :: fs := by
    cases h : t.frames with
    | nil => exact absurd h (crec.frames active)
    | cons f fs => exact ⟨f, fs, rfl⟩
  have top := crec.origins f (by rw [hfr]; exact List.mem_cons_self)
  have ownAct : z <+: f.act.1 := by
    rw [top.2]
    exact top.1
  have framesS : s.frames = f :: (fs ++ rest) := by
    have h := congrArg Strand.frames hs₀
    have h' : s.frames = t.frames ++ rest := h
    rw [h', hfr, List.cons_append]
  have pre : z.isPrefixOf f.origin = true := List.isPrefixOf_iff_prefix.mpr top.1
  have sameCount : w.counts f.origin = u.counts f.origin := by
    rw [pos.counts, ite_eq_left pre]
  have reachS : s.reach = current.reach := ReplayCleanup.starterReach hs₀ holdC roC
  have holding : t.reach.holding = current.reach.holding := by rw [← holdS₀, reachS]
  -- The facts of the two runs.
  obtain ⟨key, birthZ, notBefore, starts⟩ := ReplaySides.childBirth given
  obtain ⟨birth, _⟩ := ReplayControl.starterBirth given
  have Fz := ReplaySides.soloFacts given.facts birthZ given.ready.live (.refl b.start)
  have Fw := ReplaySides.soloFacts given.facts birth given.ready.live (ReplayControl.starterPath given path)
  have view := ReplayRelease.viewOf given pos.begun
  have invU : FrameStep.Inv u :=
    FrameStep.inv_reaches pos.begun.reaches (ReplayCleanup.variedInv given)
  have invU' : FrameStep.Inv u' := (FrameStep.stepAt_rel (src := .strand z) invU step).now
  have lifeU : OtherStep.Life u u' := by
    have first : OtherStep.Inv ({ b.start with store := varied } : Machine P) := ⟨Fz.inv.dead, Fz.inv.owes⟩
    exact (OtherStep.Inv.step (src := .strand z) (OtherStep.Inv.path pos.begun.reaches first) step).life
  have remaining' := ReplayControl.remaining_next pos.remaining step given.input.complete
  have later : u'.trace.toList <+: v.trace.toList := ReplaySides.grows remaining' invU'
  -- The two rows and the two controls.
  obtain ⟨store, evs, ctl, m₂, e, rowT, ctlT, eqU⟩ := ReplaySteps.rowNext step look hp modeT hfr
  obtain ⟨store₂, evs₂, ctl₂, w', running, stepW, _⟩ :=
    ReplaySides.starterStep given path lookS activeS idle framesS
  have rowS := running.row
  obtain ⟨n₂, e₂, ctlS, eqW⟩ := ReplaySteps.rowNextOf stepW lookS idle modeS framesS rowS
  have lifeW : OtherStep.Life w w' :=
    (OtherStep.Inv.step (src := .strand b.starter.id) Fw.inv stepW).life
  have checked : execRow t.reach (Code.rowAt c f.point f.act).checkCopyNames u.store [] =
      .ok store evs ctl :=
    (((given.facts.sites b given.ready.wait.launch).2 z key starts.2.2.2.2.2.2 notBefore).2.2
      varied b.start.store given.input.legal
      ((given.facts.sites b given.ready.wait.launch).2 z key starts.2.2.2.2.2.2 notBefore).2.1
      u pos.begun).1.1 t f fs store evs ctl look modeT hp hfr rowT
  obtain ⟨now, sources, _, notEnd⟩ := Fw.rows s f (fs ++ rest) store₂ evs₂ ctl₂ lookS modeS idle framesS rowS
  have redirectS : s.redirect = b.starter.reach.redirect := by
    have h := ReplayAdvance.starterRedirect given hs₀
    exact h
  have apart := JoinProtection.starterRedirectsApart given.facts given.ready.live
    given.ready.wait.launch starts
  have map : ∀ p : Place, p.outsideCopies = true → b.onStack z (t.reached p) = s.reached p :=
    fun p plain => ReplayPlaces.onStack_reached b z plain run.redirect redirectS
      (ReplayPlaces.layerCells b z) apart
  let stampU := rowStamp c u store t f fs ctl
  let stampW := rowStamp c w store₂ s f (fs ++ rest) ctl₂
  have relU : FrameStep.Rel z u (u.afterStampedRow t.id store evs stampU) := by
    rw [Machine.afterStampedRow_eq]
    exact FrameStep.Rel.row (stamp := stampU) (FrameStep.Rel.refl invU) rowT
  have relW : FrameStep.Rel b.starter.id w (w.afterStampedRow s.id store₂ evs₂ stampW) := by
    rw [Machine.afterStampedRow_eq]
    exact FrameStep.Rel.row (stamp := stampW) (FrameStep.Rel.refl Fw.frame) rowS
  have tid : t.id = z := ReplaySteps.foundId look
  have originU : u.originOf z = f.origin := by
    rw [ChildWrites.found_origin look]
    unfold Strand.origin
    rw [hfr]
  have originW : w.originOf b.starter.id = f.origin := by
    rw [ChildWrites.found_origin lookS]
    unfold Strand.origin
    rw [framesS]
  obtain ⟨sameCtl, stores, accesses, words⟩ := rowMatched frk given path pos step invU.record rowT checked
    rowS map holding (fun x mem o root => ReplaySides.handleLive sources.2.2.1 mem root)
    stampU (ReplayAccess.rowSeen invU step look active hp modeT hfr rowT)
  subst ctl₂
  let child := windowStrand { t with steps := t.steps + 1 } fs ctl stampU.localBoundary
  let starter := windowStrand { s with steps := s.steps + 1 } (fs ++ rest) ctl stampW.localBoundary
  have named : ctl.outsideCopies = true := ReplayPlaces.checkedControl checked
  have sub : ∀ o ∈ t.writes, o ∈ current.reach.holding := by
    intro o mem
    rw [← holding]
    exact ReplayPlaces.writesHeld mem
  have S₁ := (Stage.start pos.storage invU.record).row (s := t.id) (s₂ := s.id) stampU stampW stores accesses words
  refine ⟨w', stepW, ?_, ?_⟩
  · intro f' fs' store' evs' ctl' _ hfr' row'
    have same : f' :: fs' = f :: fs := hfr'.symm.trans hfr
    obtain ⟨hf, _⟩ := List.cons.inj same
    rw [hf] at row' ⊢
    have eq := rowT.symm.trans row'
    injection eq with _ _ hc
    rw [← hc]
    exact ⟨store₂, evs₂, rowS⟩
  subst eqU
  subst eqW
  by_cases isRet : ∃ r, ctl = .ret r
  · obtain ⟨r, rfl⟩ := isRet
    have S₂ : ReplayStorage c env b z v q current (u.afterStampedRow t.id store evs stampU)
        (w.afterStampedRow s.id store₂ evs₂ stampW) :=
      S₁.close view.after (row_life _ _ _ _ stampU) (row_life _ _ _ _ stampW)
    have V' : ReplayKeep.View b (b.Uses c env) z v current (u.afterStampedRow t.id store evs stampU) :=
      viewGrow view relU.trace
    have Fq := ReplaySides.soloFacts given.facts birth given.ready.live
      (ReplayControl.starterPath given (inside := fun _ => True) (.refl q))
    have entry : f.act ≠ (z, 0) → f.act ∉ q.store.acts ∧
        ∀ name, q.store.root? (.binding f.act name) = none := by
      intro ne
      have notIn : f.act ∉ q.store.acts := fun mem => ne (pos.entry f.act ownAct mem)
      exact ⟨notIn, none_of_absent Fq.frame notIn⟩
    have targets := targetsOff given pos.entry (a := f.act) ownAct
    have D := destsAt given pos.begun look
    cases fs with
    | cons g gs =>
      have copiesKept : (∃ x, b.Uses c env x) → f.act ≠ (z, 0) := by
        rintro ⟨x, used⟩ eq
        refine ReplayCleanup.keepsFirst given (ReplayControl.snoc pos.begun trivial step) remaining'
          (fun mem => ?_) x used
        exact (((ReplayEffects.ret_cons ctlT rfl).2.2.2 (z, 0)).mp mem).2 eq.symm
      exact returned (t := child) (s := starter) (f := f)
        (g := g) (gs := gs) (g₂ := g) (gs₂ := gs ++ rest) S₂ V' relU.now.record copiesKept
        entry targets sub
        (fun p mem => map p (D.plain f (by rw [hfr]; exact List.mem_cons_self) p mem)) ctlT ctlS later
    | nil =>
      obtain ⟨g, gs, hr⟩ : ∃ g gs, rest = g :: gs := by
        cases h : rest with
        | nil => exact absurd h given.input.frame.1
        | cons g gs => exact ⟨g, gs, rfl⟩
      subst hr
      have noDests : f.dests = [] := by
        have h := D.bottom
        rw [hfr] at h
        exact h
      have full : t.id.isEmpty = false := by
        rw [tid]
        cases hz : z with
        | nil => exact absurd hz Fz.nonroot
        | cons _ _ => rfl
      obtain ⟨⟨_, strands⟩, _⟩ := ReplayEffects.ret_last ctlT crec.member full
      rw [ReplaySteps.stamped_strands] at strands
      have lookX := ReplayAdvance.foundAt e strands look rfl
      have over := ReplayAccess.completed_stays remaining' lookX rfl
      exact lastReturned (t := child) (s := starter) (f := f)
        (g₂ := g) (gs₂ := gs) S₂ V' relU.now.record entry targets noDests crec.member tid
        full ctlT ctlS (by rw [over]; exact Nat.le_refl _)
  · have turn : Turn c env b z v q current u w (u.afterStampedRow t.id store evs stampU)
        (w.afterStampedRow s.id store₂ evs₂ stampW) child starter f ctl :=
      { stage := S₁
        view := view
        relU := relU
        relW := relW
        originU := originU
        originW := originW
        foundU := ⟨t, look⟩
        foundW := ⟨s, lookS⟩
        counts := by rw [ReplaySteps.stamped_counts, ReplaySteps.stamped_counts, sameCount]
        below := top.1
        young := youngAt given pos.entry pos.begun
        out := by
          rw [ReplaySteps.stamped_counts]
          exact outAt given pos.begun f.origin
        sub := sub
        places := fun p mem => map p
          (List.all_eq_true.mp (Bool.and_eq_true_iff.mp named).1 p (List.mem_append_left _ mem)) }
    have S₂ := control turn (env := env.solo) (fun _ _ => rfl) now notEnd (fun r h => isRet ⟨r, h⟩)
      ctlT ctlS later
    have S₃ : Stage c env b z v q current u w (commit m₂ e) (commit n₂ e₂) :=
      S₂.same rfl rfl rfl rfl rfl rfl rfl rfl
    exact S₃.close view.after lifeU lifeW

end Kernel
