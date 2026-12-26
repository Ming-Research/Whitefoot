import Whitefoot.OwnProofs.HostWaits
import Whitefoot.OwnProofs.OtherSteps
import Whitefoot.OwnProofs.RowAgrees
import Whitefoot.OwnProofs.ShareStep
import Whitefoot.OwnProofs.StepSharesBinds
import Whitefoot.OwnProofs.StepSharesWaits

/-!
# Part L4, block F, part 1 (#819): the steps of a host call, an input and an end

Part 2 covers `WritesUnderRow` and `EffectCover` in `Cover.lean` (#929).
Part 3 covers `CallEntryAgrees` of every program in `CallSteps.lean` (#930,
#1796), which joins `CallEntry.lean`, `CallHistory.lean`, `CallWaits.lean` and
`CallReturn.lean`, and `ReturnAgrees` of every program in `ReturnStep.lean`
(#1797), which writes the result by `UpdateReturn.lean` (#1674).
Part 4 shares the argument and resume-edge corrections (#931) between
the waiting and call aliasing proofs. The call checks and lemmas in
`Waiting.lean` (#1082) support the stack order (#1146) used by
`SuspendedFramesAgree` (#1144) and by `createKeepsSuspended` (#1145), which
`WaitingCreate.lean` proves of every program.
`CallAliasing` in `Aliasing.lean` (#1147) uses what one call selects for
its callee in `CallCover.lean` (#1148).
`research/investigations/spec-redesign/LEAN-L4.md`, "Block F's parts", gives
what each proves and may take as a premise.
-/

namespace Kernel
namespace HostSteps

open RowControl StepShares SharesKept
open HostSites (open_strand)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-! ## A host call that ends the execution -/

omit [DecidableEq Ty] in
theorem ended_of {env : Env} {m1 m2 : Machine P} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
    {name : String} {args : List Owned} {status : Held} {dest : Option Place} {accs : List Access} {eff e : List Effect}
    (h : applyControl env m1 st f callers (.endExecution name args status dest) accs eff = .next m2 e) :
    m2.ended = some status := by
  simp only [applyControl] at h
  split at h
  · cases h
  · cases h
    unfold Machine.emit
    split <;> rfl

/-! ## An input -/

variable (d : RowDone C P Ty) {callers : List (Frame P)} {m' : Machine P}

/-- What the row's control is judged by. -/
theorem matched_control : controlMatches d.context d.fn d.R.prog d.R.nodeOf (d.R.val d.m d.f) d.input d.node.evs
    d.store d.f.act d.ctl = true := by
  have acts := d.toRowWhole.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  exact acts.2

/-- The value of an input is of its binding's type. -/
theorem input_value (h : d.R.StepFrom d.m d.strand d.st m') {dest : Place} {n : P} (ctl : d.ctl = .input dest n)
    {x : String} {t : Ty} (last : d.node.evs.getLast? = some (.input x t)) :
    ∃ v, d.R.env.inputs.inputValue d.f.origin (d.m.counts d.f.origin).inputs = .owned v ∧
      fitsTy d.R.tc t v = true := by
  have fit := HostCalls.values_fit d.reached.1 d.running (open_strand h) d.ran d.point d.body d.atNode
  rw [ctl] at fit
  simp only [controlValuesFit, last] at fit
  exact HostCalls.ownedFits_owned fit

/-- An input binds the value it reads. -/
theorem input_agrees (h : d.R.StepFrom d.m d.strand d.st m') (frames : d.st.frames = d.f :: callers)
    (waits : d.R.SuspendedAgree d.m d.st.frames [] d.f callers) {dest : Place} {n : P}
    (ctl : d.ctl = .input dest n) : d.R.AllAgree m' ∧ d.R.LeftWith m' d.f := by
  have pend := d.running.2.2.2.1
  have res := d.ran
  have goes := control_edge d
  have matched := matched_control d
  rw [ctl] at res goes matched
  obtain ⟨name, ty, last, target, _⟩ := controlMatches_input matched
  obtain ⟨v, value, fit⟩ := input_value d h ctl last
  have typed := typed_last_event d.reached.1.2.2.2.1 d.body d.atNode last
  have decl : d.b.decl? name = some (ty, .own) := by simpa only [evTyped, beq_iff_eq] using typed
  have out : ∃ u, d.output = (writeEffect d.context u (wholeOf name)).bind name := by
    rw [d.output_after, Creation.last_event last, List.foldl_append]
    exact ⟨_, rfl⟩
  obtain ⟨receives, good⟩ := Creation.receiver_at d.reached frames d.point d.body d.atNode d.out decl out d.store
  have held := Bool.and_eq_true_iff.mp (rowHeldWellFormed C P Ty d)
  have whole : Creation.WholeTargets d.R.tc (d.R.val d.m d.f) d.store d.f.act d.output name := by
    refine Creation.wholeTargets_of_clear good (fun _ away => away) fun z hz valid x root => ?_
    obtain ⟨G, shared⟩ := d.shared
    obtain ⟨w, hw⟩ := RowShares.witness_of_shared (RowShares.rowKeepsSharing C P Ty d G shared.1) hz valid
    obtain rfl := Option.some.inj (root.symm.trans hw.1.1)
    have resolved := (output_paths d (d.output_after.trans (Joins.passEvents_fst _ _ _).symm) z hz w.loc
      hw.1.2.2.1).1
    obtain ⟨u, shape⟩ := out
    rw [shape] at hz
    exact surviving_clear (c := d.context) decl hz valid hw resolved held.2 receives.stack held.1
  have straight : d.st.redirect = [] := (exitStackOrigins C P Ty d.R d.m d.strand d.st d.reached d.running.2.1
    d.running.2.2.1).1
  obtain ⟨m2, e, control, eq⟩ := rowStep_of_stepFrom h pend d.running.2.2.2.2.1 frames res
  have still : ({ d.st with steps := d.st.steps + 1, frames := d.f :: callers } : Strand P).reached dest = dest :=
    Strand.reached_nil straight dest
  simp only [applyControl, still, Machine.afterRow_counts, value] at control
  split at control
  case h_2 => cases control
  rename_i mc ok
  cases control
  have strands := (lifecycleWrite_strands ok).trans (Machine.afterRow_strands d.m d.strand d.store d.events)
  obtain ⟨stored, traced⟩ := owned_write ((Machine.afterRow_record _ _ _ _).trans h.2.1.1) ok
  rw [Machine.afterRow_store, target] at stored
  rw [target] at traced
  have pending : d.ctl.pendingDest = [Place.binding d.f.act name] := by
    rw [ctl, target]
    rfl
  have released : d.ctl.releasedPlaces = [] := by
    rw [ctl]
    rfl
  have binder : d.ctl.waitingBinder d.node = none := by
    rw [ctl]
    rfl
  have put : d.store.put (Place.binding d.f.act name) (some (.owned v)) = some m'.store := by
    rw [eq]
    exact stored
  have event : ∃ evs : List Event, (rowMachine d).trace = (rowMachine d).trace ++ evs.toArray ∧
      ∀ x ∈ evs, ConsumeKeeps.InertKind x.kind := ⟨[], by simp, fun _ no => nomatch no⟩
  have trace : m'.trace = (rowMachine d).trace.push
      ⟨d.st.id, Creation.written (Place.binding d.f.act name), (rowMachine d).originOf d.st.id, false⟩ := by
    rw [eq]
    exact traced
  exact binding_agrees d rowEventsAgreeShared otherStrandsAgree h frames waits decl pending released binder
    goes.2 receives whole fit eq strands put event trace

/-! ## A host call that waits -/

/-- A host call that waits leaves the store and the trace of its row, but for
the call's own event, and its frame at the node the call goes on at. The frame
agrees with the state its row's node leaves but at the place of the outcome. -/
theorem waiting_agrees (h : d.R.StepFrom d.m d.strand d.st m') (frames : d.st.frames = d.f :: callers)
    (waits : d.R.SuspendedAgree d.m d.st.frames [] d.f callers) {name : String} {args : List Owned} {dest : Place}
    {writes : List Place} {n : P} (ctl : d.ctl = .host name args true dest writes n) :
    d.R.AllAgree m' ∧ m'.store = d.store ∧
      m'.strand? d.strand =
        some (HostCalls.waiting d.st d.f callers (d.m.counts d.f.origin).hostCalls dest writes n none) ∧
      frameAgrees d.R.tc (d.R.val d.m d.f) m'.store m'.trace (d.R.rootTy d.st.frames m'.store) d.b d.f.act [dest] []
        d.output = true := by
  have after := after_row d rowEventsAgreeShared
  have below := waits_after_row d frames waits
  have goes := control_edge d
  have res := d.ran
  rw [ctl] at res after below goes
  obtain ⟨m2, e, control, eq⟩ := rowStep_of_stepFrom h d.running.2.2.2.1 d.running.2.2.2.2.1 frames res
  simp only [applyControl, ↓reduceIte] at control
  split at control
  · cases control
  cases control
  have strands := (Machine.emit_strands ((rowMachine d).setCounts d.f.origin
    { (rowMachine d).counts d.f.origin with hostCalls := ((rowMachine d).counts d.f.origin).hostCalls + 1 }) d.st.id
    [.hostCall name args ((rowMachine d).counts d.f.origin).hostCalls]).trans
    (Machine.afterRow_strands d.m d.strand d.store d.events)
  obtain ⟨evs, traced, kinds⟩ := OtherSteps.emit_appends ((rowMachine d).setCounts d.f.origin
    { (rowMachine d).counts d.f.origin with hostCalls := ((rowMachine d).counts d.f.origin).hostCalls + 1 }) d.st.id
    [.hostCall name args ((rowMachine d).counts d.f.origin).hostCalls]
  have event : ∃ evs : List Event, m'.trace = (rowMachine d).trace ++ evs.toArray ∧
      ∀ x ∈ evs, ConsumeKeeps.InertKind x.kind := by
    refine ⟨evs, by rw [eq]; exact traced, fun x hx => ?_⟩
    rw [List.mem_singleton.mp (kinds x hx)]
    exact trivial
  have stored : m'.store = d.store := by
    rw [eq]
    exact (Machine.emit_store _ _ _).trans (Machine.afterRow_store d.m d.strand d.store d.events)
  have found := acting_found h eq strands rfl
  have here : m'.strand? d.strand =
      some (HostCalls.waiting d.st d.f callers (d.m.counts d.f.origin).hostCalls dest writes n none) := by
    rw [found]
    simp only [HostCalls.waiting, Machine.afterRow_counts]
  have top : frameAgrees d.R.tc (d.R.val d.m d.f) m'.store m'.trace (d.R.rootTy d.st.frames m'.store) d.b d.f.act
      [dest] [] d.output = true := by
    rw [stored]
    exact ConsumeKeeps.frameAgrees_inert (fun _ hq => hq) event after
  refine ⟨allAgree_of_others otherStrandsAgree h found (fun _ => ?_)
    (fun _ t x old new => none_started h eq strands rfl t x old new), stored, here, top⟩
  show d.R.StackAgrees m' [dest] (pendingPlaces d.st.pending) _
  rw [d.running.2.2.2.1] at found ⊢
  refine advance d h frames (cs := d.f.children) goes.2 found rfl top ?_
  · exact waits_inert d (n := rowMachine d)
      (stored.trans (Machine.afterRow_store d.m d.strand d.store d.events).symm) event below

end HostSteps

open HostSteps RowControl StepShares SharesKept
open HostSites (open_strand)

theorem endExecutionStepAgrees : EndExecutionStepAgrees := by
  intro C P Ty _ _ R m m' s st f callers store evs name args status dest hfrom hp hm hfr hres
  have recording := ExitHistory.recording hfrom.next_reached
  obtain ⟨m1, e, step, rfl⟩ := rowStep_of_stepFrom hfrom hp hm hfr hres
  refine ⟨recording, fun live => ?_⟩
  have done := ended_of step
  rw [show m1.ended = none from live] at done
  cases done

theorem endExecutionStepShares : EndExecutionStepShares := by
  intro C P Ty _ _ R m m' s st f callers store evs name args status dest hfrom hp hm hfr hres
  obtain ⟨m1, e, step, rfl⟩ := rowStep_of_stepFrom hfrom hp hm hfr hres
  intro live
  have done := ended_of step
  rw [show m1.ended = none from live] at done
  cases done

theorem inputStepAgrees : InputStepAgrees := by
  intro C P Ty _ _ R m m' s st f callers store evs dest n h hp hm hfr hres
  exact ofRow (Q := fun R _ => R.AllAgree m') h hp hm hfr hres (fun _ e => by cases e) fun d h frames waits ctl =>
    (input_agrees d h frames waits ctl).1

theorem inputStepShares : InputStepShares := by
  intro C P Ty _ _ R m m' s st f callers store evs dest n hfrom hp hm hfr hres
  have run := running_of hfrom hp hm hfr
  have straight : st.redirect = [] := (exitStackOrigins C P Ty R m s st hfrom.1 (live_of hfrom) hfrom.2.2.1).1
  have id : st.id = s := ExitOthers.strand_id hfrom.2.2.1
  obtain ⟨fn, j, b, node, a, out, at'⟩ := at_of hfrom.1 run hres
  obtain ⟨x, t, last, place, onward⟩ := controlMatches_input at'.control
  obtain ⟨k, next, edge⟩ := onward.at_node at'.atNode
  have fit := HostCalls.values_fit hfrom.1.1 run (open_strand hfrom) hres at'.point at'.body at'.atNode
  simp only [controlValuesFit, last] at fit
  obtain ⟨v, value, _⟩ := HostCalls.ownedFits_owned fit
  obtain ⟨m1, e, step, rfl⟩ := rowStep_of_stepFrom hfrom hp hm hfr hres
  have strands := Strands.ctlInput_strands step
  rw [Machine.afterRow_strands] at strands
  have still : ({ st with steps := st.steps + 1, frames := f :: callers } : Strand P).reached dest = dest :=
    Strand.reached_nil straight dest
  simp only [applyControl, still, Machine.afterRow_counts, value] at step
  split at step
  case h_2 => cases step
  rename_i mc ok
  have stored := StoreSame.lifecycleWrite_put ok
  rw [Machine.afterRow_store] at stored
  cases step
  subst place
  exact bound_row hfrom hp hm hfr hres at' (fun _ _ _ eq => by cases eq) last rfl rfl (fun _ _ eq => by cases eq)
    List.mem_cons_self (fun before => ⟨before, rfl⟩) next (RowControl.edge_cases edge) strands id rfl rfl
    (fun _ _ _ _ _ => rfl) (fun z hz => .inl hz) stored

theorem hostCallStepAgrees : HostCallStepAgrees := by
  intro C P Ty _ _ R m m' s st f callers store evs name args waits dest writes n h hp hm hfr hres
  refine ofRow (Q := fun R _ => R.AllAgree m') h hp hm hfr hres (fun _ e => by cases e) fun d h frames below ctl => ?_
  cases waits with
  | true => exact (waiting_agrees d h frames below ctl).1
  | false => exact HostSites.now_agrees h frames below ctl

theorem hostCallStepShares : HostCallStepShares := by
  intro C P Ty _ _ R m m' s st f callers store evs name args waits dest writes n hfrom hp hm hfr hres
  have run := running_of hfrom hp hm hfr
  have id : st.id = s := ExitOthers.strand_id hfrom.2.2.1
  obtain ⟨fn, j, b, node, a, out, at'⟩ := at_of hfrom.1 run hres
  obtain ⟨onward, last⟩ := controlMatches_host at'.control
  obtain ⟨k, next, edge⟩ := onward.at_node at'.atNode
  have ordinary : node.transfers = false := ordinary_of hfrom.1 at' fun callee i eq => by
    rcases last with ⟨_, _, _, _, last, _⟩ | ⟨_, _, _, _, last, _⟩ <;>
      · rw [show node.evs.getLast? = _ from last] at eq
        cases eq
  obtain ⟨m1, e, step, rfl⟩ := rowStep_of_stepFrom hfrom hp hm hfr hres
  obtain ⟨mode, strands, _⟩ := Strands.ctlHost_strands step
  rw [Machine.afterRow_strands] at strands
  cases waits with
  | true =>
    have stored : m1.store = store := by
      simp only [applyControl, ↓reduceIte] at step
      split at step
      · cases step
      · cases step
        exact (Machine.emit_store _ _ _).trans (Machine.afterRow_store m s store evs)
    exact allShare_moved hfrom hp hm hfr hres at' ordinary stored strands id rfl next (RowControl.edge_cases edge)
      fun _ _ _ eq => by cases eq
  | false =>
    exact HostSites.of_row (Goal := fun R => R.AllShare (commit m1 e)) hfrom hp hm hfr hres (fun _ e => by cases e)
      fun d h frames below ctl => HostSites.now_shares h frames below ctl

theorem hostResumeAgrees : HostResumeAgrees := by
  intro C P Ty _ _ R m m' s st from_ owes waits
  exact HostSites.resume_agrees from_ owes waits

theorem hostResumeShares : HostResumeShares := by
  intro C P Ty _ _ R m m' s st from_ owes waits
  exact HostSites.resume_shares from_ owes waits

theorem stepsKeepStates : StepsKeepStates := by
  intro C P Ty _ _ R m m' src reach after history step
  constructor
  · exact OpenStates.steps_fit reach after history step
      (fun s st f callers store evs name args waits d ws n from_ run stack res =>
        HostSites.call_fits from_ run stack res)
      (fun s st from_ owes waits => HostSites.resume_fits from_ owes waits) fun s eq => by
        subst eq
        exact HostSites.production_fits reach history (reach.2.2.1.host step)
  · exact ReturnPlaces.steps_kept reach after history step
      (fun s st f callers store evs name args waits d ws n from_ run stack res =>
        HostSites.call_lent from_ run stack res)
      (fun s st from_ owes waits => HostSites.resume_lent from_ owes waits) fun s eq => by
        subst eq
        exact HostSites.production_lent reach history (reach.2.2.1.host step)

theorem hostStepsAgree : HostStepsAgree := by
  intro C P Ty _ _ R m m' src reach history hsrc hstep
  cases src with
  | strand s => exact absurd rfl (hsrc s)
  | host s => exact HostSites.production_agrees reach history hstep
  | terminate =>
    obtain ⟨_, hend, hrec, _, _, _⟩ := stepAt_terminate (reach.2.2.1.terminate hstep)
    exact ⟨hrec.trans history.agree.1, fun h => by simp [hend] at h⟩

theorem hostStepsShare : HostStepsShare := by
  intro C P Ty _ _ R m m' src reach history hsrc hstep
  cases src with
  | strand s => exact absurd rfl (hsrc s)
  | host s => exact HostSites.production_shares reach history hstep
  | terminate =>
    obtain ⟨_, hend, _, _, _, _⟩ := stepAt_terminate (reach.2.2.1.terminate hstep)
    exact fun h => by simp [hend] at h

end Kernel
