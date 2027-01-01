module

public import Whitefoot.ConcurrencyProof.CommutingSteps
public import Whitefoot.ConcurrencyProof.RowSplits
public import Whitefoot.SafetyMachine

/-!
# A step that ends the execution stays one after another strand's (#779)

`endIsKept` proves `EndIsKept`, and `inputsDetermineContexts` proves from it
and `stepsCommute` that the inputs determine what every context executes. A
strand ends an execution at a row, so it steps after the other step too, and
there the row has no shared effect: where the other step has one, the row at
the first machine has none, since only one of the two is next in the inputs'
order; and the row runs after the other step as it did before, for the first
place of which it would read another value is one the other step wrote, with
nothing between the two accesses that orders them, which is a race
(`Allowed.enderQuiet`). `StepsPass.lean` then says that the row does not depend
on the other step. The host's termination reads nothing a strand writes, and
no host effect has a turn once it is due.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel.KeptEnds

open DrainedSquare RecountSide StepSquare StepCounts StepsPass CommutingSteps
open ReplaySteps (rowNextWith rowNextOfWith)
open TakenTurns (taken takes)

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n p q w : Machine P} {f : StepSource} {s : StrandId}

/-! ## The events of a row -/

/-- The event a row's record makes in the trace, under the row's stamp. -/
def made (g : WindowStamp) (m : Machine P) (s : StrandId) (v : RowEvent) : Event :=
  { strand := s, kind := g.kind v, origin := m.originOf s }

/-- A step that runs a row makes the row's events, then those of its
control. -/
theorem rowEvents (record : m.record = true) {g : WindowStamp} {st t : Strand P} {fr : Frame P}
    {fs : List (Frame P)} {store : Store} {evs : List RowEvent} {ctl : Control P} {accs : List Access}
    {eff e : List Effect} (control : applyControl env (m.afterStampedRow st.id store evs g) t fr fs ctl accs eff = .next n e) :
    ∃ new more, stepEvents m (commit n e) = evs.map (made g m st.id) ++ new ∧ e = eff ++ more ∧
      new.countP (ordered .shared) = more.count .shared := by
  have kept : (m.afterStampedRow st.id store evs g).record = true := by
    rw [Machine.afterStampedRow_eq, Machine.noteClaims_record, Machine.emit_record]
    exact record
  obtain ⟨more, eq, tally⟩ := StepCounts.controls kept control
  obtain ⟨new, tr, each⟩ := StepOrders.orderedEvents tally
  -- The record of an application is no shared effect.
  let marks : List Event := (g.boundary.toList.map EvKind.window).map fun k =>
    { strand := st.id, kind := k, origin := m.originOf st.id }
  have calm : marks.countP (ordered .shared) = 0 := List.countP_eq_zero.mpr fun e he => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hk
    exact Bool.false_ne_true
  refine ⟨marks ++ new, more, stepEvents_append (n := commit n e) ?_, eq, ?_⟩
  · show n.trace.toList = _
    rw [tr, Machine.afterStampedRow_eq, PlaceFrame.trace_note, PlaceFrame.emit_trace _ _ _ (by exact record)]
    unfold WindowStamp.kinds
    rw [List.map_append, List.map_map (l := evs), List.append_assoc, List.append_assoc]
    rfl
  · rw [List.countP_append, calm, Nat.zero_add]
    exact (each .shared (by intro h; cases h)).1

/-- Whether a row's event is shared does not depend on the row's stamp. -/
theorem shared_of_row {e e' : Event} {g g' : WindowStamp} {v : RowEvent} (kind : e.kind = g.kind v)
    (kind' : e'.kind = g'.kind v) : e.shared = e'.shared := by
  unfold Event.shared
  rw [kind, kind']
  cases v <;> rfl

/-- A control that ends the execution adds no shared effect to its row's. -/
theorem endAdds {st : Strand P} {fr : Frame P} {fs : List (Frame P)} {ctl : Control P} {accs : List Access}
    {eff e more : List Effect}
    (how : (st.id = [] ∧ fs = [] ∧ ∃ results, ctl = .ret results) ∨
      ∃ fn args status dest, ctl = .endExecution fn args status dest)
    (control : applyControl env m st fr fs ctl accs eff = .next n e) (eq : e = eff ++ more) :
    more.count .shared = 0 := by
  rcases how with ⟨root, rfl, results, rfl⟩ | ⟨fn, args, status, dest, rfl⟩
  · simp only [applyControl, root, List.isEmpty_nil, Bool.and_self, ↓reduceIte] at control
    split at control
    · cases control
    · cases control
      rw [← List.append_cancel_left eq]
      decide
  · simp only [applyControl] at control
    split at control
    · cases control
    · cases control
      rw [← List.append_cancel_left eq]
      decide

/-! ## The end after another strand's step -/

theorem _root_.Kernel.CommutingSteps.Allowed.enderQuiet (A : Allowed c env f (.strand s) m p w) (ends : w.ended ≠ none)
    {x y : Strand P} (S : Start c env.unterminated f (.strand s) m p x y)
    (none_ : ∀ e ∈ stepEvents m w, e.shared = false)
    (second : stepAt c env.unterminated.unordered p (.strand s) = some q) :
    ∀ e ∈ stepEvents p q, e.shared = false := by
  obtain ⟨st, fr, fs, ctl, store, evs, look, pending, mode, frames, exec, how⟩ :
      ∃ (st : Strand P) (fr : Frame P) (fs : List (Frame P)) (ctl : Control P) (store : Store) (evs : List RowEvent),
        m.strand? s = some st ∧ st.pending = [] ∧ st.mode = .run ∧ st.frames = fr :: fs ∧
        execRow st.reach (Code.rowAt c fr.point fr.act) m.store [] = .ok store evs ctl ∧
        ((s = [] ∧ fs = [] ∧ ∃ results, ctl = .ret results) ∨
          ∃ fn args status dest, ctl = .endExecution fn args status dest) := by
    rcases endsOnlyByItsSource C P c _ m w _ A.two A.going ends with
      h | ⟨s', fs, ctl, eq, ⟨st, fr, store, evs, look, pending, mode, frames, exec⟩, how⟩
    · cases h
    · cases eq
      exact ⟨st, fr, fs, ctl, store, evs, look, pending, mode, frames, exec, how⟩
  have id := ReplaySteps.foundId look
  have ne : s ≠ f.concerns := fun h => A.ne h.symm
  have there := StepAfter.sameRecord A.reach A.one look ne
  have recordP : p.record = true := (FrameStep.inv_reaches A.reachP (FrameStep.inv_start c)).record
  obtain ⟨g₁, _, n₁, e₁, control, eqw⟩ :=
    rowNextOfWith (show stepBy c _ m s = some w from A.two) look pending mode frames exec
  obtain ⟨store', evs', ctl', g₂, _, n₂, e₂, exec', control', eqq⟩ :=
    rowNextWith (show stepBy c _ p s = some q from second) there pending mode frames
  obtain ⟨new₁, _, events₁, _, _⟩ := rowEvents A.record (st := st) control
  obtain ⟨new₂, more₂, events₂, eq₂, count₂⟩ := rowEvents recordP (st := st) control'
  rw [← eqw] at events₁
  rw [← eqq] at events₂
  have quiet : ∀ v ∈ evs, ∀ e : Event, e.kind = g₂.kind v → e.shared = false := by
    intro v hv e kind
    have mem : made g₁ m st.id v ∈ stepEvents m w := by
      rw [events₁]
      exact List.mem_append_left _ (List.mem_map_of_mem hv)
    rw [shared_of_row (e' := made g₁ m st.id v) (g' := g₁) kind rfl]
    exact none_ _ mem
  rcases RowSplits.splits _ exec exec' with ⟨rfl, rfl⟩ | ⟨pre, z, v, v', post, post', eq, eq', differ⟩
  · have still : more₂.count .shared = 0 :=
      endAdds (by exact how.imp (fun h => ⟨id.trans h.1, h.2⟩) fun h => h) control' eq₂
    intro e he
    rw [events₂] at he
    rcases List.mem_append.mp he with h | h
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      exact quiet v hv _ rfl
    · simpa [ordered] using List.countP_eq_zero.mp (count₂.trans still) e h
  · -- The first place read otherwise is one the other step wrote: a race.
    exfalso
    have access : made g₁ m st.id (.access z v) ∈ stepEvents m w := by
      rw [events₁, eq]
      exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self))
    have G := S.beside A.two
    by_cases hit : ∃ e ∈ stepEvents m p, ∃ u, e.kind = .access u ∧ u.writes = true ∧ u.place.overlaps z.place = true
    · obtain ⟨e, he, u, kind, writes, over⟩ := hit
      have own := strandOf A.one A.liveF he
      have trace : q.trace.toList = m.trace.toList ++ (stepEvents m p ++
          (pre.map (made g₂ p st.id) ++ made g₂ p st.id (.access z v') ::
            (post'.map (made g₂ p st.id) ++ new₂))) := by
        rw [StepSquare.traced A.reachP second, StepSquare.traced A.reach A.one, events₂, eq', List.map_append,
          List.map_cons]
        simp only [List.append_assoc, List.cons_append]
      refine (A.good.safe q (A.reachP.tail second)).2 (AdjacentRace.race_of_apart trace he ?_ fun d hd d' hd' => ?_)
      · have strands : f.concerns ≠ st.id := by
          rw [id]
          exact A.ne
        unfold conflictE
        rw [kind]
        simp only [made, WindowStamp.kind, own]
        have over : u.overlaps (g₂.access z) = true := over
        simp [strands, over, writes]
      · obtain ⟨r, hr, rfl⟩ : ∃ r, (∃ r' ∈ evs, g₂.kind r = g₂.kind r') ∧ d' = made g₂ p st.id r := by
          rcases List.mem_append.mp hd' with h | h
          · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
            exact ⟨r, ⟨r, by rw [eq]; exact List.mem_append_left _ hr, rfl⟩, rfl⟩
          · rw [List.mem_singleton.mp h]
            exact ⟨.access z v', ⟨.access z v, by rw [eq]; exact List.mem_append_right _ List.mem_cons_self, rfl⟩, rfl⟩
        obtain ⟨r', hr', same⟩ := hr
        have calm : (made g₂ p st.id r).shared = false := quiet r' hr' _ same
        unfold directE
        simp only [Bool.or_eq_false_iff]
        refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · rw [strandOf A.one A.liveF hd]
          refine beq_eq_false_iff_ne.mpr fun eq => A.ne ?_
          exact (eq : f.concerns = st.id).trans id
        · split
          · rename_i t kind
            refine beq_eq_false_iff_ne.mpr fun eq => S.F.starts hd kind ?_
            have eq : st.id = t := eq
            rw [← eq, id]
            exact ⟨st, look⟩
          · rfl
        · cases r <;> rfl
        · rw [calm, Bool.and_false]
        · split
          · rename_i kind'
            cases r <;> cases kind'
          · rename_i kind'
            cases r <;> cases kind'
          · rfl
    · refine differ ?_
      obtain ⟨live, entry, get⟩ := IndependentReads.untouched A.reach A.one (p := z.place)
        (fun e he u kind writes => by
          cases h : u.place.overlaps z.place with
          | false => rfl
          | true => exact absurd ⟨e, he, u, kind, writes, h⟩ hit)
        fun act name root mem => G.foreign S.two S.values access (S.F.compared mem) (names_access rfl root)
      exact FrameReads.reads_of_agree live.symm (fun l cov => (get l cov).symm) entry.symm

/-! ## The host's termination -/

theorem terminate_of {k : Nat} {status : Held} (due : env.inputs.termination = some (k, status))
    (le : k ≤ m.hostDone) : ∃ n, terminateStep env m = some n ∧ n.ended = some [status] := by
  unfold terminateStep
  rw [due]
  dsimp only
  split
  · exact ⟨_, rfl, rfl⟩
  · rename_i no
    exact absurd le no

theorem terminate_due (step : terminateStep env m = some n) :
    ∃ k status, env.inputs.termination = some (k, status) ∧ k ≤ m.hostDone := by
  unfold terminateStep at step
  split at step
  · rename_i k status due
    split at step
    · rename_i le
      exact ⟨k, status, due, le⟩
    · cases step
  · cases step

/-- The host's termination stays due after a strand's step, which takes no
host effect. -/
theorem terminationKept (calm : env.exhaust = Exhaust.never) (reach : Reaches c env.unordered (Machine.start c) m)
    (ends : endStep c env m .terminate = some n) (other : innerStep c env m f = some p) :
    ∃ n', endStep c env p .terminate = some n' ∧ observable n' = observable n := by
  obtain ⟨step, _, cover⟩ := endStep_some.mp ends
  obtain ⟨stepF, open_, coverP⟩ := innerStep_some.mp other
  have live : f ≠ .terminate := by
    rintro rfl
    exact StepSquare.stops stepF open_
  have openF := openOrdersAllowEveryStep C P c env m p f stepF
  simp only [stepAt] at step
  split at step
  case isFalse => cases step
  obtain ⟨k, status, due, le⟩ := terminate_due step
  obtain ⟨n₀, step₀, ended₀⟩ := terminate_of (m := m) due le
  obtain rfl := Option.some.inj (step.symm.trans step₀)
  obtain ⟨took, turns, _⟩ := takes reach stepF live
  have noHost : (stepEvents m p).countP (ordered .host) = 0 := by
    refine Nat.eq_zero_of_not_pos fun pos => ?_
    have turn := turns .host 0 (by intro h; cases h) pos
    simp only [inTurn, Bool.and_eq_true, Bool.not_eq_true', terminatesBy, due, decide_eq_false_iff_not] at turn
    omega
  have noEnd : (stepEvents m p).countP (ordered .ending) = 0 := List.countP_eq_zero.mpr fun e he h => by
    have running := ReorderEvents.runningEvents reach openF live open_ e he
    have kind : e.kind = .ended := eq_of_beq h
    simp [Event.ending, kind] at running
  have hosts : p.hostDone = m.hostDone := by
    have := took .host (by intro h; cases h)
    rw [noHost] at this
    exact this
  have ended : p.ends = m.ends := by
    have := took .ending (by intro h; cases h)
    rw [noEnd] at this
    exact this
  obtain ⟨n', step', ended'⟩ := terminate_of (m := p) due (by omega)
  have record := (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record
  have recordP := (FrameStep.inv_reaches (reach.tail openF) (FrameStep.inv_start c)).record
  obtain ⟨status₁, trace₁, _, host₁, ends₁, _⟩ := terminated record step
  obtain ⟨status₂, trace₂, shared₂, host₂, ends₂, _, objects₂, last₂⟩ := terminated recordP step'
  obtain ⟨_, _, _, _, _, _, _, last₁⟩ := terminated record step
  have may : p.hostMay env = true := by
    have quiet : p.exhausted env = false := by
      unfold Machine.exhausted
      rw [calm]
      exact List.any_eq_false.mpr fun _ _ => by simp [Exhaust.never]
    simp [Machine.hostMay, open_, quiet]
  refine ⟨n', endStep_some.mpr ⟨?_, (by rw [ended']; intro h; cases h), ?_⟩, ?_⟩
  · simp only [stepAt, may, ↓reduceIte]
    exact step'
  · obtain ⟨sharedP, _, _, objectsP⟩ := coverP
    obtain ⟨_, hostN, endsN, _⟩ := cover
    exact ⟨by omega, by omega, by omega, fun o ob mem => objectsP o ob (by rw [← objects₂]; exact mem)⟩
  · have one : status₁ = status := by
      have e := trace₁
      obtain ⟨status', trace', _, _, _, _, _, last'⟩ := terminated record step
      rw [trace'] at e
      have e := List.append_cancel_left e
      have e : status' = status₁ := by simpa using e
      rw [← e]
      simpa using (last'.symm.trans ended₀)
    have two : status₂ = status := by simpa using (last₂.symm.trans ended')
    unfold observable history
    rw [ended', ended₀, trace₁, trace₂, one, two, StepSquare.traced reach openF, List.filter_append,
      List.filter_append, List.filter_append,
      show (stepEvents m p).filter Event.host = [] from no_hosts noHost, List.append_nil]

/-! ## The ends -/

theorem _root_.Kernel.endIsKept : EndIsKept := by
  intro C P _ c env m n mb a b calm keep good ne ha hb
  obtain ⟨stepA, ends, coverA⟩ := endStep_some.mp ha
  obtain ⟨stepB, openB, coverB⟩ := innerStep_some.mp hb
  by_cases liveA : a = .terminate
  · subst liveA
    obtain ⟨n', step, seen⟩ := terminationKept calm good.reached ha hb
    exact ⟨n', step, seen, rfl⟩
  have liveB : b ≠ .terminate := by
    rintro rfl
    exact StepSquare.stops stepB openB
  have openA := openOrdersAllowEveryStep C P c env m n a stepA
  have apart := concerned good.reached (openOrdersAllowEveryStep C P c env m mb b stepB) openA liveB liveA ne.symm
  have A : Allowed c env b a m mb n :=
    ⟨calm, keep, good, apart, liveB, liveA, stepB, stepA, openB, coverB, coverA⟩
  -- The end is a strand's, at a row.
  obtain ⟨s, rfl, plain⟩ : ∃ s, a = .strand s ∧ ¬ GuardPoints.Waits m s := by
    rcases endsOnlyByItsSource C P c _ m n a openA A.going ends with
      h | ⟨s, fs, ctl, rfl, ⟨st, fr, store, evs, look, pending, mode, frames, exec⟩, how⟩
    · exact absurd h liveA
    · refine ⟨s, rfl, ?_⟩
      rintro ⟨x, o, hd, seen, next, look', mode'⟩
      obtain rfl := Option.some.inj (look.symm.trans look')
      rw [mode] at mode'
      cases mode'
  obtain ⟨q, second, alike⟩ := A.follows plain (.inr ⟨s, rfl⟩)
  obtain ⟨x, y, S⟩ := A.start plain
  have T : Pair c env.unterminated b (.strand s) m mb q x y := ⟨S, second, fun e he e' he' shared shared' => by
    by_cases waits : GuardPoints.Waits m b.concerns
    · rw [A.quietAfterPoint waits (alike waits) he'] at shared'
      cases shared'
    · rw [A.enderQuiet ends S (fun d hd => A.oneShares he shared hd) second e' he'] at shared'
      cases shared'⟩
  obtain ⟨use, B⟩ := A.beside T
  have over : q.ended = n.ended := B.ended.symm
  have events : EventsAlike (stepEvents mb q) (stepEvents m n) := B.events.symm
  refine ⟨q, endStep_some.mpr ⟨A.turned use second events B.origin.symm, by rw [over]; exact ends,
    A.covered use second events⟩, ?_, ?_⟩
  · -- The end is a host effect, so the other step takes none.
    have none_ : (stepEvents m mb).countP (ordered .host) = 0 := by
      refine (A.single use (z := .host) (by intro h; cases h)).resolve_right fun h => ?_
      obtain ⟨e, he, last⟩ := StepKeeps.endingEvent A.reach A.two A.going ends
      refine List.countP_eq_zero.mp h e he ?_
      show e.host = true
      unfold Event.ending at last
      unfold Event.host
      split at last <;> simp_all
    unfold observable
    rw [over, A.external second events, no_hosts none_, List.nil_append]
    unfold history
    rw [StepSquare.traced A.reach A.two, List.filter_append]
  · have kept : strandEvents mb.trace s = strandEvents m.trace s :=
      (eventsStayWithTheirStrand C P c env m mb b s stepB).2 ne
    have one : ∀ {u v : Machine P}, v.trace.toList = u.trace.toList ++ stepEvents u v →
        strandEvents v.trace s = strandEvents u.trace s ++ (stepEvents u v).filter (·.source == .strand s) := by
      intro u v h
      unfold strandEvents
      rw [h, List.filter_append]
    show shapes (strandEvents q.trace s) = shapes (strandEvents n.trace s)
    rw [one (StepSquare.traced A.reachP second), one (StepSquare.traced A.reach A.two), kept, shapes_append,
      shapes_append]
    exact congrArg _ (eventsAlike_iff.mp (events.source (.strand s)))

/-- `InputsDetermineContexts`. -/
theorem _root_.Kernel.inputsDetermineContexts : InputsDetermineContexts :=
  inputsDetermineContexts_of stepsCommute endIsKept sameRespectsSteps eventsStayWithTheirStrand completedStays
    oneEndInTurn ordersStayCovered creationFresh openOrdersAllowEveryStep

end Kernel.KeptEnds
