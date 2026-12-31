module

public import Whitefoot.ConcurrencyProof.SerialLevels
public import Whitefoot.ConcurrencyProof.HeldLive
public import Whitefoot.ConcurrencyProof.MemberOrdinaryControl
public import Whitefoot.ConcurrencyProof.StepCounts
public import Whitefoot.OwnProofs.StrandLocal
public import Whitefoot.ConcurrencyProof.StrandOrigins
public import Whitefoot.ConcurrencyProof.MemberBirths
public import Whitefoot.ConcurrencyProof.MemberRestrict
public import Whitefoot.ConcurrencyProof.MemberLineage.Paths
public import Whitefoot.ConcurrencyProof.MemberLineage.Schedule
public import Whitefoot.ConcurrencyProof.MemberLineage.Controls

/-!
# Strands that wait at a join, and what the join's reductions change

`source` finds the launch a waiting strand came from, `joining_not_late` says
that in a serial execution it is of no member after an unfinished one, and
`changed_cells` and `same_cells` say which roots the reductions of a join
change and read. The shared statements between two adjacent levels
(`SerialShared.lean`) use them for an open site of the level above.
-/

@[expose] public section


namespace Kernel

/-! ## The strand that waits at a join

These hold under one environment, whatever its choice, at a machine an
execution that has not ended reaches. -/

namespace SerialJoins

open Strands (setL strandAt)

section own
variable {C P : Type} [Code C P] {c : C} {env : Env} {u u' : Machine P} {s : StrandId}
  {x X : Strand P}

/-- One origin started the strands, each before those after it. -/
def Ascending (ids : List StrandId) : Prop :=
  ids.Pairwise fun a b => ∃ o i j, i < j ∧ a = o ++ [i] ∧ b = o ++ [j]

theorem started_ids {o : StrandId} {site : Nat} {cells : List Cell} {r : StrandReach} :
    ∀ {es : List (P × List (String × Held))} {m n : Machine P} {k : Nat} {ids : List StrandId},
      startMembers m s o site cells r k es = (n, ids) →
      (∀ z ∈ ids, ∃ i, (m.counts o).started ≤ i ∧ z = o ++ [i]) ∧ Ascending ids
  | [], m, n, k, ids, run => by
    simp only [startMembers, Prod.mk.injEq] at run
    obtain ⟨_, rfl⟩ := run
    exact ⟨fun _ h => (by cases h), List.Pairwise.nil⟩
  | (entry, args) :: rest, m, n, k, ids, run => by
    simp only [startMembers] at run
    generalize hx : startMembers _ s o site cells r (k + 1) rest = made at run
    obtain ⟨v, js⟩ := made
    simp only [Prod.mk.injEq] at run
    obtain ⟨_, rfl⟩ := run
    obtain ⟨low, up⟩ := started_ids hx
    have low : ∀ z ∈ js, ∃ i, (m.counts o).started + 1 ≤ i ∧ z = o ++ [i] := by
      intro z hz
      obtain ⟨i, le, eq⟩ := low z hz
      rw [StepWalk.counts_emit, Lineage.countsSet, ite_eq_left rfl] at le
      exact ⟨i, le, eq⟩
    refine ⟨fun z hz => ?_, List.pairwise_cons.mpr ⟨fun z hz => ?_, up⟩⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨_, Nat.le_refl _, rfl⟩
      · obtain ⟨i, le, eq⟩ := low z hz
        exact ⟨i, Nat.le_of_succ_le le, eq⟩
    · obtain ⟨i, le, eq⟩ := low z hz
      exact ⟨o, _, i, le, rfl, eq⟩

theorem started_ascend (m : Machine P) (s o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach)
    (k : Nat) (es : List (P × List (String × Held))) :
    Ascending (startMembers m s o site cells r k es).2 :=
  (started_ids (n := (startMembers m s o site cells r k es).1) rfl).2

/-- The strands a site starts are members that were not there before. -/
theorem started_members (inv : FrameStep.Inv u) {m : Machine P} (strands : m.strands = u.strands) {o : StrandId}
    (count : (u.counts o).started ≤ (m.counts o).started) {site : Nat} {cells : List Cell} {r : StrandReach}
    {k : Nat} {es : List (P × List (String × Held))} {i : StrandId}
    (hi : i ∈ (startMembers m s o site cells r k es).2) : u.strand? i = none ∧
      ∃ w, (startMembers m s o site cells r k es).1.strand? i = some w ∧ w.member = true := by
  obtain ⟨j, le, eq⟩ := (started_ids (n := (startMembers m s o site cells r k es).1) rfl).1 i hi
  have fresh : ∀ z ∈ u.strands, z.id ≠ i := by
    intro z hz id
    have lt := inv.ids z hz o j (by rw [id, eq]; exact List.prefix_refl _)
    omega
  obtain ⟨w, hw⟩ := (StrandOrigins.launched s o site cells r es m k (StrandOrigins.carriesSame rfl)
    (Nat.le_refl _)).2.2.2 i hi
  refine ⟨List.find?_eq_none.mpr fun z hz => by simpa using fresh z hz, w, hw, ?_⟩
  rcases HeldLive.launch_born s o site cells r es m k w (List.mem_of_find?_eq_some hw) with
      old | ⟨_, _, _, _, _, member, _⟩
  · exact absurd (ReplaySteps.foundId hw) (fresh w (by rw [← strands]; exact old))
  · exact member

/-- What a step from `u` to `u'` of a strand with record `x` was, where it
leaves the strand the record `X`, waiting at a join: a step it owed, or a join
row, which reduces no cell, or a site whose permission is taken, whose members
it waits for in the order it started them. -/
def Entered (c : C) (env : Env) (u u' : Machine P) (x X : Strand P) : Prop :=
  ∀ ids cells next, X.mode = .joining ids cells next →
    (x.pending ≠ [] ∧ X.mode = x.mode) ∨
    (x.mode = .run ∧ x.pending = [] ∧ X.pending = [] ∧ X.origin = x.origin ∧
      ∃ f fs store evs ctl, x.frames = f :: fs ∧
        execRow x.reach (Code.rowAt c f.point f.act) u.store [] = .ok store evs ctl ∧
        ((cells = [] ∧ ctl.waits = true ∧ ∀ i ∈ ids, i ∈ f.children) ∨
          ∃ entries, ctl = .overlap entries cells next ∧
            env.overlap f.origin (u.counts f.origin).sites = true ∧ X.frames = x.frames ∧
            X.reach = x.reach ∧ Ascending ids ∧
            ∀ i ∈ ids, u.strand? i = none ∧ ∃ w, u'.strand? i = some w ∧ w.member = true))

theorem emit_end (m : Machine P) (y : StrandId) (ks : List EvKind) : (m.emit y ks).ended = m.ended := by
  unfold Machine.emit
  split <;> rfl

theorem set_onto {m m' : Machine P} (Y : Strand P) (same : m'.strands = m.strands) :
    (m'.setStrand Y).strands = setL m.strands Y :=
  congrArg (setL · Y) same

/-- A last return either ends the execution or leaves its strand a record that
counts the step. -/
theorem ret_counted {m₁ m₂ : Machine P} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {r : List Owned}
    {accs : List Access} {eff e : List Effect}
    (h : applyControl env m₁ st f callers (.ret r) accs eff = .next m₂ e) :
    m₂.ended ≠ none ∨ ∃ Y : Strand P, m₂.strands = setL m₁.strands Y ∧ Y.id = st.id ∧
      Y.resultTo = st.resultTo ∧ Y.steps = st.steps ∧ Y.mode = st.mode := by
  cases callers with
  | nil =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         left
         rw [emit_end]
         simp
         done)
      | (rename_i hw
         have same := lifecycleWrite_strands hw
         cases h
         exact .inr ⟨_, set_onto _ same, rfl, rfl, rfl, rfl⟩)
      | (cases h
         exact .inr ⟨_, set_onto _ (Machine.lastReturn_strands _ _ _), rfl, rfl, rfl, rfl⟩)
  | cons g rest =>
    exact .inr ⟨_, (ReplayEffects.ret_cons h rfl).2.1, rfl, rfl, rfl, rfl⟩

/-- A strand's own step keeps the binding its result goes to, leaves it at a
join only as `Entered` says, and is counted unless it ends the execution. -/
theorem own_counted (inv : FrameStep.Inv u) (step : stepBy c env u s = some u') (look : u.strand? s = some x)
    (now : u'.strand? s = some X) :
    X.resultTo = x.resultTo ∧ Entered c env u u' x X ∧ (u'.ended ≠ none ∨ X.steps = x.steps + 1) := by
  have hid : x.id = s := ReplaySteps.foundId look
  obtain ⟨m₂, e, raw⟩ := stepBy_next step
  have done := ReplaySteps.commitOf step raw
  have found : ∀ i, u'.strand? i = m₂.strand? i := fun i => by
    rw [done]
    rfl
  have now' : m₂.strand? s = some X := (found s).symm.trans now
  obtain ⟨hend, ⟨x', look', active'⟩, room⟩ := stepStrand_next_shape raw
  have active : x.completed = false := by
    rw [← Option.some.inj (look'.symm.trans look)]
    exact active'
  have sets : ∀ (L : List (Strand P)) (Y : Strand P), m₂.strands = setL L Y → strandAt L s = some x →
      Y.id = s → X = Y := by
    intro L Y hs hL hY
    have h : strandAt m₂.strands s = some Y := by
      rw [hs]
      exact Strands.strandAt_setL_self hL (hid.trans hY.symm)
    exact Option.some.inj (now'.symm.trans h)
  have quiet : ∀ (L : List (Strand P)) (Y : Strand P), m₂.strands = setL L Y → strandAt L s = some x →
      Y.id = s → (Y.resultTo = x.resultTo ∧ Y.steps = x.steps + 1) → (∀ i d p, Y.mode ≠ .joining i d p) →
      X.resultTo = x.resultTo ∧ Entered c env u u' x X ∧ (u'.ended ≠ none ∨ X.steps = x.steps + 1) := by
    intro L Y hs hL hY hr hm
    rw [sets L Y hs hL hY]
    exact ⟨hr.1, fun i d p h => absurd h (hm i d p), .inr hr.2⟩
  have goes : ∀ (st : Strand P) (p : P), (st.goto p).resultTo = st.resultTo ∧ (st.goto p).steps = st.steps := by
    intro st p
    unfold Strand.goto
    split <;> exact ⟨rfl, rfl⟩
  cases hp : x.pending with
  | cons p rest =>
    rw [stepStrand_pending hend look active room hp] at raw
    have owed : p :: rest ≠ [] := by simp
    rcases ReplaySteps.pending_strands raw with ⟨pend, _, _, hs⟩ | ⟨act, _, hs⟩
    · have h := sets _ _ hs look hid
      exact ⟨(congrArg Strand.resultTo h :), fun _ _ _ _ => .inl ⟨by rw [hp]; exact owed, (congrArg Strand.mode h :)⟩,
        .inr (congrArg Strand.steps h :)⟩
    · have h := sets _ _ hs look hid
      exact ⟨(congrArg Strand.resultTo h :), fun _ _ _ _ => .inl ⟨by rw [hp]; exact owed, (congrArg Strand.mode h :)⟩,
        .inr (congrArg Strand.steps h :)⟩
  | nil =>
    cases hm : x.mode with
    | joining ids cells next =>
      exact quiet _ _ (ReplaySteps.joining_strands hend look active room hp hm raw) look
        ((StepWalk.goto_id _ _).trans hid) (goes _ _)
        (fun _ _ _ => by rw [HeldLive.goto_mode]; simp)
    | host k dest writes next produced =>
      exact quiet _ _ (ReplaySteps.resume_strands hend look active room hp hm raw) look
        ((StepWalk.goto_id _ _).trans hid) (goes _ _)
        (fun _ _ _ => by rw [HeldLive.goto_mode]; simp)
    | atomic o hd seen next =>
      simp only [stepStrand, hend, look, active, room, hp, hm, Bool.false_eq_true, ↓reduceIte] at raw
      simp only [atomicStep] at raw
      split at raw
      · split at raw
        · cases raw
          exact quiet _ _ (Strands.setStrand_strands _ _) (by rw [Machine.emit_strands]; exact look) hid ⟨rfl, rfl⟩
            (fun _ _ _ => by simp)
        · cases raw
      · split at raw
        · cases raw
        · split at raw
          · cases raw
          · cases raw
            exact quiet _ _ (Strands.setStrand_strands _ _) (by rw [Machine.emit_strands]; exact look)
              ((StepWalk.goto_id _ _).trans hid) (goes _ _)
              (fun _ _ _ => by rw [HeldLive.goto_mode]; simp)
          · split at raw
            · cases raw
              exact quiet _ _ (Strands.setStrand_strands _ _) look hid ⟨rfl, rfl⟩ (fun _ _ _ => by simp)
            · cases raw
    | run =>
      have still : ∀ i d p, x.mode ≠ .joining i d p := fun _ _ _ => by rw [hm]; simp
      rw [stepStrand_row hend look active room hp hm] at raw
      unfold rowStep at raw
      split at raw
      · cases raw
      · rename_i f fs frames'
        have frames : x.frames = f :: fs := frames'
        split at raw
        · cases raw
        · rename_i store evs ctl row
          have origin : x.origin = f.origin := by simp only [Strand.origin, frames]
          obtain ⟨M, accs, eff, pendingWindows, hMs, hMc, raw⟩ : ∃ (M : Machine P) (accs : List Access)
              (eff : List Effect) (pendingWindows : List (ActId × List WindowExtent)), M.strands = u.strands ∧ (∀ o, M.counts o = u.counts o) ∧
              applyControl env M { x with steps := x.steps + 1, windows := pendingWindows } f fs ctl accs eff = .next m₂ e :=
            ⟨_, _, _, _, by simp only [Machine.noteClaims_strands, Machine.emit_strands],
              fun o => by (rw [Strands.noteClaims_counts, StepWalk.counts_emit]) <;> rfl, raw⟩
          have here : strandAt M.strands s = some x := by
            rw [hMs]
            exact look
          have stay : m₂.strands = M.strands → m₂.ended ≠ none → X.resultTo = x.resultTo ∧
              Entered c env u u' x X ∧ (u'.ended ≠ none ∨ X.steps = x.steps + 1) := by
            intro hs last
            have h : strandAt m₂.strands s = some x := by
              rw [hs]
              exact here
            have eq : X = x := Option.some.inj (now'.symm.trans h)
            rw [eq]
            exact ⟨rfl, fun i d p h => absurd h (still i d p), .inl (by rw [done]; exact last)⟩
          cases ctl with
          | goto p => exact quiet _ _ (Strands.goto_strands raw) here hid ⟨rfl, rfl⟩ still
          | call entry args dests resume => exact quiet _ _ (Strands.call_strands raw) here hid ⟨rfl, rfl⟩ still
          | ret results =>
            rcases ret_counted raw with last | ⟨Y, hs, id, result, steps, mode⟩
            · rcases Strands.ret_strands raw with hs | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩
              · exact stay hs last
              · exact quiet _ _ hs here hid ⟨rfl, rfl⟩ still
              · exact quiet _ _ hs here hid ⟨rfl, rfl⟩ still
              · exact quiet _ _ hs here hid ⟨rfl, rfl⟩ still
            · exact quiet _ Y hs here (id.trans hid) ⟨result, steps⟩ fun i d p => by
                rw [mode]
                exact still i d p
          | tail entry args rel => exact quiet _ _ (Strands.tail_strands raw) here hid ⟨rfl, rfl⟩ still
          | start entry args dest p walk =>
            obtain ⟨S, hs, _⟩ := Strands.start_strands raw
            exact quiet _ _ hs (Strands.strandAt_append_some here) hid ⟨rfl, rfl⟩ still
          | join p =>
            have h := sets _ _ (Strands.join_strands raw) here hid
            refine ⟨(congrArg Strand.resultTo h :), fun ids cells next mode => .inr ?_,
              .inr (congrArg Strand.steps h :)⟩
            rw [h] at mode
            obtain ⟨sameIds, none, _⟩ := Mode.joining.inj mode
            exact ⟨hm, hp, (congrArg Strand.pending h).trans hp,
              (congrArg Strand.origin h).trans origin.symm, f, fs, store, evs, _, frames, row,
              .inl ⟨none.symm, rfl, by rw [← sameIds]; exact fun _ hi => hi⟩⟩
          | joinOne dest p =>
            obtain ⟨i, y, child, _, _, hs⟩ := Strands.joinOne_strands raw
            have h := sets _ _ hs here hid
            refine ⟨(congrArg Strand.resultTo h :), fun ids cells next mode => .inr ?_,
              .inr (congrArg Strand.steps h :)⟩
            rw [h] at mode
            obtain ⟨sameIds, none, _⟩ := Mode.joining.inj mode
            exact ⟨hm, hp, (congrArg Strand.pending h).trans hp,
              (congrArg Strand.origin h).trans origin.symm, f, fs, store, evs, _, frames, row,
              .inl ⟨none.symm, rfl, by
                rw [← sameIds]
                intro j hj
                rw [List.mem_singleton.mp hj]
                exact child⟩⟩
          | overlap entries cs p =>
            by_cases chosen : env.overlap f.origin (M.counts f.origin).sites = true
            · simp only [applyControl] at raw
              split at raw
              · cases raw
                have h := sets _ _ (Strands.setStrand_strands _ _)
                  (HeldLive.launch_keeps _ _ _ _ _ _ _ _ (by
                    unfold Machine.strand?
                    rw [Strands.setCounts_strands]
                    exact here)) hid
                refine ⟨(congrArg Strand.resultTo h :), fun ids cells next mode => .inr ?_,
              .inr (congrArg Strand.steps h :)⟩
                rw [h] at mode
                obtain ⟨sameIds, sameCells, sameNext⟩ := Mode.joining.inj mode
                subst sameCells sameNext
                refine ⟨hm, hp, (congrArg Strand.pending h).trans hp, (congrArg Strand.origin h :), f, fs,
                  store, evs, _, frames, row, .inr ⟨entries, rfl, by rw [← hMc]; exact chosen,
                    (congrArg Strand.frames h :), (congrArg Strand.reach h :),
                    by rw [← sameIds]; exact started_ascend _ _ _ _ _ _ _ _, fun i hi => ?_⟩⟩
                rw [← sameIds] at hi
                obtain ⟨none, w, hw, member⟩ := started_members inv
                  (m := M.setCounts f.origin { M.counts f.origin with sites := (M.counts f.origin).sites + 1 }) hMs
                  (by rw [StepWalk.counts_setCounts]; exact Nat.le_of_eq (congrArg Counts.started (hMc _)).symm) hi
                refine ⟨none, w, ?_, member⟩
                rw [found]
                refine (FrameStep.strand?_setStrand_other _ fun eq => ?_).trans hw
                have eq : i = x.id := eq
                rw [eq, hid, look] at none
                cases none
              · contradiction
            · exact quiet _ _ (ReplaySteps.inOrder_strands (Bool.eq_false_iff.mpr chosen) raw) here hid ⟨rfl, rfl⟩ still
          | create kind walk value dest p =>
            exact quiet _ _ (Strands.ctlCreate_strands raw) here hid ⟨rfl, rfl⟩ still
          | share o dest p => exact quiet _ _ (Strands.ctlShare_strands raw) here hid ⟨rfl, rfl⟩ still
          | close handle dest p =>
            obtain ⟨_, _, _, hs⟩ := ReplaySteps.close_strands raw
            exact quiet _ _ hs here hid ⟨rfl, rfl⟩ still
          | scopeExit ends rel p =>
            exact quiet _ _ (ReplaySteps.scopeExit_exact raw) here hid ⟨rfl, rfl⟩ still
          | atomicBegin o hd p =>
            exact quiet _ _ (Strands.ctlAtomicBegin_strands raw).2 here hid ⟨rfl, rfl⟩ (fun _ _ _ => by simp)
          | atomicEnd p =>
            obtain ⟨_, _, _, hs⟩ := ReplaySteps.atomicEnd_pend raw
            exact quiet _ _ hs here hid ⟨rfl, rfl⟩ still
          | host fn args waits dest writes p =>
            cases hw : waits
            · exact quiet _ _ (ReplaySteps.hostNow_strands hw raw) here hid ⟨rfl, rfl⟩ still
            · subst hw
              simp only [applyControl, ↓reduceIte] at raw
              split at raw
              · cases raw
              · cases raw
                exact quiet _ _ (Strands.setStrand_strands _ _)
                  (by rw [Machine.emit_strands, Strands.setCounts_strands]; exact here) hid ⟨rfl, rfl⟩
                  (fun _ _ _ => by simp)
          | input dest p => exact quiet _ _ (ReplaySteps.input_strands raw) here hid ⟨rfl, rfl⟩ still
          | endExecution fn args status dest =>
            simp only [applyControl] at raw
            split at raw
            · cases raw
            · cases raw
              refine stay (by simp only [Strands.setCounts_strands, Machine.emit_strands]) ?_
              simp [Machine.setCounts, emit_end]

/-- A strand's own step keeps the binding its result goes to, and leaves it
at a join only as `Entered` says. -/
theorem own (inv : FrameStep.Inv u) (step : stepBy c env u s = some u') (look : u.strand? s = some x)
    (now : u'.strand? s = some X) : X.resultTo = x.resultTo ∧ Entered c env u u' x X :=
  have all := own_counted inv step look now
  ⟨all.1, all.2.1⟩

/-- The host's production leaves its strand at the host call, and keeps its
frames and the binding its result goes to. -/
theorem produced (step : stepAt c env u (.host s) = some u') (look : u.strand? s = some x)
    (now : u'.strand? s = some X) :
    (X.frames = x.frames ∧ X.resultTo = x.resultTo) ∧ ∀ ids cells next, X.mode ≠ .joining ids cells next := by
  simp only [stepAt] at step
  split at step <;> try contradiction
  unfold produceStep at step
  split at step <;> try contradiction
  rename_i a found
  have same := Option.some.inj (found.symm.trans look)
  subst same
  split at step <;> try contradiction
  rename_i k dest writes pt mode
  split at step <;> try contradiction
  dsimp only at step
  split at step <;> try contradiction
  rename_i b made
  unfold produce at made
  generalize hpairs : writePairs _ _ _ _ = result at made
  cases result with
  | error => contradiction
  | ok w =>
    change (Except.ok (w.markHost u.trace.size) : Except String (Machine P)) = .ok b at made
    cases made
    cases step
    have strands : (w.markHost u.trace.size).strands = u.strands := by
      show w.strands = u.strands
      rw [writePairs_strands hpairs, Machine.emit_strands]
    let Y : Strand P := { a with mode := .host k dest writes pt (some (env.inputs.hostOutcome a.origin k)) }
    have h : ((w.markHost u.trace.size).setStrand Y).strand? s = some Y :=
      ReplaySteps.found (m := w.markHost u.trace.size) (old := a) (by
        unfold Machine.strand?
        rw [strands]
        exact look) (ReplaySteps.foundId look :) (Strands.setStrand_strands _ _)
    have eq : X = Y := Option.some.inj (now.symm.trans h)
    rw [eq]
    exact ⟨⟨rfl, rfl⟩, fun _ _ _ => by simp [Y]⟩

end own

section
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {T : CellDomain} {a m n last : Machine P} {s : StrandId} {st : Strand P}

theorem preserves (facts : MemberFacts c env J V den T last) (unended : last.ended = none) :
    Lineage.Preserves c env last := by
  apply Lineage.preservesOfRows facts.faithful.stayLocal unended
  intro u v t turn mode pending run
  exact turn.row facts.faithful.stayLocal facts.faithful.sites facts.permitted
    (Lineage.controls c env unended) mode pending run

/-- An invariant of the machines an execution passes through on its way to
`last`. -/
theorem along {I : Machine P → Prop}
    (step : ∀ m m' src, Reaches c env (Machine.start c) m → stepAt c env m src = some m' →
      Reaches c env m' last → I m → I m') (path : Reaches c env a n) :
    Reaches c env (Machine.start c) a → I a → Reaches c env n last → I n := by
  induction path with
  | refl => exact fun _ h _ => h
  | step m m' m'' src first rest ih =>
    exact fun before h after =>
      ih (before.tail first) (step m m' src before first (Lineage.append rest after) h) after

theorem start_strand (look : (Machine.start c : Machine P).strand? s = some st) :
    st.mode = .run ∧ st.resultTo = none := by
  have mem := List.mem_of_find?_eq_some look
  rw [List.mem_singleton.mp mem]
  exact ⟨rfl, rfl⟩

/-- A record of a machine after a step is the one before it, of the strand
the step concerns, or of a strand that begins running. -/
theorem records (reach : Reaches c env (Machine.start c) m) {src : StepSource}
    (step : stepAt c env m src = some n) (look : n.strand? s = some st) :
    m.strand? s = some st ∨
      (∃ x, src = .strand s ∧ m.strand? s = some x ∧ st.resultTo = x.resultTo ∧ Entered c env m n x st) ∨
      (∃ x, m.strand? s = some x ∧ st.resultTo = x.resultTo ∧
        ∀ ids cells next, st.mode ≠ .joining ids cells next) ∨
      (st.mode = .run ∧ m.strand? s = none) := by
  have inv := FrameStep.inv_reaches reach (FrameStep.inv_start c)
  rcases StrandOrigins.moved inv (StrandOrigins.everyone reach) step with eq | ⟨x, y, look', moves⟩
  · subst eq
    exact .inl ((StrandOrigins.strand?_same (HeldLive.terminateStrands step) s).symm.trans look)
  by_cases same : s = src.concerns
  · subst same
    cases src with
    | strand t =>
      obtain ⟨keeps, entered⟩ := own inv step look' look
      exact .inr (.inl ⟨x, rfl, look', keeps, entered⟩)
    | host t =>
      obtain ⟨⟨_, keeps⟩, leaves⟩ := produced step look' look
      exact .inr (.inr (.inl ⟨x, look', keeps, leaves⟩))
    | terminate => exact .inl ((StrandOrigins.strand?_same (HeldLive.terminateStrands step) _).symm.trans look)
  · rcases moves.others s st same look with old | ⟨begun, j, le, eq⟩
    · exact .inl old
    · refine .inr (.inr (.inr ⟨begun.mode, ?_⟩))
      cases before : m.strand? s with
      | none => rfl
      | some z =>
        have lt := inv.ids z (List.mem_of_find?_eq_some before) (m.originOf src.concerns) j (by
          rw [ReplaySteps.foundId before, eq]
          exact List.prefix_refl _)
        omega

/-- Where a strand that waits at a join came from: it is a context that
joins contexts, and reduces no cell, or it reached a site whose permission is
taken, with the frames and the reach it still has. It owes no step. -/
def Source (c : C) (env : Env) (last : Machine P) (st : Strand P) : Prop :=
  ∀ ids cells next, st.mode = .joining ids cells next → st.pending = [] ∧
    ((cells = [] ∧ st.member = false) ∨
      ∃ b : MemberSite P, b.Occurs c env last ∧ b.starter.id = st.id ∧ b.cells = cells ∧ b.next = next ∧
        st.frames = b.starter.frames ∧ st.reach = b.starter.reach)

theorem source (facts : MemberFacts c env J V den T n) (unended : n.ended = none) :
    ∀ s st, n.strand? s = some st → Source c env n st := by
  have steps := preserves facts unended
  refine along (last := n) (I := fun m => ∀ s st, m.strand? s = some st → Source c env n st) ?_
    facts.reached (.refl _) ?_ (.refl _)
  · intro m m' src before step after old s st look
    have state := steps.state ⟨before, .step _ _ _ src step after⟩
    have advance := steps m m' src before step after state
    rcases records before step look with same | ⟨x, eq, here, _, entered⟩ | ⟨_, _, _, never⟩ | ⟨run, _⟩
    · exact old s st same
    · subst eq
      intro ids cells next mode
      rcases entered ids cells next mode with ⟨owes, kept⟩ | ⟨run, idle, empty, _, f, fs, store, evs, ctl, frames, row, how⟩
      · exact absurd (old s x here ids cells next (kept.symm.trans mode)).1 owes
      · refine ⟨empty, ?_⟩
        have hid : x.id = s := ReplaySteps.foundId here
        have self : m.strand? x.id = some x := Lineage.lookupSelf here
        obtain ⟨v, hv, keep⟩ := advance.strand s x here
        have eq : v = st := Option.some.inj (hv.symm.trans look)
        subst eq
        rcases how with ⟨none, waits, _⟩ | ⟨entries, over, chosen, sameFrames, sameReach, _⟩
        · obtain ⟨z, hz, live, _⟩ := advance.stepping
          have eq : z = x := Option.some.inj (hz.symm.trans here)
          subst eq
          exact .inl ⟨none, keep.member.trans (state.contextOfWait self live
            ⟨before, .step _ _ _ (.strand s) step after⟩ facts.faithful.sites facts.permitted run idle frames row waits)⟩
        · subst over
          refine .inr ⟨⟨m, x, f, entries, cells, next, store, m'⟩, ?_, keep.id.symm, rfl, rfl, sameFrames, sameReach⟩
          exact ⟨before, self, run, idle, ⟨fs, frames⟩, ⟨evs, row⟩, chosen, by rw [hid]; exact step, after⟩
    · exact fun ids cells next mode => absurd mode (never ids cells next)
    · intro ids cells next mode
      rw [run] at mode
      cases mode
  · intro s st look ids cells next mode
    rw [(start_strand look).1] at mode
    cases mode

/-- A step after which a strand waiting at a join is late in its origin was
taken where that origin was late: the members the step begins are new
strands, so none of them is above the origin, and none belongs to a site
whose starter still waits. -/
theorem late_before (facts : MemberFacts c env J V den T last) (unended : last.ended = none)
    {src : StepSource} (before : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (after : Reaches c env n last) (look : m.strand? s = some st) (live : st.completed = false)
    (late : AfterIncomplete n st.origin) : AfterIncomplete m st.origin := by
  have steps := preserves facts unended
  have path : PassesThrough c env last m := ⟨before, .step _ _ _ src step after⟩
  have here := memberFactsRestrict C P Q c env J V den T last facts m path
  have there := memberFactsRestrict C P Q c env J V den T last facts n ⟨before.tail step, after⟩
  have open' := Lineage.openOfReaches after unended
  have open_ := Lineage.openOfReaches (.step _ _ _ src step after) unended
  have births := (memberBirths C P Q c env J V den T m n src here there open_ open' step).2.1
  have state := steps.state path
  have advance := steps m n src before step after state
  have state' := advance.state
  have inv := FrameStep.inv_reaches before (FrameStep.inv_start c)
  have owner := (state.get look).owner
  obtain ⟨k, ⟨y, pre, mem⟩, taken, z, k', z', mem', taken', origin, site, index, look', live'⟩ := late
  -- The member above the origin was there before the step.
  have known : (y, k) ∈ m.members := by
    refine Classical.byContradiction fun new => ?_
    have none := (births y k mem new taken).1
    obtain ⟨w, hw, _⟩ := state'.taken y k ⟨mem, taken⟩
    rcases StrandOrigins.moved inv (StrandOrigins.everyone before) step with eq | ⟨x, _, hx, moves⟩
    · subst eq
      have was := (StrandOrigins.strand?_same (HeldLive.terminateStrands step) y).symm.trans hw
      rw [none] at was
      cases was
    · have ne : y ≠ src.concerns := by
        intro eq
        rw [← eq, none] at hx
        cases hx
      rcases moves.others y w ne hw with was | ⟨_, j, le, eq⟩
      · rw [none] at was
        cases was
      · have lt := owner.used (m.originOf src.concerns) j (by rw [← eq]; exact pre)
        omega
  have present : Lineage.Present m y := by
    obtain ⟨w, hw, _⟩ := state.taken y k ⟨known, taken⟩
    exact ⟨w, hw⟩
  obtain ⟨t, b, parent, ids, ht, unfinished, _, starts, _, wait, _⟩ :=
    state.ancestor (Lineage.lookupSelf look) live ⟨known, taken⟩ (owner.longest y present pre)
  -- Its starter still waits after the step, so the site has no new member.
  have stays : n.strand? parent.id = some parent :=
    advance.blocked parent wait.atParent wait.pending _ _ _ wait.mode t.id wait.listed
      ⟨t, Lineage.lookupSelf ht, unfinished⟩
  have known' : (z, k') ∈ m.members := by
    refine Classical.byContradiction fun new => ?_
    have none := (births z k' mem' new taken').1
    have hz : z'.id = z := Lineage.foundId look'
    obtain ⟨b', _, starts', _, parent', ids', wait'⟩ :=
      state'.launch z' (Lineage.lookupSelf look') live' k' ⟨by rw [hz]; exact mem', taken'⟩
    obtain ⟨_, i, edge⟩ := wait.edge (state.get wait.lookup)
    obtain ⟨_, i', edge'⟩ := wait'.edge (state'.get wait'.lookup)
    have at_ : parent.origin = k.origin :=
      (Lineage.sameEdge (edge.symm.trans ((Lineage.foundId ht).trans starts.2.2.2.2.1))).1
    have at' : parent'.origin = k'.origin :=
      (Lineage.sameEdge (edge'.symm.trans starts'.2.2.2.2.1)).1
    have own' := (state'.get wait'.atParent).owner
    rw [at', origin, ← at_] at own'
    have same : parent'.id = parent.id :=
      own'.unique (state'.get stays).owner ⟨_, wait'.atParent⟩ ⟨_, stays⟩
    have look2 := wait'.atParent
    rw [same, stays] at look2
    have eq := Option.some.inj look2
    subst eq
    have lists := (Mode.joining.inj (wait.mode.symm.trans wait'.mode)).1
    have listed : z ∈ ids := by
      rw [lists, ← hz]
      exact wait'.listed
    obtain ⟨⟨w, hw⟩, _⟩ := ((state.get wait.lookup).joining _ _ _ wait.mode).1 z listed
    rw [none] at hw
    cases hw
  obtain ⟨w, hw, _⟩ := state.taken z k' ⟨known', taken'⟩
  obtain ⟨v, hv, keep⟩ := advance.strand z w hw
  have eq : v = z' := Option.some.inj (hv.symm.trans look')
  subst eq
  exact ⟨k, ⟨y, pre, known⟩, taken, z, k', w, known', taken', origin, site, index, hw, keep.completed live'⟩

/-- In a serial execution that has not ended, a strand that waits at a join
executes for no member after one that has not completed: it was not late when
it reached the join, and no step has made it late since. -/
theorem joining_not_late (facts : MemberFacts c env J V den T n) (unended : n.ended = none)
    (path : SerialReaches c env (Machine.start c) n) :
    ∀ s st ids cells next, n.strand? s = some st → st.completed = false →
      st.mode = .joining ids cells next → ¬ AfterIncomplete n (n.originOf s) := by
  have steps := preserves facts unended
  have main : ∀ a b, SerialReaches c env a b → Reaches c env (Machine.start c) a → Reaches c env b n →
      (∀ s st ids cells next, a.strand? s = some st → st.completed = false →
        st.mode = .joining ids cells next → ¬ AfterIncomplete a st.origin) →
      ∀ s st ids cells next, b.strand? s = some st → st.completed = false →
        st.mode = .joining ids cells next → ¬ AfterIncomplete b st.origin := by
    intro a b path
    induction path with
    | refl => exact fun _ _ h => h
    | step m m' m'' src serial first rest ih =>
      intro before after old
      have after' := Lineage.append rest.reaches after
      refine ih (before.tail first) after ?_
      intro s st ids cells next look live mode late
      have here := memberFactsRestrict C P Q c env J V den T n facts m ⟨before, .step _ _ _ src first after'⟩
      have open_ := Lineage.openOfReaches (.step _ _ _ src first after') unended
      rcases records before first look with same | ⟨x, eq, was, _, entered⟩ | ⟨_, _, _, never⟩ | ⟨run, _⟩
      · exact old s st ids cells next same live mode
          (late_before facts unended before first after' same live late)
      · subst eq
        rcases entered ids cells next mode with ⟨owes, kept⟩ | ⟨_, _, _, origin, _⟩
        · exact owes (source here open_ s x was ids cells next (kept.symm.trans mode)).1
        · obtain ⟨z, hz, unfinished, _⟩ :=
            (steps m m' (.strand s) before first after'
              (steps.state ⟨before, .step _ _ _ (.strand s) first after'⟩)).stepping
          have eq : z = x := Option.some.inj (hz.symm.trans was)
          subst eq
          rw [origin] at late
          have back := late_before facts unended before first after' was unfinished late
          apply serial
          show AfterIncomplete m (m.originOf s)
          rw [show m.originOf s = z.origin by simp [Machine.originOf, was]]
          exact back
      · exact never ids cells next mode
      · rw [run] at mode
        cases mode
  intro s st ids cells next look live mode
  rw [show n.originOf s = st.origin by simp [Machine.originOf, look]]
  refine main _ _ path (.refl _) (.refl _) ?_ s st ids cells next look live mode
  intro s st ids cells next look _ mode
  rw [(start_strand look).1] at mode
  cases mode

end

/-! ## What a join changes

The store at the roots it names, the trace and the ends of bindings. The
history gains nothing, since no event of a join is the host's. -/

section change
variable {P : Type} {m n u m' n' : Machine P} {s y y' : StrandId} {r : StrandReach} {acts : List ActId}
  {ks : List EvKind}

open StrandLocal (SameOn)

/-- `n` is `m` but for the roots in `W`, the trace, binding ends and member notifications,
with `m`'s history and activations. -/
structure Changed (W : Root → Prop) (m n : Machine P) : Prop where
  rest : n = { m with store := n.store, trace := n.trace, endedBindings := n.endedBindings,
                    memberWindows := n.memberWindows }
  history : history n.trace = history m.trace
  acts : n.store.acts = m.store.acts
  roots : ∀ x, ¬ W x → n.store.root? x = m.store.root? x

theorem Changed.refl (W : Root → Prop) (m : Machine P) : Changed W m m := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

theorem Changed.trans {W : Root → Prop} (a : Changed W m n) (b : Changed W n u) : Changed W m u := by
  refine ⟨?_, b.history.trans a.history, b.acts.trans a.acts,
    fun x h => (b.roots x h).trans (a.roots x h)⟩
  have hb := b.rest
  rw [a.rest] at hb
  exact hb

theorem Changed.mono {W W' : Root → Prop} (a : Changed W m n) (sub : ∀ x, W x → W' x) : Changed W' m n :=
  ⟨a.rest, a.history, a.acts, fun x h => a.roots x fun w => h (sub x w)⟩

/-- Whether an event of this kind is the host's: its strand and origin do not
matter. -/
def hostKind (k : EvKind) : Bool := Event.host { strand := [], kind := k, origin := [] }

/-- Events that are not the host's leave the history. -/
theorem changed_emit (W : Root → Prop) (m : Machine P) (y : StrandId)
    (quiet : ∀ k ∈ ks, hostKind k = false) : Changed W m (m.emit y ks) := by
  have store := FrameStep.emit_store m y ks
  refine ⟨?_, ?_, by rw [store], fun _ _ => by rw [store]⟩
  · unfold Machine.emit
    split <;> rfl
  · unfold Machine.emit
    split
    · have none : (ks.map fun k => ({ strand := y, kind := k, origin := m.originOf y } : Event)).filter
          Event.host = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
        have q := quiet k hk
        simp only [hostKind, Event.host] at q ⊢
        simp [q]
      simp only [Kernel.history, FrameStep.trace_toList_append, List.filter_append, none, List.append_nil]
    · rfl

theorem quiet_write (a : Access) (p : Place) (v : Held) :
    ∀ k ∈ EvKind.ofWrite a p v, hostKind k = false := by
  intro k hk
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hk
  cases e <;> rfl

theorem changed_write {hs : List ObjId} {p : Place} {v : Held} (ok : lifecycleWrite m y hs p v = .ok n) :
    Changed (· = p.root) m n := by
  simp only [lifecycleWrite] at ok
  split at ok
  · rename_i t _ put
    cases ok
    have first : Changed (· = p.root) m { m with store := t } := by
      obtain ⟨h, rfl, _⟩ := FrameStep.put_root put
      exact ⟨rfl, rfl, FrameStep.setRoot_acts _ _ _, fun x ne => Store.root?_setRoot_other _ _ ne⟩
    exact first.trans (changed_emit _ _ _ (quiet_write _ _ _))
  · cases ok

theorem quiet_reads (acts : List ActId) (x : CellPart) :
    ∀ k ∈ acts.map (fun a => EvKind.access { kind := .read, place := x.copy a }),
      hostKind k = false := by
  intro k hk
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk
  rfl

theorem changed_cell {cl : CellPart} (ok : reduceCell m y r acts cl = .ok n) :
    Changed (· = (cl.cell.redirectBy r.redirect).root) m n := by
  obtain ⟨i, below, p, family⟩ := cl
  cases family with
  | op e op =>
    simp only [reduceCell] at ok
    split at ok
    · split at ok
      · cases ok
      · have write := changed_write ok
        refine (changed_emit _ _ _ ?_).trans write
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · rfl
        · exact quiet_reads acts _ k hk
    · cases ok
  | mark x =>
    simp only [reduceCell] at ok
    split at ok
    · have write := changed_write ok
      exact (changed_emit _ _ _ (quiet_reads acts _)).trans write
    · cases ok
      exact changed_emit _ _ _ (quiet_reads acts _)

theorem changed_parts : ∀ {parts : List CellPart} {m n : Machine P}, reduceParts m y r acts parts = .ok n →
    Changed (fun x => ∃ d ∈ parts, x = (d.cell.redirectBy r.redirect).root) m n := fun {parts m _} ok =>
  reduceParts_keeps (R := Changed (fun x => ∃ d ∈ parts, x = (d.cell.redirectBy r.redirect).root) m) ok
    (.refl _ _) fun _ _ x mem h first => h.trans ((changed_cell first).mono fun _ e => ⟨x, mem, e⟩)

theorem quiet_family (acts : List ActId) (i : Nat) (cells : List Cell) :
    ∀ k ∈ familyReads acts i cells, hostKind k = false := by
  intro k hk
  obtain ⟨_, _, _, rfl⟩ := familyReads_mem hk
  rfl

/-- A join's reductions change the roots of the parts they combine alone. -/
theorem changed_cells {cells : List Cell} (ok : reduceCells m y r acts 0 cells = .ok n) :
    Changed (fun x => ∃ d ∈ joinedParts m.store acts 0 cells, x = (d.cell.redirectBy r.redirect).root) m n :=
  (changed_emit _ _ _ (quiet_family acts 0 cells)).trans (changed_parts ok)

/-! ### The same writes in two stores -/

/-- A write reads only its place's root: where another store holds the same
there, it sets that root to the same value. -/
theorem put_like {a b a' : Store} {p : Place} {w : Option Held} (same : b.root? p.root = a.root? p.root)
    (put : a.put p w = some a') : ∃ h, a' = a.setRoot p.root h ∧ b.put p w = some (b.setRoot p.root h) := by
  cases path : p.path with
  | nil =>
    simp only [Store.put, path] at put ⊢
    exact ⟨w, (Option.some.inj put).symm, rfl⟩
  | cons i rest =>
    obtain ⟨v, v', w', held, edit, eq⟩ := FrameStep.put_cons path put
    refine ⟨_, eq, ?_⟩
    simp only [Store.put, path, same, held] at put ⊢
    cases w with
    | none =>
      obtain ⟨x, hx, back⟩ := WinFacts.map_some put
      have eq' := congrArg (fun t : Store => t.root? p.root) (back.trans eq)
      simp only [Store.root?_setRoot_self, Option.some.injEq, Held.owned.injEq] at eq'
      show (v.setAt (i :: rest) none).map (fun w => b.setRoot p.root (some (.owned w))) = _
      rw [hx, ← eq']
      rfl
    | some z =>
      cases z with
      | owned z =>
        obtain ⟨x, hx, back⟩ := WinFacts.map_some put
        have eq' := congrArg (fun t : Store => t.root? p.root) (back.trans eq)
        simp only [Store.root?_setRoot_self, Option.some.injEq, Held.owned.injEq] at eq'
        show (v.setAt (i :: rest) (some z)).map (fun w => b.setRoot p.root (some (.owned w))) = _
        rw [hx, ← eq']
        rfl
      | ref _ => cases put
      | range _ _ => cases put

theorem same_setRoot {Z : Root → Prop} {a b : Store} (same : SameOn Z a b) (x : Root) (h : Option Held) :
    SameOn Z (a.setRoot x h) (b.setRoot x h) := by
  refine ⟨fun q hq => ?_, fun act name hq => ?_⟩
  · by_cases e : q = x
    · rw [e, Store.root?_setRoot_self, Store.root?_setRoot_self]
    · rw [Store.root?_setRoot_other _ _ e, Store.root?_setRoot_other _ _ e]
      exact same.root q hq
  · rw [FrameStep.setRoot_acts, FrameStep.setRoot_acts]
    exact same.act act name hq

theorem same_write {Z : Root → Prop} (same : SameOn Z m.store m'.store) {hs : List ObjId} {p : Place} {v : Held}
    (used : Z p.root) (ok : lifecycleWrite m y hs p v = .ok n) :
    ∃ n', lifecycleWrite m' y' hs p v = .ok n' ∧ SameOn Z n.store n'.store := by
  simp only [lifecycleWrite] at ok
  split at ok
  · rename_i t defined put
    cases ok
    obtain ⟨h, rfl, put'⟩ := put_like (same.root _ used) put
    have defined' : ({ kind := .write, place := p } : Access).defined m'.store hs = true := by
      obtain ⟨x, path⟩ := p
      simp only [Access.defined, same.placeExists path used, same.holds path used] at defined ⊢
      exact defined
    refine ⟨({ m' with store := m'.store.setRoot p.root h } : Machine P).emit y'
      (EvKind.ofWrite { kind := .write, place := p } p v), ?_, ?_⟩
    · simp only [lifecycleWrite, defined', put']
    · rw [FrameStep.emit_store, FrameStep.emit_store]
      exact same_setRoot same _ h
  · cases ok

theorem any_like {α : Type} {f g : α → Bool} : ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.any f = l.any g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.any_cons, List.any_cons, h a List.mem_cons_self,
      any_like l fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- A reduction reads the cell and the copies: where another store holds the
same at their roots, it is defined there and leaves the same. -/
theorem same_cell {Z : Root → Prop} (same : SameOn Z m.store m'.store) {cl : CellPart}
    (target : Z (cl.cell.redirectBy r.redirect).root) (copies : ∀ a ∈ acts, Z (.binding a (copyName cl.index)))
    (ok : reduceCell m y r acts cl = .ok n) :
    ∃ n', reduceCell m' y' r acts cl = .ok n' ∧ SameOn Z n.store n'.store := by
  have cell : m'.store.get? (cl.cell.redirectBy r.redirect) = m.store.get? (cl.cell.redirectBy r.redirect) :=
    same.get? _ target
  have copy : ∀ a ∈ acts, m'.store.get? (cl.copy a) = m.store.get? (cl.copy a) :=
    fun a ha => same.get? (r := .binding a (copyName cl.index)) cl.sub (copies a ha)
  have emits : ∀ ks ks', SameOn Z (m.emit y ks).store (m'.emit y' ks').store := by
    intro ks ks'
    rw [FrameStep.emit_store, FrameStep.emit_store]
    exact same
  obtain ⟨i, below, p, family⟩ := cl
  cases family with
  | op e op =>
    have values : (acts.filterMap fun a => match m'.store.get? ((CellPart.mk i below p (.op e op)).copy a) with
        | some (.owned w) => some w
        | _ => none) = acts.filterMap fun a => match m.store.get? ((CellPart.mk i below p (.op e op)).copy a) with
        | some (.owned w) => some w
        | _ => none :=
      WinFacts.filterMap_congr_mem _ fun a ha => by rw [copy a ha]
    simp only [reduceCell] at ok cell ⊢
    split at ok
    · rename_i held
      split at ok
      · cases ok
      · rename_i count
        obtain ⟨n', wrote, done⟩ := same_write (y' := y') (emits _
          (EvKind.access { kind := .read, place := p.redirectBy r.redirect } ::
            acts.map fun a => EvKind.access { kind := .read, place := ((CellPart.mk i below p (.op e op)).copy a) })) target ok
        rw [cell, held]
        erw [values]
        exact ⟨n', (ite_eq_right count).trans wrote, done⟩
    · cases ok
  | mark x =>
    have marks : (acts.any fun a => (m'.store.get? ((CellPart.mk i below p (.mark x)).copy a)).isSome) =
        acts.any fun a => (m.store.get? ((CellPart.mk i below p (.mark x)).copy a)).isSome :=
      any_like _ fun a ha => by rw [copy a ha]
    simp only [reduceCell] at ok ⊢
    rw [marks]
    split at ok
    · rename_i test
      simp only [test, ↓reduceIte]
      exact same_write (emits _ _) target ok
    · rename_i test
      cases ok
      simp only [test]
      exact ⟨_, rfl, emits _ _⟩

theorem same_parts {Z : Root → Prop} : ∀ {parts : List CellPart} {m m' n : Machine P},
    SameOn Z m.store m'.store → (∀ cl ∈ parts, Z (cl.cell.redirectBy r.redirect).root) →
    (∀ a ∈ acts, ∀ j, Z (.binding a (copyName j))) → reduceParts m y r acts parts = .ok n →
      ∃ n', reduceParts m' y' r acts parts = .ok n' ∧ SameOn Z n.store n'.store
  | [], m, m', n, same, _, _, ok => by
    simp only [reduceParts, Except.ok.injEq] at ok
    subst ok
    exact ⟨m', rfl, same⟩
  | cl :: cs, m, m', n, same, targets, copies, ok => by
    cases h : reduceCell m y r acts cl with
    | error e => simp [reduceParts, h] at ok
    | ok u =>
      simp only [reduceParts, h] at ok
      obtain ⟨u', h', same'⟩ := same_cell (y' := y') same (targets cl List.mem_cons_self)
        (fun a ha => copies a ha cl.index) h
      obtain ⟨n', ok', done⟩ := same_parts same' (fun c hc => targets c (List.mem_cons_of_mem _ hc)) copies ok
      exact ⟨n', by simp only [reduceParts, h', ok'], done⟩

theorem same_cells {Z : Root → Prop} {cells : List Cell} (same : SameOn Z m.store m'.store)
    (targets : ∀ cl ∈ joinedParts m.store acts 0 cells, Z (cl.cell.redirectBy r.redirect).root)
    (copies : ∀ a ∈ acts, ∀ j, Z (.binding a (copyName j))) (ok : reduceCells m y r acts 0 cells = .ok n) :
    ∃ n', reduceCells m' y' r acts 0 cells = .ok n' ∧ SameOn Z n.store n'.store := by
  have parts : joinedParts m'.store acts 0 cells = joinedParts m.store acts 0 cells :=
    joinedParts_congr (fun a ha j => same.get? (r := .binding a (copyName j)) [] (copies a ha j)) cells 0
  unfold reduceCells at ok ⊢
  rw [parts]
  refine same_parts ?_ targets copies ok
  rw [FrameStep.emit_store, FrameStep.emit_store]
  exact same

/-! ### The activations a join ends -/

theorem dropped_other {x : Root} : ∀ {acts : List ActId} {m : Machine P},
    (∀ a ∈ acts, ∀ name, x ≠ .binding a name) → (m.dropActivations acts).store.root? x = m.store.root? x
  | [], _, _ => rfl
  | a :: acts, m, h => by
    show ((m.dropActivation a).dropActivations acts).store.root? x = _
    rw [dropped_other fun b hb => h b (List.mem_cons_of_mem _ hb)]
    exact FrameStep.root?_drop_other _ _ (h a List.mem_cons_self)

theorem dropped_gone {a : ActId} {name : String} : ∀ {acts : List ActId} {m : Machine P}, a ∈ acts →
    (m.dropActivations acts).store.root? (.binding a name) = none
  | b :: acts, m, h => by
    show ((m.dropActivation b).dropActivations acts).store.root? _ = none
    by_cases later : a ∈ acts
    · exact dropped_gone later
    · have eq : a = b := (List.mem_cons.mp h).resolve_right later
      subst eq
      rw [dropped_other fun b hb name' e => later (by rw [(Root.binding.inj e).1]; exact hb)]
      exact FrameStep.root?_drop_self _ _ _

theorem same_dropped {Z : Root → Prop} (same : SameOn Z m.store m'.store) (acts : List ActId) :
    SameOn Z (m.dropActivations acts).store (m'.dropActivations acts).store := by
  refine ⟨fun x hx => ?_, fun act name hx => ?_⟩
  · by_cases h : ∃ a ∈ acts, ∃ name, x = .binding a name
    · obtain ⟨a, ha, name, rfl⟩ := h
      rw [dropped_gone ha, dropped_gone ha]
    · have away : ∀ a ∈ acts, ∀ name, x ≠ .binding a name := fun a ha name e => h ⟨a, ha, name, e⟩
      rw [dropped_other away, dropped_other away]
      exact same.root x hx
  · rw [StrandOrigins.mem_dropAll, StrandOrigins.mem_dropAll, same.act act name hx]

end change

end SerialJoins

end Kernel
