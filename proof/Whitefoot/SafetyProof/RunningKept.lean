module

public import Whitefoot.ConcurrencyProof.FrameSites
public import Whitefoot.OwnProofs.NamedModes
public import Whitefoot.SafetyProof.WaitingPoints

/-!
# An ordinary turn leaves the same members running

The members running are read off the stacks: each frame that stands in a member,
with its activation. A step changes them only where it launches members or hands
one back. A row's control that goes on in the member its frame stands in, enters
only code outside every member, and returns or transfers only from such code
leaves them as they are (`running_row`), and so does a step that runs no row
(`running_owed`, `running_waited`). The names a boundary reads are then the same before and after
the turn.
-/

@[expose] public section


namespace Kernel.RunningKept

open DescribeProof.MemberStacks

variable {m u v : Machine SourcePt} {x y : Strand SourcePt} {f : Frame SourcePt}
  {callers : List (Frame SourcePt)} {env : Env} {ctl : Control SourcePt}

private theorem same_strands (same : u.strands = m.strands) : u.running = m.running := by
  unfold Machine.running
  rw [same]

/-- One strand's record replaced by one with the same members on its stack. -/
theorem replaced (nd : (m.strands.map (·.id)).Nodup) (mem : x ∈ m.strands)
    (strands : u.strands = Strands.setL m.strands y) (id : y.id = x.id)
    (same : runningMembers y.frames = runningMembers x.frames) :
    u.running = m.running := by
  unfold Machine.running
  rw [strands]
  simp only [Strands.setL, List.flatMap_def, List.map_map]
  refine congrArg List.flatten (List.map_congr_left fun z hz => ?_)
  by_cases eq : z.id = y.id
  · have zx : z = x := SerialSites.nodup_inj nd z hz x mem (eq.trans id)
    subst zx
    simp only [Function.comp_apply, eq, beq_self_eq_true, ↓reduceIte, same]
  · simp only [Function.comp_apply, beq_eq_false_iff_ne.mpr eq, Bool.false_eq_true, ↓reduceIte]

/-- What a control asks so that no member begins to run or stops: it goes on in
the member of the frame that ran it, enters code outside every member, and
leaves the activation only from such code. -/
structure Keeps (f : Frame SourcePt) (ctl : Control SourcePt) : Prop where
  goes : ∀ q ∈ ctl.continuations, q.inside = f.point.inside
  enters : ∀ e ∈ ctl.entries, e.inside = none
  leaves : ∀ results, ctl = .ret results → f.point.inside = none
  transfers : ∀ e args rel, ctl = .tail e args rel → f.point.inside = none
  launches : ∀ ms cells next, ctl ≠ .overlap ms cells next

private theorem top {q : SourcePt} (same : q.inside = f.point.inside) (children : List StrandId) :
    runningMembers ({ f with point := q, children } :: callers) = runningMembers (f :: callers) := by
  simp only [runningMembers, same]

private theorem bare {g : Frame SourcePt} (none_ : g.point.inside = none) :
    runningMembers (g :: callers) = runningMembers callers := by
  simp only [runningMembers, none_]

/-- A control that keeps the members leaves the machine with the same ones. -/
theorem running_control (nd : (m.strands.map (·.id)).Nodup) (inv : FrameStep.Inv m) (mem : x ∈ m.strands)
    (same : u.strands = m.strands) (counts : ∀ o, u.counts o = m.counts o) (id : y.id = x.id)
    (frames : x.frames = f :: callers) (frames' : y.frames = f :: callers)
    (keeps : Keeps f ctl) {accs : List Access} {eff es : List Effect}
    (ok : applyControl env u y f callers ctl accs eff = .next v es) : v.running = m.running := by
  have put : ∀ {Y : Strand SourcePt}, v.strands = Strands.setL u.strands Y → Y.id = y.id →
      runningMembers Y.frames = runningMembers (f :: callers) → v.running = m.running := by
    intro Y strands is members
    rw [same] at strands
    exact replaced nd mem strands (is.trans id) (by rw [members, frames])
  have here : ∀ {q : SourcePt}, q ∈ ctl.continuations → ∀ children,
      runningMembers ({ f with point := q, children } :: callers) = runningMembers (f :: callers) :=
    fun at_ children => top (keeps.goes _ at_) children
  cases ctl with
  | goto q =>
    simp only [applyControl] at ok
    cases ok
    exact put rfl rfl (here List.mem_cons_self f.children)
  | call e args dests q =>
    refine put (Strands.call_strands ok) rfl ?_
    exact (bare (keeps.enters e List.mem_cons_self)).trans (here List.mem_cons_self f.children)
  | ret results =>
    have none_ := keeps.leaves results rfl
    have less : runningMembers callers = runningMembers (f :: callers) := (bare none_).symm
    rcases Strands.ret_strands ok with eq | ⟨none', _, _, eq⟩ | ⟨none', _, _, eq⟩ | ⟨g, rest, stack, eq⟩
    · exact same_strands (eq.trans same)
    · refine put eq rfl ?_
      rw [none'] at less
      rw [none']
      exact less
    · refine put eq rfl ?_
      rw [none'] at less
      rw [none']
      exact less
    · refine put eq rfl ?_
      rw [stack] at less
      rw [stack]
      exact less
  | tail e args rel =>
    refine put (Strands.tail_strands ok) rfl ?_
    exact (bare (keeps.enters e List.mem_cons_self)).trans (bare (keeps.transfers e args rel rfl)).symm
  | start e args dest q walk =>
    obtain ⟨S, strands, sid, sframes, _⟩ := Strands.start_strands ok
    have plain := keeps.enters e List.mem_cons_self
    have fresh : runningMembers S.frames = [] := by
      rw [sframes]
      simp only [runningMembers, plain]
    have members := here (q := q) List.mem_cons_self (f.children ++ [S.id])
    have split : Strands.setL (u.strands ++ [S]) { y with
        frames := { f with point := q, children := f.children ++ [S.id] } :: callers } =
        Strands.setL u.strands { y with
          frames := { f with point := q, children := f.children ++ [S.id] } :: callers } ++
        Strands.setL [S] { y with
          frames := { f with point := q, children := f.children ++ [S.id] } :: callers } := by
      simp only [Strands.setL, List.map_append]
    have own : S.id ≠ y.id := by
      intro is
      have none_ := (FrameSites.fresh_absent inv (o := f.origin) (t := S.id)
        ⟨_, Nat.le_refl _, by rw [sid, counts]⟩).1
      exact List.find?_eq_none.mp none_ x mem (beq_iff_eq.mpr (id.symm.trans is.symm))
    have apart : Strands.setL [S] { y with
        frames := { f with point := q, children := f.children ++ [S.id] } :: callers } = [S] := by
      simp only [Strands.setL, List.map_cons, List.map_nil, beq_eq_false_iff_ne.mpr own, Bool.false_eq_true,
        ↓reduceIte]
    rw [split, apart] at strands
    have kept : ({ u with strands := Strands.setL u.strands { y with
        frames := { f with point := q, children := f.children ++ [S.id] } :: callers } } :
        Machine SourcePt).running = m.running :=
      replaced (y := { y with frames := { f with point := q, children := f.children ++ [S.id] } :: callers }) nd mem
        (by rw [← same]) id (by rw [frames]; exact members)
    unfold Machine.running at kept ⊢
    rw [strands, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, fresh]
    simpa using kept
  | join q => exact put (Strands.join_strands ok) rfl rfl
  | joinOne dest q =>
    obtain ⟨_, _, _, _, _, strands⟩ := Strands.joinOne_strands ok
    exact put strands rfl rfl
  | overlap ms cells q => exact absurd rfl (keeps.launches ms cells q)
  | create => exact put (Strands.ctlCreate_strands ok) rfl (here List.mem_cons_self f.children)
  | share => exact put (Strands.ctlShare_strands ok) rfl (here List.mem_cons_self f.children)
  | close =>
    obtain ⟨_, _, _, _, strands⟩ := Strands.ctlClose_strands ok
    exact put strands rfl (here List.mem_cons_self f.children)
  | scopeExit ends rel q =>
    simp only [applyControl] at ok
    split at ok
    · cases ok
      refine put (Y := { y with
        frames := { f with point := q } :: callers
        pending := y.pending ++ (rel.map fun x => (y.reached x.1, x.2)).map fun x => Pending.release x.1 x.2 })
        ?_ rfl (here List.mem_cons_self f.children)
      rw [Strands.setStrand_strands]
      split
      · rfl
      · rw [Machine.emit_strands] <;> rfl
    · cases ok
  | atomicBegin =>
    obtain ⟨_, strands⟩ := Strands.ctlAtomicBegin_strands ok
    exact put strands rfl (congrArg runningMembers frames')
  | atomicEnd =>
    obtain ⟨_, strands⟩ := Strands.ctlAtomicEnd_strands ok
    exact put strands rfl (here List.mem_cons_self f.children)
  | host =>
    obtain ⟨_, strands, _⟩ := Strands.ctlHost_strands ok
    exact put strands rfl (here List.mem_cons_self f.children)
  | input => exact put (Strands.ctlInput_strands ok) rfl (here List.mem_cons_self f.children)
  | endExecution => exact same_strands ((Strands.ctlEnd_strands ok).trans same)

section Steps

variable {b : Started SiteCode} {s : StrandId}

/-- A turn at which a strand runs a row whose control keeps the members. -/
theorem running_row (nd : (m.strands.map (·.id)).Nodup) (inv : FrameStep.Inv m) (taken : stepBy b env m s = some u)
    (found : m.strand? s = some x) (owes : x.pending = []) (runs : x.mode = .run) (frames : x.frames = f :: callers)
    {t : Store} {evs : List RowEvent}
    (row : execRow x.reach (Code.rowAt b f.point f.act) m.store [] = .ok t evs ctl) (keeps : Keeps f ctl) :
    u.running = m.running := by
  obtain ⟨v, es, raw⟩ := stepBy_next taken
  rw [ReplaySteps.commitOf taken raw]
  change v.running = m.running
  obtain ⟨live, ⟨x', look, active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl : x = x' := Option.some.inj (found.symm.trans look)
  rw [stepStrand_row live look active room owes runs] at raw
  unfold rowStep at raw
  split at raw
  · cases raw
  rename_i g gs stack
  obtain ⟨rfl, rfl⟩ := List.cons.inj (frames.symm.trans stack)
  split at raw
  · cases raw
  rename_i t' evs' ctl' row'
  cases row'.symm.trans row
  obtain ⟨M, accs, eff, windows, strands, counts, raw⟩ : ∃ (M : Machine SourcePt) (accs : List Access)
      (eff : List Effect) (windows : List (ActId × List WindowExtent)), M.strands = m.strands ∧
      (∀ o, M.counts o = m.counts o) ∧
      applyControl env M { x with steps := x.steps + 1, windows := windows } f callers ctl accs eff = .next v es :=
    ⟨_, _, _, _, by simp only [Machine.noteClaims_strands, Machine.emit_strands],
      fun o => by (rw [Strands.noteClaims_counts, StepWalk.counts_emit]) <;> rfl, raw⟩
  exact running_control (u := M) (y := { x with steps := x.steps + 1, windows := windows }) nd inv
    (List.mem_of_find?_eq_some found) strands counts rfl frames frames keeps raw

/-- A turn at which a strand takes a step it owes. -/
theorem running_owed (nd : (m.strands.map (·.id)).Nodup) (taken : stepBy b env m s = some u)
    (found : m.strand? s = some x) {q : Pending} {rest : List Pending} (owed : x.pending = q :: rest) :
    u.running = m.running := by
  obtain ⟨v, es, raw⟩ := stepBy_next taken
  rw [ReplaySteps.commitOf taken raw]
  change v.running = m.running
  obtain ⟨live, ⟨x', look, active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl : x = x' := Option.some.inj (found.symm.trans look)
  rw [stepStrand_pending live look active room owed] at raw
  have mem := List.mem_of_find?_eq_some found
  rcases ReplaySteps.pending_strands raw with ⟨_, _, _, eq⟩ | ⟨_, _, eq⟩
  · exact replaced nd mem eq rfl rfl
  · exact replaced nd mem eq rfl rfl

/-- A turn at which a strand that waits goes on, in the member its frame stands
in, or waits on. -/
theorem running_waited (nd : (m.strands.map (·.id)).Nodup) (taken : stepBy b env m s = some u)
    (found : m.strand? s = some x) (owes : x.pending = []) (frames : x.frames = f :: callers) {next : SourcePt}
    (on : x.mode.onward = some next) (near : next.inside = f.point.inside) : u.running = m.running := by
  obtain ⟨v, es, raw⟩ := stepBy_next taken
  rw [ReplaySteps.commitOf taken raw]
  change v.running = m.running
  obtain ⟨live, ⟨x', look, active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl : x = x' := Option.some.inj (found.symm.trans look)
  have mem := List.mem_of_find?_eq_some found
  have goes : ∀ {Y : Strand SourcePt}, v.strands = Strands.setL m.strands (Y.goto next) → Y.id = x.id →
      Y.frames = f :: callers → v.running = m.running := by
    intro Y strands id stack
    refine replaced nd mem strands ((StepWalk.goto_id _ _).trans id) ?_
    rw [NamedSteps.goto_cons stack, frames]
    exact top near f.children
  cases mode : x.mode with
  | run =>
    rw [mode] at on
    cases on
  | joining ids cells next' =>
    rw [mode] at on
    obtain rfl : next' = next := Option.some.inj on
    exact goes (ReplaySteps.joining_strands live look active room owes mode raw) rfl frames
  | host k dest writes next' made =>
    rw [mode] at on
    obtain rfl : next' = next := Option.some.inj on
    exact goes (ReplaySteps.resume_strands live look active room owes mode raw) rfl frames
  | atomic o header seen next' =>
    rw [mode] at on
    obtain rfl : next' = next := Option.some.inj on
    simp only [stepStrand, live, look, active, room, owes, mode, Bool.false_eq_true, ↓reduceIte] at raw
    simp only [atomicStep] at raw
    repeat' split at raw
    all_goals first
      | contradiction
      | (cases raw; exact replaced nd mem rfl rfl rfl)
      | (cases raw
         exact replaced nd mem (congrArg (fun L => Strands.setL L _) (Machine.emit_strands _ _ _)) rfl rfl)
      | (cases raw
         exact goes (congrArg (fun L => Strands.setL L _) (Machine.emit_strands _ _ _)) rfl frames)

end Steps

#print axioms running_control
#print axioms running_row
#print axioms running_owed
#print axioms running_waited

end Kernel.RunningKept
