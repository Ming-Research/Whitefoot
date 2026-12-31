module

public import Whitefoot.OwnProofs.MemberMachines
public import Whitefoot.OwnProofs.Strands
public import Whitefoot.StopStatements
public import Whitefoot.ConcurrencyProof.FrameSample
public import Whitefoot.ConcurrencyProof.JoinLaunch
public import Whitefoot.ConcurrencyProof.StrandOrigins
public import Whitefoot.MemberKinds

/-!
# A checked launch in an execution

The membership record decides which side of the first taken launch the
successor is on. In order, the machine installs exactly the frames of
the checked chain. The projection retains the first call and the
starter's destinations, with the rest of the chain behind the call.
-/

@[expose] public section


namespace Kernel.InOrder

variable {C P Ty : Type} {m n : Machine P} {t : Strand P} {f : Frame P} {fs : List (Frame P)}
  {store : Store} {evs : List RowEvent} {next : P} {cells : List Cell} {es : Launch.Entries P}

private theorem record_choice (o : StrandId) (site : Nat) (taken : Bool) (d k len : Nat) :
    ∀ x ∈ Launch.records o site taken d k len, x.2.taken = taken := by
  induction len generalizing d k with
  | zero => simp [Launch.records]
  | succ len ih =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl | tail
    · rfl
    · exact ih _ _ x tail

private theorem members_after {extra : Launch.Args} {parent : Strand P} {born : List (Strand P)}
    {taken : Bool} {o : StrandId} (step : Launch.Launched m n t o taken es extra store evs parent born)
    (nonempty : es.isEmpty = false) : NoneTaken n ↔ NoneTaken m ∧ taken = false := by
  obtain ⟨u, batch, _, members, _⟩ := step.batch
  have kept : (Launch.prepare m t.id o store evs).members = m.members :=
    FrameSample.afterRow_members m t.id store evs
  unfold NoneTaken
  rw [members, batch.members, kept]
  constructor
  · intro all
    refine ⟨fun x mem => all x (List.mem_append_left _ mem), ?_⟩
    have pos : 0 < es.length := by
      cases es with
      | nil => cases nonempty
      | cons => exact Nat.zero_lt_succ _
    have first := List.mem_of_getElem? (Launch.recordAt o (m.counts o).sites taken
      ((Launch.prepare m t.id o store evs).counts o).started 0 es.length 0 pos)
    exact all _ (List.mem_append_right _ first)
  · rintro ⟨earlier, rfl⟩ x mem
    rcases List.mem_append.mp mem with old | new
    · exact earlier x old
    · exact record_choice _ _ _ _ _ _ x new

/-- The indices used when reconstructing a launch from its step are
the same ones assigned by the machine's recursive member installation. -/
private theorem column_frames (m : Machine P) (o : StrandId) (site i : Nat) (ms : Launch.Entries P) :
    Launch.column (Launch.childFrame o) (m.counts o).started ms = (inOrderMembers m o site i ms).2 := by
  induction ms generalizing m i with
  | nil => rfl
  | cons e ms ih =>
    obtain ⟨p, args⟩ := e
    rw [inOrderMembers_cons, Launch.column]
    have tail := ih (inOrderNext m o site i args) (i + 1)
    simp only [inOrderNext, StepWalk.counts_setCounts] at tail
    exact congrArg (List.cons (Launch.childFrame o (m.counts o).started (p, args))) tail

variable [Code C P] {c : C} {env : Env}

/-- A nonempty launch is a boundary of the proved prefix precisely
when the environment takes the permission and no earlier site was taken. -/
theorem launch_choice (row : Launch.Running c env m t f fs store evs (.overlap es cells next))
    (step : stepBy c env m t.id = some n) (nonempty : es.isEmpty = false) :
    NoneTaken n ↔ NoneTaken m ∧ env.overlap f.origin (m.counts f.origin).sites = false := by
  cases choice : env.overlap f.origin (m.counts f.origin).sites with
  | false => exact members_after (Launch.orderedExact row choice step) nonempty
  | true => exact members_after (Launch.takenExact row choice step) nonempty

variable [PointReading P] {nodes : NodeMap P Ty} {b : Body Ty} {fn : Nat} {prev : Node Ty}

/-- The shape and storage claims of a checked launch on the strand
that reached it. No assumption on the environment's choice is needed. -/
theorem installed (reach : Reaches c env (Machine.start c) m)
    (row : Launch.Running c env m t f fs store evs (.overlap es cells next))
    (check : MemberControl.launch m.store b fn nodes f (m.counts f.origin).started prev es next = true)
    (step : stepBy c env m t.id = some n) (ordered : NoneTaken n) :
    Launch.Installed m n f.origin false es [] store ∧
      ∃ queue, MemberControl.Queued b fn nodes f next prev queue ∧
        n.strand? t.id = some { Launch.tick t with frames := queue ++ fs } ∧
        (queue.map Frame.act).Nodup := by
  simp only [MemberControl.launch, Bool.and_eq_true, Bool.not_eq_true'] at check
  have choice := ((launch_choice row step check.1.2).mp ordered).2
  obtain ⟨bound, found⟩ := Launch.orderedLaunch (Launch.reachedValid reach) row choice step
  let queue := (inOrderMembers m f.origin (m.counts f.origin).sites 0 es).2 ++ [{ f with point := next }]
  have after : n.strand? t.id = some { Launch.tick t with frames := queue ++ fs } := by
    rw [column_frames m f.origin (m.counts f.origin).sites 0 es] at found
    simpa only [queue, List.append_assoc, List.cons_append, List.nil_append] using found
  have path := reach.tail (s := .strand t.id) step
  have distinct := (StrandOrigins.everyone path _ _ after).nodup
  change ((queue ++ fs).map Frame.act ++ StrandOrigins.dropsOf t.pending).Nodup at distinct
  rw [List.map_append] at distinct
  exact ⟨bound, queue, MemberControl.queued (site := (m.counts f.origin).sites) es m 0 prev check.2, after,
    (List.nodup_append.mp (List.nodup_append.mp distinct).1).1⟩

/-- The stack of the projected machine at the end of the launch. The
whole suspended chain, including the continuation, can be recovered. -/
theorem launched_stack (clock : Numbering) (reach : Reaches c env (Machine.start c) m)
    (row : Launch.Running c env m t f fs store evs (.overlap es cells next))
    (check : MemberControl.launch m.store b fn nodes f (m.counts f.origin).started prev es next = true)
    (step : stepBy c env m t.id = some n) (ordered : NoneTaken n) :
    ∃ (st : Strand (Point P)) (g : Frame (Point P)),
      (project clock nodes n).strand? t.id = some st ∧ st.frames = g :: stack nodes fs ∧
      g.act = f.act ∧ g.dests = f.dests ∧ g.children = f.children ∧
      MemberControl.Queued b fn nodes f next prev (expand g) := by
  obtain ⟨_, queue, chain, found, distinct⟩ := installed reach row check step ordered
  obtain ⟨g, frames, act, dests, children, saved⟩ := queued_stack chain distinct fs
  unfold project
  rw [lookup, found, Option.map_some]
  exact ⟨_, g, rfl, frames, act, dests, children, saved.symm ▸ chain⟩

/-- At a real boundary the projection changes the point of a join,
but never its cells. A realized in-order run can wait on children
started by the program, and such a join has no reduction cells. -/
theorem join_cells [DecidableEq Ty] {R : SeqRun (Program C) (Point P) Ty} {clock : Numbering}
    (real : R.realizes) (at_ : R.At (project clock nodes m))
    {s : StrandId} {ids : List StrandId} (found : m.strand? s = some t)
    (joining : t.mode = .joining ids cells next) : cells = [] := by
  have look : (project clock nodes m).strand? s =
      some (strand Point.own (stack nodes) clock.number t) := by
    rw [project, lookup, found, Option.map_some]
  have shape := (reached_strands real at_).2.2 _ (List.mem_of_find?_eq_some look)
  have joined : (strand Point.own (stack nodes) clock.number t).mode =
      .joining ids cells (.own next) := by
    change mode Point.own t.mode = _
    simp only [joining, mode]
  rcases shape.mode with run | ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, h, _⟩ | host
  · cases joined.symm.trans run
  · exact (Mode.joining.inj (joined.symm.trans h)).2.1
  · cases joined.symm.trans h
  · obtain ⟨_, _, _, _, _, _, _, h⟩ := host
    cases joined.symm.trans h

/-- In particular the reduction stop cannot be the site of an
undefined write at any such boundary. #2118 handles taken launches. -/
theorem no_reduction [DecidableEq Ty] {R : SeqRun (Program C) (Point P) Ty} {clock : Numbering}
    (real : R.realizes) (at_ : R.At (project clock nodes m)) (s : StrandId) :
    siteAt c m s ≠ some .reduction := by
  have ordinary (ctl : Control P) : controlSite ctl ≠ some .reduction := by
    cases ctl <;> simp [controlSite]
  intro hit
  cases found : m.strand? s with
  | none => simp [siteAt, found] at hit
  | some st =>
    simp only [siteAt, found] at hit
    cases hp : st.pending with
    | cons p ps =>
      simp only [hp] at hit
      cases p with
      | release | endOfLife => cases hit
      | drop => dsimp only at hit; split at hit <;> cases hit
    | nil =>
      simp only [hp] at hit
      cases md : st.mode with
      | joining ids cs pt => simp [md, join_cells real at_ found md] at hit
      | run =>
        cases top : st.frames with
        | nil => simp [md, top] at hit
        | cons g gs =>
          simp only [md, top] at hit
          cases row : execRow st.reach (Code.rowAt c g.point g.act) m.store [] with
          | stuck => simp [row] at hit
          | ok _ _ ctl => exact ordinary ctl (by simpa only [row] using hit)
      | host | atomic => simp [md] at hit

end Kernel.InOrder
