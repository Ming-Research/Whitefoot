module

public import Whitefoot.ConcurrencyProof.MemberLineage.Ordinary

/-! # The row of a running strand

The machine increments the step count before evaluating a row. The
source premises and launch records refer to the strand before that
increment. A waiting control would contradict the view that permitted
this strand's own launch.
-/

@[expose] public section


namespace Kernel.Lineage

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {last m n u : Machine P}
  {st : Strand P} {f : Frame P} {fs : List (Frame P)} {ctl : Control P}
  {J : Judges Q} {V : Views Q} {den : Denotes Q} {T : CellDomain}

def running (st : Strand P) : Strand P :=
  { st with steps := st.steps + 1, mode := .run, pending := [] }

structure Executing (c : C) (env : Env) (last m n u : Machine P) (st : Strand P)
    (f : Frame P) (fs : List (Frame P)) (ctl : Control P) : Prop where
  turn : Turn c env last m n st
  frames : st.frames = f :: fs
  pending : st.pending = []
  quiet : Quiet Any st.origin [] m u
  operands : Operands env m f.origin ctl
  waits : ctl.waits = true → st.member = false
  launch : ∀ entries cells next, ctl = .overlap entries cells next →
    env.overlap f.origin (m.counts f.origin).sites = true →
    ∃ store, (⟨m, st, f, entries, cells, next, store, n⟩ : MemberSite P).Occurs c env last

theorem Executing.origin (r : Executing c env last m n u st f fs ctl) : st.origin = f.origin := by
  rw [Strand.origin, r.frames]

theorem Executing.stack (r : Executing c env last m n u st f fs ctl) :
    Stack m st.id (f :: fs) := by
  rw [← r.frames]
  exact r.turn.ok.stack

theorem Executing.safe (r : Executing c env last m n u st f fs ctl) :
    Redirects f.origin st.reach.redirect := by
  rw [← r.origin]
  exact r.turn.ok.safe

theorem Executing.target (r : Executing c env last m n u st f fs ctl) (p : Place)
    (hp : p ∈ ctl.places) : Local st.origin (st.reached p) := by
  rw [r.origin]
  exact (r.operands.places p hp).redirect r.safe

theorem Executing.go (r : Executing c env last m n u st f fs ctl) (pt : P) :
    Edit m st { running st with frames := { f with point := pt } :: fs } :=
  Edit.go (ps := []) r.turn.ok r.frames pt (by simp [Queue])

theorem State.contextOfWaitingRows (h : State c env last m) (get : m.strand? st.id = some st)
    (live : st.completed = false) (path : PassesThrough c env last m)
    (fit : LaunchesFitIn c J V den env last) (waits : WaitingRowsIn c V env last) (permitted : PermittedChoice J V env)
    (mode : st.mode = .run) (pending : st.pending = []) (frames : st.frames = f :: fs)
    {store : Store} {evs : List RowEvent}
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl)
    (wait : ctl.waits = true) : st.member = false := by
  cases member : st.member with
  | false => rfl
  | true =>
    obtain ⟨key, tk⟩ := h.marked _ get member
    obtain ⟨b, occurs, starts, _⟩ := h.launch _ get live _ tk
    have sub := ((h.get get).stack.frame f (by rw [frames]; exact List.mem_cons_self)).owner.under
    have barred := waits m st f fs store evs ctl st.id key path
      (List.mem_of_find?_eq_some get) mode pending frames row wait tk.1 sub
    obtain ⟨origin, site, _, index, _⟩ := starts
    have ok := MemberSite.unbarredOfFit occurs fit permitted index
    rw [site, origin] at barred
    simp [Member.barred, barred] at ok

theorem State.contextOfWait (h : State c env last m) (get : m.strand? st.id = some st)
    (live : st.completed = false) (path : PassesThrough c env last m)
    (sites : SitesFaithfulIn c J V den env last) (permitted : PermittedChoice J V env)
    (mode : st.mode = .run) (pending : st.pending = []) (frames : st.frames = f :: fs)
    {store : Store} {evs : List RowEvent}
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl)
    (wait : ctl.waits = true) : st.member = false :=
  h.contextOfWaitingRows get live path sites.1 sites.2.1 permitted mode pending frames row wait

theorem Turn.contextOfWait (d : Turn c env last m n st) (sites : SitesFaithfulIn c J V den env last)
    (permitted : PermittedChoice J V env)
    (mode : st.mode = .run) (pending : st.pending = []) (frames : st.frames = f :: fs)
    {store : Store} {evs : List RowEvent}
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl)
    (wait : ctl.waits = true) : st.member = false :=
  d.state.contextOfWait d.get d.live d.path sites permitted mode pending frames row wait

-- spec PAR-1 dc35131b6545d3cd
/-- A taken member's self-tail transfer is not from its first frame: the
transfer's owed drop is of the activation it leaves, so the member's first
activation `(y, 0)`, whose bindings hold the copies of the cells it
accumulates [WAIT-2], is never queued to be dropped before the join. The
member's view has no row that leaves it, since it permitted the launch, and
`StepsFaithful.firstFrame` makes a first-frame transfer one. -/
theorem Turn.firstFrameKept (d : Turn c env last m n st) (facts : MemberFacts c env J V den T last)
    (mode : st.mode = .run) (pending : st.pending = []) (frames : st.frames = f :: fs)
    {store : Store} {evs : List RowEvent}
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl)
    (tail : ctl.isTail = true) (member : st.member = true) : f.act ≠ (st.id, 0) := by
  intro hfirst
  obtain ⟨key, tk⟩ := d.state.marked _ d.get member
  obtain ⟨b, occurs, starts, _⟩ := d.state.launch _ d.get d.live _ tk
  have leaves := facts.faithful.firstFrame m st f fs store evs ctl st.id key d.path
    (List.mem_of_find?_eq_some d.get) mode pending frames row tail tk.1 hfirst
  obtain ⟨origin, site, _, index, _⟩ := starts
  have ok := MemberSite.unbarred occurs facts.faithful.sites facts.permitted index
  rw [site, origin] at leaves
  simp [Member.barred, leaves] at ok

/-- Each case of applyControl sees the same pre-row strand and the
accesses emitted by the successful row. -/
def Controls (c : C) (env : Env) (last : Machine P)
    (outcome : Machine P → Machine P → Strand P → Prop) : Prop :=
  ∀ m n u st f fs ctl accs eff (b : Option WindowBoundary), Executing c env last m n u st f fs ctl →
    Yields n (applyControl env u (windowStrand (running st) fs ctl b) f fs ctl accs eff) →
      outcome m n st

variable {outcome : Machine P → Machine P → Strand P → Prop}

theorem Turn.rowWithWait (d : Turn c env last m n st) (localRows : RowsStayLocalIn c env last)
    (waits : ∀ f fs, st.frames = f :: fs → ∀ store evs ctl,
      execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl →
      ctl.waits = true → st.member = false)
    (controls : Controls c env last outcome) (mode : st.mode = .run) (pending : st.pending = [])
    (run : Yields n (rowStep c env m { st with steps := st.steps + 1 })) :
    outcome m n st := by
  obtain ⟨f, fs, frames⟩ := d.ok.running d.live pending
  have current : { st with steps := st.steps + 1 } = running st := by
    unfold running
    rw [← mode, ← pending]
  have currentFrames : (running st).frames = f :: fs := frames
  rw [current, rowStep, currentFrames] at run
  dsimp only at run
  split at run
  · cases run
  · rename_i store evs control row
    have src := localRows.1 m st f fs store evs control (d.taken mode)
      (List.mem_of_find?_eq_some d.get) mode pending frames row
    have act := (d.ok.stack.frame f (by rw [frames]; exact List.mem_cons_self)).origin
    have origin : st.origin = f.origin := by rw [Strand.origin, frames]
    have safe := d.ok.safe
    rw [origin] at safe
    let b := windowBoundary c m.store store (running st) f fs control
    obtain ⟨ops, q⟩ := rowQuiet (N := Any) (rowStamp c m store (running st) f fs control) d.state.roots act safe row src
    rw [← origin] at q
    refine controls m n _ st f fs control _ _ b
      ⟨d, frames, pending, q, ops, waits f fs frames store evs control row, ?_⟩ run
    intro entries cells next eq take
    subst control
    exact ⟨store, d.before, d.get, mode, pending, ⟨fs, frames⟩, ⟨evs, row⟩, take, d.rowRun mode, d.after⟩

theorem Turn.rowOfWaitingRows (d : Turn c env last m n st) (localRows : RowsStayLocalIn c env last)
    (fit : LaunchesFitIn c J V den env last) (waits : WaitingRowsIn c V env last) (permitted : PermittedChoice J V env)
    (controls : Controls c env last outcome) (mode : st.mode = .run) (pending : st.pending = [])
    (run : Yields n (rowStep c env m { st with steps := st.steps + 1 })) :
    outcome m n st :=
  d.rowWithWait localRows
    (fun _ _ frames _ _ _ row =>
      d.state.contextOfWaitingRows d.get d.live d.path fit waits permitted mode pending frames row)
    controls mode pending run

theorem Turn.row (d : Turn c env last m n st) (localRows : RowsStayLocalIn c env last)
    (sites : SitesFaithfulIn c J V den env last) (permitted : PermittedChoice J V env)
    (controls : Controls c env last outcome) (mode : st.mode = .run) (pending : st.pending = [])
    (run : Yields n (rowStep c env m { st with steps := st.steps + 1 })) :
    outcome m n st :=
  d.rowOfWaitingRows localRows sites.1 sites.2.1 permitted controls mode pending run

end Kernel.Lineage
