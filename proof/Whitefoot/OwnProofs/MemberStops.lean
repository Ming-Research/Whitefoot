module

public import Whitefoot.OwnProofs.MemberQuiet
public import Whitefoot.OwnProofs.RunStops
public import Whitefoot.OwnProofs.Stops

/-!
# The run stops where the execution does

At the last machine of the path read, a strand that is stuck in the execution is
stuck in the run for the same reason and at the same site (`Ordered.stops`), so
the exclusions proved of a run's stops are exclusions of the execution's. A
member's empty return is never stuck: its frame waits for nothing, and its
bindings hold nothing whose release does work (`MemberQuiet.lean`).
-/

@[expose] public section


namespace Kernel.InOrder

open _root_.Kernel.InOrder.Numbering

section
variable {D Q : Type} [Code D Q] {code : D} {env : Env} {u : Machine Q} {s : StrandId} {t : Strand Q}

private theorem site_pending {p : Pending} {rest : List Pending} (found : u.strand? s = some t)
    (work : t.pending = p :: rest) : siteAt code u s = match p with
      | .release .. => some .release
      | .endOfLife .. => some .endOfLife
      | .drop _ => if t.frames.isEmpty then some .discardedDrop else some .tailDrop := by
  cases p <;> simp only [siteAt, found, work]

private theorem site_joining {ids cells next} (found : u.strand? s = some t) (empty : t.pending = [])
    (md : t.mode = .joining ids cells next) :
    siteAt code u s = if cells.isEmpty then some .joinedResult else some .reduction := by
  simp only [siteAt, found, empty, md]

private theorem site_host {k dest writes next produced} (found : u.strand? s = some t) (empty : t.pending = [])
    (md : t.mode = .host k dest writes next produced) : siteAt code u s = some .hostResume := by
  simp only [siteAt, found, empty, md]

private theorem site_atomic {o h seen next} (found : u.strand? s = some t) (empty : t.pending = [])
    (md : t.mode = .atomic o h seen next) : siteAt code u s = some .guard := by
  simp only [siteAt, found, empty, md]

private theorem site_bare (found : u.strand? s = some t) (empty : t.pending = []) (md : t.mode = .run)
    (frames : t.frames = []) : siteAt code u s = none := by
  simp only [siteAt, found, empty, md, frames]

private theorem site_row {f : Frame Q} {rest : List (Frame Q)} (found : u.strand? s = some t)
    (empty : t.pending = []) (md : t.mode = .run) (frames : t.frames = f :: rest) :
    siteAt code u s = match execRow t.reach (Code.rowAt code f.point f.act) u.store [] with
      | .stuck _ => some .row
      | .ok _ _ ctl => controlSite ctl := by
  simp only [siteAt, found, empty, md, frames]
  cases execRow t.reach (Code.rowAt code f.point f.act) u.store [] <;> rfl

private theorem row_bare (frames : t.frames = []) :
    rowStep code env u t = .stop (.stuck "a strand with no activation") := by
  simp only [rowStep, frames]

omit [Code D Q] in
/-- A launch is defined. -/
private theorem launch_moves {f : Frame Q} {rest : List (Frame Q)} {ms cells next accs eff} :
    ∃ v e, applyControl env u t f rest (.overlap ms cells next) accs eff = .next v e := by
  unfold applyControl
  dsimp only
  split <;> exact ⟨_, _, rfl⟩

end

/-- The site of a control is that of the control it is read as. -/
theorem control_site {P : Type} {pt : P} {x : Option (ActId × List (Frame P))} {ctl : Control P} :
    controlSite (control pt x ctl) = controlSite ctl := by
  cases ctl with
  | overlap ms =>
    cases ms with
    | nil => rfl
    | cons y ys => cases y; rfl
  | _ => rfl

variable {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty] {R : Realized C P Ty} {sizes : Extra}
  {last : Machine P}

local notation "view" => project (ofExtra sizes) R.nodeOf
local notation "mapped" => strand Point.own (stack R.nodeOf) (boundary sizes)
local notation "S" => inOrder R sizes last
local notation "codeV" => Program.mk R.code
local notation "envV" => environment (ofExtra sizes) R.env

/-- A member's empty return is not stuck. -/
theorem Ordered.end_moves (h : Ordered R sizes last)
    (quiet : ∀ a : ActId, a.2 = 0 → (order last).home a.1 ≠ a.1 →
      (last.store.activation a).any Held.releaseWork = false)
    {st : Strand P} (found : last.strand? st.id = some st) {f below : Frame P} {tail : List (Frame P)}
    (frames : st.frames = f :: below :: tail)
    (plain_ : RowUnapplied R.code last st f (below :: tail))
    (ends : MemberControl.ends R.nodeOf f below (Code.rowAt R.code f.point f.act) = true) {why : String} :
    rowStep R.code R.env last { st with steps := st.steps + 1 } ≠ .stop (.stuck why) := by
  intro stop
  have p := h.passed_last
  have mem := List.mem_of_find?_eq_some found
  have fMem : f ∈ st.frames := by rw [frames]; exact List.mem_cons_self
  have stand := (h.stood p st mem).1
  have diff := (MemberControl.handover ends).2.2.1
  obtain ⟨first, other, _⟩ := member_above p.reach p.finish found frames diff stand
  have plain : f.dests = [] ∧ f.children = [] := by
    rw [frames] at stand
    cases stand with
    | own here => exact absurd here.symm diff
    | member _ _ ds cs => exact ⟨ds, cs⟩
  have ran : execRow st.reach (Code.rowAt R.code f.point f.act) last.store [] = .ok last.store [] (.ret []) := by
    rw [(MemberControl.handover ends).1]
    rfl
  have unchanged : last.afterRow st.id last.store [] = last := by
    unfold Machine.afterRow
    rw [List.map_nil, Machine.emit_nil]
    rfl
  have clean := quiet f.act (by rw [first]) (by
    rw [first]
    show (order last).home f.origin ≠ f.origin
    rw [home_frame p.reach p.finish found fMem]
    exact other.symm)
  rw [← held_member p.reach found fMem first other] at clean
  have row := row_control (env := R.env) (m := last) (st := { st with steps := st.steps + 1 }) frames (.inr plain_) ran
  rw [row] at stop
  change applyControl R.env (last.afterRow st.id last.store []) _ f (below :: tail) (.ret []) _ _ = _ at stop
  rw [unchanged] at stop
  simp [applyControl, plain.1, plain.2, clean, writePairs] at stop

/-- A strand of the last machine that is stuck in the execution is stuck in the
run, for the same reason and at the same site. -/
theorem Ordered.stops (h : Ordered R sizes last)
    (quiet : ∀ a : ActId, a.2 = 0 → (order last).home a.1 ≠ a.1 →
      (last.store.activation a).any Held.releaseWork = false)
    {st : Strand P} (found : last.strand? st.id = some st) (size : sizes st.id st.steps = 0) {why : String}
    (stop : stepStrand R.code R.env last st.id = .stop (.stuck why)) :
    stepStrand (S).code (S).env (view last) st.id = .stop (.stuck why) ∧
      siteAt (S).code (view last) st.id = siteAt R.code last st.id := by
  obtain ⟨live, x, there, active, room⟩ := Stops.stuck_at stop
  obtain rfl := Option.some.inj (found.symm.trans there)
  have p := h.passed_last
  have mem := List.mem_of_find?_eq_some found
  have look : (view last).strand? st.id = some (mapped st) := by
    unfold project
    rw [lookup, found]
    rfl
  have live' : (view last).ended = none := live
  have active' : (mapped st).completed = false := active
  have room' : (view last).exhausted envV = false := (exhausted_project _ _ _ _).trans room
  have next_ : Numbering.boundary sizes st.id st.steps + 1 = Numbering.boundary sizes st.id (st.steps + 1) := by
    show _ = Numbering.boundary sizes st.id st.steps + 1 + sizes st.id st.steps
    rw [size]
  cases work : st.pending with
  | cons q rest =>
    have work' : (mapped st).pending = q :: rest := work
    have tick : { mapped st with steps := (mapped st).steps + 1, pending := rest } =
        strand Point.own (stack R.nodeOf) (ofExtra sizes).number
          { st with steps := st.steps + 1, pending := rest } :=
      congrArg (fun k => { mapped st with steps := k, pending := rest }) next_
    have here := (stepStrand_pending live found active room work).symm.trans stop
    refine ⟨?_, ?_⟩
    · exact (stepStrand_pending (c := codeV) (env := envV) live' look active' room' work').trans
        ((congrArg (fun t => pendingStep (view last) t q) tick).trans
          ((project_pending (ofExtra sizes) R.nodeOf last { st with steps := st.steps + 1, pending := rest } q).trans
            (congrArg (projectStep (ofExtra sizes) R.nodeOf) here)))
    · refine (site_pending (code := codeV) look work').trans (Eq.trans ?_ (site_pending found work).symm)
      cases q with
      | drop a =>
        have empty : (mapped st).frames.isEmpty = st.frames.isEmpty := stack_empty R.nodeOf st.frames
        simp only [empty]
      | _ => rfl
  | nil =>
    have work' : (mapped st).pending = [] := work
    have tick : { mapped st with steps := (mapped st).steps + 1 } =
        strand Point.own (stack R.nodeOf) (ofExtra sizes).number { st with steps := st.steps + 1 } :=
      congrArg (fun k => { mapped st with steps := k }) next_
    have waits : WaitsInFrame st :=
      (h.stood p).waits mem (joins_plain h.rows p.reach p.finish h.limit st mem)
    unfold WaitsInFrame at waits
    cases md : st.mode with
    | run =>
      have md' : (mapped st).mode = .run := by
        change mode Point.own st.mode = _
        rw [md]
        rfl
      have here := (running_at live found active room work md).symm.trans stop
      have goes {r : StrandStep (Point P)} (row : rowStep codeV envV (view last)
          (strand Point.own (stack R.nodeOf) (ofExtra sizes).number { st with steps := st.steps + 1 }) = r) :
          stepStrand (S).code (S).env (view last) st.id = r :=
        (running_at (code := codeV) (env := envV) live' look active' room' work' md').trans
          ((congrArg (rowStep codeV envV (view last)) tick).trans row)
      cases frames : st.frames with
      | nil =>
        have none_ : (mapped st).frames = [] := congrArg (stack R.nodeOf) frames
        cases here.symm.trans (row_bare (t := { st with steps := st.steps + 1 }) frames)
        exact ⟨goes (row_bare none_),
          (site_bare (code := codeV) look work' md' none_).trans (site_bare found work md frames).symm⟩
      | cons f rest =>
        have running : RunningFrame R.code R.env last st.id st f := ⟨p.reach, live, found, work, md, rest, frames⟩
        have exposed : speaks R.nodeOf f rest ∧
            ∀ store events ctl, R.result last st f = .ok store events ctl →
              (∀ ms cells next, ctl ≠ .overlap ms cells next) → SingleControl R.nodeOf f rest ctl := by
          obtain ⟨plain_, turn⟩ := h.rows last p.reach p.finish h.limit st.id st f rest running frames
          rcases turn with
            ⟨fn, j, c, a, node, atNode, _, ok⟩ | ⟨below, tail, rfl, ends⟩ | lib
          · refine ⟨h.speaks_at p running frames (by rw [atNode]; simp), ?_⟩
            intro store events ctl ran single
            rw [ran] at ok
            obtain ⟨seen, read, _⟩ := checked_control ok
            exact SingleControl.of_read read single
          · exact (h.end_moves quiet found frames plain_ ends here).elim
          · exact ⟨.inl lib.own, fun _ _ _ ran single =>
              SingleControl.of_supplied lib.own (lib.ends ran).1 single⟩
        have plain_ := (h.rows last p.reach p.finish h.limit st.id st f rest running frames).1
        obtain ⟨top, checked⟩ := exposed
        obtain ⟨g, gs, _, k⟩ := h.view_faces p running frames top
        have res : execRow (mapped st).reach (Code.rowAt codeV g.point g.act) (view last).store [] =
            InOrder.result (control f.point (saved R.nodeOf f rest))
              (execRow st.reach (Code.rowAt R.code f.point f.act) last.store []) := k.result_eq (last := last)
        refine ⟨?_, ?_⟩
        · cases ran : R.result last st f with
          | stuck w =>
            cases here.symm.trans (stuck_at (t := { st with steps := st.steps + 1 }) frames ran)
            have ran' : execRow st.reach (Code.rowAt R.code f.point f.act) last.store [] = .stuck why := ran
            rw [ran'] at res
            exact goes (stuck_at (f := g) (rest := gs) k.reads res)
          | ok store evs ctl =>
            have row := row_control (env := R.env) (st := { st with steps := st.steps + 1 }) frames (.inr plain_) ran
            have here := row.symm.trans here
            obtain ⟨entry, continues⟩ := h.points last p.reach p.finish h.limit st.id st f rest running frames store evs ctl ran
            by_cases group : ∃ ms cells next, ctl = .overlap ms cells next
            · obtain ⟨ms, cells, next, rfl⟩ := group
              obtain ⟨v, e, moves⟩ := launch_moves (env := R.env) (u := last.afterRow st.id store evs)
                (t := { st with steps := st.steps + 1 }) (f := f) (rest := rest) (ms := ms) (cells := cells)
                (next := next) (accs := RowEvent.accesses evs)
                (eff := ((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared)
              cases moves.symm.trans here
            · have single : ∀ ms cells next, ctl ≠ .overlap ms cells next :=
                fun ms cells next eq => group ⟨ms, cells, next, eq⟩
              obtain ⟨g', gs', shape, _, _, projected⟩ := projected_control (ofExtra sizes) R.nodeOf R.env
                (st := { st with steps := st.steps + 1 }) frames plain_ top ran
              have same := same_checked (ofExtra sizes) R.nodeOf R.env (last.afterRow st.id store evs)
                { st with steps := st.steps + 1 } f rest (RowEvent.accesses evs)
                (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared)
                top (checked store evs ctl ran single) entry continues g' gs' ((congrArg (stack R.nodeOf) frames).symm.trans shape)
              exact goes (projected.trans (same.trans (congrArg (projectStep (ofExtra sizes) R.nodeOf) here)))
        · refine (site_row (code := codeV) look work' md' k.reads).trans
            (Eq.trans ?_ (site_row found work md frames).symm)
          rw [res]
          cases execRow st.reach (Code.rowAt R.code f.point f.act) last.store [] with
          | stuck => rfl
          | ok => exact control_site
    | joining ids cells next =>
      rw [md] at waits
      obtain ⟨rfl, plain⟩ := waits
      have md' : (mapped st).mode = .joining ids [] (.own next) := by
        change mode Point.own st.mode = _
        rw [md]
        rfl
      have here := (join_at live found active room work md).symm.trans stop
      exact ⟨(join_at (code := codeV) (env := envV) live' look active' room' work' md').trans
          ((congrArg (fun t => joinAt (view last) st.id t ids (.own next)) tick).trans
            ((project_join (ofExtra sizes) R.nodeOf last { st with steps := st.steps + 1 } ids next plain).trans
              (congrArg (projectStep (ofExtra sizes) R.nodeOf) here))),
        (site_joining (code := codeV) look work' md').trans (site_joining found work md).symm⟩
    | host k dest writes next produced =>
      rw [md] at waits
      have md' : (mapped st).mode = .host k dest writes (.own next) produced := by
        change mode Point.own st.mode = _
        rw [md]
        rfl
      have here := (host_at live found active room work md).symm.trans stop
      exact ⟨(host_at (code := codeV) (env := envV) live' look active' room' work' md').trans
          ((congrArg (fun t => resumeAt (view last) st.id t k dest (.own next) produced) tick).trans
            ((project_resume (ofExtra sizes) R.nodeOf last { st with steps := st.steps + 1 } k dest next produced waits).trans
              (congrArg (projectStep (ofExtra sizes) R.nodeOf) here))),
        (site_host (code := codeV) look work' md').trans (site_host found work md).symm⟩
    | atomic o a seen next =>
      rw [md] at waits
      have md' : (mapped st).mode = .atomic o a seen (.own next) := by
        change mode Point.own st.mode = _
        rw [md]
        rfl
      have here := (atomic_at live found active room work md).symm.trans stop
      exact ⟨(atomic_at (code := codeV) (env := envV) live' look active' room' work' md').trans
          ((congrArg (fun t => atomicStep (view last) t o a seen (.own next)) tick).trans
            ((project_atomic (ofExtra sizes) R.nodeOf last { st with steps := st.steps + 1 } o a seen next waits).trans
              (congrArg (projectStep (ofExtra sizes) R.nodeOf) here))),
        (site_atomic (code := codeV) look work' md').trans (site_atomic found work md).symm⟩

end Kernel.InOrder
