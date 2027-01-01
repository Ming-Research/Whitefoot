module

public import Whitefoot.OwnProofs.CaptureHostEdits
public import Whitefoot.ConcurrencyProof.ReplaySteps

/-! # The row and both phases of an immediate host call -/

@[expose] public section


namespace Kernel.CaptureArrival

open HostPlaces HostSites HostWrites

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]
  {R : SeqRun C P Ty} {T : Frames P Ty} {d : RowDone C P Ty} {n : Machine P}
  {rest : List (Frame P)}

/-- Extract just the control reached by this row, before proving any
capture judgment for the edge. -/
theorem actual_control (d : RowDone C P Ty) (stack : d.st.frames = d.f :: rest)
    (step : stepBy d.R.code d.R.env d.m d.strand = some n) :
    ∃ u e, applyControl d.R.env (d.m.afterRow d.strand d.store d.events)
      { d.st with steps := d.st.steps + 1, frames := d.f :: rest } d.f rest d.ctl
      (RowEvent.accesses d.events)
      (((RowEvent.accesses d.events).filter Access.shared).map fun _ => Effect.shared) = .next u e ∧
      n = commit u e := by
  have result := d.result
  rw [d.starts] at result
  obtain ⟨u, e, control, done⟩ := ReplaySteps.rowNextOf step d.running.2.2.1
    d.running.2.2.2.1 d.running.2.2.2.2.1 stack result
  have row : ReplaySteps.rowMachine d.m d.st.id d.store d.events =
      d.m.afterRow d.strand d.store d.events :=
    congrArg (fun s => ReplaySteps.rowMachine d.m s d.store d.events)
      (ReplaySteps.foundId d.running.2.2.1)
  rw [row] at control
  refine ⟨u, e, ?_, done⟩
  rw [← stack]
  exact control

omit [Code C P] in
theorem HostEdits.append {s t u : Store} (first : HostEdits R T s t)
    (last : HostEdits R T t u) : HostEdits R T s u := by
  induction first with
  | done => exact last
  | more level place fit one _ ih => exact .more level place fit one (ih last)

private theorem complete {s : Store} {dest : Place} {writes : List Place}
    {gives : List Held} {outcome : Held} {m N M U : Machine P} {sid : StrandId} {hs : List ObjId}
    (ready : HostSites.Ready R T s dest writes gives outcome) (reach : R.Reached m) (static : T.Static R)
    (wrote : writePairs N sid hs (writes.zip gives) = .ok M) (store : N.store = s)
    (level : Level R T N [dest]) (last : lifecycleWrite M sid hs dest outcome = .ok U) :
    HostEdits R T s U.store ∧ rangesWellFormed U.store = true := by
  subst s
  have edits := host_pairs reach static ready level wrote
  obtain ⟨td, v, out, fit, after, lands⟩ := ready.produced reach static wrote rfl level
  rw [out] at last
  exact ⟨edits.append (.more after lands fit last .done),
    (write_outcome reach static after lands fit last).rests.ranges⟩

theorem host_now {name : String} {args : List Owned} {dest : Place} {writes : List Place} {p : P}
    (stack : d.st.frames = d.f :: rest) (below : d.R.SuspendedAgree d.m d.st.frames [] d.f rest)
    (ctl : d.ctl = .host name args false dest writes p)
    (step : stepBy d.R.code d.R.env d.m d.strand = some n) :
    n.strands = Strands.setL d.m.strands (wentOn d rest p) ∧
      HostEdits d.R (rowFrames d rest) d.store n.store ∧ rangesWellFormed n.store = true := by
  obtain ⟨_, _, taken⟩ := stepBy_next step
  obtain ⟨st, hit, live⟩ := (stepStrand_next_shape taken).2.1
  have equal := Option.some.inj (hit.symm.trans d.running.2.2.1)
  subst st
  obtain ⟨h⟩ := host_call d ctl
  have ready := ready_row stack below h live
  have level := level_row stack below h
  have straight : d.st.redirect = [] := (exitStackOrigins C P Ty d.R d.m d.strand d.st d.reached
    d.running.2.1 d.running.2.2.1).1
  obtain ⟨u, e, control, eq⟩ := actual_control d stack step
  rw [ctl] at control
  have still : ∀ q : Place, ({ d.st with steps := d.st.steps + 1, frames := d.f :: rest } : Strand P).reached q
      = q := Strand.reached_nil straight
  have all : writes.map ({ d.st with steps := d.st.steps + 1, frames := d.f :: rest } : Strand P).reached
      = writes := (List.map_congr_left fun q _ => still q).trans (List.map_id _)
  simp only [applyControl, still, all, Machine.afterRow_counts, Bool.false_eq_true, ↓reduceIte] at control
  split at control
  · cases control
  rename_i N₁ wrote
  split at control
  case h_2 => cases control
  rename_i N₂ last
  cases control
  have strands := (lifecycleWrite_strands last).trans ((writePairs_strands wrote).trans
    ((Machine.emit_strands _ _ _).trans (Machine.afterRow_strands _ _ _ _)))
  rw [eq]
  refine ⟨?_, complete (U := N₂) ready d.reached (static_row stack) wrote
    ((Machine.emit_store _ _ _).trans (Machine.afterRow_store _ _ _ _)) ?_ last⟩
  · change Strands.setL N₂.strands (wentOn d rest p) = _
    rw [strands]
  · refine Level.emit ?_ _ trivial
    exact Level.still level rfl level.record (fun _ => rfl) fun _ ok => ok

open CapturePrefix

/-- A row with no new stack frame converts after the last edit. Every
caller below it uses the same edits after tracking the row's accesses. -/
theorem edited_frames [PointReading P] {children : List StrandId} {p : P} {y : Strand P}
    {past future : ActId → List (Nat × Nat)} {old : ActId → Valuation}
    {origins : ActId → Holder Ty → Loc Ty → Prop}
    (accounts : ∀ act, Account d.R.toRealized d.m act (origins act) (past act) (old act))
    (values : ∀ g ∈ d.st.frames, d.R.val d.m g = old g.act)
    (free : d.R.toRealized.MemberFree)
    (before : Reaches d.R.code d.R.env (Machine.start d.R.code) d.m)
    (after : Reaches d.R.code d.R.env (Machine.start d.R.code) n)
    (step : d.R.Goes d.m (.strand d.strand) n)
    (stack : d.st.frames = d.f :: rest) (found : n.strand? d.strand = some y)
    (frames : y.frames = { d.f with point := p, children := children } :: rest)
    (goes : Strands.EdgeTo d.R.nodeOf d.fn d.node p) (leaves : GoesOn d.ctl p)
    (topEdit : ∀ entry G chosen,
      Delivery d entry G chosen d.store (d.R.rootTy d.st.frames d.store) →
      Delivery d entry G chosen n.store (d.R.rootTy d.st.frames n.store))
    (lowerEdit : ∀ g ∈ rest, ∀ fn j b a, d.R.nodeOf g.point = some (fn, j) →
      d.R.prog[fn]? = some b → d.R.stateAt fn j = some a → ∀ entry G,
      Paths entry d.R.tc (d.R.val d.m g) d.store (d.R.rootTy d.st.frames d.store) g.act G b a →
      Paths entry d.R.tc (d.R.val d.m g) n.store (d.R.rootTy d.st.frames n.store) g.act G b a)
    (wf : rangesWellFormed n.store = true)
    (shape : CaptureFresh.sourceShape d.b = true)
    (fresh : ∀ k, d.R.nodeOf p = some (d.fn, k) → ∀ i z, (i, z) ∈ future d.f.act →
      CaptureFresh.freshAt d.b k i = true)
    (same : ∀ act i z w, (i, z) ∈ future act → (i, w) ∈ future act → z = w)
    (silent : ∀ act ∈ waitingActs n, future act = []) :
    ∀ g ∈ y.frames, ∃ v origin, Landing d.R.toRealized d.m n (.strand d.strand) g.act
      (old g.act) (origins g.act) (future g.act) v origin := by
  have previous (g) (mem : g ∈ d.st.frames) :
      Account d.R.toRealized d.m g.act (origins g.act) (past g.act) (d.R.val d.m g) := by
    rw [values g mem]
    exact accounts _
  obtain ⟨k, pos, edge⟩ := goes
  have types : d.R.rootTy y.frames = d.R.rootTy (d.f :: rest) := by
    rw [frames]
    exact SharesKept.rootTy_top rfl d.point pos
  intro g mem
  have was := mem
  rw [frames, List.mem_cons] at mem
  rcases mem with rfl | below
  · have top : d.f ∈ d.st.frames := by rw [stack]; exact List.mem_cons_self
    obtain ⟨G, paths⟩ := (previous d.f top).at_frame (R := d.R) free before d.running.2.2.1 top
      d.point d.body d.state
    obtain ⟨chosen, saved⟩ := delivery_of_row d shape (paths.choices fun _ => rfl)
    have delivered : Delivery d (origins d.f.act) G chosen n.store (d.R.rootTy y.frames n.store) := by
      rw [types, ← stack]
      exact topEdit _ _ _ saved
    obtain ⟨j, next, point, account, update, renews⟩ := delivered.land (m := d.m) free after found was rfl
      ⟨k, pos, edge⟩ wf shape fresh (same d.f.act)
    have equal := (Prod.mk.inj (Option.some.inj (point.symm.trans pos))).2
    subst j
    have active := running_active (R := d.R) free before d.running.2.2.1 d.running.2.2.2.2.1 stack
    rw [values d.f top] at update renews
    exact ⟨next, Arrived d k G (origins d.f.act) next, account, update, fun h => (active h).elim,
      .edge d k G rfl rfl rfl step rfl (values d.f top) (RowControl.edge_cases edge) pos leaves
        ⟨_, renews⟩, renews.draws⟩
  · obtain ⟨_, _, fn, j, b, a, site⟩ := waiting_at d stack below
    have source : g ∈ d.st.frames := by rw [stack]; exact List.mem_cons_of_mem _ below
    obtain ⟨G, paths⟩ := (previous g source).at_frame (R := d.R) free before d.running.2.2.1 source
      site.waits.point site.waits.body site.waits.state
    have out := Paths.through_row d stack below site.waits.point site.waits.body site.waits.state paths
    have held : Paths (origins g.act) d.R.tc (old g.act) n.store (d.R.rootTy y.frames n.store) g.act G b a := by
      rw [types, ← stack, ← values g source]
      exact lowerEdit g below fn j b a site.waits.point site.waits.body site.waits.state _ _ out
    have plain := free.stack after found
    have waits : g.act ∈ waitingActs n := by
      rw [← plain g was]
      exact waiting_below (f := { d.f with point := p, children := children }) found (by rw [speakers_plain plain, frames]) below
    rw [silent _ waits]
    have both := Paths.account (R := d.R) (m := d.m) (old := old g.act) (reads := []) held free after
      found was site.waits.point site.waits.body site.waits.state (by simp) (.inl rfl)
    exact ⟨_, _, both.1, both.2, fun _ _ => rfl,
      .kept (.inl rfl) (.below (R := d.R) before d.running.2.2.1 stack below), .same _ _⟩

theorem host_frames [PointReading P] {p : P} {y : Strand P}
    {past future : ActId → List (Nat × Nat)} {old : ActId → Valuation}
    {origins : ActId → Holder Ty → Loc Ty → Prop}
    (accounts : ∀ act, Account d.R.toRealized d.m act (origins act) (past act) (old act))
    (values : ∀ g ∈ d.st.frames, d.R.val d.m g = old g.act)
    (free : d.R.toRealized.MemberFree)
    (before : Reaches d.R.code d.R.env (Machine.start d.R.code) d.m)
    (after : Reaches d.R.code d.R.env (Machine.start d.R.code) n)
    (step : d.R.Goes d.m (.strand d.strand) n)
    (stack : d.st.frames = d.f :: rest) (found : n.strand? d.strand = some y)
    (frames : y.frames = { d.f with point := p } :: rest)
    (goes : Strands.EdgeTo d.R.nodeOf d.fn d.node p) (leaves : GoesOn d.ctl p)
    (edits : HostEdits d.R (rowFrames d rest) d.store n.store)
    (wf : rangesWellFormed n.store = true)
    (shape : CaptureFresh.sourceShape d.b = true)
    (fresh : ∀ k, d.R.nodeOf p = some (d.fn, k) → ∀ i z, (i, z) ∈ future d.f.act →
      CaptureFresh.freshAt d.b k i = true)
    (same : ∀ act i z w, (i, z) ∈ future act → (i, w) ∈ future act → z = w)
    (silent : ∀ act ∈ waitingActs n, future act = []) :
    ∀ g ∈ y.frames, ∃ v origin, Landing d.R.toRealized d.m n (.strand d.strand) g.act
      (old g.act) (origins g.act) (future g.act) v origin := by
  refine edited_frames (children := d.f.children) accounts values free before after step stack found
    frames goes leaves ?_ ?_ wf shape fresh same silent
  · intro entry G chosen saved
    rw [stack] at saved ⊢
    exact edits.delivery (static_row stack) (.inl ⟨rfl, rfl, rfl⟩) saved
  · intro g below fn j b a point body state entry G out
    rw [stack] at out ⊢
    exact edits.paths d.reached (static_row stack) (.inr ⟨below, fn, j, point, body, state⟩) out

end Kernel.CaptureArrival
