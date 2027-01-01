module

public import Whitefoot.OwnProofs.CaptureWaitBindings
public import Whitefoot.OwnProofs.CaptureBound

/-! # Deliver the entering choices after the actual child results -/

@[expose] public section


namespace Kernel.CaptureArrival

open StepShares SharesKept

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]
  {d : RowDone C P Ty} {p : P} {y z : Strand P}
  {ms : Nat → Machine P} {ss : Nat → StepSource} {start i : Nat}
  {entry : Holder Ty → Loc Ty → Prop} {G : TargetMap}
  {chosen : Holder Ty → Option (RowSelection Ty)} {ids : List StrandId}

/-- A result may change a binding of the joining frame. All other
readable roots and the type function survive the cleanup. -/
structure ResumeStore (d : RowDone C P Ty) (y : Strand P) (s t : Store) : Prop where
  types : d.R.rootTy d.st.frames t = d.R.rootTy d.st.frames s
  roots : ∀ r, StrandLocal.Readable d.R.order.home y.id y.holding r →
    (∀ name, r ≠ .binding d.f.act name) → t.root? r = s.root? r

/-- Cleanup only removes roots belonging to completed children. Use
the input state for readability and the output for the selected paths. -/
theorem WaitingOn.cleanup (wait : WaitingOn d p ms ss start i y)
    (past : ∀ j, start < j → j < i → d.R.Reached (ms j) ∧ d.R.Arrival (ms j) ∧
      (ms j).ended = none ∧ d.R.Goes (ms j) (ss j) (ms (j+1)))
    (reach : d.R.Reached (ms i)) (agree : d.R.AllAgree (ms i)) (live : (ms i).ended = none)
    (homes : ∀ j ∈ ids, d.R.order.home j = j) (no : d.strand ∉ ids)
    (original : Delivery d entry G chosen d.store (d.R.rootTy d.st.frames d.store))
    (kept : ∀ h ∈ d.output.holders, h.invalid = none → h ∈ d.input.holders) :
    let u := dropped (ids.map fun j => (j, 0)) (ms i).store
    Delivery d entry G chosen u (d.R.rootTy d.st.frames u) := by
  intro u
  obtain ⟨_, _, _, look, paused⟩ := wait.current
  obtain ⟨f, rest, stack, act, point, _⟩ := paused.stack
  have top : f ∈ y.frames := by rw [stack]; exact List.mem_cons_self
  have strand : y ∈ (ms i).strands := List.mem_of_find?_eq_some look
  have id := ExitOthers.strand_id look
  have here : d.R.nodeOf f.point = some (d.fn, d.j) := by rw [point]; exact d.point
  have same (r) (read : StrandLocal.Readable d.R.order.home y.id y.holding r) :
      u.root? r = (ms i).store.root? r := dropped_reads homes _ (id.symm ▸ no) read
  have bindings : ∀ g ∈ y.frames, ∀ name,
      u.root? (.binding g.act name) = (ms i).store.root? (.binding g.act name) :=
    fun g hg _ => same _ (ExitHistory.frame_ids reach live strand g hg)
  have types : d.R.rootTy y.frames u = d.R.rootTy y.frames (ms i).store := rootTy_same bindings
  rw [← paused.types u]
  refine ⟨original.good, ?_⟩
  intro h mem valid
  obtain ⟨w, pick, tr, wit⟩ := original.pick h mem valid
  have old := wait.older past (kept h mem valid) valid wit
  refine ⟨w, pick, tr, ?_⟩
  rw [← act] at old ⊢
  refine Paths.keep_selection (a := d.output) original.good (fun _ => rfl) (ranges_at live agree look top)
    (.of_same (bindings f top)) ?_ (fun _ _ _ r _ _ => congrFun types r) mem valid old
  intro a ha ok r nf hit
  obtain ⟨v, ts, root, targets, sel⟩ := hit
  have named : Named d.R (ms i).store f r :=
    ⟨a.name, v, ts, root, targets, sel, d.fn, d.j, d.b, d.input, here, d.body, d.state,
      a, kept a ha ok, ok, rfl⟩
  obtain ⟨accessible, owned⟩ := named_at reach live look top named
  exact same r (StrandLocal.readable_of_accessible (ExitHistory.frame_ids reach live strand f top)
    r nf accessible owned)

theorem WaitingOn.join_delivery (wait : WaitingOn d p ms ss start i y)
    (past : ∀ j, start < j → j < i → d.R.Reached (ms j) ∧ d.R.Arrival (ms j) ∧
      (ms j).ended = none ∧ d.R.Goes (ms j) (ss j) (ms (j+1)))
    (reach : d.R.Reached (ms i)) (agree : d.R.AllAgree (ms i))
    (mode : y.mode = .joining ids [] p) (turn : ss i = .strand d.strand)
    (step : stepAt d.R.code d.R.env (ms i) (ss i) = some (ms (i+1)))
    (found : (ms (i+1)).strand? d.strand = some z)
    (original : Delivery d entry G chosen d.store (d.R.rootTy d.st.frames d.store)) :
    ResumeStore d y (ms i).store (ms (i+1)).store ∧
      rangesWellFormed (ms (i+1)).store = true ∧
      Delivery d entry G chosen (ms (i+1)).store (d.R.rootTy z.frames (ms (i+1)).store) := by
  obtain ⟨_, _, _, look, paused⟩ := wait.current
  obtain ⟨f, rest, stack, act, point, originalStack⟩ := paused.stack
  have top : f ∈ y.frames := by rw [stack]; exact List.mem_cons_self
  have mem : y ∈ (ms i).strands := List.mem_of_find?_eq_some look
  have shape := (reached_strands reach.1 reach.2.2.1).2.2 y mem
  have joins : Strands.Joining d.R.tc d.R.prog d.R.nodeOf (ms i).strands f ids p := by
    rcases shape.mode with h | ⟨g, tail, js, q, frames, h, join⟩ |
        ⟨_, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, h⟩
    · rw [mode] at h; contradiction
    · cases mode.symm.trans h
      cases stack.symm.trans frames
      exact join
    · rw [mode] at h; contradiction
    · rw [mode] at h; contradiction
  rw [turn] at step
  change stepBy d.R.code d.R.env (ms i) d.strand = some (ms (i+1)) at step
  obtain ⟨n, e, taken, eq⟩ := ConsumeKeeps.stepBy_commit step
  obtain ⟨live, ⟨st, hit, running⟩, more⟩ := stepStrand_next_shape taken
  have equal := Option.some.inj (look.symm.trans hit)
  subst st
  have done := Hold.joining_done live look running more paused.empty mode taken
  have no := joined_frameless reach done look (by rw [stack]; exact List.cons_ne_nil _ _)
  have homes := joins.home reach.2.2.1
  obtain ⟨w, results, stored, _⟩ := joining_writes live look running more paused.empty mode taken
  have store : (ms (i+1)).store = dropped (ids.map fun j => (j, 0)) w.store := by
    rw [eq]; exact stored
  obtain ⟨X, strands, xid, _, _, _, _, _, _, _, moved⟩ :=
    Strands.joining_strands live look running more paused.empty mode stack taken
  have set : (ms (i+1)).strands = Strands.setL (ms i).strands X := by rw [eq]; exact strands
  have same : z = X := (strand_after set (xid.trans (ExitOthers.strand_id look)) found).elim
    And.right (fun bad => (bad.1 rfl).elim)
  subst z
  obtain ⟨k, dest, _⟩ := paused.edge
  have types : d.R.rootTy X.frames = d.R.rootTy d.st.frames := by
    rw [moved, originalStack]
    exact rootTy_top act d.point dest
  rw [types]
  have clean : ResumeStore d y (ms i).store (dropped (ids.map fun j => (j, 0)) (ms i).store) := by
    have away : y.id ∉ ids := by rw [ExitOthers.strand_id look]; exact no
    constructor
    · rw [← paused.types (ms i).store, ← paused.types (dropped _ _)]
      exact rootTy_same fun g hg name => dropped_reads homes (ms i).store away
        (holding := y.holding) (r := .binding g.act name) (ExitHistory.frame_ids reach live mem g hg)
    · exact fun _ read _ => dropped_reads homes _ away read
  obtain ⟨fn, j, b, node, pos, body, atNode, _, kind, children⟩ := joins
  rw [point, d.point] at pos
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj pos)
  have db := Option.some.inj (body.symm.trans d.body)
  subst b
  have dn := Option.some.inj (atNode.symm.trans d.atNode)
  subst node
  have formed := (out_of d.reached d.body d.atNode d.state).2
  rcases kind with ⟨last, none⟩ | ⟨name, child, t, last, rfl, childAt, to⟩
  · have untouched := joinResults_none ids results (fun j hj => by rw [Machine.emit_strands]; exact none j hj)
    rw [untouched, Machine.emit_store] at store
    rw [store]
    refine ⟨clean, dropped_ranges (ranges_at live agree look top), ?_⟩
    apply wait.cleanup past reach agree live homes no original
    rw [d.leaves, single_of formed last rfl]
    exact fun _ h _ => h
  · have atChild : ((ms i).emit d.strand ([child].map EvKind.join)).strand? child = some t := by
      unfold Machine.strand?
      rw [Machine.emit_strands]
      exact childAt
    obtain ⟨v, result⟩ := joinResults_result results atChild to
    obtain ⟨v, rfl⟩ : ∃ o, v = .owned o := by
      have plain := StackOrder.result_plain reach t (List.mem_of_find?_eq_some childAt) v result
      cases v with
      | owned o => exact ⟨o, rfl⟩
      | ref q => cases plain
      | range q es => cases plain
    have put := (joinResults_one results atChild to result (Strand.reached_nil shape.redirect _)).1
    rw [Machine.emit_store, act, Place.binding, Store.put_root] at put
    obtain ⟨t', hit', childFacts⟩ := children child (List.mem_singleton_self _)
    have childEq := Option.some.inj (childAt.symm.trans hit')
    subst t'
    obtain ⟨fn, j, b, T, atF, prog, decl, _⟩ := childFacts name to
    rw [point, d.point] at atF
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj atF)
    have db := Option.some.inj (prog.symm.trans d.body)
    subst b
    have home : d.R.order.home d.f.act.1 = d.strand := by
      rw [← act]
      exact (ExitHistory.frame_ids reach live mem f top).trans (ExitOthers.strand_id look)
    have fresh : d.f.act ∉ ([child].map fun j => ((j, 0) : ActId)) := by
      intro bad
      obtain ⟨j, hj, equal⟩ := List.mem_map.mp bad
      have same : j = d.strand := (homes j hj).symm.trans
        ((congrArg (fun a : ActId => d.R.order.home a.1) equal).trans home)
      exact no (same ▸ hj)
    let u := dropped ([child].map fun j => (j, 0)) (ms i).store
    have write : u.put (Place.binding d.f.act name) (some (.owned v)) = some (ms (i+1)).store := by
      rw [Place.binding, Store.put_root, store, ← Option.some.inj put, dropped_set _ _ _ fresh]
    have output : d.output.holders = (writeEffect d.context d.input (wholeOf name)).holders := by
      rw [d.leaves, single_of formed last rfl]; rfl
    have kept : ∀ h ∈ d.output.holders, h.invalid = none → h ∈ d.input.holders := by
      rw [output]
      exact fun h m valid => (RowEditAccess.write_survives _ _ _ h valid m).1
    have base := wait.cleanup past reach agree live homes no original kept
    have wf : rangesWellFormed u = true := dropped_ranges (ranges_at live agree look top)
    refine ⟨⟨(bound_types d decl write).trans clean.types, ?_⟩, ?_, ?_⟩
    · intro r read away
      rw [Place.binding, Store.put_root] at write
      rw [← Option.some.inj write, Store.root?_setRoot_other _ _ (away name)]
      exact clean.roots r read away
    · rw [Place.binding, Store.put_root] at write
      rw [← Option.some.inj write]
      apply List.all_eq_true.mpr
      intro pair member
      rcases List.mem_cons.mp member with rfl | tail
      · rfl
      · exact List.all_eq_true.mp wf pair (List.mem_filter.mp tail).1
    refine base.bound decl output wf
      (dropped_outside (StackOrder.passedOutsideAt reach d.f.act)) ?_ write
    have ready := FrameSteps.ready (ReferenceNames.nameTracking d.R) reach live mem
    unfold FrameSteps.Ready at ready
    simp only [mode, stack] at ready
    have names : ReferenceNames.NamesAt d.R (ms i).store { f with point := p } := ready.2.1.1.2.2
    rintro a r ⟨held, ts, root, targets, sel⟩
    have before : (ms i).store.root? (.binding d.f.act a) = some held :=
      (dropped_reads homes (ms i).store no (holding := y.holding) (r := .binding d.f.act a) home).symm.trans root
    rw [← act] at before
    exact names d.fn k d.b dest d.body a r ⟨held, ts, before, targets, sel⟩

end Kernel.CaptureArrival
