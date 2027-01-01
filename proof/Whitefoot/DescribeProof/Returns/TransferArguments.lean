module

public import Whitefoot.DescribeProof.ClauseReads.ReturnedValid
public import Whitefoot.DescribeProof.Expressions.Arguments
public import Whitefoot.DescribeProof.Returns.EntryCopies
public import Whitefoot.DescribeProof.Returns.TransferInterval
public import Whitefoot.DescribeProof.Returns.WrittenArguments

/-!
# The references a self transfer passed, where its call goes on [CALL-6]

Only what is older than the replaced activation outlives the transfer. A
reference it passes selects and depends on such places alone [FN-10]. At the
last row of the interval, which returns or transfers again, a reference the new
activation's row writes through still selects values of its type, and one a
contract clause reads through still selects the places it selected.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open CallProof CallWrites ClauseReads ReadyArrivalsProof

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
  {env : Env} {start : EntryStart} {received : start.Formed}
  {W : Ongoing (w.realized src env start received).run} {n m v a b : Machine SourcePt}
  {whole later earlier prior since : List (Machine SourcePt)} {st z under : Strand SourcePt}
  {old g h : Frame SourcePt} {k : Nat} {store out : Store} {events evs : List RowEvent}
  {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))} {ctl : Control SourcePt}

/-- The transfer's row, as its machine ran it. -/
theorem Replacement.turn
    (P : Replacement w src env start received W whole m v earlier a prior st old z g k store events args rel) :
    (w.realized src env start received).run.Running m W.call.strand st old ∧
      (w.realized src env start received).run.result m st old = .ok store events (.tail g.point args rel) := by
  obtain ⟨live, _, here, _, empty, mode, _⟩ := P.row.ready
  obtain rfl := Option.some.inj (P.row.found.symm.trans here)
  exact ⟨⟨⟨P.made.1.2.2.1, rfl, Realized.run_calm⟩, live, P.row.found, empty, mode, W.below, P.row.frames⟩, P.row.ran⟩

/-- What a reference the transfer passes selects and depends on is older than
the activation the transfer ends. -/
theorem Replacement.passed_old
    (P : Replacement w src env start received W whole m v earlier a prior st old z g k store events args rel)
    (began : W.first.val = W.call.act.2) (plain : ReferencesOrdinary a.store) {x : String} {u : Held} {ts : List Place}
    (given : (entryName x, u) ∈ args) (targets : u.targets = some ts) :
    ∀ q ∈ ts ++ u.support.places, W.Old q.root := by
  letI : StackOrder.Named := StackOrder.everyObject
  obtain ⟨_, _, now⟩ := P.current
  obtain ⟨_, _, _, _, _, _, holding⟩ := now.parts P.first.2.2.1
  have below := StackOrder.tail_below P.made.1 P.turn.1 P.turn.2 _ given ts targets
  have entry := ClauseReads.ready_old P.ready plain given targets
  have older : ∀ r : Root, (CallWrites.replacing (w.realized src env start received) a W.call.strand z g W.below
      W.call.fn W.body).Old r →
      StackOrder.Below (w.realized src env start received).run.order old.act r → W.Old r := by
    intro r newer under
    cases r with
    | binding b x =>
      have home : b.1 = g.act.1 := newer.1
      have lower : b.2 < old.act.2 := under.2 b x rfl
      refine ⟨home.trans (show g.act.1 = W.call.act.1 by rw [P.act]), ?_⟩
      show b.2 < W.first.val
      rw [began, ← P.outgoing]
      exact lower
    | state o =>
      obtain ⟨held, opened⟩ := newer
      have held : o ∈ z.holding := held
      have same : z.holding = W.held := holding opened
      exact ⟨same ▸ held, opened⟩
    | constant => trivial
    | frozen | word => cases newer
  intro q hq
  rcases List.mem_append.mp hq with target | support
  · exact older _ (entry.1 q target) (below.1 q target)
  · exact older _ (entry.2 q support) (below.2 q support)

/-- The function the activations run, in chapter 9 and in chapter 7. -/
theorem Replacement.boundary (pr : StaticPremises w permits src env start received)
    (P : Replacement w src env start received W whole m v earlier a prior st old z g k store events args rel)
    (current : W.At m) {fn : SourceFn} (mem : fn ∈ (R.source src).fns) (point : g.point = entryOf fn) :
    letI := R.bodyTypes src
    (R.bodies src)[W.call.fn]? = some W.body ∧
    ∃ boundary, boundaryOf (R.functions src) fn.name = some boundary ∧
      boundaryOf (R.functions src) (w.views.name W.call.fn) = some boundary ∧
      W.body.params = boundary.bodyParams := by
  letI := R.bodyTypes src
  have code : (R.bodies src)[W.call.fn]? = some W.body := current.body
  obtain ⟨boundary, named, params, _⟩ := ViewsProof.body_view pr.ownership.views.agree code
  have same : fn.name = w.views.name W.call.fn :=
    (pr.callees.functions g.point W.call.fn 0 P.node).source fn mem (by rw [point]; exact (Formed.entry_point fn).1)
  exact ⟨code, boundary, by rw [same]; exact named, named, params⟩

/-- The last row of the interval, one that ran at the depth of the transfer: it
returns or transfers again. -/
structure LastRow (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart) (received : start.Formed)
    (W : Ongoing (w.realized src env start received).run) (a b : Machine SourcePt) (since : List (Machine SourcePt))
    (n : Machine SourcePt) (later : List (Machine SourcePt)) (under : Strand SourcePt) (h : Frame SourcePt)
    (out : Store) (evs : List RowEvent) (ctl : Control SourcePt) : Prop where
  rest : AboveIn W.call.strand W.call.depth a b since (n :: later)
  run : RunningFrame (R.started src start received) env n W.call.strand under h
  stack : under.frames = h :: W.below
  ran : (w.realized src env start received).result n under h = .ok out evs ctl
  ends : ctl.pendingDest = []

variable {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {fn : SourceFn}

/-- A passed reference, a parameter of the function, selects places older than the
activation the transfer ends, whether a clause reads it or not. -/
theorem Replacement.reference_old (pr : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (P : Replacement w src env start received W whole m v earlier a prior st old z g k store events args rel)
    (current : W.At m) (began : W.first.val = W.call.act.2)
    (mem : fn ∈ (R.source src).fns) (point : g.point = entryOf fn) (callee : info.callee = fn.name)
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of old.point) before info after)
    {x : String} {ty rty : (R.setting src).Ty} (param : (x, ty) ∈ info.ctx.params)
    (referent : (R.setting src).referent ty = some rty) {u : Held} (given : (x, u) ∈ args) :
    ∀ p ∈ heldPlaces u, W.Old p.root := by
  letI := R.bodyTypes src
  have code := acceptedCodeFormed R src pr.accepts pr.reads
  obtain ⟨body, boundary, of_f, _, params⟩ := P.boundary pr.static current mem point
  have bind : EntryBindings W.body store g.act args := P.checked.bind
  obtain ⟨_, _, _, _, _, _, _, _, _, _, inBody, _⟩ :=
    param_view pr.static code mem (by rw [point]; exact (Formed.entry_point fn).1) P.node body bind.distinct into callee
      param referent boundary of_f params
  obtain ⟨u', one, two, refers⟩ := entry_pair bind.names bind.copies inBody
  obtain rfl : u = u' := Option.some.inj ((bind.lookup given).symm.trans (bind.lookup one))
  obtain ⟨ts, targets⟩ := Option.isSome_iff_exists.1 refers
  have eq : heldPlaces u = ts := by
    cases held : u <;> rw [held] at targets <;> cases targets <;> rfl
  intro p hp
  exact P.passed_old began (pr.frozenUnread free a P.first.1).1 two targets p (List.mem_append_left _ (eq ▸ hp))

/-- No machine before the first row of the new activation has it ready. -/
theorem Replacement.unready
    (ex : Execution (R.started src start received) env (a :: prior))
    (P : Replacement w src env start received W whole m v earlier a prior st old z g k store events args rel) :
    ∀ x l, (x :: l) <:+ prior → ∀ y, Ready x W.call.strand y → y.act ≠ g.act := by
  intro x l sub y ready
  have same : z.id = W.call.strand := ExitOthers.strand_id P.first.2.2.1
  rw [← same] at ready
  exact clearing_first P.clearing ex x l sub y ready

/-- At the last row, a reference the new activation's row writes through selects
values of its type, as it did when the transfer evaluated it, and what lies above
them has the shape it had. -/
theorem Replacement.written (pr : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (n :: later))
    (P : Replacement w src env start received W whole m v earlier a prior st old z g k store events args rel)
    (L : LastRow w src env start received W a b since n later under h out evs ctl) (current : W.At m)
    (mem : fn ∈ (R.source src).fns) (point : g.point = entryOf fn) (callee : info.callee = fn.name)
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of old.point) before info after)
    {x : String} {region : RowRegion} (writes : (x, region) ∈ (R.setting src).rowWrites info.callee)
    {ty rty : (R.setting src).Ty} (param : (x, ty) ∈ info.ctx.params) (referent : (R.setting src).referent ty = some rty)
    {u : Held} (given : (x, u) ∈ args) :
    u.counted ∧ ∃ t ts, R.ownType src rty = some t ∧ u.targets = some ts ∧
      FitsAcross (R.cells src) store out [] t u ts ∧
      ∀ p ∈ ts, ∀ y : Place, y.covers p = true → p.covers y = false →
        (out.get? y).map Held.shape = (store.get? y).map Held.shape := by
  letI := R.bodyTypes src
  have runs := pr.runsAt free L.run.1
  have code := acceptedCodeFormed R src pr.accepts pr.reads
  obtain ⟨body, boundary, of_f, of_name, params⟩ := P.boundary pr.static current mem point
  have bind : EntryBindings W.body store g.act args := P.checked.bind
  obtain ⟨_, _, agree, _, _, _, c, _, _, _, inBody, own⟩ :=
    param_view pr.static code mem (by rw [point]; exact (Formed.entry_point fn).1) P.node body bind.distinct into callee
      param referent boundary of_f params
  rw [callee] at writes
  have written : W.body.writesParam x = true := by
    obtain ⟨_, _, _, _, _, _, place⟩ := SharesKept.at_of P.made.1 P.turn.1 P.turn.2
    have enter := TailSteps.enters
      (d := SharesKept.contextOf P.made.1 P.made.2.2.2.2.2.1 P.turn.1 P.row.frames P.turn.2 place) rfl
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (enter.symm.trans P.node))
    have same := Option.some.inj (place.body.symm.trans body)
    exact row_written pr.static body (same ▸ place.atNode) boundary of_name agree writes
  obtain ⟨u', one, two, refers⟩ := entry_pair bind.names bind.copies inBody
  obtain rfl : u = u' := Option.some.inj ((bind.lookup given).symm.trans (bind.lookup one))
  obtain ⟨ts, targets⟩ := Option.isSome_iff_exists.1 refers
  have counted := pr.ownership.counted free a P.first.1 ⟨.binding g.act (entryName x), []⟩ u
    ((Store.get?_root _ _).trans (P.ready.root two))
  have rest : AboveIn W.call.strand W.below.length a b since (n :: later) := by
    rw [current.depth]
    exact L.rest
  have fits := written_chain runs ex rest P.ready P.checked L.run L.stack L.ran L.ends x c.type inBody written u two
  obtain ⟨value, ranged⟩ := P.checked.values.reference x c.type inBody u one
  have path := (Realized.run_passesAbove (R := w.realized src env start received)).mpr (rest.path ex)
  have last := (Realized.run_running (R := w.realized src env start received)).mpr L.run
  refine ⟨counted, c.type, ts, own, targets, ⟨fun _ no => (nomatch no),
    ⟨.binding g.act x, P.checked.whole _ two _⟩, value.fits ranged, fits⟩, ?_⟩
  intro p hp y above strict
  have present : store.holds p = true := by
    obtain ⟨_, held⟩ := occupied_of value targets p hp
    unfold Store.holds
    rw [held]
    rfl
  exact P.ready.written_shape P.checked path runs.source last L.ran L.ends
    (P.ready.current path runs.source last (by rw [L.stack]; rfl)) two targets written hp present above strict

/-- A parameter a clause of the return reads through, from the store `store` the
activation `act` was handed it in to the store `out` after the row of `last`.
What it selects and depends on stays at the roots `Z`. Its entry copy keeps the
selection, and is valid in the history the clauses are read in. -/
structure ReadKept (R : Reader) (src : SourceProgram) (a : Machine SourcePt) (act last : ActId) (Z : Root → Prop)
    (store out : Store) (finish : History) (e : RootEntry (R.setting src).toRelSetting) : Prop where
  roots : ∀ p ∈ heldPlaces e.held ++ e.held.support.places, Z p.root
  heads : WaysKept.HeadsKept store out e.held
  original : ∃ i, OriginalReadAt a act finish e.name e.held i
  valid : refValid (contractHistory act last a.trace finish) (.binding act (entryName e.name)) = true
  counted : e.held.counted
  fits : ∃ rty t, (R.setting src).referent e.ty = some rty ∧ R.ownType src rty = some t ∧
    FitsAcross (R.cells src) store out [] t e.held (heldPlaces e.held)

/-- What such a parameter names is there in any two stores that hold the same
at the places it selects. -/
theorem ReadKept.there (pr : StaticPremises w permits src env start received) {act last : ActId} {Z : Root → Prop}
    {finish : History} {e : RootEntry (R.setting src).toRelSetting}
    (read : ReadKept R src a act last Z store out finish e) {initial final : Store} {hist : (R.setting src).History}
    (same : (R.setting src).refValid hist e.root = (R.setting src).refValid
      (R.history src (contractHistory act last a.trace finish)) (.binding act (entryName e.name)))
    (early : ∀ p ∈ heldPlaces e.held, initial.get? p = store.get? p)
    (late : ∀ p ∈ heldPlaces e.held, final.get? p = out.get? p) (atEntry : Bool) :
    PassedThere (R.setting src) initial final hist atEntry e := by
  obtain ⟨rty, t, referent, own, fits⟩ := read.fits
  refine ⟨same.trans ((pr.validity _ _).1.trans read.valid), rty, referent, ?_⟩
  cases atEntry with
  | true => exact named_there pr own early fits.atCall fits.whole read.counted
  | false => exact named_there pr own late fits.atEnd fits.whole read.counted

/-- A reference a clause of the return reads through is kept up to the end of
the last row. -/
theorem Replacement.read_places (pr : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (n :: later))
    (P : Replacement w src env start received W whole m v earlier a prior st old z g k store events args rel)
    (L : LastRow w src env start received W a b since n later under h out evs ctl) (current : W.At m)
    (began : W.first.val = W.call.act.2)
    (mem : fn ∈ (R.source src).fns) (point : g.point = entryOf fn) (callee : info.callee = fn.name)
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of old.point) before info after)
    {σst : State (R.setting src)} (state : R.stateAt src (SPt.of old.point) = some σst)
    (once : (info.ctx.params.map (·.1)).Nodup) :
    ∀ e ∈ parameters g.act info args, info.readsThrough e.name →
      ReadKept R src a g.act h.act W.Old store out (n.afterRow W.call.strand out evs).trace e := by
  letI := R.bodyTypes src
  have runs := pr.runsAt free L.run.1
  have atA := pr.runsAt free P.first.1
  have code := acceptedCodeFormed R src pr.accepts pr.reads
  have shape := returnShape_of (continuation_formed code into state)
  have plain : ∀ x ty y, (R.setting src).constant x = some (ty, y) → (R.setting src).referent ty = none :=
    fun x ty y hy => (pr.reads.constants x ty y hy).1
  obtain ⟨body, boundary, of_f, of_name, params⟩ := P.boundary pr.static current mem point
  have bind : EntryBindings W.body store g.act args := P.checked.bind
  rintro e he ⟨cl, tag, hc, u, hu, name, sel, captured⟩
  obtain ⟨ty, param, refers⟩ := (ClauseRoots.stated_uses (return_rooted pr.laws plain shape hc) u hu).2 sel
  obtain ⟨rty, referent⟩ := Option.isSome_iff_exists.mp refers
  have given : (u.root, e.held) ∈ args := by
    rw [name]
    exact (at_entry (info := info) (passed := args) g.act).2 e he
  have typed : (R.setting src).referent e.ty = some rty := by
    have listed : (u.root, e.ty) ∈ info.ctx.params := by
      obtain ⟨y, mem', found⟩ := List.mem_filterMap.1 (show e ∈ parameters g.act info args from he)
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 found
      rw [name]
      exact mem'
    rw [Arguments.value_once once listed param]
    exact referent
  obtain ⟨_, _, agree, contract, ctx, _, p, hp, pname, pmode, inBody, own⟩ :=
    param_view pr.static code mem (by rw [point]; exact (Formed.entry_point fn).1) P.node body bind.distinct into callee
      param referent boundary of_f params
  obtain ⟨rd, hrd, at_root, kind⟩ := return_read_named pr.laws plain shape agree contract ctx hc hu sel hp pmode pname
  have physical : rd.read.isCapturedLength boundary.params = false := by
    rw [kind]
    unfold CallInfo.capturedCount CallInfo.sig at captured
    rw [ctx] at captured
    exact captured
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
  obtain ⟨u', one, two, refers'⟩ := entry_pair bind.names bind.copies inBody
  obtain rfl : e.held = u' := Option.some.inj ((bind.lookup given).symm.trans (bind.lookup one))
  obtain ⟨ts, targets⟩ := Option.isSome_iff_exists.1 refers'
  have safe := fun c chosen => transfer_read_apart pr.static P.made.1 P.made.2.2.2.2.2.1 P.row P.node body boundary of_name
    i p hi pmode rd hrd (at_root.trans pname.symm) physical e.held ts (by rw [pname]; exact two) targets c
    (P.checked.writes c chosen)
  have rest : AboveIn W.call.strand W.below.length a b since (n :: later) := by
    rw [current.depth]
    exact L.rest
  have path := (Realized.run_passesAbove (R := w.realized src env start received)).mpr (rest.path ex)
  have last := (Realized.run_running (R := w.realized src env start received)).mpr L.run
  have selection := P.ready.selection path runs.source last L.ran two targets
    (fun c hc => (safe c hc).1) (fun c hc => (safe c hc).2)
  have whole := written_chain runs ex rest P.ready P.checked L.run L.stack L.ran L.ends
  have fits := P.ready.fits_of_written P.checked path runs.source last L.ran L.ends
    (P.ready.current path runs.source last (by rw [L.stack]; rfl)) inBody two targets whole (fun c hc => (safe c hc).1)
  have plainA := (pr.frozenUnread free a P.first.1).1
  have older := P.passed_old began plainA two targets
  have heads := ready_heads P.ready (rest.path ex) runs.source L.run L.ran plainA two targets
    (fun q hq => P.old_kept atA.source (older q hq)) selection under
    (by rw [ExitOthers.afterRow_strand?]; exact L.run.2.2.1)
  have eq : heldPlaces e.held = ts := by
    cases held : e.held <;> rw [held] at targets <;> cases targets <;> rfl
  obtain ⟨j, _, recorded, _⟩ := selection.recorded
  refine ⟨by rw [eq]; exact older, heads.2, ⟨j, ?_⟩, ?_, ?_, rty, p.type, ?_, own,
    ⟨fun _ no => (nomatch no), ⟨.binding g.act u.root, P.checked.whole _ two _⟩, fits.1, fits.2⟩⟩
  · rw [name, ← eq] at selection
    rw [name] at recorded two
    rw [← eq] at recorded
    exact ⟨P.ready.root two, recorded, selection⟩
  · rw [← name]
    unfold contractHistory
    split
    · rename_i same
      exact (P.ready.kept path runs.source last L.ran same two targets (fun c hc => (safe c hc).1)
        (fun c hc => (safe c hc).2)).2
    · exact selection.valid
  · exact pr.ownership.counted free a P.first.1 ⟨.binding g.act (entryName u.root), []⟩ e.held
      ((Store.get?_root _ _).trans (P.ready.root two))
  · exact typed

end Kernel.DescribeProof.Returns
