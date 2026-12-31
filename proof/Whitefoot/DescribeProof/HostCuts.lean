module

public import Whitefoot.DescribeProof.ReferentVersions.WindowOperands
public import Whitefoot.DescribeProof.ReferentVersions.ArgumentFields
public import Whitefoot.DescribeProof.Returns.ObservationOrigin
public import Whitefoot.DescribeProof.ReferentVersions.ArgumentCuts
public import Whitefoot.DescribeProof.Returns.FormalWrites
public import Whitefoot.DescribeProof.CallWriteApart

/-! # Caller versions at host argument evaluation -/

@[expose] public section


namespace Kernel.DescribeProof.HostCalls

open StateProof ReferentVersions

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {earlier : List (Machine SourcePt)}
  {s : StrandId} {made : Machine SourcePt} {g : Frame SourcePt}

/-- Even a saved target or a capture with no matching parent contributes
a prefix. An empty physical range does not erase that prefix. -/
theorem capture_step {σ : StateSetting} (st : State σ) (n : Nat) (t : RefTarget) :
    ∃ x, x ∈ st.captureSteps n t := by
  induction n generalizing t with
  | zero => exact ⟨none, List.mem_cons_self⟩
  | succ n ih =>
    have below (xs : List RefTarget) (steps : List RStep) :
        ∃ x : Option (List RStep), x ∈ (match xs with
          | [] => [none]
          | us => us.flatMap fun u => (st.captureSteps n u).map (fun path => Option.map (· ++ steps) path)) := by
      cases xs with
      | nil => exact ⟨none, List.mem_cons_self⟩
      | cons u us =>
        obtain ⟨x, hx⟩ := ih u
        exact ⟨_, List.mem_flatMap.mpr ⟨u, List.mem_cons_self, List.mem_map_of_mem hx⟩⟩
    rw [State.captureSteps]
    split <;> first | exact ⟨_, List.mem_cons_self⟩ | exact below _ _

/-- For a listed write, one path checked for this target forces the caller to
write the root. A position or window part ends the static path. An
empty list only suffices if the comparison covered the entire path.
The code lookup itself comes from CallInfo.writesListed. -/
def RootWrite {σ : StateSetting} (st : State σ) (t : RefTarget) (row : RowRegion) : Prop :=
  ∃ known whole, (known, whole) ∈ st.targetSteps t [] ∧
    ∀ steps, row.code = some steps →
      match (if whole then known ++ steps else known) with
      | [] => whole = true
      | s :: _ => s.isStatic = false

private theorem end_cons (s : RStep) (rest : List RStep) :
    ∃ s', endDuringCall (s :: rest) = s' :: endDuringCall rest ∧
      (s' = s ∨ ∃ w, s = .part w ∧ s' = .part w.duringCall) := by
  cases s with
  | part w =>
    cases rest with
    | nil => exact ⟨_, rfl, .inr ⟨w, rfl, rfl⟩⟩
    | cons => exact ⟨_, rfl, .inl rfl⟩
  | _ => exact ⟨_, rfl, .inl rfl⟩

/-- The part a path ends in is no static step, whichever part it is. -/
private theorem static_end (steps : List RStep) : staticSteps (endDuringCall steps) = staticSteps steps := by
  induction steps with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨s', eq, same⟩ := end_cons s rest
    rw [eq]
    rcases same with rfl | ⟨w, rfl, rfl⟩
    · unfold staticSteps at ih ⊢
      rw [List.takeWhile_cons, List.takeWhile_cons, ih]
    · rfl

private theorem end_force {known : List RStep} {whole : Bool}
    (force : match known with | [] => whole = true | s :: _ => s.isStatic = false) :
    match endDuringCall known with | [] => whole = true | s :: _ => s.isStatic = false := by
  cases known with
  | nil => exact force
  | cons s rest =>
    obtain ⟨s', eq, same⟩ := end_cons s rest
    rw [eq]
    rcases same with rfl | ⟨w, rfl, rfl⟩
    · exact force
    · rfl

private theorem root_anchor {p : CodePath} {known : List RStep} {whole : Bool}
    (force : match known with | [] => whole = true | s :: _ => s.isStatic = false)
    (aligned : p.isAt known whole = true) : staticSteps p.steps = [] := by
  obtain ⟨root, steps⟩ := p
  cases steps with
  | nil => rfl
  | cons step tail =>
    cases known with
    | nil =>
      change whole = true at force
      subst whole
      cases step <;> first | rfl | simp [CodePath.isAt, anchorSteps, RStep.isBelow] at aligned
    | cons s rest =>
      change s.isStatic = false at force
      unfold CodePath.isAt at aligned
      have pairs := (Bool.and_eq_true_iff.mp aligned).1
      cases step <;> first | rfl | (
        cases s <;> simp [RStep.isStatic] at force <;>
          simp [anchorSteps, RStep.isBelow, RStep.alike, beq_iff_eq] at pairs)

private theorem static_prefix_nil {steps : List RStep} (empty : staticSteps steps = []) (n : Nat) :
    staticSteps (steps.take n) = [] := by
  cases n with
  | zero => rfl
  | succ k =>
    cases steps with
    | nil => rfl
    | cons step tail => cases step <;> first | rfl | cases empty

private theorem empty_resolution {T : Type} [DecidableEq T] {o : OverlapAt T}
    {e : Entry} {c : RowEntry}
    (stepped : o.stepwise ⟨.refParam e.root, e.steps⟩ = true)
    (res : o.resolve ⟨.refParam e.root, staticSteps e.steps⟩ = some (.path c.path.place))
    (empty : staticSteps e.steps = []) : c.path.steps = [] := by
  cases found : o.resolve ⟨.refParam e.root, e.steps⟩ with
  | none => simp [OverlapAt.stepwise, found] at stepped
  | some l =>
    have cut := (ViewsProof.stepwise_at stepped found).2.2 0 (Nat.zero_le _)
    rw [empty] at res
    have same := Loc.path.inj (Option.some.inj (res.symm.trans cut))
    have parts := congrArg RPlace.steps same
    simpa [RowPath.place, RPlace.take] using parts

/-- A cut at the parameter covers all of a reference's descendants.
For a projected argument the first component identifies the original slot. -/
theorem below_whole {rows : List RowEntry} {e : RowEntry} {d : FormalReads}
    {h : Held} {p : Place} {path : Path} (entry : e ∈ rows) (write : e.cat = .writes)
    (param : e.path.param = d.parameter) (whole : e.path.steps = [])
    (placed : CallWrites.placeOf h path = some p) : BelowCut rows d h p path := by
  cases h with
  | owned => cases placed
  | range => exact BelowCut.of_range entry write param whole placed
  | ref base keys =>
    refine ⟨e, entry, write, param, [], base, path, ?_, rfl, (Option.some.inj placed).symm⟩
    simp [CutPath, RowPath.below, whole, Place.below]

private theorem static_zip {steps known : List RStep}
    (pairs : ((anchorSteps steps).zip known).all (fun (s, t) => s.alike t) = true)
    (len : (anchorSteps steps).length ≤ known.length) :
    staticSteps steps <+: staticSteps known := by
  induction steps generalizing known with
  | nil => exact List.nil_prefix
  | cons s rest ih =>
    by_cases fixed : s.isStatic = true
    · have anchor : anchorSteps (s :: rest) = s :: anchorSteps rest := by
        cases s <;> first | rfl | cases fixed
      rw [anchor] at len pairs
      cases known with
      | nil => cases len
      | cons t tail =>
        rw [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at pairs
        have same : s = t := by
          have matchStep := pairs.1
          cases s <;> simp [RStep.isStatic] at fixed <;>
            cases t <;> simp [RStep.alike, beq_iff_eq] at matchStep ⊢ <;> exact matchStep
        subst t
        simp only [staticSteps, List.takeWhile_cons_of_pos fixed]
        exact List.cons_prefix_cons.mpr ⟨rfl, ih pairs.2 (Nat.le_of_succ_le_succ len)⟩
    · simp only [staticSteps, List.takeWhile_cons, fixed]
      exact List.nil_prefix

private theorem whole_static {p : CodePath} {known : List RStep} (aligned : p.isAt known true = true) :
    staticSteps p.steps <+: staticSteps known := by
  unfold CodePath.isAt at aligned
  obtain ⟨pairs, bound⟩ := Bool.and_eq_true_iff.mp aligned
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at bound
  exact static_zip pairs bound.1

/-- A complete path whose static part is already in the argument.
A page or interval can follow the last field without adding a field. -/
def FieldWrite {σ : StateSetting} (st : State σ) (t : RefTarget) (row : RowRegion) : Prop :=
  ∃ known, (known, true) ∈ st.targetSteps t [] ∧
    ∀ steps, row.code = some steps → staticSteps (known ++ steps) <+: t.path.map SStep.code

def FieldRegion (t : RefTarget) (d : FormalReads) : Prop :=
  ∃ region ∈ d.writes, ∃ steps, writtenAs region steps = true ∧
    staticSteps steps <+: t.path.map SStep.code

/-- A formal selected by a host write contributes a caller write even
when its capture has no elements. Use the static path of the actual node
before resolving any physical writes. -/
theorem host_writer (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received made earlier)
    (ready : Ready made s g)
    {q : SPt} {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs out : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g q pre info post st inputs a1 out)
    {x : String × RowRegion} {t : RefTarget} {d : FormalReads}
    (write : x ∈ callWrites (R.setting src) info (st.applyAll pre).canon)
    (target : t ∈ (st.applyAll pre).targetsOf (st.applyAll pre).nodes.length x.1)
    (formal : (st.applyAll pre).formal? t.root = some d) :
    (∃ region, region ∈ d.writes) ∧
    (¬ RootWrite (st.applyAll pre) t x.2 → FieldWrite (st.applyAll pre) t x.2 → FieldRegion t d) ∧
    (RootWrite (st.applyAll pre) t x.2 →
      ∀ f ∈ (R.source src).fns, (SPt.of g.point).fn = f.name →
      ∀ callerBody, FnRow R w src f callerBody →
        ∃ c ∈ callerBody.row, c.cat = .writes ∧ c.path.param = d.parameter ∧ c.path.steps = []) := by
  letI := R.bodyTypes src
  have origin : Origin R src made earlier s g.readAct (SPt.of g.point) st
      (R.reading src made earlier s g) inputs :=
    .inr ⟨g, rfl, rfl, .point st inputs at_.state ⟨_, at_.traced, .inl rfl⟩⟩
  obtain ⟨caller, hg, name, _⟩ := origin_row h covered free so origin
  have runs := h.runsAt free (newest_reached so.execution)
  obtain ⟨i, j, body, fn, b, n, o, node⟩ :=
    OwnWriteApart.nodeRow_of runs (h.rowsApart free so.inOrder) ready
  have key := (h.callees.functions g.point i j node.node).source caller hg name
  have boundary : boundaryOf (R.functions src) caller.name = some fn.boundary := by
    rw [key, boundaryOf, (ViewsProof.viewAt_some node.view).1]
    rfl
  have listed := continuation_listed at_.into at_.state
  have all := h.callWrites _ _ _ listed g.point rfl i j node.node
  unfold contributedPaths at all
  rw [node.view] at all
  obtain ⟨ref, region⟩ := x
  have per := List.all_eq_true.mp all (ref, region) write
  have each := List.all_eq_true.mp per t target
  simp only [formal, Option.any_eq_true, List.all_eq_true] at each
  obtain ⟨steps, code, paths⟩ := each
  let state := st.applyAll pre
  have choice : ∃ known whole, (known, whole) ∈ state.targetSteps t [] ∧
      (¬ RootWrite state t region → FieldWrite state t region →
        whole = true ∧ staticSteps (known ++ steps) <+: t.path.map SStep.code) ∧
      (RootWrite state t region → match (if whole then known ++ steps else known) with
        | [] => whole = true | s :: _ => s.isStatic = false) := by
    by_cases forced : RootWrite state t region
    · obtain ⟨known, whole, mem, first⟩ := id forced
      exact ⟨known, whole, mem, fun no => (no forced).elim, fun _ => first steps code⟩
    by_cases fields : FieldWrite state t region
    · obtain ⟨known, mem, pre⟩ := fields
      exact ⟨known, true, mem, fun _ _ => ⟨rfl, pre steps code⟩, fun h => (forced h).elim⟩
    obtain ⟨part, member⟩ := capture_step state (state.nodes.length + 1) t
    have someSteps : ∃ z, z ∈ state.targetSteps t [] := ⟨_, List.mem_map_of_mem member⟩
    obtain ⟨⟨known, whole⟩, mem⟩ := someSteps
    exact ⟨known, whole, mem, fun _ h => (fields h).elim, fun h => (forced h).elim⟩
  obtain ⟨known, whole, here, field, first⟩ := choice
  obtain ⟨path, hp, aligned⟩ := List.any_eq_true.mp (paths (known, whole) here)
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
  obtain ⟨contributes, writes⟩ := List.mem_filter.mp hy
  have root : y.path.root = .refParam d.parameter := beq_iff_eq.mp (Bool.and_eq_true_iff.mp aligned).1
  obtain ⟨a, ha, category, cuts⟩ :=
    ViewsProof.exhibited_cut (self := fn.boundary) node.bound contributes root
  obtain ⟨e, he, stated, len, path⟩ := ViewsProof.entry_states node.eff2 ha
  have param : e.root = d.parameter := SRoot.refParam.inj
    ((congrArg CodePath.root (path.symm.trans (cuts e.steps.length len).2)).trans root)
  obtain ⟨r, hr, written⟩ := region_of_entry h.static hg name at_.into at_.state formal
    (caller := fn) boundary he (stated (category.trans writes)) param
  have either := Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp aligned).2
  refine ⟨⟨r, hr⟩, ?_, ?_⟩
  · intro no fields
    obtain ⟨rfl, pre⟩ := field no fields
    have within : staticSteps y.path.steps <+: staticSteps (known ++ steps) := by
      rcases either with same | ends
      · exact whole_static same
      · have ended : staticSteps (endDuringCall y.path.steps) <+: staticSteps (endDuringCall (known ++ steps)) :=
          whole_static ends
        rwa [static_end, static_end] at ended
    have prefixPath : e.steps <+: b.rowSteps n y := List.prefix_iff_eq_take.mpr
      (congrArg CodePath.steps (path.symm.trans (cuts e.steps.length len).2))
    have prefixStatic : staticSteps e.steps <+: staticSteps y.path.steps := by
      rw [← ViewsProof.row_static b n y]
      exact ViewsProof.takeWhile_prefix RStep.isStatic prefixPath
    exact ⟨r, hr, e.steps, written, prefixStatic.trans (within.trans pre)⟩
  intro force f hf fname callerBody row
  obtain ⟨k, l, other, _, _, overlap, entry, _, view, same⟩ := row
  have entryKey := (h.callees.functions (entryOf f) k l entry).source f hf (Formed.entry_point f).1
  have eq : w.views.name k = w.views.name i :=
    entryKey.symm.trans (fname.symm.trans (name.trans key))
  have lookup := (ViewsProof.viewAt_some view).1
  rw [eq] at lookup
  have equal := Option.some.inj (lookup.symm.trans (ViewsProof.viewAt_some node.view).1)
  subst other
  have anchor : staticSteps y.path.steps = [] := by
    rcases either with same | ends
    · exact root_anchor (first force) same
    · rw [← static_end]
      exact root_anchor (end_force (first force)) ends
  have empty : staticSteps e.steps = [] := by
    have prefixEq : e.steps = (b.rowSteps n y).take e.steps.length :=
      congrArg CodePath.steps (path.symm.trans (cuts e.steps.length len).2)
    exact (congrArg staticSteps prefixEq).trans (static_prefix_nil ((ViewsProof.row_static b n y).trans anchor) _)
  unfold OverlapAt.sameRow at same
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp same).1 e he
  obtain ⟨c, hc, matches_⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp one).1
  unfold OverlapAt.sameEntry at matches_
  simp only [Bool.and_eq_true, beq_iff_eq] at matches_
  obtain ⟨⟨cat, rootEq⟩, res⟩ := matches_
  have written : (e.cat == .writes) = true := beq_iff_eq.mpr (stated (category.trans writes))
  exact ⟨c, hc, eq_of_beq (cat.trans written), rootEq.trans param,
    empty_resolution (e := e) (Bool.and_eq_true_iff.mp one).2 res empty⟩

/-- Recover the version path from the actual row selection and the suffix
of the physical place. This does not use resolution of the host write. -/
theorem cut_below_selected {rows : List RowEntry} {e : RowEntry} {d : FormalReads}
    {h : Held} {z p : Place} (entry : e ∈ rows) (write : e.cat = .writes)
    (param : e.path.param = d.parameter) (selected : z ∈ heldRowPlaces e.path (some h))
    (covers : z.covers p = true) : ∃ path, BelowCut rows d h p path := by
  obtain ⟨cut, atCut⟩ := CutPath.of_member (e := e) selected
  obtain ⟨root, tail, path⟩ := ov_covers_iff.mp covers
  refine ⟨cut ++ tail, e, entry, write, param, cut, z, tail, atCut, rfl, ?_⟩
  cases p
  simp only [Place.below, Place.mk.injEq] at root path ⊢
  exact ⟨root, path.symm⟩

open FormalsApart

/-- Coverage in the body of the executing caller, before it is identified
with the body used by the version induction. -/
def HostCallerCoverage {R : Reader} (w : Witness R) (src : SourceProgram) (made : Machine SourcePt)
    (g : Frame SourcePt) (d : FormalReads) (arg : Held) : Prop :=
  ∃ i j body, w.nodeOf g.point = some (i, j) ∧ (R.bodies src)[i]? = some body ∧
    ∀ p ∈ heldPlaces arg,
      ∃ e ∈ body.row, e.cat = .writes ∧ e.path.param = d.parameter ∧ UnderEntry made.store g.act e p

/-- Follow the activation that supplied this saved reference back to its
entry. A host call leaves the caller on top and has no frame of its own. -/
theorem caller_body_at_host (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior)
    (sub : (made :: earlier) <:+ prior) (ready : Ready made s g)
    {x : String} {cap : Held} (ref : ∀ u, cap ≠ .owned u)
    (saved : (R.reading src made earlier s g).entry.root? (.binding g.readAct (entryName x)) = some cap)
    {fn : SourceFn} (hg : fn ∈ (R.source src).fns) (name : (SPt.of g.point).fn = fn.name)
    {body : Body R.BodyTy} (row : FnRow R w src fn body)
    {i j : Nat} (node : w.nodeOf g.point = some (i, j))
    {current : Body R.BodyTy} (code : (R.bodies src)[i]? = some current) : current = body := by
  have past := soFar_before so sub
  have runs := h.runsAt free (newest_reached past.execution)
  have read := Others.read_ready runs.toLandsAt ready
  rw [read] at saved
  obtain ⟨W, first, before, begins, _, sid, act, ⟨_, _, begun⟩, path⟩ :=
    begun_at_ready runs past.execution (ClauseReads.direct_before runs.toLandsAt covered past) ready ref saved
  have here : Ready made W.call.strand g := by rw [sid]; exact ready
  obtain ⟨_, _, entered, _⟩ := begun.running
  obtain ⟨_, ⟨k, point⟩, _⟩ := ready_of_path (R := w.realized src env start received)
    begun.under entered.1 path runs.source here act.symm
  have atNode : w.nodeOf g.point = some (W.call.fn, k) := point
  have index := (Prod.mk.inj (Option.some.inj (node.symm.trans atNode))).1
  have same := body_eq_of_entry (before := before) begun.under h covered free so sub
    (by rw [sid, act]; exact begins) here (read.trans act.symm) hg name row
  have selected : (R.bodies src)[W.call.fn]? = some W.body := begun.under.body
  rw [index] at code
  exact (Option.some.inj (code.symm.trans selected)).trans same

/-- Match the field offsets of the evaluated operand to the caller cut.
For a range use the ordinal in the original capture. -/
theorem operand_below {σ : StateSetting} {st : State σ} {v : SValuation}
    {a : ArrivalAt σ} {t : RefTarget} {arg c : Held} {d : FormalReads}
    {ver : String} {rows : List RowEntry} {p : Place} {path : Path}
    (laws : StateLaws σ) (cov : CoversUnder σ st a v) (rooted : st.formalsRooted = true)
    (target : OperandTarget st v t arg) (formal : st.formal? t.root = some d)
    (found : st.rootVer t.root = some ver) (cap : a.capture d = some c)
    (fields : FieldRegion t d) (selected : RowsSelected σ st rows)
    (hp : p ∈ heldPlaces arg) (placed : CallWrites.placeOf c path = some p) :
    BelowCut rows d c p path := by
  obtain ⟨region, member, steps, written, pre⟩ := fields
  obtain ⟨_, atBase, agree⟩ := cov.2.2.2.1 _ (mem_of_lookup _ found)
  dsimp only at agree atBase
  unfold RootAgreement at agree
  rw [formal] at agree
  obtain ⟨other, _, parts⟩ := Iterations.formalParts_of laws agree
  have eq := Option.some.inj ((CallWrites.formal_frame cov rooted (mem_of_lookup _ found)
    formal parts).1.symm.trans cap)
  subst other
  obtain ⟨e, mem, cat, param, cut, _⟩ :=
    selected _ _ _ _ formal found parts.verTy region member _ _ c parts.held (fun _ => none)
  refine BelowCut.of_fields mem cat param cut written pre placed ?_
  intro base keys same
  subst c
  have typed := parts.held
  simp only [captureTyped, Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at typed
  obtain ⟨⟨ordinary, rfl⟩, _⟩ := typed
  have offsets := ((target.fields d formal ordinary).2 _ _
    ((congrFun cov.2.1 _).trans atBase) parts.entryTy).1
  have hit : p ∈ arg.targets.getD [] := by cases arg <;> exact hp
  have actual := (offsets _ rfl p hit).2
  cases Option.some.inj placed
  simpa only [List.drop_left] using actual

/-- Take the version comparison and the reached rows from one caller
entry. Attribution here concerns the actual argument, before rowPlaces
can enumerate any writes. Empty ranges need a writer but no element. -/
theorem formal_source_at_host (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (history : DescribedSoFar (R := R) src env start received m prior)
    (sub : (made :: earlier) <:+ prior)
    (ready : Ready made s g) (frames : FramesAgree) (reach : ParametersReachStorage)
    (filled : EveryDescribed ThroughWritesFilled)
    (cuts : ∀ fn ∈ (R.source src).fns, ∀ body : Body R.BodyTy, FnRow R w src fn body →
      RunCuts R src s g.readAct fn.name body.row (knownOf R src fn) (UsedIn R src fn.name) (made :: earlier))
    {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {out : SValuation → Prop}
    {v : SValuation} {root : String} {d : FormalReads} {arg : Held}
    (edge : OnEdge R src made earlier s g [] st a out) (rooted : st.formalsRooted = true)
    (entryAt : a.entry = (R.reading src made earlier s g).entry)
    (hv : out v) (cov : CoversUnder (R.setting src) st a v) (formal : st.formal? root = some d)
    (empty : heldPlaces arg = [] → ∃ region, region ∈ d.writes)
    {ref : String}
    (source : (∀ f ∈ (R.source src).fns, (SPt.of g.point).fn = f.name →
        ∀ body, FnRow R w src f body →
          ∃ e ∈ body.row, e.cat = .writes ∧ e.path.param = d.parameter ∧ e.path.steps = []) ∨
      (∃ t, t.root = root ∧ OperandTarget st v t arg ∧ FieldRegion t d) ∨
      HostCallerCoverage w src made g d arg ∨
      (∀ p ∈ heldPlaces arg, attributedWrite st a root p = true)) :
    ∃ rows alive, AtFormals st v (ValueAt (R.setting src) rows alive a.store) ∧
      (heldPlaces arg = [] → Tracked rows alive root d) ∧
      ∀ c, a.capture d = some c → ∀ p ∈ heldPlaces arg,
        (∃ path, CallWrites.pathOf st v root ref p = some path) → ∃ path, BelowCut rows d c p path := by
  have so := soFar_before history sub
  obtain ⟨initial, first, pre, post, inputs, listed, rfl, from_, taken⟩ := id edge
  rw [List.append_nil] at listed
  have origin : Origin R src made earlier s g.readAct (SPt.of g.point) initial first inputs :=
    .inr ⟨g, rfl, rfl, from_⟩
  obtain ⟨fn, hg, name, _⟩ := origin_row h covered free so origin
  obtain ⟨⟨u, given, _⟩, _⟩ := FormsProof.acts_back taken ⟨v, hv, cov⟩
  obtain ⟨body, row, begins⟩ := origin_start h covered free so origin ⟨u, given⟩ hg name
  have formed := transfers_formed R src h.accepts h.reads _ _ _ listed
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  have now := begins.acts h.laws formed.1 (known_along h hg listed name).2 taken ⟨v, hv⟩
  obtain ⟨saved, reached⟩ := now.rows h.laws (row.selected h hg listed name) cov rooted
  have cases_ : OriginCases R src made earlier s g.readAct (SPt.of g.point).fn body.row
      (knownOf R src fn) (UsedIn R src fn.name) := by
    rw [name]
    exact cases_for_row h covered free so filled hg row (cuts fn hg body row)
  have lasts : Lasting (knownOf R src fn) (UsedIn R src fn.name) (fun _ => False) a :=
    fun _ _ no => no.elim
  have values := cases_.values (runsKnown covered acceptedCodeFormed h.static)
    h.accepts origin listed taken lasts v hv cov
  obtain ⟨ver, _, c, found, _, capture, _⟩ := values root d formal
  have cap := captured h.laws cov formal found (parameter_root rooted formal found) capture
  obtain ⟨_, _, agree⟩ := cov.2.2.2.1 (root, ver) (mem_of_lookup _ found)
  dsimp only at agree
  unfold RootAgreement at agree
  rw [formal] at agree
  obtain ⟨originalCap, _, parts⟩ := Iterations.formalParts_of h.laws agree
  have rows := reached _ _ _ _ _ formal found parts.verTy cap
  refine ⟨body.row, _, values, ?_, ?_⟩
  · intro none
    obtain ⟨region, mem⟩ := empty none
    obtain ⟨e, he, write, param, _⟩ := rows region mem
    exact tracked_row he write param
  intro other held p hp named
  have eq := Option.some.inj (held.symm.trans cap)
  subst other
  rcases source with whole | fields | physical | attr
  · obtain ⟨e, he, write, param, all⟩ := whole fn hg name body row
    obtain ⟨path, selected⟩ := named
    have same : a.sameBut a := ⟨rfl, rfl, rfl, fun _ _ _ _ => rfl⟩
    obtain ⟨original, frame, savedAt⟩ := CallWrites.root_capture h.laws cov rooted same (mem_of_lookup _ found)
    have equal := Option.some.inj ((savedAt d formal).symm.trans cap)
    subst original
    exact ⟨path, below_whole he write param all (frame.path ref p path selected)⟩
  · obtain ⟨t, rfl, operand, region⟩ := fields
    obtain ⟨path, selected⟩ := named
    have same : a.sameBut a := ⟨rfl, rfl, rfl, fun _ _ _ _ => rfl⟩
    obtain ⟨original, frame, savedAt⟩ := CallWrites.root_capture h.laws cov rooted same (mem_of_lookup _ found)
    have equal := Option.some.inj ((savedAt d formal).symm.trans cap)
    subst original
    exact ⟨path, operand_below h.laws cov rooted operand formal found cap region
      (row.selected h hg listed name) hp (frame.path ref p path selected)⟩
  · obtain ⟨idx, jdx, current, point, code, physical⟩ := physical
    have refCap : ∀ u, originalCap ≠ .owned u := by
      intro u eq
      have held := parts.held
      rw [eq] at held
      cases held
    have savedAt := (saved.entry root d formal).trans
      (CallWrites.formal_frame cov rooted (mem_of_lookup _ found) formal parts).1
    rw [entryAt] at savedAt
    have same := caller_body_at_host h covered free history sub ready refCap savedAt hg name row point code
    subst current
    obtain ⟨e, he, write, param, z, selected, covers⟩ := physical p hp
    have runs := h.runsAt free (newest_reached so.execution)
    obtain ⟨i, j, b, f, view, n, o, node⟩ :=
      OwnWriteApart.nodeRow_of runs (h.rowsApart free so.inOrder) ready
    obtain ⟨_, reaches⟩ := reach frames R w permits src env start received h free made earlier so s g ready
      i j node.node b f view n o node.code node.view
    have entry := reaches.entered _ _ _ _ edge root d c formal cap
    rw [param, entry] at selected
    exact cut_below_selected he write param selected covers
  have under : ∃ e ∈ body.row, e.cat = .writes ∧ e.path.param = d.parameter ∧
      UnderEntry a.entry g.readAct e p := by
    refine attributed_region formal cap found parts.verTy ?_ (attr p hp)
    intro region mem _
    obtain ⟨e, he, write, param, selected⟩ := rows region mem
    exact ⟨e, he, write, param, by rw [param, saved.entry _ _ formal, cap], selected⟩
  obtain ⟨e, he, write, param, z, selected, covers⟩ := under
  rw [param, saved.entry _ _ formal, cap] at selected
  exact cut_below_selected he write param selected covers

end Kernel.DescribeProof.HostCalls
