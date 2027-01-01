module

public import Whitefoot.DescribeProof.StableBindings
public import Whitefoot.SafetyProof.EdgeSettling

/-! # The parameters whose referents the source reads keep their references

A reference binding whose referent is read in a function leads to a parameter
that no statement of the function assigns (`used_parameter`). The activation
runs that function from its first reading on, so each later row of it leaves
the parameter's reference in place (`FixedSteps.of_source`). -/

@[expose] public section


namespace Kernel.SafetyAssembly.Input

open DescribeProof DescribeProof.FormalsApart ReferentVersions StateProof PrefixInduction ReadyArrivalsProof
open SourceJoins (RowsSettle siteCode_rowsSettle sitesFollow_of_formed)

variable {R : Reader} {src : SourceProgram} {m : Event} {xs : Path} {s : StrandId} {act : ActId}

/-- What the source says of a parameter whose referent a use reads. -/
theorem used_parameter (know : RunsKnown R src) (accepts : R.Accepts src) {fn : SourceFn}
    (member : fn ∈ (R.source src).fns) {r : String} {d : FormalReads} (used : UsedIn R src fn.name r)
    (found : (knownOf R src fn).lookup r = some d) :
    d.parameter ∈ fn.params ∧ isReference fn ((fnPositions fn).length + 1) d.parameter = true ∧
      rebindsRoot fn (fnPositions fn) d.parameter = false := by
  obtain ⟨g, mem, name, holder, pos, points⟩ := used
  obtain rfl := Formed.function_same know.reads member mem name
  have passed := (KnownReferents.source_sound accepts know.reads know.laws fn member).passes holder r d
    ⟨pos, points⟩ (StateProof.mem_of_lookup _ found)
  refine ⟨passed.1, ?_, passed.2.stable⟩
  have listed := (passed.2.param know.reads member passed.1).1
  rw [isReference, Bool.or_eq_true]
  exact .inl (by simpa using listed)

/-- The function of a frame that runs in the activation `act` is the one the
activation's first reading stands in. -/
private theorem running_function {env : Env} {start : EntryStart} {received : start.Formed}
    (know : RunsKnown R src) (accepts : R.Accepts src) (formed : SitesFormed (R.code src))
    (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (once : (R.typing src).SettlesAsRows (R.code src).base.params (R.code src).base.source)
    {u : Event} {ys : Path} (ex : Execution (R.started src start received) env (u :: ys)) (none_ : NoneTaken u)
    (apart : ∀ v zs, v :: zs <:+ ys → ¬ Race v.trace)
    (places : RowsNameTheirPlaces (P := SourcePt) (R.started src start received) env) (live : u.ended = none)
    {n : Event} {zs : Path} {f : Frame SourcePt} {p e : SPt} {a : ArrivalAt (R.setting src)}
    (began : BeganWith R src s act (u :: ys) p a n zs f e) {fn : SourceFn} (member : fn ∈ (R.source src).fns)
    (name : p.fn = fn.name) {y : Strand SourcePt} (hy : y ∈ u.strands) (mode : y.mode = .run)
    {g : Frame SourcePt} {gs : List (Frame SourcePt)} (stack : y.frames = g :: gs) (own : g.act = act) :
    MemberStacks.fnOf (R.code src) g.point = some fn := by
  obtain ⟨plain, ownAct, _⟩ := first_outside ex none_ accepts formed texts once places apart began
  have settle := siteCode_rowsSettle (c := R.started src start received) accepts.contexts formed
    (sitesFollow_of_formed formed) texts once
  have keeps := MemberStacks.places_keep (b := R.started src start received) accepts.contexts formed texts once
  have reach := newest_reached (execution_suffix _ n zs ex began.sub)
  have path := ObjectsMade.reaches_between ys u ex began.sub
  obtain ⟨_, x, look, _, _, running, rest, frames⟩ := began.ready
  have hx := List.mem_of_find?_eq_some look
  have inv := FrameReach.struct_reaches reach
  have mine : (act, MemberStacks.placeOf (R.code src) f.point) ∈
      MemberRoles.rolesBy (MemberStacks.placeOf (R.code src)) x.mode x.frames := by
    rw [running, frames, ← ownAct]
    exact List.mem_map.mpr ⟨f, List.mem_cons_self, rfl⟩
  have there : FrameStep.Allocated n act := by
    refine inv.allocated hx (List.mem_append_left _ ?_)
    have acts := List.mem_map_of_mem (f := Prod.fst) mine
    rw [MemberRoles.roleActs] at acts
    exact acts
  have late : (act, MemberStacks.placeOf (R.code src) g.point) ∈
      MemberRoles.rolesBy (MemberStacks.placeOf (R.code src)) y.mode y.frames := by
    rw [mode, stack, ← own]
    exact List.mem_map.mpr ⟨g, List.mem_cons_self, rfl⟩
  obtain ⟨z, hz, _, role⟩ := MemberRoles.earlierRole settle keeps reach path live hy late there
  have eq : MemberStacks.fnOf (R.code src) g.point = MemberStacks.fnOf (R.code src) f.point :=
    (congrArg Prod.fst (MemberRoles.oneRole inv hx hz mine role)).symm
  rw [eq]
  unfold MemberStacks.fnOf
  rw [plain]
  have at_ : f.point.fn = fn.name := began.fn.symm.trans name
  change (R.source src).fn? f.point.fn = some fn
  rw [at_]
  exact Formed.found_fn know.reads member

/-- No step of the history binds a reference at a parameter whose referent the
source reads, once its activation has begun. A member's row is left to its own
frame: `outside` says no frame that reads the activation stands in one. -/
theorem FixedSteps.of_source (w : Witness R) {env : Env} {start : EntryStart} {received : start.Formed}
    (know : RunsKnown R src) (accepts : R.Accepts src) (formed : SitesFormed (R.code src))
    (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (once : (R.typing src).SettlesAsRows (R.code src).base.params (R.code src).base.source)
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (caller : start.CallerPlain)
    (apart : ∀ u ys, u :: ys <:+ xs → ¬ Race u.trace)
    (ex : Execution (R.started src start received) env (m :: xs)) (none_ : NoneTaken m)
    (places : RowsNameTheirPlaces (P := SourcePt) (R.started src start received) env)
    (realized :
      letI := R.bodyTypes src
      let A := w.realized src env start received
      ∀ u ys, u :: ys <:+ xs → RowsRealize A.code A.env A.tc A.pr A.prog A.nodeOf A.val u)
    (outside : ∀ u ys, u :: ys <:+ xs → ∀ y ∈ u.strands, y.mode = .run → ∀ g gs, y.frames = g :: gs →
      g.readAct = act → g.point.inside = none)
    {ms : Path} {p : SPt} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop} (within : ms <:+ m :: xs)
    (trace : R.Traced src s act ms p a inputs) {fn : SourceFn} (member : fn ∈ (R.source src).fns)
    (name : p.fn = fn.name) {r : String} {d : FormalReads} (used : UsedIn R src fn.name r)
    (found : (knownOf R src fn).lookup r = some d) :
    FixedSteps R src m xs s act d.parameter := by
  obtain ⟨param, ref, fixed⟩ := used_parameter know accepts member used found
  apply FixedSteps.of_rows w apart ex none_ places realized
  intro v u ys sub begun _ t st taken look _ mode g gs stack own _ _ _ store events ctl ran
  have prior : u :: ys <:+ xs := by
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · rw [(List.cons.inj eq).2]
      exact List.suffix_refl _
    · exact (List.suffix_cons _ _).trans shorter
  have exu := (execution_tail (execution_suffix _ v (u :: ys) ex sub)).2
  have whole : u :: ys <:+ m :: xs := prior.trans (List.suffix_cons _ _)
  have noneU := noneTaken_suffix xs m u ys ex none_ whole
  have reach := newest_reached exu
  have step : stepAt (R.started src start received) env u (.strand t) = some v := taken
  have live : u.ended = none := running_of_stepAt step
  have early : ∀ v zs, v :: zs <:+ ys → ¬ Race v.trace := fun v zs part =>
    apart v zs (part.trans ((List.suffix_cons u ys).trans prior))
  have hy := List.mem_of_find?_eq_some look
  have settle := siteCode_rowsSettle (c := R.started src start received) accepts.contexts formed
    (sitesFollow_of_formed formed) texts once
  have good : (R.code src).Good g.point :=
    (SourceStops.settled settle reach st hy).1 g (by rw [stack]; exact List.mem_cons_self)
  have local_ : RowsStayLocalIn (R.started src start received) env u :=
    MemberRestriction.localRows (.step _ _ _ _ step (.refl _)) (places u v _ reach (apart u ys prior) step)
  have only : RowTargets.StoreOnly (MemberStacks.Declared (R.code src) u) u.store := by
    obtain ⟨seq, run, last, _⟩ := indexed exu
    have all := MemberStacks.declaredTargets (b := R.started src start received) (ms := seq) (j := ys.length)
      accepts.contexts formed texts once names know.reads.known.stored know.reads received caller
      (by rw [last]; exact local_) run (by rw [last]; exact noneU) (by rw [last]; exact live)
    rw [last] at all
    exact all
  have runs : g.point.caller = none → (R.code src).base.source.fn? g.point.fn = some fn := by
    intro plain
    have act_ : g.readAct = g.act := by
      simp [Frame.readAct, PointReading.act, SourcePt.callAct?, SourcePt.inside, plain]
    obtain ⟨q, c, given, begunTrace⟩ := begun
    obtain ⟨_, _, _, _, left⟩ := (traced_places know accepts exu begunTrace (List.suffix_refl _)).1
    have wide : BeganWith R src s act (m :: xs) q c _ _ _ _ := { left with sub := left.sub.trans whole }
    obtain ⟨_, _, _, _, right⟩ := (traced_places know accepts ex trace within).1
    have same := (same_first_reading ex none_ accepts formed texts once wide right).2.2.2.2.1
    have runs := running_function know accepts formed texts once exu noneU early places live left member
      (same.trans name) hy mode stack (act_.symm.trans own.symm)
    unfold MemberStacks.fnOf at runs
    rw [MemberStacks.memberOf_plain plain] at runs
    exact runs
  have quiet := MemberStacks.row_unbinding (b := R.started src start received) texts names
    know.reads.known.stored know.reads
    (MemberStacks.located (b := R.started src start received) accepts.contexts formed texts once reach noneU)
    hy mode stack good only (outside u ys prior st hy mode g gs stack own.symm) member runs param ref fixed ran
  rw [own]
  exact quiet

#print axioms used_parameter
#print axioms FixedSteps.of_source

end Kernel.SafetyAssembly.Input
