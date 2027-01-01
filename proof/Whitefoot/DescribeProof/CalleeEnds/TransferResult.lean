module

public import Whitefoot.DescribeProof.CalleeEnds.BodyEntry
public import Whitefoot.DescribeProof.CalleeEnds.TransferExit
public import Whitefoot.DescribeProof.Forms.RootsApart
public import Whitefoot.DescribeProof.ResultDeclaration
public import Whitefoot.DescribeProof.ReturnSlots
public import Whitefoot.DescribeProof.Returns.Serving

/-!
# The logical return of a transfer's call (part L8) [CALL-6]

Once the activation a transfer began has an end, the transfer's call has
returned in the symbolic code: its clauses hold (`source_result`) and its writes
are replayed (`transfer_kept`). The code then takes the replaced activation from
the call to an end of its own, where only roots leave (`transfer_end`). No row of
that activation runs again, and the machine's frames are as they were.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open StateProof FormsProof ClauseReads ReadyArrivalsProof Returns FramesAlike

variable {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
  {env : Env} {start : EntryStart} {received : start.Formed}
  {W : CallWrites.Ongoing (w.realized src env start received).run}
  {n m v a b first second atEnd : Machine SourcePt}
  {later earlier prior since later' : List (Machine SourcePt)} {st z y under : Strand SourcePt}
  {old g h f k' : Frame SourcePt} {k : Nat} {before₀ store out : Store} {events evs : List RowEvent}
  {args₀ args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))} {rs : List Owned}
  {rt : Root → Option R.BodyTy} {fn : SourceFn} {n' : Machine SourcePt}
  {q : SPt} {before post : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
  {σ : State (R.setting src)} {inputs values : SValuation → Prop} {a1 a2 : ArrivalAt (R.setting src)}
  {x : ExitPoint (R.setting src)}

theorem leaving_roots {σ : StateSetting} : ∀ {acts : List (Act σ)}, Formed.AllLeave acts →
    ∃ roots : List String, acts = roots.map Act.leave
  | [], _ => ⟨[], rfl⟩
  | act :: acts, all => by
    obtain ⟨root, rfl⟩ := all act List.mem_cons_self
    obtain ⟨roots, rfl⟩ := leaving_roots all.tail
    exact ⟨root :: roots, rfl⟩

/-- **The activation a transfer ended has an end in the symbolic code**, given
that the activation the transfer began has one. Its contract is read in its own
entry record, the store of the last row and its own history. -/
theorem transfer_end (pr : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (covered : StepStaysCovered) (others : OthersAndAtomic)
    (codeFormed : AcceptedCodeFormed)
    (soM : DescribedSoFar (R := R) src env start received m earlier)
    (ex : Execution (R.started src start received) env (n :: later))
    (S : Serving w src env start received W first (second :: since) y f before₀ args₀ rt)
    (L : LastRow w src env start received W first second since n later under h out evs (.ret rs))
    (ended : atEnd.store = out) (moved : h.act ≠ W.call.act)
    (mem : fn ∈ (R.source src).fns) (own₀ : f.point = entryOf fn) (named : fn.name = old.point.fn) (current : W.At m)
    (entry₀ : (R.reading src m earlier W.call.strand old).entry = first.store)
    (P : Replacement w src env start received W (n :: later) m v earlier a prior st old z g k store events args rel)
    (point : g.point = entryOf fn)
    (at_ : ArgumentsAt R src m earlier W.call.strand old q before info [] σ inputs a1 values)
    (handed : EntryRows.Passed R src m earlier W.call.strand old st store events (.tail g.point args rel) fn args σ
      before info inputs a1 values)
    (kept : TransferKept R src a g.act h.act W.Old store atEnd (σ.applyAll before) info a1 values a2
      (R.history src (contractHistory g.act h.act a.trace atEnd.trace))
      (R.history src (contractHistory W.call.act h.act first.trace atEnd.trace))
      (parameters g.act info args) (bodyResult info h.act rs))
    (rootless : Formed.Rootless before) (hx : x ∈ (R.symbolic src).exits) (here : x.point.fn = fn.name)
    (leads : SymCode.into (R.symbolic src) x.point = .step q post) (leaves : Formed.AllLeave post)
    (forwards : ∀ ty, ((R.stateParams src).declared fn.name).map (·.resultTy) = some ty →
      Forwards (⟨x.value, x.info⟩ : SymExit) ty info)
    (own' : k'.readAct = g.act) (initial' : (R.reading src n' later' W.call.strand k').entry = a.store)
    (end_ : LogicalEnd R src g.act fn.name (R.reading src n' later' W.call.strand k') rs atEnd.store
      (R.history src (contractHistory g.act h.act a.trace atEnd.trace))) :
    LogicalEnd R src W.call.act fn.name (R.reading src m earlier W.call.strand old) rs atEnd.store
      (R.history src (contractHistory W.call.act h.act first.trace atEnd.trace)) := by
  letI := R.bodyTypes src
  have code := acceptedCodeFormed R src pr.accepts pr.reads
  have formed := continuation_formed code at_.into at_.state
  have reachM := newest_reached soM.execution
  have atA := pr.runsAt free P.first.1
  have actM : old.readAct = W.call.act :=
    (Others.read_ready (pr.runsAt free reachM).toLandsAt P.row.ready).trans P.outgoing
  have plainM := Others.ready_plain (pr.runsAt free reachM) P.row.ready
  have callee := handed.callee
  have began : W.first.val = W.call.act.2 := S.ready.first
  obtain ⟨sig, entrySig, _⟩ := pr.reads.entry fn mem
  obtain ⟨v₀, hv₀, cov₀⟩ := handed.covers
  have args₀ := kept.given v₀ hv₀ cov₀
  obtain ⟨atEntry, listed⟩ := at_entry (info := info) (passed := args) g.act
  have plain : ∀ x ty c, (R.setting src).constant x = some (ty, c) → (R.setting src).referent ty = none :=
    fun x ty c hc => (pr.reads.constants x ty c hc).1
  have shape := returnShape_of formed
  -- What the clauses of the call read is there.
  have there : ∀ e ∈ parameters g.act info args, info.readsThrough e.name →
      ((R.setting src).referent e.ty).isSome = true → ∀ (initial final : Store) (hist : (R.setting src).History),
        (R.setting src).refValid hist e.root = (R.setting src).refValid
          (R.history src (contractHistory g.act h.act a.trace atEnd.trace)) (.binding g.act (entryName e.name)) →
        HeldAgree initial a1.store e.held → HeldAgree final atEnd.store e.held →
        ∀ early, PassedThere (R.setting src) initial final hist early e := by
    intro e he read _ initial final hist same early late atEntry
    exact (kept.reads e he read).there pr.static same
      (fun p hp => (early p hp).trans (congrArg (fun s => s.get? p) kept.stored)) late atEntry
  have now : ∀ e ∈ parameters g.act info args, info.readsThrough e.name → HeldAgree a2.store atEnd.store e.held :=
    fun e he read p hp => kept.kept p ((kept.reads e he read).roots p (List.mem_append_left _ hp))
  have firstSame : ConstantsKept (R.setting src).toRelSetting a.store a1.store :=
    argument_constants pr.reads P.first.1 reachM at_.taken hv₀
  have stand : ∀ x, ((R.setting src).constant x).isSome = true → (a2.store.get? ⟨.constant x, []⟩).isSome = true := by
    intro x hx
    obtain ⟨⟨t, c⟩, hc⟩ := Option.isSome_iff_exists.1 hx
    obtain ⟨_, present, -⟩ := EntryRows.constant_there (env := env) (received := received) pr.reads hc
    have eq := (firstSame x t c hc).trans (kept.same.2.2.2 x t c hc)
    rw [← FrameStep.get?_of_root (q := ⟨.constant x, []⟩) eq, present a P.first.1]
    rfl
  have available : ∀ v, values v → CoversUnder (R.setting src) (σ.applyAll before) a1 v →
      ∀ cl tag, (cl, tag) ∈ info.returnClauses → ∀ u ∈ cl.readUses, info.capturedCount u = false →
        u.available (R.setting src) (returnFrame (R.setting src) (parameters g.act info args) (bodyResult info h.act rs)
          a1.store a2.store (R.history src (contractHistory g.act h.act a.trace atEnd.trace))) := by
    intro v hv cov
    have given := kept.given v hv cov
    refine return_available pr.laws plain shape given.1 given.2.1 rfl ⟨_, rfl⟩ stand
      (fun e he none_ => (parameter_held formed given he).1 none_) ?_
    intro cl tag hs u hu early sel physical e he name refers
    have read : info.readsThrough e.name := ⟨cl, tag, hs, u, hu, name.symm, (by rw [sel]; rfl), physical⟩
    exact there e he read refers a1.store a2.store _
      (by rw [atEntry e he ((parameter_held formed given he).2 refers)]) (fun _ _ => rfl) (now e he read) early
  -- The activation the transfer began guarantees them.
  have old_ : ∀ e ∈ parameters g.act info args, HeldAgree a.store a1.store e.held := by
    intro e he p hp
    cases refers : (R.setting src).referent e.ty with
    | none =>
      obtain ⟨u, eq⟩ := (parameter_held formed args₀ he).1 refers
      rw [eq] at hp
      cases hp
    | some rty =>
      have param : (e.name, e.ty) ∈ info.ctx.params := by
        rw [← args₀.1]
        exact List.mem_map.2 ⟨e, he, rfl⟩
      have older := P.reference_old pr current began mem point callee at_.into param refers (listed e he) p hp
      exact (FrameStep.get?_of_root (P.old_kept atA.source older)).trans
        (congrArg (fun s => s.get? p) kept.stored).symm
  have given : ResultGiven R src info a1
      { a2 with history := R.history src (contractHistory g.act h.act a.trace atEnd.trace) }
      (parameters g.act info args) (bodyResult info h.act rs) :=
    source_result covered pr.accepts pr.reads pr.laws pr.counted mem end_ entrySig at_.into callee formed args₀
      ⟨rfl, rfl⟩ rfl atEntry listed P.received P.first.1 initial' own' there kept.counts firstSame kept.same.2.2.2 old_
      (fun _ _ _ => rfl) now
  -- The call returns to the replaced activation in the symbolic code.
  have back : SymReturn (R.symbolic src) (R.derives src) (SPt.of old.point)
      (R.reading src m earlier W.call.strand old) inputs a1 values a2 q a2
      (FromCall (σ.applyAll before) info a1 a2 (bodyResult info h.act rs).held values) :=
    .mk q (SPt.of old.point) before [] info σ (R.reading src m earlier W.call.strand old) a1 a2 a2 inputs values _
      (parameters g.act info args) (bodyResult info h.act rs)
      (R.history src (contractHistory g.act h.act a.trace atEnd.trace)) at_.into at_.state at_.taken
      (fun v hv cov => ⟨kept.call v hv cov (available v hv cov), kept.given v hv cov⟩)
      given.typed given.posts given.invariants (.nil _ _ _) fun op hop => by
        rw [callee, pr.reads.rows.source fn mem] at hop
        cases hop
  have run : R.Run src q a2 (FromCall (σ.applyAll before) info a1 a2 (bodyResult info h.act rs).held values) :=
    return_run (traced_run at_.traced) back
  obtain ⟨T, _, state, _, _, _⟩ := covered _ _ _ _ _ _ pr.laws pr.sound pr.accepts.headers code run
  have wellCalled : Extend.WF (callContinuation (R.setting src) (σ.applyAll before) info) :=
    (Extend.callContinuation_wf pr.laws (Extend.wellFormed_iff.1 handed.wellFormed) formed).2
  have madeT : T = (callContinuation (R.setting src) (σ.applyAll before) info).readMeasures := by
    obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (state_made code.1 state)
    have at' : stateAt (R.symbolic src) (R.derives src) (SPt.of old.point) = some σ := at_.state
    rw [at_.into] at made
    simp only [transferRule, at', Option.map_some, Option.some.injEq] at made
    rw [← eq, ← made]
    rfl
  -- None of its roots is at a copy that the entry kept of a reference.
  obtain ⟨roots, rfl⟩ := leaving_roots leaves
  have placed := (others covered codeFormed R w permits src env start received pr free m earlier soM).placed
  have apart : ∀ r ∈ T.roots, ∀ p, a2.place r.1 = some p →
      p.root ∉ fn.params.map fun y => Root.binding W.call.act (entryName y) := by
    intro r hr p place inside
    obtain ⟨y, hy, eq⟩ := List.mem_map.1 inside
    rw [madeT, (Extend.readMeasures_more pr.laws wellCalled).quiet.roots] at hr
    obtain ⟨r', hr', name⟩ := DescribeProof.caller_roots pr.laws rootless handed.wellFormed formed r hr
    rw [kept.same.2.1, at_.place, ← name] at place
    have whole := placed W.call.strand old P.row.ready σ at_.state r' hr' p place
      (.inl ⟨entryName y, by rw [← eq, actM]⟩)
    have same : Root.binding W.call.act (entryName y) = Root.binding old.readAct r'.1 := by
      rw [eq, whole]
      rfl
    exact declared_entries_apart pr.accepts pr.reads pr.laws mem named.symm plainM at_.state hr' hy (Root.binding.inj same).2.symm
  obtain ⟨hist, out', taken, keeps⟩ := taken_leaves_keeping pr.validity
    (fn.params.map fun y => Root.binding W.call.act (entryName y)) roots a2 T
    (FromCall (σ.applyAll before) info a1 a2 (bodyResult info h.act rs).held values) apart
  have ends : R.Run src x.point { a2 with history := hist } out' :=
    .step q x.point (roots.map Act.leave) T a2 _ _ out' leads state run taken
  obtain ⟨settled, _, _, _, placedCode, _⟩ := RootTypes.part_placed R src pr.accepts pr.reads pr.laws mem
  have bindings : ∀ x, referentBinding x = none →
      (R.reading src m earlier W.call.strand old).place x = some (.binding W.call.act x) := by
    intro x own
    have here : (R.reading src m earlier W.call.strand old).place x = some (Place.binding old.readAct x) := by
      show placesAt _ _ _ _ x = _
      unfold placesAt
      rw [own]
    rw [here, actM]
  have resultTy : ((R.stateParams src).declared fn.name).map (·.resultTy) = some info.resultTy := by
    obtain ⟨d, decl, _, _, ty⟩ := continuation_declared pr.reads at_.into
    rw [← callee, decl, ty]
    rfl
  refine ⟨⟨x, hx, here, _, out', ends, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨kept.same.1.trans at_.entry, fun start' sig' into same y hy => ⟨?_, fun p held place value refers => ?_⟩⟩
    · show a2.place y = _
      rw [kept.same.2.1, at_.place]
    · have place' : (R.reading src m earlier W.call.strand old).place y = some p := by
        rw [← at_.place, ← kept.same.2.1]
        exact place
      have value' : (R.reading src m earlier W.call.strand old).entry.get? p = some held := by
        rw [← at_.entry, ← kept.same.1]
        exact value
      obtain ⟨param, _, _, _, _, _, _, _, _, _, _, copy, ts, targets, eq⟩ :=
        S.reference pr mem own₀ into same hy entry₀ bindings place' value' refers
      refine ⟨fun q' hq => kept.kept q' (S.older copy targets q' (eq ▸ hq)), ?_⟩
      have same := keeps (.binding W.call.act (entryName y)) (List.mem_map.2 ⟨y, param, rfl⟩)
      rw [kept.history] at same
      exact same
  · intro T' state' ty declared
    obtain ⟨T'', v, state'', _, cov, _⟩ := covered _ _ _ _ _ _ pr.laws pr.sound pr.accepts.headers code ends
    obtain rfl := Option.some.inj (state''.symm.trans state')
    have value := returned_value pr.laws placedCode.formed placedCode.wf back state at_.into (.inl (forwards ty declared))
    have receives : Receives (fun p acts => p = q ∧ acts = roots.map Act.leave)
        (SymCode.into (R.symbolic src) x.point) := by
      rw [leads]
      exact ⟨rfl, rfl⟩
    exact arriving_value pr.laws placedCode.formed placedCode.wf receives state taken (.step leads) state' ⟨v, cov⟩
      fun _ => value.supplies pr.laws (placedCode.wf _ _ state)
  · intro T' state' v hv _
    obtain rfl := Formed.step_state code state state' leads
    obtain ⟨u, hu, keep, _⟩ := Formed.leaves_back taken leaves v hv
    have value := (ResultDeclaration.result_value pr.laws handed.wellFormed formed given.typed hu).1
    have grown := Grows.measures pr.laws wellCalled.wellFormed
    rw [← madeT] at grown
    have valueT := grown.holds (Identities.keeps_refl _ u) value
    obtain ⟨_, _, postOk⟩ := formed_into code state'
    rw [leads] at postOk
    have at' : stateAt (R.symbolic src) (R.derives src) q = some T := state
    simp only [Into.formedIn, at', Option.map_some, Option.getD_some] at postOk
    have more := Grows.acts pr.laws grown.two postOk
    have named : info.result = x.value := (forwards _ resultTy).1
    rw [← named]
    exact (more.trans (Grows.measures pr.laws more.two)).holds keep valueT
  · intro start' sig' into same o _ t _ y early _ param _ need p held place value refers
    rw [ended]
    exact S.valid pr free ex L moved mem own₀ entry₀ bindings into same param need place value refers

#print axioms transfer_end

end Kernel.DescribeProof.CalleeEnds
