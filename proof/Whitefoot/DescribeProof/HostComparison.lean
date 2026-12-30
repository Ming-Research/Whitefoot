import Whitefoot.DescribeProof.EntryArguments
import Whitefoot.DescribeProof.Returns.Signature
import Whitefoot.SafetyProof.SelectedLanding

/-! # Comparing host references at the calling turn

The suffix in CallRow identifies the turn even if two machines have
equal stores. CallsAt uses the activation of the frame itself. On a
launch-free prefix the source reading uses that same activation.
-/

namespace Kernel.DescribeProof.HostCalls

open CallProof PrefixInduction EntryArguments StateProof ReadyArrivalsProof

theorem paths_at_host {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {ms : Nat → Machine SourcePt} {ss : Nat → StepSource} {n : Nat}
    (land : LandsOn w permits src env start received ms ss n)
    {s : StrandId} {act : ActId} {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {host : HostFn} {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    (row : CallRow R src (prior ms n) s act made earlier g strand store events
      (.host host args waits dest writes next))
    (e : EntryCall R.BodyTy) (reading : RunReading SourcePt R.OverlapPlace R.BodyTy) :
    letI := R.bodyTypes src
    let c := R.started src start received
    let r := w.realization src
    CallBasis (R.functions src) c r e (R.cells src) (R.answers src) w.views w.nodeOf.node w.callVal →
    (∀ j < n, CallsAt (R.functions src) c r (R.judges src) reading env e (R.cells src)
      (R.answers src) w.nodeOf.node w.callVal ms j) →
    (letI : PointReading SourcePt := PointReading.own SourcePt
     CoverTargetsHeldAt c env (R.functions src) r made) →
    ∀ fn i f b site actual, AtNode (R.functions src) r g.point fn i f b →
      (b.node i).callSite? = some site → boundaryOf (R.functions src) site.callee = some actual →
      ComparedPathsApart r made g fn i site actual := by
  letI := R.bodyTypes src
  intro c r basis turns targets fn i f b site actual node call resolved
  obtain ⟨j, lt, eq, _, cut, _, _⟩ := land.earlier row.before
  subst made
  obtain ⟨live, st, found, _, pending, mode, rest⟩ := row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans found)
  have run : RunningFrame c env (ms j) s strand g :=
    ⟨cut.inputs.path.reaches, live, row.running, pending, mode, rest⟩
  have plain := plainPoints_running (c := R.started src start received) (sourceJudged land.accepts)
    land.contexts.sites (sitesFollow_of_formed land.contexts.sites) land.rows.texts land.rows.once
    cut.launchFree (cut.launchAt _) run
  have own : g.readAct = @Frame.readAct SourcePt (PointReading.own SourcePt) g :=
    (SourcePt.reading_plain plain).1 g.act
  have judged := (turns j lt).comparedPathsApart basis targets run node call resolved
  constructor
  · simpa only [Realization.standsAt, Realization.placesAt, own] using judged.apart
  · simpa only [Realization.standsAt, Realization.selectedAt, Realization.placesAt, own] using judged.around
  · simpa only [Realization.standsAt, Realization.selectedAt, Realization.belowAt, own] using judged.below

/-- Argument moves cannot remove storage still occupied by a captured
reference. This transfers constants and all observed places, including
the support of a frozen index, before comparing the host effects. -/
theorem captures_before {σ : StateSetting} {sig : EntrySig σ} {info : CallInfo σ}
    {st : State σ} {before : List (Act σ)} {a a1 : ArrivalAt σ}
    {inputs values : SValuation → Prop} {v : SValuation} {params : List (RootEntry σ.toRelSetting)}
    (acts : Formed.ArgumentActs before) (formed : st.actsFormed before = true)
    (taken : ActsTaken σ st before a a1 inputs values) (hv : values v)
    (whole : ∀ x ver p, Act.write x [] .consumed ver ∈ before → a.place x = some p → p.path = [])
    (order : info.sig.params = sig.params) (ret : ReturnArgs σ (st.applyAll before) info v params)
    (captured : Captures sig a1.store params) :
    Captures sig a.store params ∧ comparisonParts σ sig a.store params = comparisonParts σ sig a1.store params := by
  have kept : ∀ e ∈ params, FramesAlike.HeldAgree a.store a1.store e.held := by
    intro e he p hp
    rcases (ret.2.2 e he).2 with ⟨_, _, _, own, _⟩ | ⟨_, ty, _, _, _, ref, _⟩
    · rw [own] at hp
      cases hp
    have mem : (e.name, e.ty, true) ∈ sig.params := by
      rw [← order]
      simp only [CallInfo.sig, ← ret.1, List.map_map, Function.comp_def]
      exact List.mem_map.mpr ⟨e, he, by simp [ref]⟩
    obtain ⟨other, _, _, found, _, cap, _⟩ := captured e.name e.ty mem ty ref
    have eq : other = e := eq_of_name (·.name) (List.nodup_cons.mp ret.2.1).2
      (List.mem_of_find?_eq_some found) he (eq_of_beq (List.find?_some found))
    subst other
    obtain ⟨_, now⟩ := EntryFrame.captured_present cap p hp
    exact (PassedLive.operands_back acts formed taken ⟨v, hv⟩ whole now).trans now.symm
  refine ⟨?_, Returns.comparison_same sig kept (acts_keepConstants taken hv).2.2⟩
  intro x ty mem t ref
  obtain ⟨e, y, q, found, tp, cap, sel⟩ := captured x ty mem t ref
  exact ⟨e, y, q, found, tp, EntryFrame.captured_agree
    (fun p hp => (kept e (List.mem_of_find?_eq_some found) p hp).symm) cap, sel⟩

/-- Direct host calls compare their captures before the result is written.
The caller has no installation step in another frame. -/
theorem compared_at_arguments {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {σ : StateSetting} {sig : EntrySig σ} {params : List (RootEntry σ.toRelSetting)}
    {r : Realization T SourcePt} {made : Machine SourcePt} {g : Frame SourcePt}
    {fn : String} {i : Nat} {site : CallSite} {actual : Boundary T K} {o : OverlapAt T}
    {tyOf : T → σ.Ty} {a1 : ArrivalAt σ}
    (laws : StateLaws σ) (lawful : LawfulCells o.tc) (formed : sig.formed = true)
    (regions : SuppliedRegions sig tyOf actual o)
    (captures : Captures sig made.store params)
    (operands : Interpreted r made g fn i site actual sig tyOf o params)
    (judged : ComparedPathsApart r made g fn i site actual)
    (moves : comparisonParts σ sig made.store params = comparisonParts σ sig a1.store params) :
    comparedApart σ sig a1.store params [] = true := by
  obtain ⟨rt, v, ch, positions, typed, paths⟩ := operands
  have parts := supplied_parts (σ := σ) (sig := sig) (params := params) (rt := rt)
    (EntryApart.argumentsTyped_of_laws laws) lawful formed regions positions captures typed
  have checked := direct_apart (σ := σ) (sig := sig) (params := params) judged paths parts
  unfold comparedApart at checked ⊢
  rw [← moves]
  exact checked

/-- The call signature omits the range table. Transfer the comparison
using the actual declaration and the clauses of its reference parameters. -/
theorem compared_signature {R : Reader} {src : SourceProgram} {t : CallTarget}
    {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    {d : DeclaredFn (R.setting src)} {info : CallInfo (R.setting src)}
    {params : List (RootEntry (R.setting src).toRelSetting)} {store : Store}
    {host : HostFn} {names : List String}
    (agree : DeclarationAgrees R src t sig ty written d) (kind : t.kind = .host host names false)
    (callee : info.callee = t.name) (contract : info.contract = d.contract) (ctx : info.ctx = d.ctx)
    (clauses : ParameterClausesAgree sig d)
    (checked : comparedApart (R.setting src) sig store params = true) :
    comparedApart (R.setting src) info.sig store params [] = true := by
  have order : info.sig.params = sig.params := by
    unfold CallInfo.sig
    simp only [ctx, agree.types, List.map_map]
    refine (List.map_congr_left fun p hp => ?_).trans (List.map_id sig.params)
    show (p.1, p.2.1, ((R.setting src).referent p.2.1).isSome) = p
    rw [agree.referents p hp]
  have same : info.contract = sig.contract := by
    rw [contract, agree.contract, (agree.host host names false kind).2.1]
    simp [Contract.promising]
  unfold comparedApart at checked ⊢
  rw [Returns.comparison_signature (other := info.sig) agree.formed order
    (callee.trans agree.name.symm) same]
  · exact checked
  · rintro ⟨x, ty, ref⟩ mem flag k member
    change ref = true at flag
    subst ref
    change (invariantPositions _ info.ctx).filterMap (carriedAt _ x k) = _
    rw [ctx]
    exact clauses x ty mem k member

end Kernel.DescribeProof.HostCalls
