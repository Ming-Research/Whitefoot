module

public import Whitefoot.StateProof.Call
public import Whitefoot.StateProof.CallReads
public import Whitefoot.StateProof.CallWrites
public import Whitefoot.StateProof.ReadMap
public import Whitefoot.StateProof.Extend
public import Whitefoot.DescribeProof.InPlaceSteps
public import Whitefoot.DescribeProof.ListCallsFill
public import Whitefoot.DescribeProof.ArgumentVersions
public import Whitefoot.DescribeProof.CallWay
public import Whitefoot.DescribeProof.Entries

/-!
# From an operation's arguments to the next arrival (#2192)

An operation with no reference arguments has no windows to compare.
This lets the argument and version proof for a body return apply at
the cut inside the row. The statement supplies the acts after that
cut and the moment at its end.
-/

@[expose] public section


namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof Arrivals
open _root_.Kernel.DescribeProof.Formed (liveEdges walkLeaves)

theorem windows_held {σ : StateSetting} {info : CallInfo σ} (refs : info.refs = [])
    (st : State σ) (v : SValuation) (store : Store) : WindowsHeld σ st info v store := by
  intro op _ t mem
  unfold TableCall.targets at mem
  obtain ⟨operand, present, target⟩ := List.mem_flatMap.1 mem
  unfold tableCall at present
  obtain ⟨name, _, value⟩ := List.mem_filterMap.1 present
  rw [refs, List.lookup_nil] at value
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 value
  cases target

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {m made : Machine SourcePt}
  {prior earlier : List (Machine SourcePt)} {s : StrandId} {f g : Frame SourcePt}
  {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {ctl : Control SourcePt}

/-- When the row finishes by jumping with no releases, the arrival already
has the whole store. Reading measures preserves its roots and versions. -/
theorem direct_result (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {next : SourcePt} (row : CallRow R src prior s f.readAct made earlier g strand store events (.goto next))
    (caller : next.caller = g.point.caller)
    {S : State (R.setting src)} {b : ArrivalAt (R.setting src)} {out : SValuation → Prop}
    (wf : S.WellFormed = true) (saved : store = b.store)
    (valid : ValidAs made s g.readAct events S b)
    (follow : ∀ v, out v → CoversUnder (R.setting src) S b v → versionsFollow (R.setting src) S v b = true)
    (empty : hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct = []) :
    R.Moment src m prior s f m.view [] ∧ TakenResult R src m prior s f S.readMeasures [] b out := by
  obtain ⟨_, stored, trace, moment⟩ := ListCalls.goto_arrival h free ex ready arrives row caller
  have kept := readMeasures_kept S
  have same := stored.trans saved
  refine ⟨moment, ?_, ?_, ?_, ?_, ?_⟩
  · intro rest perm
    obtain rfl := perm.eq_nil
    refine ⟨b, .nil _ _ (leaves_first ?_ fun _ mem => absurd (mem_ended.mp mem).1 List.not_mem_nil)⟩
    intro r mem
    rw [kept.roots] at mem
    change _ = refValid m.trace _
    rw [trace, afterRow_events, ← row.own]
    exact valid r mem
  · change Reader.holdsAt _ m.store _ = true
    rw [same]
    exact holds_of_same (Z := fun _ => True) ⟨fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩
      fun _ _ _ _ _ => ⟨trivial, fun _ _ _ _ _ => trivial⟩
  · rw [same]
    exact ⟨fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩
  · intro v hv cover
    have more := StateProof.measuresCover h.laws wf
    exact follows_same wf more.1 more.2.1.1.1 kept.roots kept.known (fun _ _ => rfl)
      (follow v hv (covers_down h.laws wf cover)) cover
  · intro v hv cover
    rw [empty]
    rfl

/-- A valuation exists at the cut before the caller resumes. Start with
the caller's trace and extend a valuation of its arguments using the
actual result and return clauses. -/
theorem continuation_admits (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered)
    {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs args : SValuation → Prop} {a1 a2 : ArrivalAt (R.setting src)}
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 args)
    (post : ResultGiven R src info a1 a2 params result)
    (returned : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      CallReturned (R.setting src) (st.applyAll before) info v a1 a2 params result ∧
      ReturnArgs (R.setting src) (st.applyAll before) info v params) :
    ∃ u, FromCall (st.applyAll before) info a1 a2 result.held args u ∧
      CoversUnder (R.setting src) (callContinuation (R.setting src) (st.applyAll before) info) a2 u := by
  obtain ⟨_, formed, call⟩ := call_transfer h.accepts h.reads at_.into at_.state
  obtain ⟨wf, _, v, hv, cov⟩ := taken_covers covered R src h.accepts h.reads h.laws h.sound
    formed at_.state (traced_run at_.traced) at_.taken
  obtain ⟨back, given⟩ := returned v hv cov
  have extend := StateProof.callContinuationCovered_of readMapMeans callWritesCovered
    (StateProof.callReadMapAgrees_of transfersExtend tableReads)
  obtain ⟨u, cover, keeps, value, supplied⟩ :=
    extend _ _ _ _ _ v params result h.laws wf call cov back given post.typed post.posts post.invariants
  exact ⟨u, ⟨⟨v, hv, cov, keeps⟩, value, supplied⟩, cover⟩

/-- What remains for the statement once the operation has given its
value. The result of the operation fixes both the arrival and its inputs. -/
def Receives (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) (made : Machine SourcePt) (earlier : List (Machine SourcePt))
    (g : Frame SourcePt) (e : SymEdge (R.setting src)) (c : SymCall (R.setting src))
    (st : State (R.setting src)) (a1 : ArrivalAt (R.setting src)) (args : SValuation → Prop) : Prop :=
  ∀ own r targs, CalledInPlace R src made s g c.info.callee targs a1.store own r →
    let a2 := { a1 with history := R.history src (made.afterRow s a1.store own).trace }
    let S := callContinuation (R.setting src) (st.applyAll e.acts) c.info
    let vs := FromCall (st.applyAll e.acts) c.info a1 a2 (.owned r) args
    let T := (S.applyAll (walkLeaves e c.after).2).readMeasures
    EdgeFrom R src made earlier s g S a2 vs →
    ∀ result, ResultEntry (R.setting src) c.info result → result.held = .owned r →
    (∃ v, vs v ∧ CoversUnder (R.setting src) S a2 v) →
    (∀ v, vs v → CoversUnder (R.setting src) S a2 v → versionsFollow (R.setting src) S v a2 = true) →
    ∃ b out t ends, ActsTaken (R.setting src) S (walkLeaves e c.after).2 a2 b vs out ∧
      a2.sameBut b ∧ R.Moment src m prior s f t ends ∧
      TakenAt R src m prior s f T (walkLeaves e c.after).1 b out t ends ∧
      ∀ U, R.stateAt src (SPt.of f.point) = some U →
        ∀ x ∈ (T.applyAll (walkLeaves e c.after).1).roots, Root.binding f.readAct x.1 ∈ ends →
          ∃ ver, (x.1, ver) ∈ U.roots

/-- Once the actual edge has been selected, every evaluation of its arguments
uses the same operation result for the store guarantee and the subsequent acts. -/
theorem operation_goes_on (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (noCall : ∀ entry given dests resume, ctl ≠ .call entry given dests resume)
    (noJoin : ∀ dest next, ctl ≠ .joinOne dest next)
    (noHost : ∀ fn args waits dest writes next, ctl ≠ .host fn args waits dest writes next)
    (closed : (R.symbolic src).opens (PointReading.statement g.point) = [])
    {fn : SourceFn} (hf : fn ∈ (R.source src).fns) {e : SymEdge (R.setting src)}
    (live : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn)
    (source : e.src = g.point) (dst : e.dst = f.point)
    {c : SymCall (R.setting src)} (called : e.call = some c)
    {st : State (R.setting src)} {inputs args : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g e.callPoint e.acts c.info (walkLeaves e c.after).2 st inputs a1 args)
    (initial : VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of g.point)
      (R.reading src made earlier s g) inputs)
    (given : ArgumentsGiven R src made s g st e.acts c.info (R.reading src made earlier s g) inputs store events ctl a1 args)
    (takes : Receives R src m prior s f made earlier g e c st a1 args) :
    ∃ a2 params result atEnd,
      StoreKept R src (m :: prior) s made earlier g store events ctl (st.applyAll e.acts) c.info a1 args a2 params result atEnd
        a2.history ∧
      GoesOn R src m prior s f e.callPoint (st.applyAll e.acts) c.info (walkLeaves e c.after).2 a1 args a2 params result
        a2.history := by
  have landed := h.lands free so.execution
  have noEnd := ListCalls.not_ended h free so.execution ready arrives row
  obtain ⟨refs, own, r, targs, here, _, edge, a2, params, result, eq, kept, held, post⟩ :=
    returned_with_edge landed covered so ready arrives row noCall noJoin noHost noEnd at_ given
  subst a2
  have five := (row_at_call landed covered so row noJoin ⟨_, _, _, _, at_.into⟩).1
  have acts := (continuation_given h.accepts h.reads at_.into five).1.evaluated.1
  have returned := (return_arguments reads row at_ (fun _ => given) kept (fun _ _ _ _ bad => absurd bad (noCall _ _ _ _)) post).2.2
  have follow := ReturnVersions.arguments_follow h covered formed free so row at_ acts initial kept.given
    (fun v _ _ => windows_held refs _ v _) (params := params) (result := result)
    (a2 := { a1 with history := R.history src (made.afterRow s a1.store own).trace })
    (fun v hv cov => (returned v hv cov).1)
  have admits := continuation_admits h covered at_ post returned
  rw [held] at follow admits
  obtain ⟨b, out, t, ends, taken, same, moment, landed, remain⟩ :=
    takes own r targs here edge result post.typed held admits follow
  rw [← held] at taken
  exact ⟨_, params, result, _, kept, post, call_way h free known parts so.execution ready arrives row closed
    moment hf live source dst called at_ kept.same taken same landed remain⟩

end Kernel.DescribeProof.InPlaceCalls
