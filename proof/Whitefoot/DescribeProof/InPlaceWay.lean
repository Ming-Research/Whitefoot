import Whitefoot.DescribeProof.InPlaceSteps
import Whitefoot.DescribeProof.ListCallsFill
import Whitefoot.DescribeProof.ArgumentVersions
import Whitefoot.DescribeProof.CallWay
import Whitefoot.DescribeProof.Entries

/-!
# From an operation's arguments to the next arrival (#2192)

An operation with no reference arguments has no windows to compare.
This lets the argument and version proof for a body return apply at
the cut inside the row. The statement supplies the acts after that
cut and the moment at its end.
-/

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
    (takes : ∀ own r targs, CalledInPlace R src made s g c.info.callee targs a1.store own r →
      let a2 := { a1 with history := R.history src (made.afterRow s a1.store own).trace }
      let S := callContinuation (R.setting src) (st.applyAll e.acts) c.info
      let vs := FromCall (st.applyAll e.acts) c.info a1 a2 (.owned r) args
      let T := (S.applyAll (walkLeaves e c.after).2).readMeasures
      EdgeFrom R src made earlier s g S a2 vs →
      ∀ result, ResultEntry (R.setting src) c.info result → result.held = .owned r →
      (∀ v, vs v → CoversUnder (R.setting src) S a2 v → versionsFollow (R.setting src) S v a2 = true) →
      ∃ b out t ends, ActsTaken (R.setting src) S (walkLeaves e c.after).2 a2 b vs out ∧
        a2.sameBut b ∧ R.Moment src m prior s f t ends ∧
        TakenAt R src m prior s f T (walkLeaves e c.after).1 b out t ends ∧
        ∀ U, R.stateAt src (SPt.of f.point) = some U →
          ∀ x ∈ (T.applyAll (walkLeaves e c.after).1).roots, Root.binding f.readAct x.1 ∈ ends →
            ∃ ver, (x.1, ver) ∈ U.roots) :
    ∃ a2 params result atEnd,
      StoreKept R src (m :: prior) s made earlier g store events ctl (st.applyAll e.acts) c.info a1 args a2 params result atEnd ∧
      GoesOn R src m prior s f e.callPoint (st.applyAll e.acts) c.info (walkLeaves e c.after).2 a1 args a2 params result := by
  have noEnd := ListCalls.not_ended h free so.execution ready arrives row
  obtain ⟨refs, own, r, targs, here, _, edge, a2, params, result, eq, kept, held, post⟩ :=
    returned_with_edge h covered free so row noCall noJoin noHost noEnd at_ given
  subst a2
  have five := (row_in_place h covered free so row noJoin ⟨_, _, _, _, at_.into⟩).1
  have acts := (continuation_given h.accepts h.reads at_.into five).1.evaluated.1
  have returned := (return_arguments reads row at_ (fun _ => given) kept post).2.2
  have follow := ReturnVersions.arguments_follow h covered formed free so row at_ acts initial kept.given
    (fun v _ _ => windows_held refs _ v _) (params := params) (result := result)
    (a2 := { a1 with history := R.history src (made.afterRow s a1.store own).trace })
    (fun v hv cov => (returned v hv cov).1)
  rw [held] at follow
  obtain ⟨b, out, t, ends, taken, same, moment, landed, remain⟩ :=
    takes own r targs here edge result post.typed held follow
  rw [← held] at taken
  exact ⟨_, params, result, _, kept, post, call_way h free known parts so.execution ready arrives row closed
    moment hf live source dst called at_ kept.same taken same landed remain⟩

end Kernel.DescribeProof.InPlaceCalls
