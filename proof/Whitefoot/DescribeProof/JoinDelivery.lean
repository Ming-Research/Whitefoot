import Whitefoot.DescribeProof.JoinArguments
import Whitefoot.DescribeProof.JoinStore
import Whitefoot.DescribeProof.JoinWrite

/-!
# Delivering the value of a started call (part L8, #2187)

The step that resumes the caller writes the value of the child's last
return. That same return supplies the frame for its guarantees. The only
act on the continuation is the declaration of the result, even when
another join at the same site follows immediately.
-/

namespace Kernel.DescribeProof

open FormsProof StrandLocal Arrivals _root_.Kernel.DescribeProof.Formed

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- To continue after a join it suffices to take the one declaration at
the store and history left by the wait. -/
theorem join_goes_on (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (calls : ∀ n later, (n :: later) <:+ prior → CallsTake R src env start n later)
    (joins : JoinReachesStart R src env start m prior) (gives : JoinGives R src m prior)
    (take : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
      ∀ (made : Machine SourcePt) earlier (g : Frame SourcePt) strand x ver,
        CallRow R src prior s f.readAct made earlier g strand made.store []
          (.joinOne (.binding g.readAct (binderName x g.point.pos)) f.point) →
      ∀ q (info : CallInfo (R.setting src)) st inputs,
        let a := R.reading src made earlier s g
        let root := binderName x g.point.pos
        let acts : List (Act (R.setting src)) := [.declare x root info.result ver]
        let S := callContinuation (R.setting src) st info
        ArgumentsAt R src made earlier s g q [] info acts st inputs a inputs →
        VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of g.point) a inputs →
        info.refs = [] →
        ∀ params result value, ResultGiven R src info a a params result → result.held = .owned value →
          SameOn (Readable s strand.holding) (made.store.setRoot (.binding g.readAct root) (some (.owned value)))
            m.store →
          JoinWrite (Readable s strand.holding) made.trace m.trace (Place.binding g.readAct root) →
          ∃ b out, ActsTaken (R.setting src) S acts a b (FromCall st info a a result.held inputs) out ∧
            a.sameBut b ∧ TakenResult R src m prior s f (S.applyAll acts).readMeasures [] b out) :
    JoinGoesOn R src m prior := by
  intro s f ready arrives made earlier g strand store events dest next row _
  obtain ⟨closed, storedAtRow, noEvents, fn, hf, e, live, source, dst, acts, _, c, x, ver, st, inputs,
    called, target, after, at_, follows, rd, fuel, expr, launch, name, site, args, read⟩ :=
    JoinEdges.join_arguments (f := f) h covered free so row
  subst store events dest
  obtain ⟨moment, nextEq, t, under, n, later, k, rs, atEnd, child, ends, alone, to_, z, waiting, y, step,
    pend, mode, frames, holds, found, place, value, same, waited⟩ := joined_at h free so.execution ready arrives row
  subst nextEq
  obtain ⟨params, kept⟩ := JoinStore.kept h covered so calls joins ready arrives row at_ read child ends alone to_
  let a := R.reading src made earlier s g
  let result : RootEntry (R.setting src).toRelSetting :=
    ⟨c.info.contract.result, .binding g.readAct c.info.contract.result, .owned (packResults rs), c.info.resultTy⟩
  have given := gives s f ready arrives made earlier g strand made.store [] _ f.point row
    e.callPoint [] c.info c.after st inputs a inputs at_ a params result atEnd t under n later k rs kept
  refine ⟨closed, e.callPoint, [], c.info, c.after, st, inputs, a, inputs, at_, a, params, result,
    atEnd, t, under, n, later, k, rs, kept, ?_⟩
  have quiet : (made.afterRow s made.store []).trace = made.trace := by
    rw [afterRow_events]
    unfold Machine.emit
    split <;> simp
  rw [quiet] at waited
  obtain ⟨stored, write⟩ := join_writes step pend mode frames holds found place value same waited
  have decl := at_
  rw [after] at decl
  obtain ⟨b, out, taken, alike, landed⟩ := take s f ready arrives made earlier g strand x ver row
    e.callPoint c.info st inputs decl follows (JoinStore.declared read).2.1 params result (packResults rs)
    given kept.returned stored write
  have walk : walkLeaves e c.after = ([], c.after) := by rw [after]; rfl
  have way := call_way h free known parts so.execution ready arrives row closed moment hf live source dst called
    (st := st) (inputs := inputs) (args := inputs) (a1 := a) (a2 := a) (b := b) (out := out) (result := result)
  rw [acts, walk] at way
  rw [after] at way ⊢
  exact way decl kept.same taken alike landed

end Kernel.DescribeProof
