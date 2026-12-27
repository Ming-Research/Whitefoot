import Whitefoot.DescribeProof.JoinArguments
import Whitefoot.DescribeProof.JoinDeclaration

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
    (places : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
      ∀ (made : Machine SourcePt) earlier (g : Frame SourcePt) strand x,
        CallRow R src prior s f.readAct made earlier g strand made.store []
          (.joinOne (.binding g.readAct (binderName x g.point.pos)) f.point) →
      ∀ st, R.stateAt src (SPt.of g.point) = some st →
        JoinPlaces R src made earlier s g f (Readable s strand.holding) st (binderName x g.point.pos)) :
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
  obtain ⟨_, refs, callee, mem, named⟩ := JoinStore.declared read
  have body : (R.setting src).rowOp c.info.callee = none := by rw [named, h.reads.rows.source callee mem]
  have reach := newest_reached so.execution
  have logged := ExitHistory.recordedAt (Others.owned_reached h free reach).1
  have mine : g.readAct.1 = s := by
    rw [row.own, Others.read_ready h free reach ready]
    exact ready_own h free reach ready
  obtain ⟨b, out, taken, alike, landed⟩ := join_declaration (prior := prior) h.accepts h.reads known h.validity
    logged row.own mine decl follows refs body given.typed kept.returned stored write
    (places s f ready arrives made earlier g strand x row st at_.state)
  have walk : walkLeaves e c.after = ([], c.after) := by rw [after]; rfl
  have way := call_way h free known parts so.execution ready arrives row closed moment hf live source dst called
    (st := st) (inputs := inputs) (args := inputs) (a1 := a) (a2 := a) (b := b) (out := out) (result := result)
  rw [acts, walk] at way
  rw [after] at way ⊢
  exact way decl kept.same taken alike landed

end Kernel.DescribeProof
