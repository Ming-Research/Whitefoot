import Whitefoot.DescribeProof.Forms.Began
import Whitefoot.DescribeProof.Forms.ListObject
import Whitefoot.DescribeProof.Forms.SharingRows

/-!
# The rows of the sharing group (part L8, #2123)

A successful first row of an atomic statement only starts the wait. Its
edge is taken when the statement enters. The row can still stop while
finding a handle, before any object is held.
-/

namespace Kernel.FormsProof

open DescribeProof

private theorem begins_only {P : Type} {row : Row P} {Q : Place → Held → Control P → Prop}
    (binds : Began.Binds Q row) (begins : ∀ p v c, Q p v c → ∃ o hd n, c = .atomicBegin o hd n) :
    RowFinishes (fun c => ∃ o hd n, c = .atomicBegin o hd n) row := by
  induction binds with
  | read p k _ ih => exact .read p k ih
  | consume p k _ ih => exact .consume p k ih
  | write p v c q => exact .write p v _ (.finish c (begins p v c q))
  | several writes o hd n _ => exact .of_writeAll (.finish _ ⟨o, hd, n, rfl⟩)
  | outside why => exact .outside why

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

/-- Once a source row has begun the wait, no return or ordinary continuation
is possible, including when the guard is absent. -/
private theorem sharing_begin (H : Here R src m prior s f strand fn s0 st0 inputs)
    (first : f.point.phase = 0) (kind : s0.stmt.prod = "atomic_stmt")
    (row : Code.rowAt (R.code src) f.point f.act = sourceRowOf (R.params src) (R.source src) posInfo f.point f.act)
    (stops : ∀ why, execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why →
      stuckOwner why = some .operations → R.SiteReached src) :
    SharingRow R src env m prior s f strand := by
  refine ⟨?_, stops⟩
  intro t events c ran _
  have finishes : RowFinishes (fun ctl => ∃ o hd n, ctl = .atomicBegin o hd n)
      (Code.rowAt (R.code src) f.point f.act) := by
    rw [row]
    refine begins_only (Began.atomicRow_binds H.fn_ H.caller H.stands kind first) ?_
    rintro p v ctl ⟨_, _, _, _, o, hd, n, eq, _⟩
    exact ⟨o, hd, n, eq⟩
  obtain ⟨o, hd, n, rfl⟩ := own_execRow_finishes strand.reach finishes ran
  refine ⟨(fun _ eq => by cases eq), ?_⟩
  intro m1 st1 g step _ found on
  obtain ⟨_, z, _, at_, _, _, mode, _⟩ := Began.begins_after H.ready H.at_ ran step
  obtain rfl := Option.some.inj (at_.symm.trans found)
  simp [Strand.goesOn, mode] at on

/-- All ordinary rows, with the operation failures of the handle walks
supplied at the first point of an atomic statement. -/
theorem sharing_row (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (described : R.Described src env start (m :: prior)) (others : OthersKeep R src env m prior)
    (expressions : ExpressionsTake R src env start m prior) (writes : WritesTake R src env start m prior)
    (H : Here R src m prior s f strand fn s0 st0 inputs) (group : R.rowGroup src f.point = .sharing)
    (stops : f.point.phase = 0 → s0.stmt.prod = "atomic_stmt" →
      Code.rowAt (R.code src) f.point f.act = sourceRowOf (R.params src) (R.source src) posInfo f.point f.act →
      ∀ why, execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why →
        stuckOwner why = some .operations → R.SiteReached src) :
    SharingRow R src env m prior s f strand := by
  by_cases early : f.point.phase = 0 ∨ f.point.phase = afterPartMove
  · cases sharing_head (pt := f.point) (sp := R.stateParams src) (prm := R.params src)
        H.caller H.fn_ H.stands early group with
    | atomic first kind =>
      rcases H.shape with row | ⟨_, prep⟩ | ⟨header, _⟩
      · exact sharing_begin H first kind row (stops first kind row)
      · exact sharing_prepares h free (newest_reached so.execution) H prep
      · omega
    | expression row e mem makes =>
      exact sharing_expression h free so others expressions writes H row mem makes covered described
    | listed e rest op args first stage whole object =>
      exact sharing_list h free so others expressions writes H first stage whole object
  exact later_sharing_row h covered free so described others expressions writes H group
    (fun eq => early (.inl eq)) (fun eq => early (.inr eq))

end Kernel.FormsProof
