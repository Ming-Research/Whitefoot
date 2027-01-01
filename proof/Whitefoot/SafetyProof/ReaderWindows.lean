module

public import Whitefoot.SafetyProof.ArgumentWindows
public import Whitefoot.SafetyProof.ReaderAnswers

/-! # Window evidence at the calling turn, before the return -/

@[expose] public section


namespace Kernel.JointInduction.ReaderCalls
open PrefixInduction StateProof DescribeProof ReferentVersions

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {track : ActId → FormalTracking}
  {m : Machine SourcePt} {xs : List (Machine SourcePt)}

/-- Choose the function by its actual row. Only the prefix up to the
argument evaluation is in scope for the reference and act providers. -/
def ArgumentInputs (w : Witness R) (src : SourceProgram) (m : Machine SourcePt)
    (xs : List (Machine SourcePt)) : Prop :=
  ∀ s g, Ready m s g → ∀ strand, m.strand? s = some strand →
    ∀ store events entry given dests resume,
    execRow strand.reach (Code.rowAt (R.code src) g.point g.act) m.store [] =
      .ok store events (.call entry given dests resume) →
    ∀ q before info after st inputs a1 args,
    ArgumentsAt R src m xs s g q before info after st inputs a1 args →
    ∃ fn body known used, FnRow R w src fn body ∧ fn ∈ (R.source src).fns ∧
      (SPt.of g.point).fn = fn.name ∧
      TraceCases R src s g.readAct (SPt.of g.point).fn body.row known used (m :: xs) ∧
      ActsSupport body.row g.readAct st before (R.reading src m xs s g) inputs

def FrameWindows (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (xs : List (Machine SourcePt)) (s : StrandId) (g : Frame SourcePt) : Prop :=
    ∀ q before info after st inputs a1 args,
    ArgumentsAt R src m xs s g q before info after st inputs a1 args →
    ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
    ∀ op, (R.setting src).rowOp info.callee = some op →
    ∀ t ∈ (tableCall (st.applyAll before) info op).targets, ∀ p path,
      t.place v (evalAll (R.setting src) v (st.applyAll before)) = some (p, path) →
      (contentValue (evalAll (R.setting src) v (st.applyAll before)) t.before).bind (·.at? path) =
        ownedAt a1.store p

/-- Store this with the outgoing row, for every valuation compatible
with its argument arrival. No suffix after the call is quantified. -/
def AtArguments (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (xs : List (Machine SourcePt)) : Prop :=
  ∀ s g, Ready m s g → ∀ strand, m.strand? s = some strand →
    ∀ store events entry given dests resume,
    execRow strand.reach (Code.rowAt (R.code src) g.point g.act) m.store [] =
      .ok store events (.call entry given dests resume) →
    FrameWindows R src m xs s g

theorem atArguments (rules : MeasureRules R src) (h : StaticPremises w permits src env start received)
    (ex : Execution (R.started src start received) env (m :: xs)) (none_ : NoneTaken m)
    (past : Before (R.started src start received) env
      (Histories (R.started src start received) env (EdgeFacts R src track)) m)
    (now : EdgeFacts R src track m xs) (argsAt : ArgumentInputs w src m xs) :
    AtArguments R src m xs := by
  intro s g ready strand found store events entry given dests resume ran q before info after st inputs a1 args call
  obtain ⟨_, _, _, _, row, member, name, cases_, support⟩ :=
    argsAt s g ready strand found store events entry given dests resume ran q before info after st inputs a1 args call
  exact argument_windows rules call h.sound ex none_ past now h row member name cases_ support

def RowWindows (R : Reader) (src : SourceProgram) (xs : List (Machine SourcePt)) : Prop :=
  ∀ s act made ys g strand store events entry given dests resume,
    CallRow R src xs s act made ys g strand store events (.call entry given dests resume) →
    FrameWindows R src made ys s g

/-- Match a continuation to the calling machine by its suffix. The
returning machine contributes no evidence about the window contents. -/
theorem windowsAtRow (earlier : ∀ u ys, (u :: ys) <:+ xs → AtArguments R src u ys) :
    RowWindows R src xs := by
  intro s act made ys g strand store events entry given dests resume row
  exact earlier made ys row.before s g row.ready strand row.running store events entry given dests resume row.row

theorem writesAtReturn (before : CallWriteApartBefore R src env start m xs)
    (after : CallWriteApartAfter R src env start m xs) : CallWriteApart R src env start m xs := by
  intro s f ready arrives made ys g strand store events c row q pre info post st inputs a1 args call v hv cover
  exact ⟨before s f ready arrives made ys g strand store events c row q pre info post st inputs a1 args call v hv cover,
    after s f ready arrives made ys g strand store events c row q pre info post st inputs a1 args call v hv cover⟩

#print axioms atArguments
#print axioms windowsAtRow

end Kernel.JointInduction.ReaderCalls
