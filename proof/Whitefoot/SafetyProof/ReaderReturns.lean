module

public import Whitefoot.SafetyProof.ReaderFrames
public import Whitefoot.SafetyProof.ReaderWindows
public import Whitefoot.DescribeProof.Forms.Start
public import Whitefoot.DescribeProof.Entries

/-! # Returning to the caller on one selected execution -/

@[expose] public section


namespace Kernel.JointInduction.ReaderCalls
open PrefixInduction ReadyArrivalsProof DescribeProof FormsProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {w : Witness R} {permits : HostPermits}
  {ms : Nat → Machine SourcePt} {ss : Nat → StepSource} {n : Nat}

theorem callerAt (land : LandsOn w permits src env start received ms ss n)
    {s : StrandId} {f : Frame SourcePt} (ready : Ready (ms n) s f) : f.point.caller = none := by
  obtain ⟨live, st, found, _, pending, mode, rest⟩ := ready
  exact plainPoints_running (c := R.started src start received) (sourceJudged land.accepts) land.contexts.sites
    (sitesFollow_of_formed land.contexts.sites) land.rows.texts land.rows.once land.launchFree (land.launchAt _)
    (s := s) (st := st) ⟨land.inputs.path.reaches, live, found, pending, mode, rest⟩

/-- Only the call's source, strictly before the resumption, needs a
realized row. Its frame and description belong to that same suffix. -/
theorem hereAtCall (land : LandsOn w permits src env start received ms ss n)
    (covered : StepStaysCovered)
    (so : DescribedSoFar (R := R) src env start received (ms n) (prior ms n))
    {s : StrandId} {act : ActId} {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {c : Control SourcePt}
    (row : CallRow R src (prior ms n) s act made earlier g strand store events c) :
    ∃ fn t st inputs, Here R src made earlier s g strand fn t st inputs := by
  obtain ⟨i, _, rfl, rfl, old, runs, _⟩ := land.earlier row.before
  have reach := old.inputs.path.reaches
  have quiet := land.launchAt (ms i)
  have caller := callerAt old row.ready
  obtain ⟨z, fn, t, st, inputs, here⟩ := here_at land.toStaticPremises reach quiet
    (fun a mem => ((reached_strands runs.1 runs.2.2.1).2.2 a mem).redirect)
    caller covered (so.before _ row.before) row.ready (land.source _ _ _ _ _ _ _ _ _ row)
  obtain rfl := Option.some.inj (here.at_.symm.trans row.running)
  exact ⟨fn, t, st, inputs, here⟩

/-- The remaining delivery proofs select the continuation and implement
its writes and subsequent acts. Window contents are supplied only at the
calling machine. A join instead supplies its own arguments and child. -/
structure Deliveries (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (m : Machine SourcePt) (xs : List (Machine SourcePt)) : Prop where
  body : CallWriteApart R src env start m xs →
    ∀ s f, Ready m s f → Reader.Arrives (m :: xs) s f →
    ∀ (made : Machine SourcePt) (earlier : List (Machine SourcePt)) (g : Frame SourcePt)
      (strand : Strand SourcePt) (store : Store) (events : List RowEvent)
      (calleePt : SourcePt) (passed : List (String × Held)) (dests : List Place) (next : SourcePt),
      CallRow R src xs s f.readAct made earlier g strand store events (.call calleePt passed dests next) →
      PassesCall (R.symbolic src) (SPt.of g.point) →
    ∀ fn t base vals, Here R src made earlier s g strand fn t base vals →
      FrameWindows R src made earlier s g →
      ∃ q before info after,
        SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after ∧
        ∀ st inputs a1 args, ArgumentsAt R src made earlier s g q before info after st inputs a1 args →
          VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of g.point)
            (R.reading src made earlier s g) inputs →
          R.SlotsHold src g (R.reading src made earlier s g) inputs →
          ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
            (.call calleePt passed dests next) a1 args →
          (R.symbolic src).opens (PointReading.statement g.point) = [] →
        ∀ a2 params result atEnd h rs,
          BodyKept R src (m :: xs) s made earlier g store events (.call calleePt passed dests next)
            (st.applyAll before) info a1 args a2 params result atEnd h rs →
          ResultGiven R src info a1
            { a2 with history := ClauseReads.bodyHistory R src (m :: xs) made earlier g h atEnd } params result →
          (∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
            CallReturned (R.setting src) (st.applyAll before) info v a1
              { a2 with history := ClauseReads.bodyHistory R src (m :: xs) made earlier g h atEnd } params result ∧
            ReturnArgs (R.setting src) (st.applyAll before) info v params) →
          WayOn R src m xs s f q (st.applyAll before) info after a1 args a2 result
  joined : CallWriteApart R src env start m xs →
    (∀ u ys, (u :: ys) <:+ xs → CallsTake R src env start u ys) →
    ∀ s f, Ready m s f → Reader.Arrives (m :: xs) s f →
    ∀ (made : Machine SourcePt) (earlier : List (Machine SourcePt)) (g : Frame SourcePt)
      (strand : Strand SourcePt) (store : Store) (events : List RowEvent) (dest : Place) (next : SourcePt),
      CallRow R src xs s f.readAct made earlier g strand store events (.joinOne dest next) →
      PassesCall (R.symbolic src) (SPt.of g.point) →
    ∀ fn t base vals, Here R src made earlier s g strand fn t base vals →
      (R.symbolic src).opens (PointReading.statement g.point) = [] ∧
      ∃ q before info after st inputs a1 args,
        ArgumentsAt R src made earlier s g q before info after st inputs a1 args ∧
        ∃ a2 params result atEnd child under u ys h rs,
          JoinKept R src (m :: xs) s made earlier g store events dest next (st.applyAll before) info a1 args
            a2 params result atEnd child under u ys h rs ∧
          (ResultGiven R src info a1 a2 params result →
            (∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
              CallReturned (R.setting src) (st.applyAll before) info v a1 a2 params result ∧
              ReturnArgs (R.setting src) (st.applyAll before) info v params) →
            WayOn R src m xs s f q (st.applyAll before) info after a1 args a2 result)

theorem resume (land : LandsOn w permits src env start received ms ss n)
    (covered : StepStaysCovered)
    (so : DescribedSoFar (R := R) src env start received (ms n) (prior ms n))
    (calls : ∀ u ys, (u :: ys) <:+ prior ms n → CallsTake R src env start u ys)
    (reads : ReadsThere R src (ms n) (prior ms n))
    (windows : RowWindows R src (prior ms n))
    (writes : CallWriteApart R src env start (ms n) (prior ms n))
    (callee : CalleeGuarantees R src env start (ms n) (prior ms n))
    (delivery : Deliveries R src env start (ms n) (prior ms n)) :
    ReturnGoesOn R src env start (ms n) (prior ms n) := by
  constructor
  · intro s f ready arrives made earlier g strand store events calleePt passed dests next row passes
    obtain ⟨fn, t, base, vals, here⟩ := hereAtCall land covered so row
    obtain ⟨q, before, info, after, into, finish⟩ := delivery.body writes s f ready arrives made earlier
      g strand store events calleePt passed dests next row passes fn t base vals here
      (windows s _ made earlier g strand store events calleePt passed dests next row)
    refine ⟨q, before, info, after, into, ?_⟩
    intro st inputs a1 args at_ follow slots argued a2 params result atEnd h rs kept
    have closed := ((calls made earlier row.before).calls (so.before _ row.before) s g strand row.ready
      row.running q before info after st inputs into at_.state at_.walked store events _ row.row rfl).1
    have post := callee.body s f ready arrives made earlier g strand store events calleePt passed dests next row
      q before info after st inputs a1 args at_ argued a2 params result atEnd h rs kept
    exact finish st inputs a1 args at_ follow slots argued closed a2 params result atEnd h rs kept post
      (return_arguments reads row at_ (fun _ => argued) kept.toStoreKept kept.contract post).2.2
  · intro s f ready arrives made earlier g strand store events dest next row passes
    obtain ⟨fn, t, base, vals, here⟩ := hereAtCall land covered so row
    obtain ⟨closed, q, before, info, after, st, inputs, a1, args, at_, a2, params, result, atEnd,
      child, under, u, ys, h, rs, kept, finish⟩ := delivery.joined writes calls s f ready arrives
        made earlier g strand store events dest next row passes fn t base vals here
    have post := callee.joined s f ready arrives made earlier g strand store events dest next row
      q before info after st inputs a1 args at_ a2 params result atEnd child under u ys h rs kept
    exact ⟨closed, q, before, info, after, st, inputs, a1, args, at_, a2, params, result, atEnd,
      child, under, u, ys, h, rs, kept, finish post
        (return_arguments reads row at_ (fun ne => (ne dest next rfl).elim) kept.toStoreKept
          (fun _ _ _ _ no => by cases no) post).2.2⟩

#print axioms hereAtCall
#print axioms resume

end Kernel.JointInduction.ReaderCalls
