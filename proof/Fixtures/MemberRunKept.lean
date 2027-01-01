import Whitefoot.DescribeProof.MemberRunKept

/-!
# A run's launch inside a member keeps what its statement reads

An execution has passed one launch, and a strand launches another run from
inside a member. `nestedReading` applies `launchReading` there with no premise
on the first launch, and `namesKept` checks its two conclusions against the
fields of `Reader.NamesKept`.
-/

namespace MemberRunKept

open Kernel Kernel.DescribeProof.MemberStacks

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed} {env : Env}
  {ms : Nat → Machine SourcePt} {i j : Nat} {s s' : StrandId} {f f' g g' : Frame SourcePt} {ty : SourceTyping}
  {x y : Strand SourcePt} {fs tail : Frames} {site inner : SourceSite} {fn body : SourceFn}
  {es args : Launch.Entries SourcePt} {next after : SourcePt} {w : MemberAt}

abbrev view (R : Reader) (src : SourceProgram) := Machine.asStatements (R.code src)

abbrev past (R : Reader) (src : SourceProgram) (ms : Nat → Machine SourcePt) (j : Nat) :=
  (PrefixInduction.prior ms j).map (view R src)

/-- What the source and its acceptance give. -/
structure Source (R : Reader) (src : SourceProgram) (start : EntryStart) (received : start.Formed)
    (ty : SourceTyping) : Prop where
  accepts : R.Accepts src
  reads : R.Reads src
  laws : StateLaws (R.setting src)
  sound : DerivesSound (R.setting src) (R.derives src)
  covered : StepStaysCovered
  typed : sourceRejections (R.code src).base.params (R.code src).base.source ty = []
  formed : SitesFormed (R.code src)
  texts : ReaderTexts (R.code src).base.params (R.code src).base.source
  once : ty.SettlesAsRows (R.code src).base.params (R.code src).base.source
  names : ReaderNames (R.code src).base.params (R.code src).base.source
  store : BorrowsStorage (R.code src).base.source (R.code src).base.params
  entry : (Code.entryStart (P := SourcePt) (R.started src start received)).Formed
  caller : (Code.entryStart (P := SourcePt) (R.started src start received)).CallerPlain
  args : ∀ a ∈ (Code.entryStart (P := SourcePt) (R.started src start received)).args, namesOpened a.1 = false

/-- Both steps of a launch: the condition on the step is that of
`LaunchNamesKept`. The last two fields are the caller's. -/
theorem namesKept {u : Machine SourcePt} {from_ : StepSource} (h : Source R src start received ty)
    (rows : RowsStayLocalIn (R.started src start received) env (ms j))
    (path : RunTo (R.started src start received) env ms j)
    (described : R.StrandDescribed src (view R src (ms j)) (past R src ms j) s f)
    (step : stepAt (R.started src start received) env (ms j) from_ = some u) (ordered : NoneTaken u)
    (ready : Ready (view R src (ms j)) s f) (run : (R.code src).launchesRun f.point = true)
    (changed : u.strand? s ≠ (ms j).strand? s)
    (history : ∀ st, R.stateAt src (SPt.of f.point) = some st → ∀ x ∈ st.roots,
      refValid ((view R src u).trace.toList.take (view R src (ms j)).trace.size).toArray
          (.binding f.readAct x.1) = true →
        refValid (view R src (ms j)).trace (.binding f.readAct x.1) = true)
    (later : ∀ st, R.stateAt src (SPt.of f.point) = some st → ∀ x ∈ st.roots,
      ∀ e ∈ (view R src u).trace.toList.drop (view R src (ms j)).trace.size, ∀ q ts b, e.kind = .refBind q ts b →
        q ≠ .binding f.readAct x.1) :
    R.NamesKept src (view R src u) (view R src (ms j)) (past R src ms j) s f :=
  have kept := launchReading (received := received) h.accepts h.reads h.laws h.sound h.covered h.typed h.formed
    h.texts h.once h.names h.store h.entry h.caller h.args rows path described step ordered ready run changed
  ⟨kept.1, kept.2, history, later⟩

/-- After a launch at step `i`, a run launched from inside a member. -/
theorem nestedReading (h : Source R src start received ty)
    (_ : RunTurn (R.started src start received) env (ms i) (ms (i + 1)) s' f' g' x fs site fn es next) (_ : i < j)
    (nested : RunTurn (R.started src start received) env (ms j) (ms (j + 1)) s f g y tail inner body args after)
    (_ : g.point.inside = some w)
    (rows : RowsStayLocalIn (R.started src start received) env (ms j))
    (path : RunTo (R.started src start received) env ms j) (ordered : NoneTaken (ms (j + 1)))
    (described : R.StrandDescribed src (view R src (ms j)) (past R src ms j) s f)
    (ready : Ready (view R src (ms j)) s f) (run : (R.code src).launchesRun f.point = true)
    (changed : (ms (j + 1)).strand? s ≠ (ms j).strand? s) (r : Root)
    (read : R.ReadsRoot src (view R src (ms j)) (past R src ms j) s f r) :
    (view R src (ms (j + 1))).store.root? r = (view R src (ms j)).store.root? r :=
  (launchReading (received := received) (from_ := .strand y.id) h.accepts h.reads h.laws h.sound h.covered h.typed
    h.formed h.texts h.once h.names h.store h.entry h.caller h.args rows path described nested.step ordered ready run
    changed).1 r read

#print axioms namesKept
#print axioms nestedReading

end MemberRunKept
