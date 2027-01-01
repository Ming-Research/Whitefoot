module

public import Whitefoot.DescribeProof.ClauseReads.Return
public import Whitefoot.DescribeProof.Returns.Statements
public import Whitefoot.OwnProofs.StepSharesWaits

/-! # A supplied child's return at the join of its binding

The join evaluates no new arguments. Its caller retains the values of
the start in reach. The child returns a single result to the destination
selected by the join, which can receive it later than the return.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns.Supplied

open ClauseReads StateProof

variable {R : Reader} {src : SourceProgram} {prior : List (Machine SourcePt)}

/-- The local start and join witnesses. The birth edge and reach are
the ones in `JoinReachesStart`. The child's result is observed again in
the machine on which the joining step runs `joinResults`. -/
structure Delivery (R : Reader) (src : SourceProgram) (prior : List (Machine SourcePt)) where
  s : StrandId
  made : Machine SourcePt
  earlier : List (Machine SourcePt)
  g : Frame SourcePt
  strand : Strand SourcePt
  store : Store
  events : List RowEvent
  dest : Place
  next : SourcePt
  q : SPt
  info : CallInfo (R.setting src)
  after : List (Act (R.setting src))
  st : State (R.setting src)
  inputs : SValuation → Prop
  a1 : ArrivalAt (R.setting src)
  row : CallRow R src prior s g.readAct made earlier g strand store events (.joinOne dest next)
  at_ : ArgumentsAt R src made earlier s g q [] info after st inputs a1 inputs
  child : StrandId
  member : child ∈ g.children
  launch : Machine SourcePt
  launchPrior : List (Machine SourcePt)
  caller : Frame SourcePt
  passed : List (String × Held)
  acts : List (Act (R.setting src))
  original : CallInfo (R.setting src)
  start : R.StartRow src (made :: earlier) s g.readAct launch launchPrior caller passed acts original
  birth : ∃ first, (first :: launch :: launchPrior) <:+ (made :: earlier) ∧
    launch.strand? child = none ∧ (first.strand? child).isSome = true
  reach : Reader.InReach (made :: earlier) s g.readAct launchPrior (SPt.of caller.point)
  name : original.callee = info.callee
  values : original.values = info.values
  names : ∀ y x, (y, x) ∈ original.values → ∃ v, (y, v) ∈ passed
  under : Strand SourcePt
  n : Machine SourcePt
  later : List (Machine SourcePt)
  frame : Frame SourcePt
  value : Owned
  atEnd : Machine SourcePt
  ends : FrameReturns R src prior child under n later frame [value] atEnd
  marked : (R.layout src).supplied frame.point = some original.callee
  alone : under.frames = [frame]
  into : under.resultTo = some dest
  joining : Machine SourcePt
  tail : List (Machine SourcePt)
  newest : prior = joining :: tail
  afterJoinRow : (made :: earlier) <:+ tail
  afterReturn : (n :: later) <:+ tail
  parent : Strand SourcePt
  running : joining.strand? s = some parent
  mode : parent.mode = .joining [child] [] next
  current : Machine SourcePt
  env : Env
  step : stepStrand (R.code src) env joining s = .next current []
  waiting : Machine SourcePt
  emitted : waiting = joining.emit s [.join child]
  finished : Strand SourcePt
  done : waiting.strand? child = some finished
  complete : finished.completed = true
  destination : finished.resultTo = under.resultTo
  result : finished.result = some (.owned (packResults [value]))
  delivered : Machine SourcePt
  straight : dest.redirectBy parent.reach.redirect = dest
  joined : joinResults waiting s parent.reach [child] = .ok delivered

/-- The actual launch values and result are the ones in the return
frame. The history is fixed by the join row, even for a child that
completed before the caller reached it. -/
theorem delivered_reads (d : Delivery R src prior)
    (members : ∀ n ∈ prior, n.CallsOrLaunch (R.code src)) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (code : CodeFormed (R.setting src) (R.symbolic src) (R.derives src))
    {v : SValuation} (hv : d.inputs v) {params : List (RootEntry (R.setting src).toRelSetting)}
    (args : ReturnArgs (R.setting src) d.st d.info v params)
    (typed : (R.setting src).typed d.value d.info.resultTy = true)
    (stand : ∀ x, ((R.setting src).constant x).isSome = true →
      (d.delivered.store.get? ⟨.constant x, []⟩).isSome = true) :
    let result := bodyResult d.info d.frame.act [d.value]
    let ctl : Control SourcePt := .joinOne d.dest d.next
    (R.layout src).supplied d.frame.point = some d.info.callee ∧
    CallEnds R src (d.current :: prior) d.s d.made d.earlier d.g d.store d.events params d.atEnd ctl ∧
    (∀ e ∈ params, (e.name, e.held) ∈ d.passed) ∧
    d.delivered.store.get? d.dest = some result.held ∧
    ∀ cl tag, (cl, tag) ∈ d.info.returnClauses → ∀ u ∈ cl.readUses,
      d.info.capturedCount u = false →
      u.available (R.setting src) (returnFrame (R.setting src) params result d.a1.store d.delivered.store
        (R.history src (ctl.goesOnFrom d.made d.atEnd).trace)) := by
  have saved := d.at_.started _ _ _ _ _ _ d.start d.reach
  have calls := members d.made (d.row.before.subset List.mem_cons_self)
  have phase := ready_sourcePhase calls d.row.ready
  have none_ := joined_passes_none reads phase d.at_.into d.row.row
  have values : ∀ e ∈ params, (∃ w, e.held = .owned w) ∧ (e.name, e.held) ∈ d.passed := by
    intro e he
    rcases (args.2.2 e he).2 with ⟨x, w, look, held, content, _⟩ | ⟨r, _, look, _⟩
    · have named := StateProof.mem_of_lookup _ look
      rw [← d.values] at named
      obtain ⟨a, sent⟩ := d.names _ _ named
      have eq := Option.some.inj ((saved _ _ _ named sent _ d.at_.state v hv).symm.trans content)
      exact ⟨⟨w, held⟩, eq ▸ sent⟩
    · rw [none_] at look
      cases look
  have entry : ParametersAtEntry d.frame.act params := by
    intro e he ref
    obtain ⟨w, eq⟩ := (values e he).1
    exact (ref w eq).elim
  have put := (StepShares.joinResults_one d.joined d.done (d.destination.trans d.into) d.result d.straight).1
  have plain : ∀ x ty k, (R.setting src).constant x = some (ty, k) → (R.setting src).referent ty = none :=
    fun x ty k hk => (reads.constants x ty k hk).1
  refine ⟨d.marked.trans (congrArg some d.name), .joined _ _ _ _ _ _ _ _ d.member d.ends d.alone d.into entry,
    fun e he => (values e he).2, get?_put_self put, ?_⟩
  exact joined_available reads laws plain phase d.at_.into d.row.row (continuation_formed code d.at_.into d.at_.state)
    args ⟨rfl, rfl, d.value, rfl, typed⟩ stand

end Kernel.DescribeProof.Returns.Supplied
