module

public import Whitefoot.SafetyProof.ReaderDescription
public import Whitefoot.QueryAnswers

/-! # Composing the local steps for a Reader execution -/

@[expose] public section


namespace Kernel.JointInduction.ReaderCalls
open PrefixInduction ReadyArrivalsProof StateProof DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {w : Witness R} {permits : HostPermits}
  (B : ReaderCalls w src start received) (track : ActId → FormalTracking)

/-- The description and measured edges are separate inputs to the next
stages. The latter are indexed by the view of each individual machine. -/
structure Incoming (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (track : ActId → FormalTracking) (m : Machine SourcePt) (xs : List (Machine SourcePt)) : Prop where
  described : R.Described src env start (m :: xs)
  plain : ∀ u ∈ m :: xs, u.CallsOrLaunch (R.code src)
  complete : RowsTake R src env start m xs → PiecesAt R src env start m xs
  edges : ViewedEdges R src track (Machine.asStatements (R.code src)) m xs

theorem Incoming.original {m : Machine SourcePt} {xs : List (Machine SourcePt)}
    (now : Incoming R src env start track m xs) : EdgeFacts R src track m xs := by
  have edges := now.edges
  unfold ViewedEdges at edges
  rw [Machine.asStatements_callsOrLaunch (now.plain m List.mem_cons_self),
    asStatements_callsOrLaunch (ms := xs) (fun u hu => now.plain u (List.mem_cons_of_mem _ hu))] at edges
  exact edges

def parts (env : Env) (more : SourceStage) : Parts SourcePt (R.setting src) :=
  readerParts R src track (FramesOn (w.realized src env start received)) (B.Separated env)
    (Incoming R src env start track) (B.Answered env)
    (fun m xs => (w.realized src env start received).TurnInputs m ∧
      RowResults R src env start m xs ∧ PiecesAt R src env start m xs ∧ AtArguments R src m xs ∧ more m xs)

variable {more : SourceStage}

/-- Static sites and the observations of an individual measured node.
The transfer and the reference selection precede all key extensions. -/
structure OperandReads (w : Witness R) (src : SourceProgram) (env : Env)
    (start : EntryStart) (received : start.Formed) where
  atNode : Nat → Nat → Option (State (R.setting src))
  heads : Nat → Nat → Option String
  sites : ArrivalValues.ReaderSites R src w.nodeOf.node atNode heads
  source : ∀ p i j, w.nodeOf.node p = some (i, j) → R.InSource src p
  counts : ∀ z : Int, inRange 64 false z = true →
    (R.setting src).typed (.int 64 false z) ((R.setting src).int 64 false) = true
  constants : ∀ m xs, Execution (R.started src start received) env (m :: xs) →
    ∀ x, ((R.setting src).constant x).isSome = true →
      (m.store.get? ⟨.constant x, []⟩).isSome = true
  select : ∀ m xs, Execution (R.started src start received) env (m :: xs) →
    NoneTaken m → SelectsReferences R src env start m xs
  observe : ∀ m xs, Execution (R.started src start received) env (m :: xs) → NoneTaken m →
    ∀ s y f i j, RunningFrame (R.started src start received) env m s y f →
    ∀ point : w.nodeOf.node f.point = some (i, j), ∀ st u inputs,
    ∀ lookup : R.stateAt src (SPt.of f.point) = some st,
    R.Walked src s f.readAct (m :: xs) (SPt.of f.point) (R.reading src m xs s f) inputs →
    Measured st (R.reading src m xs s f) inputs u →
    (∃ acts, (SPt.of f.point, some st, acts) ∈ (R.symbolic src).transfers (R.derives src)) ∧
    (∀ b h, ArrivalValues.RowReads ((sites.questions f.point i j st point lookup).sites b h)
      (R.reading src m xs s f) f.act (w.ownVal m f)) ∧
    ArrivalValues.HeaderInputs (R.cells src) (R.bodies src) heads (R.answers src) i j st
      (R.reading src m xs s f) u f.act (w.ownVal m f)

/-- Local inputs at each selected prefix. The acts and cuts are those of the
same incoming steps, and none of them states that a state covers an arrival. -/
structure ArrivalRules (B : ReaderCalls w src start received) (permits : HostPermits)
    (env : Env) (track : ActId → FormalTracking) : Prop where
  members : ∀ ms ss n, LandsOn w permits src env start received ms ss n →
    NoneTaken (ms n) → (ms n).CallsOrLaunch (R.code src)
  arguments : ∀ m xs, Execution (R.started src start received) env (m :: xs) → NoneTaken m →
    FramesOn (w.realized src env start received) m xs → B.Separated env m xs → ArgumentInputs w src m xs
  transfers : ∀ ms ss n, LandsOn w permits src env start received ms ss n →
    DescribedSoFar (R := R) src env start received (ms n) (prior ms n) →
    ¬ Race (ms n).trace → HandlesInOrder (ms n) → B.Separated env (ms n) (prior ms n) →
    Transfers R src env start track (ms n) (prior ms n)
  effects : ∀ ms ss n, LandsOn w permits src env start received ms ss n →
    DescribedSoFar (R := R) src env start received (ms n) (prior ms n) →
    PartsAt R src env start received (ms n) (prior ms n) →
    SelectedEffects R src env (ms n) (prior ms n)

theorem describe (h : StaticPremises w permits src env start received)
    (ranges : RangesCounted (R.started src start received) env)
    (unread : FrozenUnread (P := SourcePt) (R.started src start received) env)
    (arrival : ArrivalRules B permits env track)
    {m : Machine SourcePt} {xs : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: xs)) (none_ : NoneTaken m)
    (past : Past (B.parts track env more) (R.started src start received) env m)
    (frames : FramesOn (w.realized src env start received) m xs)
    (free : ¬ Race m.trace) (order : HandlesInOrder m) (sep : B.Separated env m xs) :
    Incoming R src env start track m xs := by
  obtain ⟨ms, run, last, hist⟩ := indexed ex
  generalize xs.length = n at run last hist
  subst m xs
  obtain ⟨ss, path⟩ := SelectedPrefix.select run
  have land := readerLanding h ranges unread path frames
  have earlier := earlier_history (X := Joint (B.parts track env more)) ex past
  have members : ∀ u ∈ ms n :: prior ms n, u.CallsOrLaunch (R.code src) := by
    intro u mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact arrival.members ms ss n land none_
    obtain ⟨_, ys, eq⟩ := List.append_of_mem old
    exact (earlier u ys ⟨_, eq.symm⟩).incoming.plain u List.mem_cons_self
  obtain ⟨so, calls⟩ := prefix_inputs ex none_ members (by
    intro u v source reach taken rest ys history
    have old := past u v source reach taken rest ys history
    exact ⟨old.incoming.described, old.outgoing.2.2.1.rows.calls⟩)
  have transfer := arrival.transfers ms ss n land so free order sep
  have localRows : ∀ u ∈ ms n :: prior ms n, RowsStayLocalIn (R.started src start received) env u := by
    letI := R.bodyTypes src
    intro u mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact (sep ms ss n path rfl rfl).inputs.rows
    obtain ⟨_, ys, eq⟩ := List.append_of_mem old
    have sub : (u :: ys) <:+ prior ms n := ⟨_, eq.symm⟩
    obtain ⟨j, lt, rfl, rfl⟩ := SelectedPrefix.strictSuffix sub
    exact ((earlier _ _ sub).separate ms ss j (path.cut (Nat.le_of_lt lt)) rfl rfl).inputs.rows
  -- What the edges on the way to these arrivals give, here and at each earlier
  -- machine, covers the arrivals before any run to them is used.
  have seen : EdgesSeen R src (ms n) (prior ms n) := by
    have viewed := EdgeFacts.seen (Machine.asStatements (R.code src)) ⟨h.accepts, h.reads, h.laws⟩ h.sound ex none_
      (fun u v source reach taken rest ys run => (past u v source reach taken rest ys run).incoming.edges)
      (transfer.edges members)
    rwa [Machine.asStatements_callsOrLaunch (members _ List.mem_cons_self),
      asStatements_callsOrLaunch (ms := prior ms n) (fun u hu => members u (List.mem_cons_of_mem _ hu))] at viewed
  have windows := windowsAtRow (R := R) (src := src) (xs := prior ms n) fun u ys sub =>
    (earlier u ys sub).outgoing.2.2.2.1
  have reads := readsAtPrefix h.reads h.laws so.execution land.stored transfer.localReturns
    transfer.externalReturns transfer.invariants
  have onReturn := resume land so calls reads windows
    (writesAtReturn transfer.writesBefore transfer.writesAfter) transfer.callee transfer.delivery
  have fields := transfer.partsAt (noLaunchAt land) onReturn (fun u ys sub => (earlier u ys sub).outgoing.2.1) localRows
    seen
  have facts := programFacts h
  have here := selectedLocal land facts fields (fun u ys sub => (earlier u ys sub).outgoing.2.2.1.others)
    (arrival.effects ms ss n land so fields)
  exact ⟨prefix_description facts so calls here _ (List.suffix_refl _), members,
    fun rows => prefix_pieces facts so calls here (fun _ _ => rows), transfer.edges members⟩

theorem steps (h : StaticPremises w permits src env start received)
    (never : LaunchesNone (R.started src start received) env)
    (ranges : RangesCounted (R.started src start received) env)
    (unread : FrozenUnread (P := SourcePt) (R.started src start received) env)
    (frames : FrameRules (w.realized src env start received))
    (sites : SiteInputs (R.started src start received) env (R.judges src) (w.launchReading src))
    (inputs : B.Inputs permits env) (rules : MeasureRules R src)
    (carries : ∀ u ys source v, Execution (R.started src start received) env (u :: ys) →
      (B.parts track env more).outgoing u ys →
      stepAt (R.started src start received) env u source = some v → NoneTaken v →
      CaptureEdge (w.realized src env start received) u source v)
    (arrival : ArrivalRules B permits env track)
    (reads : OperandReads w src env start received)
    (outgoing : ∀ m xs, Execution (R.started src start received) env (m :: xs) → NoneTaken m →
      Past (B.parts track env more) (R.started src start received) env m →
      FramesOn (w.realized src env start received) m xs → HandlesCountedIn m →
      ¬ Race m.trace → HandlesInOrder m → B.Separated env m xs → Incoming R src env start track m xs →
      (B.parts track env more).Arrived m xs → B.Answered env m xs →
      RowInputs (w.realized src env start received) m ∧
      RowResults R src env start m xs ∧ more m xs) :
    JointSteps (B.parts track env more) (R.started src start received) env := by
  have plain := PlainPoints.launchFree_of_none never
  have noMembers : (w.realized src env start received).MemberFree :=
    Kernel.memberFree h.accepts h.contexts.sites h.rows.texts h.rows.once never
  exact {
    frames _ _ _ _ past :=
      framesFromPast (D := B.parts track env more) frames noMembers
        (fun _ _ x => x.1) carries past
    counted _ _ ex _ _ land := FramesOn.counted (Q := w.realized src env start received) land ex
    race _ _ _ _ ex edge none_ past _ _ :=
      ⟨_, _, _, _, readerRace sites (fun u _ _ _ => plain u) ex edge none_ past⟩
    separate _ _ _ none_ past land count free order :=
      B.separate (D := B.parts track env more) h ranges unread inputs (fun _ _ x => x)
        none_ past land count free order
    incoming _ _ ex none_ past land _ free order sep :=
      B.describe track h ranges unread arrival ex none_ past land free order sep
    path := by
      intro m xs ex none_ past _ _ _ _ _ now s d p a prior here
      refine readerPath (track := track) (frames := (B.parts track env more).frames)
        (separate := B.Separated env) (incoming := Incoming R src env start track)
        (answers := B.Answered env) (outgoing := (B.parts track env more).outgoing)
        rules ex none_ ?_ now.edges (s := s) (d := d) here
      intro u v source reach taken rest ys run
      exact (past u v source reach taken rest ys run).incoming.edges
    answers := by
      intro m xs ex none_ _ _ _ _ _ sep now arrived
      apply B.finish sep
      refine readerAnswers (track := track) (frames := (B.parts track env more).frames)
        (separate := B.Separated env) (incoming := Incoming R src env start track)
        (answers := B.Answered env) (outgoing := (B.parts track env more).outgoing)
        rules h.sound ex arrived now.described now.plain reads.sites.same reads.source
        reads.sites.origin reads.counts (reads.constants m xs ex) ?_
      intro s y f i j run point st u inputs lookup walk measured
      obtain ⟨⟨_, transfer⟩, rows, header⟩ :=
        reads.observe m xs ex none_ s y f i j run point st u inputs lookup walk measured
      exact ⟨ArrivalValues.selectingAt (reads.select m xs ex none_) walk.stands.standing transfer
        lookup measured.input measured.covered, ⟨reads.sites.questions _ _ _ _ point lookup, rows⟩, header⟩
    outgoing := by
      intro m xs ex none_ past land count free order sep now arrived answers
      have arguments := arrival.arguments m xs ex none_ land sep
      have windows : AtArguments R src m xs := by
        refine atArguments rules h ex none_ ?_ (Incoming.original track now) arguments
        intro u v source reach taken rest ys history
        exact Incoming.original track (past u v source reach taken rest ys history).incoming
      obtain ⟨row, results, extra⟩ := outgoing m xs ex none_ past land count free order sep now arrived answers
      obtain ⟨ms, run, last, hist⟩ := indexed ex
      obtain ⟨ss, path⟩ := SelectedPrefix.select run
      letI := R.bodyTypes src
      have holds := (answers ms ss _ path last hist).proves
      rw [last] at holds
      refine ⟨⟨row.rows, row.walks, row.host, row.machine, ?_, row.keeps, row.exits, row.bare, row.starts⟩,
        results, now.complete results.rows, windows, extra⟩
      intro s st f fn j running point v keys q yes
      rw [noMembers.own (Realized.run_running.mpr running)]
      exact holds s st f fn j running point v keys q yes
  }

#print axioms describe
#print axioms steps

end Kernel.JointInduction.ReaderCalls
