module

public import Whitefoot.ViewsStatements
public import Whitefoot.SafetyProof.PrefixMembers

/-! # The ownership frame before the outgoing stage of a prefix -/

@[expose] public section


namespace Kernel.SafetyAssembly.Input
open PrefixInduction MemberSelections

variable {R : Reader} (i : Input R) (d : Reading R)

/-- Check the covering entries themselves. When the constant is on the
left the ownership comparison also needs the reverse orientation. -/
def FrameCovers (m : Event) (f : Frame SourcePt) (k j : Nat) : Prop :=
  ∀ p q, R.answers i.src k j (.apart p q) = true →
    ∃ c input nd, nodeAt? (R.cells i.src) (R.bodies i.src) (R.answers i.src) k j = some (c, input, nd) ∧
      EntryPairs (R.cells i.src) (R.answers i.src k j) c.body (d.ownVal m f) (i.sourceStore m) f.readAct p q ∧
      ((∃ x, p.root = .constant x) →
        EntryPairs (R.cells i.src) (R.answers i.src k j) c.body (d.ownVal m f) (i.sourceStore m) f.readAct q p)

structure FrameFacts (m : Event) (f : Frame SourcePt) (k j : Nat) : Prop where
  answer : ∀ v, KeyVals (d.ownVal m f) v → ∀ q, R.answers i.src k j q = true →
    q.answerHolds (R.cells i.src) v (i.sourceStore m) f.readAct = true
  grounds : ∀ p q, R.answers i.src k j (.apart p q) = true →
    ∃ b, (R.bodies i.src)[k]? = some b ∧
      apartGround (R.cells i.src) (R.answers i.src k j) b (d.ownVal m f) (i.sourceStore m) f.readAct p q = true

variable {i d} {ms : Nat → Event} {n : Nat} {s : StrandId} {st : Strand SourcePt}
  {f : Frame SourcePt} {k j : Nat}

theorem Done.frameFacts
    (answers : i.Done d i.sourceStore (ms n) (prior ms n))
    (turn : MemberOwnership.Turn i.code i.env ms n s st f)
    (point : d.nodes f.point = some (k, j))
    (views : letI := R.bodyTypes i.src;
      ViewPremises (R.cells i.src) (R.answers i.src) (R.bodies i.src) (R.functions i.src)
        (R.nodeStates i.src) d.views)
    (covers : i.FrameCovers d (ms n) f k j) :
    i.FrameFacts d (ms n) f k j := by
  letI := R.bodyTypes i.src
  refine ⟨?_, ?_⟩
  · exact answers.answers.inSource answers.answers.changed s st f k j turn.here.1 point
  · intro p q yes
    exact turn.grounds (nodes := d.nodes) (val := d.ownVal) views.agree views.rows point yes
      (fun _ _ _ => covers p q yes)

/-- Each actual access uses the answers already available on this
history. Its pre-access store and the source row are paired by Turn.frame. -/
theorem Done.checkedFrame
    (answers : i.Done d i.sourceStore (ms n) (prior ms n))
    (turn : MemberOwnership.Turn i.code i.env ms n s st f)
    (views : letI := R.bodyTypes i.src;
      ViewPremises (R.cells i.src) (R.answers i.src) (R.bodies i.src) (R.functions i.src)
        (R.nodeStates i.src) d.views)
    (covers : i.FrameCovers d (ms n) f k j)
    {ok D C u} (pair : MemberOwnership.Rows i.code (ms n) st f ok D C u)
    {c : Ctx R.BodyTy} {input : AState R.BodyTy} {node : Node R.BodyTy}
    {rest : List (Frame SourcePt)} (stack : st.frames = f :: rest)
    (point : d.nodes f.point = some (k, j))
    (at_ : nodeAt? (R.cells i.src) (R.bodies i.src) (R.answers i.src) k j = some (c, input, node))
    {final es ctl} (ran : execRow st.reach (Code.rowAt i.code f.point f.act) (ms n).store [] = .ok final es ctl)
    (count : (RowEvent.accesses es).length =
      (nodeAccesses (keyWidths (d.ownVal (ms n) f)) c input node.evs).length)
    {result : Store} {raw control : Control SourcePt}
    (sourceRun : execRow st.reach u (i.sourceStore (ms n)) [] =
      .ok result (es.map (RowEvent.renamed (viewNames (ms n).running))) raw)
    (read : MemberControl.read result c.body k d.nodes f rest ((ms n).counts f.origin).started node raw = some control)
    (each : i.FrameFacts d (ms n) f k j → ∀ {row now past a added next after},
      RowPrefix st.reach (Code.rowAt i.code f.point f.act) (ms n).store row now past →
      RowAdvance st.reach row now a added next after →
      execRow st.reach next after (past ++ added) = .ok final es ctl →
      NamedRows.Checks.input ⟨c, d.ownVal (ms n) f, i.sourceStore (ms n), u.storeBefore st.reach f.point (i.sourceStore (ms n)),
        stackRootTy (R.bodies i.src) d.nodes (readFrames d.nodes st.frames), f.readAct, control.pendingDest,
        nodeAccesses (keyWidths (d.ownVal (ms n) f)) c input node.evs⟩ (viewNames (ms n).running) ok
        (homeIn f.point.inside f.act) (ms n).store now past a)
    (crossings : completedCrossings c (d.ownVal (ms n) f) (i.sourceStore (ms n))
      (u.storeBefore st.reach f.point (i.sourceStore (ms n))) f.readAct
      (RowEvent.accesses (es.map (RowEvent.renamed (viewNames (ms n).running))))
      (nodeAccesses (keyWidths (d.ownVal (ms n) f)) c input node.evs) none = true)
    (claims : ((es.map (RowEvent.renamed (viewNames (ms n).running))).all fun
      | .access a value => !a.claim || ((value.bind Held.targets).isNone &&
          !node.evs.any (fun e => e.boundRefs.any fun x => a.place == Place.binding f.readAct x))
      | .refBind .. => true) = true)
    (matchesCtl : controlMatches c k (R.bodies i.src) d.nodes (d.ownVal (ms n) f) input node.evs result f.readAct control = true)
    (leaves : stepLeaves c (R.bodies i.src) (d.ownVal (ms n) f) (i.sourceStore (ms n)) f.readAct
      (u.storeBefore st.reach f.point (i.sourceStore (ms n))) input node result
      (es.map (RowEvent.renamed (viewNames (ms n).running))) control = true)
    (sources : rowSources c (R.bodies i.src) (d.ownVal (ms n) f) (i.sourceStore (ms n)) (stackRootTy (R.bodies i.src) d.nodes (readFrames d.nodes st.frames))
      f.readAct (u.storeBefore st.reach f.point (i.sourceStore (ms n))) ⟨input, 0, 0, []⟩ node.evs = true) :
    frameRealizes (R.cells i.src) (d.ownVal (ms n) f) (R.bodies i.src) d.nodes (R.answers i.src) k j (i.sourceStore (ms n))
      (u.storeBefore st.reach f.point (i.sourceStore (ms n))) f rest ((ms n).counts f.origin).started
      (execRow st.reach u (i.sourceStore (ms n)) []) = true := by
  have facts := answers.frameFacts turn point views covers
  exact turn.frame (tc := R.cells i.src) (pr := R.answers i.src) (prog := R.bodies i.src)
    (nodes := d.nodes) (val := d.ownVal) pair stack point at_ ran count sourceRun read
    (fun _ _ _ => each facts) crossings claims matchesCtl leaves sources

#print axioms Done.frameFacts
#print axioms Done.checkedFrame

end Kernel.SafetyAssembly.Input
