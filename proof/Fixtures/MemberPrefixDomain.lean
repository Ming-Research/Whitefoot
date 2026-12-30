import Whitefoot.DescribeProof.MemberSavedPrefix
import Whitefoot.DescribeProof.MemberRunTurn

/-!
# Domain check for the ownership premises of a member prefix

A physical launch is a row ending in overlap even when the environment
chooses in-order execution. Check whether attaching the sequential
ownership run directly to that prefix permits the launch.
-/

namespace MemberPrefixDomain

open Kernel Kernel.DescribeProof.MemberStacks

variable {Ty : Type} [DecidableEq Ty] {Q : SeqRun (Started SiteCode) SourcePt Ty}
  {m : Machine SourcePt} {x : Strand SourcePt} {g : Frame SourcePt} {fs : Frames}
  {store : Store} {evs : List RowEvent} {es : Launch.Entries SourcePt}
  {cells : List Cell} {next : SourcePt}

def EarlierEdges (R : SeqRun (Started SiteCode) SourcePt Ty) (ms : Nat → Machine SourcePt) (j : Nat) :=
  ∀ i, i < j → R.Reached (ms i) ∧ R.AgreedRun (ms i) ∧
    ∃ src, stepAt R.code R.env (ms i) src = some (ms (i+1)) ∧
      R.Edge (ms i) src (ms (i+1)) ∧ R.Goes (ms i) src (ms (i+1))

theorem launchNotReached
    (launch : Launch.Running Q.code Q.env m x g fs store evs (.overlap es cells next)) :
    ¬ Q.Reached m := by
  intro reach
  have at_ := reach.2.2.1
  have run : Q.Running m x.id x g :=
    ⟨⟨at_, at_.busy_row launch.row, at_.calm launch.room⟩, launch.live, launch.lookup,
      launch.empty, launch.mode, fs, launch.frames⟩
  obtain ⟨_, _, _, realized⟩ := realizes_at reach.1 run
  rw [launch.row] at realized
  obtain ⟨_, _, _, _, acts, _⟩ := stepRealizes_ok realized
  simp only [stepActs, Bool.and_eq_true] at acts
  have ok := controlMatches_realizable acts.2
  cases ok

theorem afterRunTurn {ms : Nat → Machine SourcePt} {i j : Nat} {s : StrandId}
    {f : Frame SourcePt} {site : SourceSite} {fn : SourceFn}
    (turn : RunTurn Q.code Q.env (ms i) (ms (i+1)) s f g x fs site fn es next)
    (lt : i < j) : ¬ EarlierEdges Q ms j := by
  intro edges
  exact launchNotReached (Q := Q) turn.running (edges i lt).1

/-- The copy and target conclusion still applies past exactly the launch
that rules out the sequential ownership hypothesis. -/
theorem copiesAfterRunTurn {ms : Nat → Machine SourcePt} {i j : Nat} {s : StrandId}
    {f : Frame SourcePt} {site : SourceSite} {fn : SourceFn} {ty : SourceTyping}
    (turn : RunTurn Q.code Q.env (ms i) (ms (i+1)) s f g x fs site fn es next)
    (lt : i < j)
    (accepts : sourceRejections Q.code.code.base.params Q.code.code.base.source ty = [])
    (formed : SitesFormed Q.code.code)
    (texts : ReaderTexts Q.code.code.base.params Q.code.code.base.source)
    (once : ty.SettlesAsRows Q.code.code.base.params Q.code.code.base.source)
    (entry : (Code.entryStart (P := SourcePt) Q.code).Formed)
    (rows : RowsStayLocalIn Q.code Q.env (ms j)) (run : RunTo Q.code Q.env ms j)
    (ordered : NoneTaken (ms j)) (live : (ms j).ended = none) :
    ¬ EarlierEdges Q ms j ∧ Copies.All (ms j) ∧ Targets Q.code Q.env (ms j) :=
  ⟨afterRunTurn (Q := Q) turn lt,
    copiesAndTargets accepts formed texts once entry rows run ordered live⟩

#print axioms copiesAfterRunTurn
#print axioms launchNotReached
#print axioms afterRunTurn

end MemberPrefixDomain
