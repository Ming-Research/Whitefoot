module

public import Whitefoot.DescribeProof.Expressions.Operands
public import Whitefoot.DescribeProof.Expressions.PayloadVariants
public import Whitefoot.DescribeProof.Transfers

/-!
# The edges of the whole program

The premises `OperandPremises` has of a described execution give the induction what it
reads of any edge (`EdgePremises`), at the edges of the program's own code
(`OperandPremises.cut`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend RootTypes

section Edge

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
  {f : Frame SourcePt} {fn : SourceFn} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}
  {held : SValuation → Prop}

/-! ## The named constants on an edge -/

/-- Where an edge starts the stores hold the named constants as the setting folds them. -/
theorem _root_.Kernel.EdgeFrom.folds (covered : StepStaysCovered) (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (sound : DerivesSound (R.setting src) (R.derives src))
    (origin : EdgeFrom R src m prior s f st a held) : StoresFold a := by
  cases origin with
  | point _ _ state stands =>
    exact (taken_covers covered R src accepts reads laws sound (acts := []) rfl state (standing_run stands)
      (.nil _ _ _)).2.1
  | called _ before _ _ _ _ _ _ _ _ _ into state stands taken =>
    obtain ⟨_, formed, _⟩ := call_continues_of_reads accepts reads laws into state
    exact constantsInStore_stores
      (taken_covers covered R src accepts reads laws sound formed state (standing_run stands) taken).2.1 rfl rfl

/-- So they do at each cut of an edge that a run reaches. -/
theorem EdgeSource.At.folds {W : EdgeSource (R.setting src)} {acts : List (Act (R.setting src))}
    (edge : W.At acts st a held) (F : EdgeFacts R src f fn W) (some_ : ∃ v, held v) : StoresFold a := by
  obtain ⟨_, _, _, _, _, _, _, origin, taken, _⟩ := edge
  obtain ⟨v, holds⟩ := some_
  obtain ⟨_, entry, constants⟩ := acts_keepConstants taken holds
  exact storesFold_kept (F.folds origin) entry constants

/-- What acceptance and the reading of the source give of the edges of the program's code. -/
theorem wholeFacts (covered : StepStaysCovered) (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (sound : DerivesSound (R.setting src) (R.derives src))
    (found : (R.source src).fn? f.point.fn = some fn) :
    EdgeFacts R src f fn (wholeEdge R src m prior s f) where
  toEdgeTyping := wholeTyping accepts reads laws found
  folds := fun origin => EdgeFrom.folds covered accepts reads laws sound origin
  subscripts := by
    intro st pre post act base i front tl transfer place
    have judged := accepts.states
    unfold stateRejections at judged
    simp only [List.append_eq_nil_iff] at judged
    exact ⟨_, R.derives src, .refl _ _ _, sound,
      subscript_at judged.1.1.1.1.1.1.1.2 (p := SPt.of f.point) transfer place⟩
  payloads := by
    intro st pre post act base variant g front tail transfer place
    have judged := accepts.states
    unfold stateRejections at judged
    simp only [List.append_eq_nil_iff] at judged
    exact ⟨_, R.derives src, .refl _ _ _, sound,
      payload_at judged.1.1.1.1.1.1.2 (p := SPt.of f.point) transfer place⟩

end Edge

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

theorem OperandPremises.cut (given : OperandPremises env start received m prior s f K fn rd q written) :
    EdgePremises (wholeEdge R src m prior s f) K fn rd q written := by
  obtain ⟨_, _, h⟩ := given.premises
  obtain ⟨tree, n, listed⟩ := given.reads
  exact {
    facts := wholeFacts given.covered h.accepts h.reads h.laws h.sound given.fn_
    reads := ⟨tree, n, listed⟩
    edge := fun edge => (given.edge edge).whole
    inRow := fun edge stands => given.inRow edge stands
    keys := fun {st0 a0 inputs pre post a1 out v} origin transfer ran holds covers r root p value refers here live
        stored version valid =>
      given.keys s f st0 a0 inputs origin _ pre post transfer rfl a1 out ran v holds covers fn given.fn_ tree rd n q
        written listed r root p value refers here live stored version valid
    sets := given.sets }

end DescribeProof
end Kernel
