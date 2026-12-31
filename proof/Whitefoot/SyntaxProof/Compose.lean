module

public import Whitefoot.SyntaxProof.FloatLeast
public import Whitefoot.SyntaxProof.GrammarData
public import Whitefoot.SyntaxProof.Lexer
public import Whitefoot.SyntaxProof.Lowering
public import Whitefoot.SyntaxProof.Recognize
public import Whitefoot.SyntaxProof.RenderInverse
public import Whitefoot.SyntaxProof.RenderLex
public import Whitefoot.SyntaxProof.Rounding
public import Whitefoot.SyntaxProof.Select
public import Whitefoot.SyntaxProof.Shape
public import Whitefoot.SyntaxProof.Spelling
public import Whitefoot.SyntaxProof.Tables
public import Whitefoot.SyntaxProof.Worked

/-! The L2 theorems obtained by applying each piece's proof to its premises. -/

@[expose] public section


namespace Kernel

theorem floatCanonicalIsLeast : FloatCanonicalIsLeast :=
  floatCanonicalIsLeast_of_roundBinaryExact roundBinaryExact

theorem grammarTablesBounded : GrammarTablesBounded :=
  TablesProof.grammarTablesBoundedOfData grammarDataLiteral

theorem grammarStrongLL2 : GrammarStrongLL2 :=
  TablesProof.grammarStrongLL2OfData grammarDataLiteral

theorem derivationStepsBounded : DerivationStepsBounded :=
  derivationStepsBounded_of_literal grammarDataLiteral

theorem grammarFollowsInhabited : GrammarFollowsInhabited :=
  grammarFollowsInhabited_of grammarDataLiteral grammarTablesBounded tablesClosed

theorem firstSound : FirstSound :=
  firstSound_of grammarTablesBounded

theorem followSound : FollowSound :=
  followSound_of grammarTablesBounded

theorem armChoiceExact : ArmChoiceExact :=
  armChoiceExact_of grammarStrongLL2 grammarTablesBounded

theorem recognitionExact : RecognitionExact :=
  recognitionExact_of armChoiceExact loweringExact derivationStepsBounded

theorem grammarUnambiguous : GrammarUnambiguous :=
  grammarUnambiguous_of armChoiceExact loweringExact grammarFollowsInhabited

theorem atomOnlyPositionsDeriveNoCall : AtomOnlyPositionsDeriveNoCall :=
  atomOnlyPositionsDeriveNoCall_of_grammarUnambiguous grammarUnambiguous

theorem renderLexes : RenderLexes :=
  renderLexes_of grammarDataLiteral grammarTablesBounded firstSound loweringExact

theorem renderParseInverse : RenderParseInverse :=
  RenderInv.renderParseInverse_of renderLexes lexShaped lexDeterministic segmentsPartition
    recognitionExact grammarUnambiguous

theorem workedExampleCanonical : WorkedExampleCanonical :=
  workedExampleCanonical_of recognitionExact grammarUnambiguous

end Kernel
