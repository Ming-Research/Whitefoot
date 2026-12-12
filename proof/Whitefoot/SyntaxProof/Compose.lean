import Whitefoot.SyntaxProof.FloatLeast
import Whitefoot.SyntaxProof.GrammarData
import Whitefoot.SyntaxProof.Lexer
import Whitefoot.SyntaxProof.Lowering
import Whitefoot.SyntaxProof.Recognize
import Whitefoot.SyntaxProof.RenderInverse
import Whitefoot.SyntaxProof.RenderLex
import Whitefoot.SyntaxProof.Rounding
import Whitefoot.SyntaxProof.Select
import Whitefoot.SyntaxProof.Shape
import Whitefoot.SyntaxProof.Spelling
import Whitefoot.SyntaxProof.Tables
import Whitefoot.SyntaxProof.Worked

/-! The L2 theorems obtained by applying each piece's proof to its premises. -/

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
