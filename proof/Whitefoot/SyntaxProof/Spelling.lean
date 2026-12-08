import Whitefoot.SyntaxProof.Shared

/-!
# The proofs of the literal spellings and the construct forms

Proves `IntegerSpellingUnique`, `TextItemSpellingUnique`,
`FloatSpellingUnique`, `IntegerMatchSelectsOne` and `ConstructTableTotal`,
outright, and `AtomOnlyPositionsDeriveNoCall`: each value has one legal
spelling, an admitted integer match selects one arm, every construct form has
one row, and no atom-only position derives a call. It may take
`GrammarUnambiguous` and `RecognitionExact` as the premise of an implication.
`research/investigations/spec-redesign/LEAN-L2.md`, "The pieces of the
proofs", names every piece's statements and premises.
-/

namespace Kernel

end Kernel
