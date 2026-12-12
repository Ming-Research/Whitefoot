import Whitefoot.SyntaxProof.Shared
import Whitefoot.SyntaxProof.RenderLexTables

/-!
# The proof that a rendering forms its tokens again

Proves `RenderLexes`: the canonical rendering of a start production's tree
over shaped tokens, naming no field by a mode word, forms its tokens again. It
may take `LexShaped`, `GrammarDataLiteral`, `GrammarTablesBounded`,
`FirstSound`, `FollowSound` and `LoweringExact` as the premise of an
implication. `research/investigations/spec-redesign/LEAN-L2.md`, "The pieces
of the proofs", names every piece's statements and premises.
-/

namespace Kernel

namespace RenderLex

/-- Conditions on the following bytes that preserve a whole token. A
numeric run ends before two dots only when the token's own final byte
cannot combine with the first of those dots. -/
def Stops (sh : Shape) (w : Bytes) : Bytes → Bool
  | [] => true
  | bs@(b :: rest) =>
    match sh with
    | .lower => !isLowerCont b && (modeSuffix bs).isNone
    | .label => !isLowerCont b
    | .opname | .chr => !isWordByte b
    | .upper => !isUpperCont b
    | .num => !isWordByte b && b != 0x2B && b != 0x2D &&
        (b != 0x2E || (rest.head? == some 0x2E && w.getLast? != some 0x2E))
    | .oper => !isLowerByte b &&
        (w != [0x2D] || (!isDigitByte b && b != 0x3E)) &&
        (w != [0x2F] || (b != 0x2F && b != 0x2A))
    | .punct => match w with
      | [c] => !compoundPunct.contains (asciiText [c, b])
      | _ => true
    | .str => true

end RenderLex

end Kernel
