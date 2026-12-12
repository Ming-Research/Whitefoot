import Whitefoot.SyntaxProof.RenderLex

/-!
# Checks of the rendering proof

The example fixes the premises of the implication. The guards exercise
the two table checks on changed grammar data and the boundaries where
raw formation could take bytes from the next token.
-/

namespace RenderLexChecks

open Kernel Kernel.RenderLex

example : GrammarDataLiteral → GrammarTablesBounded → FirstSound → LoweringExact → RenderLexes :=
  Kernel.renderLexes_of

/-- A rule with two consecutive terminal leaves. The pair check reads
only its right side. -/
def adjacentRule (a b : Terminal) : Rules :=
  [(0, [.t (termIndex a), .t (termIndex b)])]

#guard !pairsOK epsLit lastLit badLit beforeLit (adjacentRule .literal (.fixed "."))
#guard !pairsOK epsLit lastLit badLit beforeLit (adjacentRule (.fixed ".") .opname)

/-- Choose a real one-terminal rule. Deleting its terminal from the left
side's LAST mask must lose the contribution of that very rule. -/
def deletionDetected : Bool :=
  match rulesLit.find? (fun r => match r.2 with | [.t _] => true | _ => false) with
  | some (a, [.t i]) =>
    let m := lastLit.getD a 0
    m.testBit i && !lastClosed epsLit (lastLit.set a (m ^^^ bit i)) [(a, [.t i])]
  | _ => false

#guard deletionDetected
#guard !pairSafe (.fixed ".") (.fixed "..")
#guard !pairSafe (.fixed ":") (.fixed ":")
#guard !pairSafe (.fixed "-") (.fixed ">")
#guard !pairSafe .digits (.fixed ".")
#guard !Stops .opname (bytesOf "f.wrap") (bytesOf "x")

end RenderLexChecks
