import Lean
import Whitefoot.Delivery
import Whitefoot.Example
import Whitefoot.Embed

/-!
# The worked example as literal data

The proof that the worked example passes the syntactic stages
(`SyntaxProof/Worked.lean`) has the kernel check facts of literal data
rather than run the model's judgment, which the kernel cannot finish
(`research/investigations/spec-redesign/LEAN-L2.md`, "What the kernel
evaluates"). This file holds that data: the example's bytes, its lines as
characters, the reserved words and terminal predicates of the grammar, and
the items of the example's derivation tree, each token with its text as a
list of characters. `lit% t` evaluates a term `t` as native code when the
file is elaborated and inserts its value as a literal, as `nats%` and
`strs%` do (`Embed.lean`); nothing here is trusted, as every fact a proof
uses of a literal is checked by the kernel.

A token's text is kept as its characters because the kernel computes
`String.toList` by well-founded recursion over the text's UTF-8 bytes, which
it cannot finish on the example's longer texts; `String.ofList` of the
characters is the text, and `String.toList_ofList` gives the characters back
without that computation.
-/

section
open Lean Elab Term Meta

/-- The value of a term of type `Expr`, evaluated as native code. -/
unsafe def evalLitUnsafe (e : Expr) : MetaM Expr :=
  evalExpr Expr (mkConst ``Expr) e

@[implemented_by evalLitUnsafe]
def evalLit (_e : Expr) : MetaM Expr := throwError "not evaluated"

/-- The literal of the value of a term whose type has a `ToExpr` instance. -/
elab "lit% " t:term : term => do
  let e ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let ty ← instantiateMVars (← inferType e)
  let inst ← synthInstance (mkApp (mkConst ``ToExpr [Level.zero]) ty)
  evalLit (mkApp3 (mkConst ``ToExpr.toExpr [Level.zero]) ty inst e)

end

namespace Kernel

deriving instance Lean.ToExpr for Shape
deriving instance Lean.ToExpr for Terminal

/-- A formed token with its text as its characters. -/
structure CTok where
  shape : Shape
  chars : List Char
  start : Nat
  stop : Nat
  deriving DecidableEq, Lean.ToExpr

/-- The token a `CTok` stands for. -/
def CTok.tok (t : CTok) : Tok :=
  { shape := t.shape, text := String.ofList t.chars, start := t.start, stop := t.stop }

/-- A derivation tree whose tokens' texts are lists of characters. -/
inductive CTree where
  | leaf (t : CTok)
  | node (prod : String) (kids : List CTree)
  deriving Lean.ToExpr

mutual
/-- The derivation tree a `CTree` stands for. -/
def CTree.toTree : CTree → Tree
  | .leaf t => .leaf t.tok
  | .node p kids => .node p (CTree.toTreeList kids)

/-- `CTree.toTree` of each tree of a list. -/
def CTree.toTreeList : List CTree → List Tree
  | [] => []
  | k :: ks => CTree.toTree k :: CTree.toTreeList ks
end

mutual
/-- The tokens of a `CTree`, in order. -/
def CTree.ctoks : CTree → List CTok
  | .leaf t => [t]
  | .node _ kids => CTree.ctoksList kids

/-- The tokens of a list of `CTree`s, in order. -/
def CTree.ctoksList : List CTree → List CTok
  | [] => []
  | k :: ks => CTree.ctoks k ++ CTree.ctoksList ks
end

mutual
/-- The `CTree` of a derivation tree; used to compute the literal below. -/
def CTree.ofTree : Tree → CTree
  | .leaf t => .leaf { shape := t.shape, chars := t.text.toList, start := t.start, stop := t.stop }
  | .node p kids => .node p (CTree.ofTreeList kids)

/-- `CTree.ofTree` of each tree of a list. -/
def CTree.ofTreeList : List Tree → List CTree
  | [] => []
  | k :: ks => CTree.ofTree k :: CTree.ofTreeList ks
end

/-- The items of the derivation tree the model's judgment gives the worked
example, evaluated only natively, to compute `exItems`. -/
def exampleItems : List Tree :=
  match judgeRecord .source workedExample with
  | .derived t _ => t.kids
  | _ => []

/-- The items of the worked example's derivation tree, as a literal. -/
def exItems : List CTree := lit% CTree.ofTreeList exampleItems

/-- The worked example's derivation tree. -/
def exTree : Tree := .node "program" (CTree.toTreeList exItems)

/-- The worked example's bytes, as a literal. -/
def exBytes : Bytes := nats% workedExample

/-- The worked example's lines as characters, as a literal. -/
def linesC : List (List Char) := lit% workedExampleLines.map String.toList

/-- The reserved words, as a literal. -/
def wordsLit : List String := strs% reservedWords

/-- The grammar's terminal predicates, as a literal. -/
def termsLit : List Terminal := lit% grammarTerms

end Kernel
