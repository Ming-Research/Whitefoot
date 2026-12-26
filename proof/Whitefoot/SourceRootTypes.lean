import Whitefoot.SafetyPremises
import Whitefoot.StateReading

/-!
# The types of a state's roots are the source's (part L8)

`TypesRead` ties the type of each expression to the types of the bindings it
reads, by one map of a function's bindings that meets `typeEquations`. The
symbolic code has no such map: a read's type comes from the version its root
has in the state. `SourceRootsTyped` says that the two agree at every root a
place of the source starts from. The types of the values an edge makes follow
from it, one edge at a time (`ExpressionsTakeActs`).

It is static, of the symbolic code alone. `sourceRootsTyped` proves it
(`DescribeProof/RootTypes/Proved.lean`). `Fixtures/TypedWalks.lean` compares
both whole programs with it, and `Fixtures/RootTypes.lean` more forms.
-/

namespace Kernel

section Roots

variable {σ : StateSetting}

/-- The part moves whose held values are at a point of a function: that of its
statement, or, at a stage of a return whose result list holds a call or makes a
handle, that of the expression the stage evaluates, as `symEdgesOf` reads them. Two
expressions of one list hold their values in slots of the same name, one after
the other, so the stage says whose they are. -/
def heldMoves (prm : RowParams) (src : Source) (f : SourceFn) (pos : SPos) (phase : Nat) : List PartMove :=
  match stmtAt f.body pos with
  | none => []
  | some s =>
    match listStage? prm src f.name s.stmt phase with
    | some (es, i, _) => (es[i]?.bind fun e => partMove? (scopeAt f pos) (.node "return_stmt" [e])).toList
    | none => (partMove? (scopeAt f pos) s.stmt).toList

/-- An atom a part move holds the value of, as its first row evaluates it: a
moved part is read where it stands (`partMoveActs`). -/
def heldAtom (a : Tree) : Tree := if (movedPart? a).isSome then .node a.prod (a.kids.drop 1) else a

/-- The roots of a state at a position of a function have the types the source
gives them, `rootTy` giving each binding's.

- `bindings`: a binding of the function.
- `referents`: the referent of a reference binding, which is a root of its own
  (`referentName`) or one the code knows (`referentAt`).
- `held`: the slot of a value a part move holds, whose type is that of the
  atom it was made from, where the reading types that atom. -/
structure RootsTyped (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (rootTy : String → Option σ.Ty) (pos : SPos) (phase : Nat) (st : State σ) : Prop where
  bindings : ∀ b ∈ bindingRoots f, ∀ ver, st.rootVer b = some ver → st.tyOf ver = rootTy b
  referents : ∀ b ∈ bindingRoots f, ∀ root, root = referentName b ∨ referentAt f pos b = some root →
    ∀ ver, st.rootVer root = some ver → st.tyOf ver = (rootTy b).bind σ.referent
  held : ∀ m ∈ heldMoves prm src f pos phase, ∀ x ∈ m.held, (pos, atomExpr (heldAtom x.2)) ∈ typedExprs f →
    ∀ ver, st.rootVer (binderName x.1 pos) = some ver → st.tyOf ver = operandTy sp f pos (heldAtom x.2)

end Roots

/-- Along the symbolic code of an accepted program read truly, at each point
and after some of the acts of each of its edges, the roots have the source's
types (`RootsTyped`), by every map of binding types that meets the source's
equations. `TypesRead.expressions` and `PlacesRead.places` each give one, and
the equations fix it at each binding a state has a version of. -/
def SourceRootsTyped : Prop :=
  ∀ (R : Reader) (src : SourceProgram), R.Accepts src →
    StateReading (R.source src) (R.params src) (R.stateParams src) (Code.consts (P := SourcePt) (R.code src)) →
    StateLaws (R.setting src) →
  ∀ f ∈ (R.source src).fns, ∀ (rootTy : String → Option (R.setting src).Ty)
    (pageTy : (R.setting src).Ty → Option (R.setting src).Ty), PageTypes pageTy →
    AllGiven (typeEquations (R.params src) (R.stateParams src) (R.source src) f rootTy pageTy) →
  ∀ p st acts pre post, (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) → p.fn = f.name →
    acts = pre ++ post →
    RootsTyped (R.params src) (R.stateParams src) (R.source src) f rootTy p.pos p.phase (st.applyAll pre)

end Kernel
