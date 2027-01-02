module

public import Whitefoot.StateReading
public import Whitefoot.Safety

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

@[expose] public section


namespace Kernel

section Roots

variable {σ : StateSetting}

/-- An atom a part move holds the value of, as its first row evaluates it: a
moved part is read where it stands (`partMoveActs`). -/
def heldAtom (a : Tree) : Tree := if (movedPart? a).isSome then .node a.prod (a.kids.drop 1) else a

/-- The current rewrite keeps its local names. Only the storage keys carry
the return item's ordinal. -/
def saveIndex (prm : RowParams) (src : Source) (f : SourceFn) (pos : SPos) (phase : Nat) : Option Nat :=
  ((stmtAt f.body pos).bind fun s => listStage? prm src f.name s.stmt phase).map (·.2.1)

def saveKey (index : Option Nat) (x : String) : String :=
  match index with
  | none => x
  | some i => listedKey i x

/-- Expression names stay local while the binding keys distinguish list items. -/
def PartMove.savedNames (m : PartMove) (pos : SPos) (index : Option Nat) : List (String × String) :=
  m.held.map fun (x, _) => (x, binderName (saveKey index x) pos)

theorem saveKey_head {x : String} (index : Option Nat) (h : x.toList.head? = some '#') :
    (saveKey index x).toList.head? = some '#' := by
  cases index with
  | none => exact h
  | some i =>
    unfold saveKey listedKey binderName
    rw [String.toList_append, String.toList_append]
    cases hx : x.toList <;> rw [hx] at h
    · cases h
    · exact h

/-- The roots of a state at a position of a function have the types the source
gives them, `rootTy` giving each binding's.

- `bindings`: a binding of the function.
- `referents`: the referent of a reference binding, which is a root of its own
  (`referentName`) or one the code knows (`referentAt`).
- `heldAt`: the slot of a value a part move holds, whose type is that of the
  atom it was made from, where the reading types that atom. -/
structure RootsTyped (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (rootTy : String → Option σ.Ty) (pos : SPos) (phase : Nat) (st : State σ) : Prop where
  bindings : ∀ b ∈ bindingRoots f, ∀ ver, st.rootVer b = some ver → st.tyOf ver = rootTy b
  referents : ∀ b ∈ bindingRoots f, ∀ root, root = referentName b ∨ referentAt f pos b = some root →
    ∀ ver, st.rootVer root = some ver → st.tyOf ver = (rootTy b).bind σ.referent
  heldAt : ∀ index, index = none ∨ index = saveIndex prm src f pos phase →
    ∀ m ∈ heldMoves prm src f pos phase, ∀ x ∈ m.held, (pos, atomExpr (heldAtom x.2)) ∈ typedExprs f →
    ∀ ver, st.rootVer (binderName (saveKey index x.1) pos) = some ver → st.tyOf ver = operandTy sp f pos (heldAtom x.2)

/-- The local key used by ordinary statements. -/
theorem RootsTyped.held {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
    {rootTy : String → Option σ.Ty} {pos : SPos} {phase : Nat} {st : State σ}
    (h : RootsTyped prm sp src f rootTy pos phase st) :
    ∀ m ∈ heldMoves prm src f pos phase, ∀ x ∈ m.held, (pos, atomExpr (heldAtom x.2)) ∈ typedExprs f →
    ∀ ver, st.rootVer (binderName x.1 pos) = some ver → st.tyOf ver = operandTy sp f pos (heldAtom x.2) :=
  h.heldAt none (.inl rfl)

/-- Read the root the saving row actually declared, including its item ordinal. -/
theorem RootsTyped.saved {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
    {rootTy : String → Option σ.Ty} {pos : SPos} {phase : Nat} {st : State σ}
    (h : RootsTyped prm sp src f rootTy pos phase st) :
    ∀ m ∈ heldMoves prm src f pos phase, ∀ x ∈ m.held, (pos, atomExpr (heldAtom x.2)) ∈ typedExprs f →
    ∀ ver, st.rootVer (binderName (saveKey (saveIndex prm src f pos phase) x.1) pos) = some ver →
      st.tyOf ver = operandTy sp f pos (heldAtom x.2) :=
  h.heldAt _ (.inr rfl)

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
