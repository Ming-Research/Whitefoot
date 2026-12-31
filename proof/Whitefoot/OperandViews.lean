module

public import Whitefoot.StateCode
public import Whitefoot.StateJudgments

/-!
# States that bind the operands a judgment asks about

A judgment of acceptance asks its relation in a state that gives each operand
a binding of its own (`State.bindOperand`), and the length of a run a value of
its reference (`State.lengthNode`). This file says what such a state is
(`OperandView`) and that it describes the arrivals the state it is made from covers:
in the frame `viewFrame`, whose new names hold the operands' contents. A
soundly derived relation then holds of the operands themselves.

It is asked of values that are values of their types (`BoundTyped`): the
contents of a covered state's nodes need not be, since a node keeps the type of
the first act that gave it.

Three judgments use it: those of operations, subscripts and runs; the
requirements of a call (`callArgView`); and the type invariants of a value
(`judgeCarried`). The proofs are in `StateProof/OperandViews.lean`, and the
applications to the three judgments in `StateProof/JudgedViews.lean`.
-/

@[expose] public section


namespace Kernel

variable {σ : StateSetting}

/-- A name a view makes: it has a space, as no written name and no const does,
and it does not begin as an entry version's name does. -/
def MadeName (s : String) : Prop := ∃ c t, s.toList = c :: t ∧ c ≠ 'e' ∧ ' ' ∈ t

/-- `V` is `st` with nodes of names of its own, among them a version of each
operand of `bs`, which the paired name reads through a root of its own. -/
structure OperandView (st V : State σ) (bs : List (String × String)) : Prop where
  nodes : ∃ N, V.nodes = N ++ st.nodes ∧ ∀ n ∈ N, MadeName n.name
  distinct : noRepeat (V.nodes.map (·.name)) = true
  older : readsOlder V.nodes = true
  aliases : V.aliases = st.aliases
  unaliased : ∀ y, V.has y = true → V.canon y = y
  facts : V.facts = st.facts
  joins : V.joins = st.joins
  known : V.known = st.known
  names : ∃ M, V.names = M ++ st.names ∧ ∀ q ∈ M, st.rootVer q.2 = none ∧ q.1 ∈ bs.map (·.1)
  roots : ∀ rr ∈ V.roots, rr ∈ st.roots ∨
    (st.rootVer rr.1 = none ∧ rr.1 ∉ st.nodeRoots ∧ rr.1 ∉ st.names.map (·.2) ∧ rr.1 ∈ V.names.map (·.2))
  kept : ∀ k, (st.rootVer k).isSome = true → V.rootVer k = st.rootVer k
  bound : ∀ b ∈ bs, ∃ r ver ty, V.names.lookup b.1 = some r ∧ V.rootVer r = some ver ∧
    (⟨ver, .ver (.value b.2), ty⟩ : SNode σ) ∈ V.nodes ∧ V.tyOf b.2 = some ty
  apart : (bs.map (·.1)).Nodup
  new : ∀ b ∈ bs, b.1 ∉ st.names.map (·.1)
  made : ∀ b ∈ bs, MadeName b.1

/-- A larger view: what `V` with `bs` has, and bindings of the values `xs`. -/
structure ViewGrows (V V' : State σ) (bs bs' : List (String × String)) (xs : List String) : Prop where
  nodes : ∀ n ∈ V.nodes, n ∈ V'.nodes
  bound : ∀ b ∈ bs, b ∈ bs'
  only : ∀ b ∈ bs', b ∈ bs ∨ b.2 ∈ xs

/-- The term `t` reads the value `x` in a view: by a name bound to it, or as
the integer literal `x` is. -/
def ReadsValue (V : State σ) (bs : List (String × String)) (t : Term) (x : String) : Prop :=
  (∃ n, t = .name n ∧ (n, x) ∈ bs) ∨
    ∃ b s z ty, t = .lit b s z ∧ (⟨x, .val (.lit (.int b s z)), ty⟩ : SNode σ) ∈ V.nodes

/-- The contents of a view of `st` under the valuation `v` of `st`: the roots
the view adds have no place. -/
abbrev viewContents (σ : StateSetting) (st V : State σ) (v : SValuation) : List (String × Option Held) :=
  evalAll σ (viewValuation st V v) V

/-- What a name of a view holds, at the machine root `root` gives it. -/
def boundEntry (σ : StateSetting) (st V : State σ) (v : SValuation) (root : String → Root) (b : String × String) :
    Option (RootEntry σ.toRelSetting) :=
  match contentIn (viewContents σ st V v) b.2, V.tyOf b.2 with
  | some h, some ty => some { name := b.1, root := root b.1, held := h, ty }
  | _, _ => none

/-- The frame a view describes at an arrival: that of the names of `st`
(`pointFrame`), and each name of the view holding its operand's content.
`root` gives a bound reference the machine root whose validity a read through
it asks. -/
def viewFrame (σ : StateSetting) (st V : State σ) (v : SValuation) (a : ArrivalAt σ) (root : String → Root)
    (bs : List (String × String)) : RelFrame σ.toRelSetting :=
  { pointFrame σ st v a with
    roots := bs.filterMap (boundEntry σ st V v root) ++ (pointFrame σ st v a).roots }

/-- The operands of a view that have contents hold values of their types. -/
def BoundTyped (σ : StateSetting) (st V : State σ) (v : SValuation) (bs : List (String × String)) : Prop :=
  ∀ b ∈ bs, ∀ h ty, contentIn (viewContents σ st V v) b.2 = some h → V.tyOf b.2 = some ty →
    typedHeld σ h ty = true

/-- Binding a value keeps a view one, and gives a term that reads it. -/
def BindOperandViews : Prop :=
  ∀ (σ : StateSetting) (st V : State σ) (bs : List (String × String)) (root ver x : String),
    OperandView st V bs → MadeName root → MadeName ver → V.has (V.canon x) = true →
    ∃ bs', OperandView st (V.bindOperand root ver x).1 bs' ∧
      ViewGrows V (V.bindOperand root ver x).1 bs bs' [st.canon x] ∧
      ReadsValue (V.bindOperand root ver x).1 bs' (V.bindOperand root ver x).2 (st.canon x)

/-- So does taking the length a reference to a run has as a value of it. -/
def LengthNodeViews : Prop :=
  ∀ (σ : StateSetting) (st V : State σ) (bs : List (String × String)) (ref : String),
    OperandView st V bs → V.has (V.canon ref) = true →
    OperandView st (V.lengthNode ref).1 bs ∧ ∀ n ∈ V.nodes, n ∈ (V.lengthNode ref).1.nodes

/-- A view of a state that covers an arrival describes its frame there, and
its nodes that are the state's have the contents they have in the state. -/
def ViewsDescribe : Prop :=
  ∀ (σ : StateSetting) (st V : State σ) (bs : List (String × String)) (a : ArrivalAt σ) (v : SValuation)
    (root : String → Root),
    StateLaws σ → st.WellFormed = true → CoversUnder σ st a v → OperandView st V bs → BoundTyped σ st V v bs →
    ModelsUnder σ V (viewFrame σ st V v a root bs) (viewValuation st V v) ∧
      ∀ n ∈ st.nodes, contentIn (viewContents σ st V v) n.name = contentIn (evalAll σ v st) n.name

end Kernel
