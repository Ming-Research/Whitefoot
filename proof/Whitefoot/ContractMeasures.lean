module

public import Whitefoot.StateJoin

/-!
# Checked numerical occurrences of mapped contracts

Resolve requests using the original mapping. In particular, the observation
is still supplied by the same input batch. Only a numerical use of its
mapped path is rewritten, never the mapping of the referent itself.
-/

@[expose] public section


namespace Kernel
namespace ContractMeasures

variable {σ : StateSetting}

/-- A path after mapping the argument and the operands of its subscripts.
A subscript without a state name cannot select a fixed path here. -/
def pathFrom (actual : String) : Term → Option SPath
  | .name y => if actual == y then some [] else none
  | .field t f => (pathFrom actual t).map (· ++ [.field f])
  | .payload t v f => (pathFrom actual t).map (· ++ [.payload v f])
  | .index t (.name i) => (pathFrom actual t).map (· ++ [.index i])
  | _ => none

structure Binding where
  base : Term
  label : String
  checked : String

/-- Follow only the wrappers installed for an independent observation.
A guard on a single target names the input underneath it. A guard over
alternatives receives its own input. -/
def inputKey (st : State σ) (actual : String) : Option String :=
  match st.node? actual with
  | some ⟨_, .val .own, _⟩ => some actual
  | some ⟨_, .val (.guarded _ none), _⟩ => some actual
  | some ⟨_, .val (.guarded _ (some x)), _⟩ =>
    match st.node? x with
    | some ⟨_, .val .own, _⟩ => some x
    | _ => none
  | _ => none

/-- Every position must have a content witness from the original map.
A frame can also name nodes whose only value is a default. -/
def mappedIndices (m : ReadMap) (path : SPath) : Bool :=
  path.subscripts.all fun i => (m.requests.getD []).any fun dep => dep.mapped m == some i

/-- Only independent observations need checking. The original formal's
own direct read and a range's captured length already have their source. -/
def prepareOne (st : State σ) (m : ReadMap) (entry : String → Option String)
    (u : ReadUse) : Option (State σ × Binding) := do
  let moment ← u.selection
  guard (m.length u.root).isNone
  let ref ← m.name u.root
  let actual ← u.mapped m
  let input ← inputKey st actual
  guard (m.inputs.any fun i => i.root == u.root && i.atEntry == moment && i.name == input)
  let .measure base label := Term.toValues m [] u.term | none
  guard (!(u.scope.any fun b => u.term.names.contains b.var))
  let path ← pathFrom actual base
  guard (path.subscripts.all st.isVal)
  guard (mappedIndices m path)
  let ty ← (st.tyOf actual).bind fun ty => pathTy σ ty (path.canonical st.canon)
  guard (defaultHeld σ ty).isNone
  let (s, checked) ← st.checkedBase (if moment then entry else st.rootVer) ref actual path label
  return (s, ⟨base, label, checked⟩)

def step (m : ReadMap) (entry : String → Option String)
    (acc : State σ × List Binding) (u : ReadUse) : State σ × List Binding :=
  match prepareOne acc.1 m entry u with
  | some (s, b) => (s, b :: acc.2)
  | none => acc

/-- Each occurrence contributes at most one binding. Repetition reuses
the same private nodes. Unsupported occurrences keep the original term. -/
def prepare (st : State σ) (m : ReadMap) (entry : String → Option String)
    (uses : List ReadUse) : State σ × List Binding :=
  uses.foldl (step m entry) (st, [])

/-- Only unprojected observations are supplied unconditionally.
A projected part can be absent even when its base is present. -/
def suppliedNames (st : State σ) (bs : List Binding) : List String :=
  bs.flatMap fun b => match b.base with
    | .name _ => [b.checked, st.scalarBase b.checked b.label]
    | _ => []

def lookup (bs : List Binding) (base : Term) (label : String) : Option String :=
  (bs.find? fun b => b.label == label && b.base.beq base).map (·.checked)

/-- The measure itself stays in the relation, so the ordinary measure
closure and translation can use the checked source. -/
def number (bs : List Binding) : Term → Term
  | .measure t m => .measure (((lookup bs t m).map Term.name).getD t) m
  | .add a b => .add (number bs a) (number bs b)
  | .sub a b => .sub (number bs a) (number bs b)
  | .mul a b => .mul (number bs a) (number bs b)
  | t => t

def relation (bs : List Binding) : Rel → Rel
  | .truth1 k a => .truth1 k (relation bs a)
  | .truth2 k a b => .truth2 k (relation bs a) (relation bs b)
  | .cmp k a b => .cmp k (number bs a) (number bs b)
  | .paired a b => .paired (number bs a) (number bs b)
  | r => r

/-- Rewrite a mapped relation. Range clauses retain their own binders
and the mapping that avoided capture when the clause was formed. -/
def stated (bs : List Binding) : Stated → Stated
  | .rel r => .rel (relation bs r)
  | .range c => .range c

end ContractMeasures
end Kernel
