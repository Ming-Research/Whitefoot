module

public import Whitefoot.StateJoin

/-!
# Checked numerical occurrences of mapped contracts

Resolve requests using the original mapping. In particular, the observation
is still supplied by the same input batch. Only a numerical use of its
mapped path is rewritten, wherever a clause reads it outside its binders,
never the mapping of the referent itself.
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

mutual
/-- The measure itself stays in the relation, so the ordinary measure
closure and translation can use the checked source. A stable clause has no
former, which the rewrite leaves as it is. -/
def number (bs : List Binding) : Term → Term
  | .measure t m =>
    match lookup bs t m with
    | some checked => .measure (.name checked) m
    | none => .measure (number bs t) m
  | .field t f => .field (number bs t) f
  | .payload t v f => .payload (number bs t) v f
  | .index t i => .index (number bs t) (number bs i)
  | .row q tys args => .row q tys (numbers bs args)
  | .add a b => .add (number bs a) (number bs b)
  | .sub a b => .sub (number bs a) (number bs b)
  | .mul a b => .mul (number bs a) (number bs b)
  | .lit b s z => .lit b s z
  | .flt b p => .flt b p
  | .name x => .name x
  | .entry t => .entry t
  | .deref t => .deref t

/-- The operands of a row. -/
def numbers (bs : List Binding) : Terms → Terms
  | .nil => .nil
  | .cons t r => .cons (number bs t) (numbers bs r)
end

def relation (bs : List Binding) : Rel → Rel
  | .truth1 k a => .truth1 k (relation bs a)
  | .truth2 k a b => .truth2 k (relation bs a) (relation bs b)
  | .cmp k a b => .cmp k (number bs a) (number bs b)
  | .defined q a b => .defined q (number bs a) (number bs b)
  | .paired a b => .paired (number bs a) (number bs b)
  | .isV t neg v => .isV (number bs t) neg v
  | .bare t => .bare (number bs t)
  | .unchanged t => .unchanged t

/-- The bindings that none of some bound variables names. -/
def outside (bs : List Binding) (vars : List String) : List Binding :=
  bs.filter fun b => (b.checked :: b.base.names).all fun x => !vars.contains x

/-- Whether a read selects a slot of a term. -/
def selects (base : Term) : Term → Bool
  | .index t i => t.beq base || selects base t || selects base i
  | .field t _ | .payload t _ _ | .measure t _ => selects base t
  | _ => false

/-- The bindings a clause under binders uses. The length that bounds a subscript
is that of the observation it selects from. A whole referent's is its version's
as well (`ObligationProblem.Env.lengthOf`). A projected part need not be there,
so one that the clause also subscripts keeps its own length in the clause. -/
def within (bs : List Binding) (c : RangeClause) : List Binding :=
  (outside bs (c.binders.map (·.var))).filter fun b => match b.base with
    | .name _ => true
    | base => !(Stated.range c).readUses.any fun u => selects base u.term

def binder (bs : List Binding) (b : Binder) : Binder :=
  { b with lo := number bs b.lo, hi := number bs b.hi }

/-- A read that names a bound variable has no binding (`prepareOne`), so
the rewrite is the same under each tuple of the binders. -/
def clause (bs : List Binding) (c : RangeClause) : RangeClause :=
  let bs := within bs c
  { c with
    binders := c.binders.map (binder bs)
    guards := c.guards.map (relation bs)
    concl := c.concl.map (relation bs) }

/-- Rewrite a mapped clause. -/
def stated (bs : List Binding) : Stated → Stated
  | .rel r => .rel (relation bs r)
  | .range c => .range (clause bs c)

end ContractMeasures
end Kernel
