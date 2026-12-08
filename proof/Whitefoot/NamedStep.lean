import Whitefoot.CertSetting

/-!
# A named step: its two lookups and its instance (PRF-2)

A step written as a name applied to values states the instance of one range
fact or type invariant at the written values. The name is looked up
lexically, among the function's range requirements and the range invariants
of the loops whose header encloses the step, and by type, among the
invariants the type of the first written value declares. Exactly one lookup
must find it, and the instance must take as many values as are written.
-/

namespace Kernel

variable {σ : RelSetting} {D : Derivation σ}

-- spec PRF-2 dfcd6d2a6c070930
/-- The two lookups of a named step's name. The lexical lookup is judged in
the resolution stage and the type lookup in the semantic stage; a rejection
of the lookups, which reads both, is judged in the semantic stage
(`NamedFailure`). -/
inductive Lookup where
  | lexical
  | type
  deriving DecidableEq, Repr

-- spec PRF-2 dfcd6d2a6c070930
/-- The stage that judges a lookup. -/
def Lookup.stage : Lookup → Modules.Stage
  | .lexical => .resolution
  | .type => .semantic

-- spec PRF-2 c07fa44a5fc0ed85
/-- What a named step's name is found as: a range clause found by the lexical
lookup, or an invariant the type of the first written value declares over
its binder, a range clause or a relation. -/
inductive NamedFact where
  | range (c : RangeClause)
  | typeRange (binder : String) (c : RangeClause)
  | typeRel (name binder : String) (r : Rel)

namespace NamedFact

/-- The lookup that finds a fact. -/
def lookup : NamedFact → Lookup
  | .range _ => .lexical
  | _ => .type

-- spec PRF-2 269c18d359898005
-- spec PRF-2 5a48e2fa67e1eb82
/-- The number of values the instance takes: one for each bound variable,
and for a type invariant the first value before them. -/
def arity : NamedFact → Nat
  | .range c => c.binders.length
  | .typeRange _ c => c.binders.length + 1
  | .typeRel _ _ _ => 1

end NamedFact

/-- The range clause of a name among clauses. -/
def rangeNamed (name : String) : Stated → Option RangeClause
  | .range c => if c.name == name then some c else none
  | .rel _ => none

/-- The range clause of a name among header invariants. -/
def headerRangeNamed (name : String) : HeaderInvariant → Option RangeClause
  | .range c => if c.name == name then some c else none
  | .rel _ _ => none

-- spec PRF-2 269c18d359898005
/-- The lexical lookup: the name among the range invariants of each loop
whose header encloses the step, innermost first, and then among the range
requirements of the function. A relation that is no range clause is no range
fact. -/
def lexicalLookup (sc : Scope σ) (name : String) : Option NamedFact :=
  match sc.headers.findSome? (headerRangeNamed name) with
  | some c => some (.range c)
  | none => (sc.requires.findSome? (rangeNamed name)).map NamedFact.range

/-- The declared invariant of a name, as a fact. -/
def declaredNamed (name : String) : TypeInvariant → Option NamedFact
  | .rel n b r => if n == name then some (.typeRel n b r) else none
  | .range b c => if c.name == name then some (.typeRange b c) else none

-- spec PRF-2 5a48e2fa67e1eb82
/-- The type lookup: the name among the invariants that the type of the first
written value declares, the type read after substitution as the place gives
it. An invariant a type carries to a part is found here only through a first
value that is that part, whose type declares it. -/
def typeLookup (C : CertSetting σ D) (sc : Scope σ) (name : String) (args : List Term) :
    Option NamedFact :=
  match args with
  | [] => none
  | v :: _ =>
    match typeOf σ (sc.ctx.rootTy .localInvariant []) v with
    | some ty => (C.declared ty).findSome? (declaredNamed name)
    | none => none

/-- Each range of `bs` written as two guards at its written value, `lo <= v`
and `v < hi`, its ends with `m` substituted: `pre` and the bound variables
before it, each by its value, since a range reads only the bound variables
before its own [REL-3]. -/
def rangeGuards (m : List (String × Term)) : List Binder → List Term → List Rel
  | b :: bs, v :: vs =>
    Rel.cmp .le (b.lo.substMany m) v :: Rel.cmp .lt v (b.hi.substMany m) ::
      rangeGuards (m ++ [(b.var, v)]) bs vs
  | _, _ => []

-- spec PRF-2 677fde717b446611
/-- The instance of a range clause at written values, with `pre` substituted
first (a type invariant's binder by the first value): each range written as
two guards at its value before the clause's own, its ends with `pre` and the
bound variables before it substituted (`rangeGuards`), and in the guards and
the conclusions one substitution of each bound variable by its value, made
at once. So the instance asserts each conclusion where its ranges and its
guards hold at the written values and every read the conclusion depends on
is defined, which is L7's meaning of a clause with no bound variable left
(`concludes`). -/
def rangeInstance (c : RangeClause) (pre : List (String × Term)) (vals : List Term) : Stated :=
  let m := pre ++ (c.binders.map (·.var)).zip vals
  .range { name := c.name, binders := [],
           guards := rangeGuards pre c.binders vals ++ c.guards.map (·.substMany m),
           concl := c.concl.map (·.substMany m) }

-- spec PRF-2 269c18d359898005
-- spec PRF-2 5a48e2fa67e1eb82
-- spec PRF-2 677fde717b446611
/-- The instance a fact states at the written values, when they are as many
as it takes: a lexical range fact's values one for each bound variable, in
order; a type invariant over the first value, with the further values one
for each bound variable. A type's relation invariant is stated as a clause
with no bound variable and no guard whose one conclusion is that relation, so
its instance, like a range fact's, asserts its conclusion where every read
the conclusion depends on is defined. -/
def NamedFact.instanceAt? : NamedFact → List Term → Option Stated
  | .range c, vals =>
    if vals.length == c.binders.length then some (rangeInstance c [] vals) else none
  | .typeRange b c, v :: vals =>
    if vals.length == c.binders.length then some (rangeInstance c [(b, v)] vals) else none
  | .typeRel n b r, [v] => some (rangeInstance { name := n, binders := [], guards := [], concl := [r] } [(b, v)] [])
  | _, _ => none

-- spec PRF-2 5882e69a8c0a21b8
-- spec PRF-2 dfcd6d2a6c070930
/-- A PRF-2 rejection, at the step: the name, the lookups that found it, and
the number of values its instance takes when one lookup found it. It is
judged in the semantic stage. -/
structure NamedFailure where
  name : String
  found : List Lookup
  takes : Option Nat
  stage : Modules.Stage := .semantic

-- spec PRF-2 c07fa44a5fc0ed85
-- spec PRF-2 dfcd6d2a6c070930
/-- A named step's instance: its name found by exactly one of the two
lookups, at as many values as the instance takes. -/
def lookupNamed (C : CertSetting σ D) (sc : Scope σ) (name : String) (args : List Term) :
    Except NamedFailure Stated :=
  match lexicalLookup sc name, typeLookup C sc name args with
  | some fact, none | none, some fact =>
    match fact.instanceAt? args with
    | some s => .ok s
    | none => .error { name, found := [fact.lookup], takes := some fact.arity }
  | some _, some _ => .error { name, found := [.lexical, .type], takes := none }
  | none, none => .error { name, found := [], takes := none }

end Kernel
