module

public import Whitefoot.Boundary
public import Whitefoot.Carried
public import Whitefoot.Contract

/-!
# The interface layer between calls and the relation language

Everything part L6 takes from the relation language of chapter 10, part L7,
or gives to it, is in this file and nowhere else, so that of the two parts
the one that merges later changes only this file.

L6 takes from a contract clause the places it reads through reference
parameters, with what EFF-5 reads of each position on them (`ContractReads`,
each a `FootRead`). Part L7's clauses (`Stated`, `Ensures`) are its instance
here, as `RelClause`. The invariants a parameter's type carries are part
L11's, and `carriedReads` gives what they read. L6 needs no derivation of its own: whether two places are
proved apart is OWN-7's judgment of the state (L4's `judge`, through
`OverlapAt`), which asks the state itself.

L6 gives to L7 what L7 calls a place context (`PlaceCtx`): a function's
parameters with their types, the reference parameters whose declared row
writes the referent, its result binders and whether the build supplies its
definition (`Boundary.toPlaceCtx`).
-/

@[expose] public section


namespace Kernel

/-- A footprint step with each value its position stands for rewritten by
`σ`; a call puts its arguments for the callee's parameters (`footprint`). -/
def FootStep.rename (σ : Term → Term) : FootStep → FootStep
  | .plain s => .plain s
  | .position s f => .position s { f with values := f.values.map σ }

/-- The reads of a contract clause through reference parameters: range
clauses with their binder bounds, guards and conclusions, entry-state reads
[MSR-3] and measures, each a `FootRead`. -/
class ContractReads (K : Type) where
  reads : K → List FootRead

/-! ## Part L7's clauses as contract reads -/

mutual
/-- A term's spelling, one text for each written term, by which a position
names the value it stands for. -/
def termKey : Term → String
  | .lit b s z => s!"{z}{if s then "i" else "u"}{b}"
  | .flt b p => s!"f{b}#{p}"
  | .name x => x
  | .entry t => s!"entry({termKey t})"
  | .field t f => s!"{termKey t}.{f}"
  | .payload t v f => s!"{termKey t}.{v}.{f}"
  | .deref t => s!"{termKey t}^"
  | .index t i => s!"{termKey t}[{termKey i}]"
  | .measure t m => s!"{termKey t}#{m}"
  | .row r tys args => s!"{r}<{", ".intercalate tys}>({termsKey args})"
  | .add a b => s!"({termKey a} + {termKey b})"
  | .sub a b => s!"({termKey a} - {termKey b})"
  | .mul a b => s!"({termKey a} * {termKey b})"

/-- The spelling of a row's operands. -/
def termsKey : Terms → String
  | .nil => ""
  | .cons t .nil => termKey t
  | .cons t r => s!"{termKey t}, {termsKey r}"
end

mutual
/-- The reads a term makes as wholes: each read that is no step of a longer
read, and the reads of its subscripts and of a row's operands. A read's
prefixes are formed reads [REL-4] but no place the read names beyond
itself, so they join no comparison. -/
def Term.wholeReads : Term → List Term
  | .lit .. => []
  | .flt .. => []
  | .name x => [.name x]
  | .entry t => .entry t :: Term.belowSpine t
  | .field t f => .field t f :: Term.belowSpine t
  | .payload t v f => .payload t v f :: Term.belowSpine t
  | .deref t => .deref t :: Term.belowSpine t
  | .index t i => .index t i :: (Term.belowSpine t ++ Term.wholeReads i)
  | .measure t m => .measure t m :: Term.belowSpine t
  | .row _ _ args => Terms.wholeReads args
  | .add a b => Term.wholeReads a ++ Term.wholeReads b
  | .sub a b => Term.wholeReads a ++ Term.wholeReads b
  | .mul a b => Term.wholeReads a ++ Term.wholeReads b

/-- The whole reads below a read's spine: those of its subscripts. -/
def Term.belowSpine : Term → List Term
  | .lit .. => []
  | .flt .. => []
  | .name _ => []
  | .entry t => Term.belowSpine t
  | .field t _ => Term.belowSpine t
  | .payload t _ _ => Term.belowSpine t
  | .deref t => Term.belowSpine t
  | .index t i => Term.belowSpine t ++ Term.wholeReads i
  | .measure t _ => Term.belowSpine t
  | .row _ _ args => Terms.wholeReads args
  | .add a b => Term.wholeReads a ++ Term.wholeReads b
  | .sub a b => Term.wholeReads a ++ Term.wholeReads b
  | .mul a b => Term.wholeReads a ++ Term.wholeReads b

/-- The whole reads of a row's operands. -/
def Terms.wholeReads : Terms → List Term
  | .nil => []
  | .cons t r => Term.wholeReads t ++ Terms.wholeReads r
end

/-- Whether a term is a root `place` gives a place for, under the entry
former or not: a reference parameter, whose referent the place is. -/
def Term.namesPlace (place : String → Option Term) (t : Term) : Bool :=
  match t.dropEntry with
  | .name x => (place x).isSome
  | _ => false

/-- The name whose referent a term is as a whole, its referent selection and
the entry former written or not. -/
def Term.referent? : Term → Option String
  | .name x => some x
  | .entry t | .deref t => t.referent?
  | _ => none

mutual
/-- A term of a callee's contract as its caller reads it at the call: a
by-value parameter is the value `value` gives, and a reference parameter,
with its referent selection or without, the place `place` gives. The length of
a parameter for which `length` gives a value is that value, and no read of the
place. The call is the callee's entry, so the entry former reads nothing else
there [MSR-3]. -/
def Term.atCall (value : String → String) (place length : String → Option Term) : Term → Term
  | .lit b s z => .lit b s z
  | .flt w b => .flt w b
  | .name x => (place x).getD (.name (value x))
  | .entry t => Term.atCall value place length t
  | .field t f => .field (Term.atCall value place length t) f
  | .payload t v f => .payload (Term.atCall value place length t) v f
  | .deref t =>
    if t.namesPlace place then Term.atCall value place length t else .deref (Term.atCall value place length t)
  | .index t i => .index (Term.atCall value place length t) (Term.atCall value place length i)
  | .measure t m =>
    (if m == "len" then t.referent?.bind length else none).getD (.measure (Term.atCall value place length t) m)
  | .row r tys args => .row r tys (Terms.atCall value place length args)
  | .add a b => .add (Term.atCall value place length a) (Term.atCall value place length b)
  | .sub a b => .sub (Term.atCall value place length a) (Term.atCall value place length b)
  | .mul a b => .mul (Term.atCall value place length a) (Term.atCall value place length b)

/-- The operands as the caller reads them. -/
def Terms.atCall (value : String → String) (place length : String → Option Term) : Terms → Terms
  | .nil => .nil
  | .cons t r => .cons (Term.atCall value place length t) (Terms.atCall value place length r)
end

mutual
/-- A term of an invariant a type carries as the caller of a function with a
parameter of the type reads it at the call: `place` is the referent of
parameter `x`, and `length` the referent's length where the argument captured
one. Every other name is the declaring type's own, a bound variable or a
constant, and stays as it is. -/
def Term.atReferent (x : String) (place : Term) (length : Option Term) : Term → Term
  | .lit b s z => .lit b s z
  | .flt w b => .flt w b
  | .name y => .name y
  | .entry t => Term.atReferent x place length t
  | .field t f => .field (Term.atReferent x place length t) f
  | .payload t v f => .payload (Term.atReferent x place length t) v f
  | .deref t => if t == .name x then place else .deref (Term.atReferent x place length t)
  | .index t i => .index (Term.atReferent x place length t) (Term.atReferent x place length i)
  | .measure t m =>
    (if m == "len" && t == .deref (.name x) then length else none).getD
      (.measure (Term.atReferent x place length t) m)
  | .row r tys args => .row r tys (Terms.atReferent x place length args)
  | .add a b => .add (Term.atReferent x place length a) (Term.atReferent x place length b)
  | .sub a b => .sub (Term.atReferent x place length a) (Term.atReferent x place length b)
  | .mul a b => .mul (Term.atReferent x place length a) (Term.atReferent x place length b)

/-- The operands as the caller reads them. -/
def Terms.atReferent (x : String) (place : Term) (length : Option Term) : Terms → Terms
  | .nil => .nil
  | .cons t r => .cons (Term.atReferent x place length t) (Terms.atReferent x place length r)
end

/-- The whole reads of a relation. `P unchanged` reads `P` and its entry
selection [REL-4]. A mapped pair already names both selections. -/
def Rel.wholeReads : Rel → List Term
  | .truth1 _ a => Rel.wholeReads a
  | .truth2 _ a b => Rel.wholeReads a ++ Rel.wholeReads b
  | .cmp _ a b | .defined _ a b | .paired a b => a.wholeReads ++ b.wholeReads
  | .isV t _ _ => t.wholeReads
  | .unchanged t => t.wholeReads ++ (Term.entry t).wholeReads
  | .bare t => t.wholeReads

/-- The variables a clause binds: a range clause's bound variables. -/
def Stated.boundVars : Stated → List String
  | .rel _ => []
  | .range rc => rc.binders.map (·.var)

/-- The whole reads of a clause: a relation's, or a range clause's ranges,
guards and conclusions. -/
def Stated.wholeReads : Stated → List Term
  | .rel r => r.wholeReads
  | .range rc =>
    rc.binders.flatMap (fun b => b.lo.wholeReads ++ b.hi.wholeReads) ++
      rc.guards.flatMap Rel.wholeReads ++ rc.concl.flatMap Rel.wholeReads

/-- Whether a term is formed by arithmetic from literals and the names of
`closed` alone [EFF-5]. -/
def Term.closedArith (closed : List String) : Term → Bool
  | .lit .. => true
  | .name x => closed.contains x
  | .add a b => Term.closedArith closed a && Term.closedArith closed b
  | .sub a b => Term.closedArith closed a && Term.closedArith closed b
  | .mul a b => Term.closedArith closed a && Term.closedArith closed b
  | _ => false

/-- A contract clause of part L7 as a call reads it: whether it is a
requirement; what it states, its block's definitions substituted [REL-1];
the names it binds that stand for the result, the result binders and a
route's field binders; and the names that stand for a value fixed at the
call, the by-value parameters, named consts and const generics. The
invariants a parameter's type carries [INV-2] are part L11's; `carriedReads`
gives their reads, each as those of a clause. -/
structure RelClause where
  requirement : Bool
  stated : Stated
  results : List String := []
  closed : List String := []

/-- A requirement of a block, its definitions substituted. -/
def RelClause.ofRequires (b : ContractBlock) (closed : List String) (s : Stated) : RelClause :=
  { requirement := true, stated := s.expand b.defines, closed }

/-- A postcondition of a block, its definitions substituted, binding the
result binders and its route's field binders. -/
def RelClause.ofEnsures (b : ContractBlock) (closed results : List String) (e : Ensures) :
    RelClause :=
  { requirement := false, stated := e.body.expand b.defines,
    results := results ++ ((e.route.map fun r => r.binds.map (·.bound)).getD []), closed }

/-- The footprint steps of a read: its fields, payloads and measures, and
each subscript a position with what EFF-5 reads of it. A referent selection
names no step, since a reference parameter's bare root already names its
referent [EFF-1]; a measure names the descriptor word that supports it, a page
count the length [EFF-1, OP-15]; and the entry former reads the same place at another
version. -/
def Term.footSteps (pos : Term → PosFacts) : Term → List FootStep
  | .entry t => Term.footSteps pos t
  | .deref t => Term.footSteps pos t
  | .field t f => Term.footSteps pos t ++ [.plain (.field f)]
  | .payload t v f => Term.footSteps pos t ++ [.plain (.payload v f)]
  | .measure t m => Term.footSteps pos t ++ [.plain (.measure (if m == "pages.len" then "len" else m))]
  | .index t i => Term.footSteps pos t ++ [.position (.index (termKey i)) (pos i)]
  | _ => []

/-- One whole read of a clause, rooted at a name, with what EFF-5 reads of
each position [EFF-5]; none for a read of a computed value. -/
def RelClause.footRead (c : RelClause) (t : Term) : Option FootRead :=
  let bound := c.stated.boundVars
  let pos : Term → PosFacts := fun i =>
    { values := [i],
      boundOrResult := i.names.any fun x => bound.contains x || c.results.contains x,
      inRequirement := c.requirement,
      closedArithmetic := i.closedArith c.closed }
  t.root?.map fun x => { param := x, steps := t.footSteps pos }

/-- The places a clause reads, each rooted at a name, with what EFF-5 reads
of each position [EFF-5, REL-1]: outside a range clause every whole read;
in a range clause those of its ranges, guards and conclusions, its bound
variables counting as clause-bound. A call keeps those rooted at a
reference parameter (`footprint`). -/
def RelClause.reads (c : RelClause) : List FootRead := c.stated.wholeReads.filterMap c.footRead

instance : ContractReads RelClause := ⟨RelClause.reads⟩

/-! ## The invariants a parameter's type carries -/

/-- Whether a read selects within the referent of the reference `x` holds. -/
def Term.throughReferent (x : String) : Term → Bool
  | .deref (.name y) => y == x
  | .entry t | .field t _ | .payload t _ _ | .deref t | .index t _ | .measure t _ => t.throughReferent x
  | _ => false

/-- What an invariant carried by the type of reference parameter `param`'s
referent reads through the parameter [INV-2, EFF-5], as a requirement or as a
postcondition [REL-3]: the reads of the declared invariant over the part its
path reaches. The path's subscripts are bound variables the invariant adds,
as a range clause's are. `consts` are the names that stand for constants.

The clause's bound variables and constants are the declaring type's names, and
a parameter of the callee may have the same spelling [TYPE-6]. So only a read
through `param`'s referent counts, and a call replaces no other name in a
position (`ContractRead.ofType`). -/
def Lifted.reads {Ty : Type} (consts : List String) (param : String) (requirement : Bool) (c : Lifted Ty) :
    List FootRead :=
  let t : Term := .deref (.name param)
  let clause : RelClause := { requirement, stated := c.stated t, results := c.names t, closed := consts }
  (clause.stated.wholeReads.filter (·.throughReferent param)).filterMap clause.footRead

/-- The reads of every invariant a type carries, at a reference parameter
whose referent has the type: the meaning of `TypeSys.invariantReads`, which
the reading of a program (#762) gives over the program's types. A constant
keeps its text in a caller's paths, so that reading spells each constant by a
name no binding of a caller has, as a qualified name is. -/
def carriedReads (base : RelSetting) (inp : CarryInputs base) (consts : List String) (ty : base.Ty)
    (param : String) (requirement : Bool) : List FootRead :=
  (carried base inp ty).flatMap (Lifted.reads consts param requirement)

/-! ## What part L6 gives a place of part L7 -/

/-- What part L6 gives the place context of a function's contract [MSR-3,
REL-3]: its parameters with their types after substitution, `ty` mapping a
type of L6's to the setting's [FN-1, FN-2]; the reference parameters whose
declared row writes the referent, those with a `writes` entry rooted at them
[EFF-1]; its result binders with the results' types, the binders' spellings
given since a boundary keeps none [FN-1]; and whether the build supplies its
definition [SCOPE-3]. The consts in scope and the block's definitions are
part L3's and the block's, and a type invariant's binder and the bindings
live at a header or an invariant are another place's. -/
def Boundary.toPlaceCtx {T K : Type} (σ : RelSetting) (ty : T → σ.Ty) (b : Boundary T K)
    (resultBinders : List String) : PlaceCtx σ :=
  { params := b.params.map fun p => (p.name, ty p.type),
    written := b.refParams.filter fun x => b.row.any fun e => e.cat == .writes && e.root == x,
    results := resultBinders.zip (b.results.map ty),
    supplied := b.supplied }

end Kernel
