import Whitefoot.Boundary
import Whitefoot.Carried
import Whitefoot.Contract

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

namespace Kernel

/-- The reads of a contract clause through reference parameters: range
clauses with their binder bounds, guards and conclusions, entry-state reads
[MSR-3] and measures, each a `FootRead`. -/
class ContractReads (K : Type) where
  reads : K → List FootRead

/-! ## Part L7's clauses as contract reads -/

mutual
/-- A term's spelling, one text for each written term, by which a position
names the value it stands for, in pieces: each name the term reads is a piece
of its own, which a call replaces by what its argument supplies. -/
def termParts : Term → List KeyPart
  | .lit b s z => [.text s!"{z}{if s then "i" else "u"}{b}"]
  | .flt b p => [.text s!"f{b}#{p}"]
  | .name x => [.value x]
  | .entry t => .text "entry(" :: (termParts t ++ [.text ")"])
  | .field t f => termParts t ++ [.text s!".{f}"]
  | .payload t v f => termParts t ++ [.text s!".{v}.{f}"]
  | .deref (.name x) => [.referent x]
  | .deref t => termParts t ++ [.text "^"]
  | .index t i => termParts t ++ .text "[" :: (termParts i ++ [.text "]"])
  | .measure t m => termParts t ++ [.text s!"#{m}"]
  | .row r tys args => .text s!"{r}<{", ".intercalate tys}>(" :: (termsParts args ++ [.text ")"])
  | .add a b => .text "(" :: (termParts a ++ .text " + " :: (termParts b ++ [.text ")"]))
  | .sub a b => .text "(" :: (termParts a ++ .text " - " :: (termParts b ++ [.text ")"]))
  | .mul a b => .text "(" :: (termParts a ++ .text " * " :: (termParts b ++ [.text ")"]))

/-- The spelling of a row's operands. -/
def termsParts : Terms → List KeyPart
  | .nil => []
  | .cons t .nil => termParts t
  | .cons t r => termParts t ++ .text ", " :: termsParts r
end

/-- A term's spelling in the names it is written with. -/
def termKey (t : Term) : String := KeyPart.join KeyPart.own (termParts t)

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
    { values := [termParts i],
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

/-- A piece of a value a type's invariant names. Its referent is the carrying
parameter's; any other name is the type's own, a bound variable or a
constant, which no call replaces. -/
def KeyPart.ofType : KeyPart → KeyPart
  | .value x => .text x
  | part => part

/-- A step of a read a type's invariant makes, its values in such pieces. -/
def FootStep.ofType : FootStep → FootStep
  | .plain s => .plain s
  | .position s f => .position s { f with values := f.values.map (·.map KeyPart.ofType) }

/-- What an invariant carried by the type of reference parameter `param`'s
referent reads through the parameter [INV-2, EFF-5], as a requirement or as a
postcondition [REL-3]: the reads of the declared invariant over the part its
path reaches. The path's subscripts are bound variables the invariant adds,
as a range clause's are. `consts` are the names that stand for constants.

The clause's bound variables and constants are the declaring type's names, and
a parameter of the callee may have the same spelling [TYPE-6]. So only a read
through `param`'s referent counts, and no other name in a position is one a
call replaces. -/
def Lifted.reads {Ty : Type} (consts : List String) (param : String) (requirement : Bool) (c : Lifted Ty) :
    List FootRead :=
  let t : Term := .deref (.name param)
  let clause : RelClause := { requirement, stated := c.stated t, results := c.names t, closed := consts }
  ((clause.stated.wholeReads.filter (·.throughReferent param)).filterMap clause.footRead).map fun r =>
    { r with steps := r.steps.map FootStep.ofType }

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
