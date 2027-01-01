module

public import Whitefoot.Boundary
public import Whitefoot.DeclaredInvariants
public import Whitefoot.Effects

/-!
# The interface layer between calls and the relation language

Everything part L6 takes from the relation language of chapter 10, part L7,
or gives to it, is in this file and nowhere else, so that of the two parts
the one that merges later changes only this file.

L6 takes from a contract clause the places it reads through reference
parameters, with what EFF-5 reads of each position on them (`ContractReads`,
each a `FootRead`). Part L7's clauses (`Stated`, `Ensures`) are its instance
here, as `RelClause`, and their reads are those a state makes of the clause
(`Term.usesIn`), so both chapters read one definition. The invariants a parameter's
type carries are part L11's, and `carriedReads` gives what they read. L6 needs no derivation of its own: whether two places are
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

/-! ## What EFF-5 compares of a clause

A clause's reads are the uses a state has of it (`Stated.readUses`). Of a value
whose variant the clause tests a state reads the tag, and EFF-5 compares the whole
value. -/

/-- The value a test of a variant compares. A measure has no variants, so a test of one
compares the value it is a measure of. -/
def Term.tested : Term → Term
  | .measure t _ => t.tested
  | t => t

/-- The reads EFF-5 compares of a relation. `P unchanged` reads `P` and its entry
selection [REL-4]. A mapped pair already names both selections. -/
def Rel.comparedUses (bs : List Binder) : Rel → List ReadUse
  | .truth1 _ a => a.comparedUses bs
  | .truth2 _ a b => a.comparedUses bs ++ b.comparedUses bs
  | .cmp _ a b | .defined _ a b | .paired a b => a.readUses bs ++ b.readUses bs
  | .isV t _ _ => Term.usesIn bs t.norm.tested t.norm.tested
  | .bare t => t.readUses bs
  | .unchanged t => t.readUses bs ++ (Term.entry t).readUses bs

/-- The reads EFF-5 compares of a clause after its first `binders` ranges and its first
`guards` guards: of its other ranges, its other guards and its conclusions. Each read has
the variables bound where it stands. -/
def Stated.comparedAfter (binders guards : Nat) : Stated → List ReadUse
  | .rel r => r.comparedUses []
  | .range c =>
    binderUses (c.binders.take binders) (c.binders.drop binders) ++
      (c.guards.drop guards ++ c.concl).flatMap (Rel.comparedUses c.binders)

/-- What a state reads of those first ranges and guards. -/
def Stated.usesBefore (binders guards : Nat) : Stated → List ReadUse
  | .rel _ => []
  | .range c => binderUses [] (c.binders.take binders) ++ (c.guards.take guards).flatMap (Rel.readUses c.binders)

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
route's field binders; the names that stand for a value fixed at the
call, the by-value parameters, named consts and const generics; and the
reference parameters of either range-reference kind, whose length is captured
[REF-4]. The
invariants a parameter's type carries [INV-2] are part L11's; `carriedReads`
gives their reads, each as those of a clause. -/
structure RelClause where
  requirement : Bool
  stated : Stated
  results : List String := []
  closed : List String := []
  runs : List String := []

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

/-- What EFF-5 reads of a use of a clause [EFF-5]: its steps, each position with the
variables bound where the read stands. A captured length is read only as the length of
the parameter itself. Another read whose steps are a length alone is no formed read of a
run [MSR-1], and stands for the whole run. -/
def ReadUse.foot (requirement : Bool) (results closed runs : List String) (u : ReadUse) : FootRead :=
  let pos : Term → PosFacts := fun i =>
    { values := [i],
      boundOrResult := i.names.any fun x => results.contains x || u.scope.any (·.var == x),
      inRequirement := requirement,
      closedArithmetic := i.closedArith closed }
  let steps := u.term.footSteps pos
  { param := u.root,
    steps := if runs.contains u.root && u.term.directLength?.isNone && steps == [.plain (.measure "len")] then []
      else steps }

/-- The places a clause reads, each rooted at a name, with what EFF-5 reads
of each position [EFF-5, REL-1]: outside a range clause every whole read;
in a range clause those of its ranges, guards and conclusions, its bound
variables counting as clause-bound. A call keeps those rooted at a
reference parameter (`footprint`). -/
def RelClause.reads (c : RelClause) : List FootRead :=
  (c.stated.comparedAfter 0 0).map (ReadUse.foot c.requirement c.results c.closed c.runs)

instance : ContractReads RelClause := ⟨RelClause.reads⟩

/-! ## Which positions a path keeps -/

/-- The spelling of the value a kept position stands for: its first, or a
range's second. -/
def PosFacts.spelled (f : PosFacts) (k : Nat) : String :=
  (f.values[k]?.map termKey).getD ""

/-- Whether EFF-5 keeps a position (`keepOrWiden`). -/
def PosFacts.kept (f : PosFacts) : Bool :=
  !f.boundOrResult && (f.inRequirement || f.closedArithmetic)

-- spec EFF-5 77a6247353fe9a68
/-- A position on a footprint path is kept, standing for its value at the
call, when it depends on neither a clause-bound variable nor the result and
either lies in a requirement or is formed by arithmetic from literals, named
constants, const generics and whole by-value parameters; otherwise it is
widened, standing for the whole run at that position, so the path ends
before it: a path through element `k` of a field, with `k` bound by the
clause, contributes the whole field. -/
def keepOrWiden : List FootStep → List RStep
  | [] => []
  | .plain s :: rest => s :: keepOrWiden rest
  | .position s f :: rest =>
    if f.kept then
      (match s with
       | .index _ => RStep.index (f.spelled 0)
       | .range _ _ => RStep.range (f.spelled 0) (f.spelled 1)
       | .page _ => RStep.page (f.spelled 0)
       | other => other) :: keepOrWiden rest
    else []

/-- The tokens that write a suffix of an effect path [EFF-1]. -/
def EffStep.rowTokens : EffStep → List String
  | .dot f => [".", f]
  | .payload v f => [".", v, ".", f]
  | .index i => ["[", i, "]"]
  | .range lo hi => ["[", lo, "..", hi, "]"]

/-- The tokens that write the steps of a path of chapter 9's. -/
def stepTokens (steps : List RStep) : List String :=
  (steps.flatMap RStep.spell).flatMap EffStep.rowTokens

/-- A path of a state's that reads a value's tag alone: a variant's name with no
field after it (`Rel.readUses`). -/
def tagPath (q : List String) : Bool := q.getLast? == some ""

/-- Whether a write that spares the place at `p` spares what is read at `q`: `q` is
at or below `p`, or `p` goes on into the payload whose tag `q` reads. -/
def sparedAlong (p q : List String) : Bool :=
  p.isPrefixOf q || (tagPath q && q.dropLast.isPrefixOf p)

/-- Whether a write that spares the read `p` of the storage spares the read `q`. A tag is
told from the steps of a path that was widened nowhere. -/
def FootRead.spares (p q : FootRead) : Bool :=
  let ps := stepTokens (keepOrWiden p.steps)
  let qs := stepTokens (keepOrWiden q.steps)
  !(p.steps == [.plain (.measure "len")]) &&
    (ps.isPrefixOf qs || ((keepOrWiden q.steps).length == q.steps.length && sparedAlong ps qs))

/-! ## The invariants a parameter's type carries -/

/-- How many ranges and guards the path to a part puts before the declared clause
(`pathScope`). -/
def Lifted.added {Ty : Type} (c : Lifted Ty) : Nat × Nat :=
  if c.path.isEmpty then (0, 0)
  else
    let t := Term.name c.inv.binder
    let (bs, gs) := pathScope false t (c.names t) c.steps
    (bs.length, gs.length)

/-- What an invariant carried by the type of reference parameter `param`'s
referent reads through the parameter [INV-2, EFF-5], as a requirement or as a
postcondition [REL-3]: the reads of the declared invariant over the part its
path reaches. The path's subscripts are bound variables the invariant adds,
as a range clause's are. `consts` are the names that stand for constants, and `run`
says that the parameter is of a range-reference kind.

A state reads the lengths and tags on the path as well. A write that spares what the
declared invariant reads of the part spares them (`FootRead.spares`), so they are no
comparison of their own. Where the declared clause reads nothing of its binder, which
REL-5 refuses, nothing spares them and they are compared.

The clause's bound variables and constants are the declaring type's names, and
a parameter of the callee may have the same spelling [TYPE-6]. So only a read
through `param`'s referent counts, and a call replaces no other name in a
position (`ContractRead.ofType`). -/
def Lifted.reads {Ty : Type} (consts : List String) (run : Bool) (param : String) (requirement : Bool) (c : Lifted Ty) :
    List FootRead :=
  let s := c.clause.2.substMany [(c.clause.1, .deref (.name param))]
  let through := fun (us : List ReadUse) =>
    (us.filter fun u => u.root == param && u.selection.isSome).map
      (ReadUse.foot requirement [] consts (if run then [param] else []))
  let own := through (s.comparedAfter c.added.1 c.added.2)
  own ++ (through (s.usesBefore c.added.1 c.added.2)).filter fun q => !own.any (·.spares q)

/-- The reads of every invariant a type carries, at a reference parameter
whose referent has the type: the meaning of `TypeSys.invariantReads`, which
the reading of a program (#762) gives over the program's types. A constant
keeps its text in a caller's paths, so that reading spells each constant by a
name no binding of a caller has, as a qualified name is. -/
def carriedReads (base : RelSetting) (inp : CarryInputs base) (consts : List String) (run : Bool) (ty : base.Ty)
    (param : String) (requirement : Bool) : List FootRead :=
  (carried base inp ty).flatMap (Lifted.reads consts run param requirement)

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
