import Whitefoot.CarriedLimit
import Whitefoot.Declarations
import Whitefoot.RelRead
import Whitefoot.StateSources

/-!
# The carried set of a program's own declarations (part L11)

`Carried.lean` takes the invariants a type declares as an input. This file
gives them from a program: `InvariantTable.ofProgram` reads the
`type_invariant` items of each struct the program declares, beside part L3's
inventory, and `InvariantTable.at` gives a type instance the invariants its
declaration writes, with the instance's arguments for the declaration's
parameters [REL-3, FN-2]. `CarryInputs.ofDeclared` puts the table and L3's
owned-part steps together, so that INV-2's carried set is a function of the
program. `CarryInputs.stateSetting` hands it to part L8, whose entry, call,
exit and shared state read it as `carries` and `carriedClause`.

`carryLimitRejection` judges INV-2's limit at the positions REL-3's type
invariant row names, with the procedure of `CarriedLimit.lean`.
-/

namespace Kernel

open Modules (Program FileId)

/-! ## An invariant at an instance -/

mutual
/-- The term with each type name of a row's type arguments replaced as `m`
says. A row takes numeric types, so a type argument is the name of one or of
a type parameter. -/
def Term.atTypes (m : List (String × String)) : Term → Term
  | .lit b s z => .lit b s z
  | .flt b p => .flt b p
  | .name x => .name x
  | .entry t => .entry (Term.atTypes m t)
  | .field t f => .field (Term.atTypes m t) f
  | .payload t v f => .payload (Term.atTypes m t) v f
  | .deref t => .deref (Term.atTypes m t)
  | .index t i => .index (Term.atTypes m t) (Term.atTypes m i)
  | .measure t k => .measure (Term.atTypes m t) k
  | .row r tys args => .row r (tys.map fun x => (m.lookup x).getD x) (Terms.atTypes m args)
  | .add a b => .add (Term.atTypes m a) (Term.atTypes m b)
  | .sub a b => .sub (Term.atTypes m a) (Term.atTypes m b)
  | .mul a b => .mul (Term.atTypes m a) (Term.atTypes m b)

/-- The same of operands. -/
def Terms.atTypes (m : List (String × String)) : Terms → Terms
  | .nil => .nil
  | .cons t r => .cons (Term.atTypes m t) (Terms.atTypes m r)
end

/-- The same of a relation. -/
def Rel.atTypes (m : List (String × String)) : Rel → Rel
  | .truth1 r a => .truth1 r (Rel.atTypes m a)
  | .truth2 r a b => .truth2 r (Rel.atTypes m a) (Rel.atTypes m b)
  | .cmp op a b => .cmp op (a.atTypes m) (b.atTypes m)
  | .defined q a b => .defined q (a.atTypes m) (b.atTypes m)
  | .isV t neg v => .isV (t.atTypes m) neg v
  | .unchanged t => .unchanged (t.atTypes m)
  | .paired a b => .paired (a.atTypes m) (b.atTypes m)
  | .bare t => .bare (t.atTypes m)

/-- The same of a range clause. -/
def RangeClause.atTypes (m : List (String × String)) (c : RangeClause) : RangeClause :=
  { c with
    binders := c.binders.map fun b => { b with lo := b.lo.atTypes m, hi := b.hi.atTypes m },
    guards := c.guards.map (Rel.atTypes m),
    concl := c.concl.map (Rel.atTypes m) }

/-- A const argument as a constant term of its parameter's integer type: a
value, a named const read by its name, or an operation over two. A const
parameter is no argument of a type instance, and reads as a name that no
source writes. -/
def CArg.term (bits : Nat) (signed : Bool) : CArg → Term
  | .lit n => .lit bits signed n
  | .param k => .name s!"%const {k}"
  | .named x => .name x
  | .op o a b =>
    let l := CArg.term bits signed a
    let r := CArg.term bits signed b
    if o == "+" then .add l r else if o == "-" then .sub l r else if o == "*" then .mul l r
    else .row o [] (.cons l (.cons r .nil))

/-- What a struct declaration writes of its invariants: the names of its type
parameters, its const parameters with their integer types, and its invariants
in declaration order. -/
structure DeclaredInvariants where
  typeParams : List String
  constParams : List (String × Nat × Bool)
  invariants : List TypeInvariant

/-- An invariant at the arguments of an instance: each const parameter
replaced by its argument, which reads no binder, and each type parameter by
the spelling of its argument. -/
def TypeInvariant.atInstance (d : DeclaredInvariants) (ts : List Ty) (cs : List CArg) :
    TypeInvariant → TypeInvariant :=
  let types := d.typeParams.zip (ts.map Ty.text)
  let consts := (d.constParams.zip cs).map fun ((x, bits, signed), c) => (x, c.term bits signed)
  fun i =>
    match i with
    | .rel n b r => .rel n b ((r.atTypes types).substMany consts)
    | .range b c =>
      match (Stated.range (c.atTypes types)).substMany consts with
      | .range c => .range b c
      | .rel r => .rel c.name b r

/-- An invariant with each last step of a read that names a measure read as
one, its binder a value of the declaring type (`Stated.measures`). -/
def TypeInvariant.measures (σ : RelSetting) (T : σ.Ty) : TypeInvariant → TypeInvariant
  | .rel n b r => .rel n b (r.measures σ fun x => if x == b then some T else (σ.constant x).map (·.1))
  | .range b c => .range b (c.measures σ fun x => if x == b then some T else (σ.constant x).map (·.1))

/-! ## The table of a program -/

/-- The invariants of each struct declaration, by its identity. -/
abbrev InvariantTable := List (DeclId × DeclaredInvariants)

/-- The invariants a `struct_decl` writes, in order, where `RelRead` reads
every one. -/
def writtenInvariants (n : Tree) : Option (List TypeInvariant) :=
  (n.kids.filter (·.prod == "type_invariant")).mapM RelRead.typeInvariant

/-- The table of a program whose record `f` derives the tree `trees f`: an
entry for each struct its modules declare, with the parameters its generic
list declares after FN-3's expansion, in the order an instance's arguments
have (`elabTy`). It is none where a struct's declaration or one of its
invariants cannot be read, so no invariant is left out of it. -/
def InvariantTable.ofProgram (pr : Modules.Params) (l3 : L3Params) (p : Program)
    (trees : FileId → Option Tree) : Option InvariantTable :=
  (p.nominals.filter (·.2.2.kind == .struct)).mapM fun (m, f, d) => do
    let sc := NameScope.of pr l3 p m f d
    let t ← trees f
    let n ← (readSource t).decls.find? fun n => n.prod == "struct_decl" && typeName n.kids == d.name
    let invariants ← writtenInvariants n
    let constParams ← (constBinders d.header.generics).mapM fun x =>
      match constParamTy sc x with
      | some (.int bits signed) => some (x, bits, signed)
      | _ => none
    return (DeclId.ofRef p.stdRoot (.decl m d.name),
      ({ typeParams := typeBinders d.header.generics, constParams, invariants } : DeclaredInvariants))

/-- The invariants a type instance declares: its declaration's at its
arguments. A type that is no declared struct declares none. -/
def InvariantTable.at (tbl : InvariantTable) : Ty → List TypeInvariant
  | .named d ts cs _ =>
    match tbl.lookup d with
    | some e => e.invariants.map (TypeInvariant.atInstance e ts cs)
    | none => []
  | _ => []

/-- A step with its part's type translated. -/
def PartStep.mapTy {A B : Type} (g : A → B) : PartStep A → PartStep B
  | .field f t => .field f (g t)
  | .payload v f t => .payload v f (g t)
  | .index t => .index (g t)

/-- INV-2's inputs for a setting whose types are part L3's, `toL3` and
`ofL3` translating between them: the owned-part steps of L3's Parts cell and
the invariants of the program's declarations at each instance. The program's
instances and the slots a value holds stay inputs: part L3 proves the
instances finite [FN-6], and parts L3 and L4 give the slots. -/
def CarryInputs.ofDeclared (base : RelSetting) (toL3 : base.Ty → Ty) (ofL3 : Ty → base.Ty)
    (inv : Inventory) (tbl : InvariantTable) (instances : List base.Ty)
    (present : base.Ty → Owned → List Int) : CarryInputs base where
  steps U := (stepsOf inv (toL3 U)).map (·.mapTy ofL3)
  declares U := (tbl.at (toL3 U)).map (·.measures base U)
  instances := instances
  present := present
  isRun U := (toL3 U).isRun

/-! ## The carried set in part L8's setting -/

/-- A bound variable over `[lo, hi)`, with the guards its range takes. Below a
payload selection (`held`) the value may hold another variant, where `lo` and
`hi` are not defined and a range clause over them would not hold [REL-1],
though the invariant, lifted to a part the value does not hold, does [INV-2].
There the variable ranges over every value of an integer type and the range is
two guards, so that a conclusion is stated only where `lo` and `hi` are
defined. -/
def liftedBinder (held : Bool) (x : String) (lo hi : Term) : Binder × List Rel :=
  if held then
    ({ var := x, lo := .sub (.lit 64 false 0) (.lit 64 false (2 ^ 63)),
       hi := .add (.lit 64 false (2 ^ 64 - 1)) (.lit 64 false 1) },
      [.cmp .le lo (.name x), .cmp .lt (.name x) hi])
  else ({ var := x, lo, hi }, [])

/-- The bound variables and guards the steps of a path add below a term `t`:
a subscript ranges over the offsets below its base's `len`, and the value
holds the variant of each payload selection. `held` says that a payload
selection precedes. -/
def pathScope {Ty : Type} : Bool → Term → List String → List (PartStep Ty) → List Binder × List Rel
  | _, _, _, [] => ([], [])
  | held, t, ns, .field f _ :: rest => pathScope held (.field t f) ns rest
  | _, t, ns, .payload v f _ :: rest =>
    let (bs, gs) := pathScope true (.payload t v f) ns rest
    (bs, .isV t false v :: gs)
  | held, t, x :: ns, .index _ :: rest =>
    let (b, own) := liftedBinder held x (.lit 64 false 0) (.measure t "len")
    let (bs, gs) := pathScope held (.index t (.name x)) ns rest
    (b :: bs, own ++ gs)
  | held, t, [], .index _ :: rest => pathScope held t [] rest

/-- Whether a step selects a payload. -/
def PartStep.isPayload {Ty : Type} : PartStep Ty → Bool
  | .payload .. => true
  | _ => false

/-- A carried invariant as one clause over its declaring type's binder name,
which here stands for the carrying value: the declared clause over the part,
under a bound variable for each subscript of the path and a guard for each
variant it selects. A clause with a guard is a range clause and has a bound
variable, so where the path and the invariant give none, one that takes a
single value is added. -/
def Lifted.clause {Ty : Type} (c : Lifted Ty) : String × Stated :=
  let b := c.inv.binder
  let t := Term.name b
  if c.path.isEmpty then (b, c.inv.stated)
  else
    let (bs, gs) := pathScope false t (c.names t) c.steps
    match bs, gs, c.stated t with
    | [], [], s => (b, s)
    | bs, gs, s =>
      let (own, guards, concl) := match s with
        | .rel r => (([] : List Binder), ([] : List Rel), [r])
        | .range d =>
          let own := d.binders.map fun x => liftedBinder (c.steps.any PartStep.isPayload) x.var x.lo x.hi
          (own.map (·.1), own.flatMap (·.2) ++ d.guards, d.concl)
      let all := bs ++ own
      (b, .range { name := c.inv.name,
                   binders := if all.isEmpty then [{ var := "#", lo := .lit 64 false 0, hi := .lit 64 false 1 }]
                     else all,
                   guards := gs ++ guards, concl })

/-- Part L8's setting with the carried set filled in, as `CarryInputs.setting`
fills part L7's: the entry state's facts, what a call and an exit owe, the
facts of a call's continuation and those of an atomic statement's block read
this one list. -/
def CarryInputs.stateSetting (base : StateSetting) (inp : CarryInputs base.toRelSetting) : StateSetting :=
  { base with
    Carried := Lifted base.Ty
    carries := carriedAtPosition base.toRelSetting inp
    carriedClause := Lifted.clause }

/-! ## The limit's verdict -/

/-- The types at a function's boundary that REL-3's type invariant row reads
an invariant from, each with its parameter or result: a parameter's type and
its referent's, and, where the build checks the function's body, each
result's. -/
def boundaryTypes (σ : RelSetting) (ctx : PlaceCtx σ) : List (String × σ.Ty) :=
  (ctx.params.flatMap fun (x, ty) => (x, ty) :: ((σ.referent ty).map fun U => (x, U)).toList) ++
    if ctx.supplied then [] else ctx.results

/-- The types at a function's boundary whose limit is judged: those of
`boundaryTypes` but for the run a range reference names, which carries nothing
(`carriedAtPosition`). -/
def limitPositions {base : RelSetting} (inp : CarryInputs base) (ctx : PlaceCtx inp.setting) :
    List (String × base.Ty) :=
  (boundaryTypes inp.setting ctx).filter fun q => !inp.isRun q.2

-- spec INV-2 966c859c9222ee67
-- spec INV-2 21ab60044be41602
-- spec INV-2 b199bde84099a2b2
/-- INV-2's rejection of a type over the carrying limit, judged in the
semantic stage: at the position, with the type there and the refusal, which
holds the refused item, its declaring type, invariant and path, and the
number of distinct steps on a way to it. -/
structure CarryLimitRejection (Ty : Type) where
  position : String
  carrying : Ty
  refusal : CarryLimit.Refusal Ty
  stage : Modules.Stage := .semantic

/-- The nonempty paths the refused invariant was allowed. -/
def CarryLimitRejection.allowance {Ty : Type} (r : CarryLimitRejection Ty) : Nat :=
  carryFactor * r.refusal.ways

/-- The first position, in order, whose type is over the limit. The
positions are a function's boundary (`limitPositions`), each formation of a
value and each atomic statement's state, with the type at each. No budget
enters: `decideCarryLimit` ends on its own. -/
def carryLimitRejection {base : RelSetting} (inp : CarryInputs base) :
    List (String × base.Ty) → Option (CarryLimitRejection base.Ty)
  | [] => none
  | (x, T) :: rest =>
    match (CarryLimit.decideCarryLimit inp T).val with
    | some r => some { position := x, carrying := T, refusal := r }
    | none => carryLimitRejection inp rest

end Kernel
