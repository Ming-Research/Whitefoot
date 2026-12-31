module

public import Whitefoot.RelMeaning
public import Whitefoot.Modules.View

/-!
# Where a relation is written, when it is formed, and what it owes
(REL-3, MSR-3, REL-5, REL-6)

The place table gives each of the five places a relation is written in its
roots, versions, the state that proves its reads' domains, what an instance
substitutes and where an instance is owed. Formation holds a written relation
to REL-5's seven conditions. An owed instance is an obligation, and so is the
definedness of each read it owes; whether an obligation is derived is the
derivation's (chapter 11, parts L8 and L9), which `Derivation` stands for.
-/

@[expose] public section


namespace Kernel

/-- The five places a relation is written in. -/
inductive PlaceKind where
  | requirement
  | postcondition
  | typeInvariant
  | headerInvariant
  | localInvariant
  deriving DecidableEq, Repr

/-- The kinds of root a place's reads may begin at. -/
inductive RootKind where
  | parameter
  | constant
  | definition
  | result
  | routeField
  | binder
  | live
  | counted
  deriving DecidableEq, Repr

-- spec MSR-3 f3419f87f4271e28
/-- The version a root is read at. A read names its version, so a read at
the entry version and the same read at the exit version are two reads, with
distinct values even where their contents are equal: no rule identifies them
by their spelling. `P unchanged` states that their contents are equal. -/
inductive Version where
  /-- The function's entry. -/
  | entry
  /-- The selected exit. -/
  | exit
  /-- The value the site gives. -/
  | site
  /-- The current values at the point. -/
  | current
  deriving DecidableEq, Repr

/-- The state that proves a read's domain outside a range clause. -/
inductive DomainState where
  | entryAfterEarlier
  | selectedExit
  | binderFunction
  | eachHeaderInput
  | entering
  deriving DecidableEq, Repr

/-- What an instance substitutes for the roots. -/
inductive Substitutes where
  | argumentsBeforeCall
  | bodyAtExitOrCallValues
  | siteValue
  | inputValues
  | currentValues
  deriving DecidableEq, Repr

/-- Where an instance is owed. -/
inductive OwedAt where
  | eachCall
  | eachSelectedExit
  | typeSites
  | headerInputs
  | itsPoint
  deriving DecidableEq, Repr

-- spec REL-3 8d6169e0b9eb2ddb
-- spec REL-3 41323c0d46e9e05d
-- spec REL-3 dd60fecaf602d313
/-- One row of the place table: the roots a place's reads begin at, the
version each root is read at, the state that proves a read's domain outside a
range clause, what an instance substitutes for the roots, and the points
where an instance is owed. -/
structure PlaceRow where
  roots : List RootKind
  version : RootKind → Version
  domain : DomainState
  substitutes : Substitutes
  owedAt : OwedAt

-- spec REL-3 f1c8e3c6f5dfdac6
-- spec REL-3 5f68437a7766dda9
-- spec REL-3 258c2950cb8d4e3a
-- spec REL-3 ba36446874e19d2a
-- spec REL-3 938f98c118b7d77f
-- spec MSR-3 dc1ae5fc8e19624a
/-- The place table. A requirement reads the parameters, named consts and
const generics, and its block's definitions, at entry; its domains are
proved in the entry state after the earlier requirements; an instance
substitutes the arguments' values before the call and is owed at each call,
each requirement on its own, in written order. A postcondition reads a
requirement's roots, each result binder, and a route's field binders in place
of its routed result binder, a parameter at entry and a result binder at the
exit; its domains are proved in the selected exit's state, a read at the
entry version included; it is owed at each exit its route
selects. A type invariant reads its binder at the value the site gives, its
domains proved as a requirement of a function whose one parameter is the
binder. A loop header invariant reads the bindings live before the loop and
a counted loop's binder at the header's current values, proved and owed at
each input, all of the header's invariants as one batch. A local invariant
reads the bindings live where it is written, at its point. The parameters
are read at their entry version by every place, a declaration whose
definition the build supplies included, so at a header or an invariant the
live parameters are roots of their own kind, read at entry. -/
def PlaceKind.row : PlaceKind → PlaceRow
  | .requirement =>
    { roots := [.parameter, .constant, .definition], version := fun _ => .entry,
      domain := .entryAfterEarlier, substitutes := .argumentsBeforeCall, owedAt := .eachCall }
  | .postcondition =>
    { roots := [.parameter, .constant, .definition, .result, .routeField],
      version := fun k =>
        match k with
        | .result => .exit
        | .routeField => .exit
        | _ => .entry,
      domain := .selectedExit, substitutes := .bodyAtExitOrCallValues,
      owedAt := .eachSelectedExit }
  | .typeInvariant =>
    { roots := [.binder], version := fun _ => .site, domain := .binderFunction,
      substitutes := .siteValue, owedAt := .typeSites }
  | .headerInvariant =>
    { roots := [.parameter, .live, .counted],
      version := fun k =>
        match k with
        | .parameter => .entry
        | _ => .current,
      domain := .eachHeaderInput, substitutes := .inputValues, owedAt := .headerInputs }
  | .localInvariant =>
    { roots := [.parameter, .live],
      version := fun k =>
        match k with
        | .parameter => .entry
        | _ => .current,
      domain := .entering, substitutes := .currentValues, owedAt := .itsPoint }

/-- The store a root of a kind is read in at a place: the store at the
function's entry for a root the place's row reads at entry, and the store at
the point for any other, which holds a result binder's value at the selected
exit and a live binding's current value [REL-3, MSR-3]. -/
def PlaceKind.storeOf (k : PlaceKind) (kind : RootKind) (entry now : Store) : Store :=
  match k.row.version kind with
  | .entry => entry
  | .exit | .site | .current => now

-- spec MSR-3 692b9dd4a1fab4e9
/-- What chapters 6 and 9 give a place: the parameters with their types after
substitution [FN-2], the reference parameters whose declared row writes the
referent [EFF-1], the named consts and const generics in scope, the block's
definitions, the result binders, a route's field binders, a type invariant's
binder, the bindings live at a header or an invariant (there `params` holds
the live parameters and `live` the other live bindings), a counted loop's
binder, whether the build supplies the function's definition [SCOPE-3],
which changes neither the spelling nor the versions of its parameters'
reads, and for a type invariant whether its declaring type admits one
[MOD-6]. Part L6 gives the function's part, L3 the types'. -/
structure PlaceCtx (σ : RelSetting) where
  params : List (String × σ.Ty) := []
  written : List String := []
  consts : List String := []
  defines : List String := []
  results : List (String × σ.Ty) := []
  routeFields : List (String × σ.Ty) := []
  binder : Option (String × σ.Ty) := none
  live : List (String × σ.Ty) := []
  /-- Resolved bindings still waiting for delivery, with the join of each. -/
  pending : List (String × String) := []
  counted : Option (String × σ.Ty) := none
  supplied : Bool := false
  /-- Whether the function is the exchange [OP-11], which owes no type
  invariant of its parameters. -/
  exchange : Bool := false
  declAdmits : Bool := true

namespace PlaceCtx

variable {σ : RelSetting}

/-- The roots of one kind. -/
def ofKind (c : PlaceCtx σ) : RootKind → List (String × σ.Ty)
  | .parameter => c.params
  | .constant => c.consts.filterMap fun x => (σ.constant x).map fun (ty, _) => (x, ty)
  | .definition => []
  | .result => c.results
  | .routeField => c.routeFields
  | .binder => c.binder.toList
  | .live => c.live
  | .counted => c.counted.toList

/-- Whether a read may begin at a name at a place: a bound variable in scope,
or a root the place's row admits. -/
def beginsRead (c : PlaceCtx σ) (k : PlaceKind) (bound : List String) (x : String) : Bool :=
  bound.contains x || (k.row.roots.flatMap c.ofKind).any (·.1 == x)

/-- The type of a name in a relation at a place: a bound variable in scope, a
root the place admits, or a named const or const generic in scope, which is
a constant and so a value of a relation at every place [REL-2]. Whether a
read with a step may begin at it is `beginsRead`'s. -/
def rootTy (c : PlaceCtx σ) (k : PlaceKind) (bound : List String) (x : String) :
    Option σ.Ty :=
  if bound.contains x then some (σ.int 64 true)
  else
    match ((k.row.roots.flatMap c.ofKind).find? (·.1 == x)).map (·.2) with
    | some ty => some ty
    | none => ((c.ofKind .constant).find? (·.1 == x)).map (·.2)

end PlaceCtx

-- spec REL-5 43f08a5f6b38c923
/-- A REL-5 rejection: the place, the condition its smallest failing node
fails, the form, and the stage that judges it. -/
structure Failure where
  place : PlaceKind
  condition : Nat
  form : String
  stage : Modules.Stage
  deriving Repr

-- spec REL-5 5c665e5f6808e027
/-- The stage that judges a failed condition: condition 6 the contract
presence stage, the distinct invariant names of condition 4 the inventory
stage, a route of condition 3 and the lookup of the root name of an
invariant's read of condition 1 the resolution stage, and every other the
semantic stage. -/
def stageOf (place : PlaceKind) (condition : Nat) (names lookup : Bool) : Modules.Stage :=
  if condition == 6 then .contractPresence
  else if condition == 4 && names then .inventory
  else if condition == 3 then .resolution
  else if condition == 1 && lookup &&
      (place == .typeInvariant || place == .headerInvariant || place == .localInvariant) then
    .resolution
  else .semantic

/-- A failure, with its stage. -/
def fail (place : PlaceKind) (condition : Nat) (form : String) (names lookup : Bool := false) :
    Failure :=
  { place, condition, form, stage := stageOf place condition names lookup }

/-- Conditions 1 and 2 on the two sides of a sum, a difference or a product,
each an integer, given the failures of the two sides themselves. -/
def affineFailure (σ : RelSetting) (ctx : PlaceCtx σ) (k : PlaceKind) (bound : List String)
    (a b : Term) (fa fb : Option Failure) : Option Failure :=
  match fa, fb with
  | some e, _ => some e
  | none, some e => some e
  | none, none =>
    match typeOf σ (ctx.rootTy k bound) a, typeOf σ (ctx.rootTy k bound) b with
    | some ta, some tb =>
      if σ.isInteger ta && σ.isInteger tb then none
      else some (fail k 1 "an affine expression over a value that is not an integer")
    | _, _ => some (fail k 1 "an affine expression over a term with no type")

/-- Condition 1 on a read with a step: it begins at a root the place's row
admits, so a read through a named const is formed only where the row lists
named consts, while the const alone is a constant at every place [REL-2,
REL-3]. -/
def readRootFailure {σ : RelSetting} (ctx : PlaceCtx σ) (k : PlaceKind) (bound : List String)
    (t : Term) : Option Failure :=
  match t.root? with
  | some x =>
    if ctx.beginsRead k bound x then none
    else some (fail k 1 s!"{x} is a constant, and no read of this place begins at it")
  | none => none

/-- Whether a value is a range clause's bound variable in `bound`, or an
affine expression with one among its terms, which no row takes as an operand
[REL-3]. -/
def Term.boundAffine (bound : List String) : Term → Bool
  | .name x => bound.contains x
  | .add a b => a.boundAffine bound || b.boundAffine bound
  | .sub a b => a.boundAffine bound || b.boundAffine bound
  | .mul a b => a.boundAffine bound || b.boundAffine bound
  | _ => false

-- spec REL-3 63622a4cc748905d
/-- Resolution has already succeeded. A pending operand fails in the
semantic stage, even where its type would suffice to prove a relation. -/
def pendingFailure {σ : RelSetting} (ctx : PlaceCtx σ) (k : PlaceKind) (bound : List String)
    (x : String) : Option Failure :=
  if bound.contains x then none
  else (ctx.pending.lookup x).map fun site =>
    fail k 1 s!"{x} is unavailable until the join at {site}. A proof cannot place a join."

/-- Condition 1 on a row at operands that are formed: none of them a bound
variable or an affine expression over one, the row one of the operation table
at their types, and its domain holding for every operand. -/
def rowFailure (σ : RelSetting) (ctx : PlaceCtx σ) (k : PlaceKind) (bound : List String) (r : String)
    (tys : List String) (args : Terms) : Option Failure :=
  if args.toList.any (Term.boundAffine bound) then
    some (fail k 1 s!"an operand of {r} that is a bound variable or an affine expression over one")
  else
    match tys.mapM σ.named, typesOf σ (ctx.rootTy k bound) args with
    | some ts, some ats =>
      if (σ.rowType r ts ats).isNone then some (fail k 1 s!"{r} is no row at these operands")
      else if !σ.rowTotal r ts then
        some (fail k 1 s!"{r}'s domain does not hold for every operand; it enters only through its domain atom")
      else none
    | _, _ => some (fail k 1 s!"the operands of {r} have no type")

-- spec REL-5 90961698ac93becf
-- spec REL-3 46d6edef4d5d15a0
-- spec REL-2 b931245dc786543e
-- spec REL-2 989d26092b0dd913
-- spec REL-2 b170446c0ce6d27a
-- spec REL-1 696d6c627e770c37
-- spec MSR-3 4453b32a20e27e4c
mutual
/-- Conditions 1 and 2 on a term, at its smallest failing node: each form is
one REL-1 and REL-2 admit, each read begins at a root the place admits, each
field selection is accessible, a row applied to values is no domain query and
one whose domain holds for every operand and none of whose operands is a bound variable or an
affine expression over one, `*` has a constant expression as a factor, and
the entry former names a reference parameter whose row writes it and appears
only in a postcondition. -/
def termFailure (σ : RelSetting) (ctx : PlaceCtx σ) (k : PlaceKind) (bound : List String) : Term → Option Failure
  | .lit .. => none
  | .flt .. => none
  | .name x =>
    if (ctx.rootTy k bound x).isSome then pendingFailure ctx k bound x
    else some (fail k 1 s!"{x} is no root of this place" (lookup := true))
  | .entry t =>
    if k != .postcondition then some (fail k 2 "an entry former outside a postcondition")
    else
      match t.root? with
      | some x =>
        if ctx.written.contains x then termFailure σ ctx k bound t
        else some (fail k 2 s!"an entry former of {x}, which is no written reference parameter")
      | none => some (fail k 1 "an entry former of no read")
  | .field t fl =>
    match (termFailure σ ctx k bound t).orElse (fun _ => readRootFailure ctx k bound t) with
    | some e => some e
    | none =>
      match typeOf σ (ctx.rootTy k bound) t with
      | some ty =>
        if (σ.field ty fl).isNone then some (fail k 1 s!"no field {fl}")
        else if !σ.accessible ty fl then some (fail k 1 s!"the field {fl} is not accessible here")
        else none
      | none => some (fail k 1 s!"a field selection {fl} of a term with no type")
  | .payload t v fl =>
    match (termFailure σ ctx k bound t).orElse (fun _ => readRootFailure ctx k bound t) with
    | some e => some e
    | none =>
      match typeOf σ (ctx.rootTy k bound) t with
      | some ty =>
        if (σ.payloadField ty v fl).isNone then some (fail k 1 s!"no field {fl} of variant {v}")
        else if !σ.accessible ty fl then some (fail k 1 s!"the field {fl} is not accessible here")
        else none
      | none => some (fail k 1 s!"a payload selection .{v}.{fl} of a term with no type")
  | .deref t =>
    match (termFailure σ ctx k bound t).orElse (fun _ => readRootFailure ctx k bound t) with
    | some e => some e
    | none =>
      match (typeOf σ (ctx.rootTy k bound) t).bind σ.referent with
      | some _ => none
      | none => some (fail k 1 "a referent selection of no reference")
  | .index t i =>
    match (termFailure σ ctx k bound t).orElse (fun _ => readRootFailure ctx k bound t),
        termFailure σ ctx k bound i with
    | some e, _ => some e
    | none, some e => some e
    | none, none =>
      match (typeOf σ (ctx.rootTy k bound) t).bind σ.element,
          typeOf σ (ctx.rootTy k bound) i with
      | some _, some ti =>
        if σ.isInteger ti then none else some (fail k 1 "a subscript that is not an integer")
      | _, _ => some (fail k 1 "a subscript of a value with no slots")
  | .measure t m =>
    match (termFailure σ ctx k bound t).orElse (fun _ => readRootFailure ctx k bound t) with
    | some e => some e
    | none =>
      match typeOf σ (ctx.rootTy k bound) t with
      | some ty => if σ.hasMeasure ty m then none else some (fail k 1 s!"no measure {m}")
      | none => some (fail k 1 s!"a measure {m} of a term with no type")
  | .row r tys args =>
    match termsFailure σ ctx k bound args with
    | some e => some e
    | none =>
      if σ.rowQuery r then
        some (fail k 1 s!"{r} is a domain query, which states its domain atom and is no value of a relation")
      else rowFailure σ ctx k bound r tys args
  | .add a b =>
    affineFailure σ ctx k bound a b (termFailure σ ctx k bound a) (termFailure σ ctx k bound b)
  | .sub a b =>
    affineFailure σ ctx k bound a b (termFailure σ ctx k bound a) (termFailure σ ctx k bound b)
  | .mul a b =>
    match affineFailure σ ctx k bound a b (termFailure σ ctx k bound a)
        (termFailure σ ctx k bound b) with
    | some e => some e
    | none =>
      if (a.foldConst σ).isSome || (b.foldConst σ).isSome || a.isConstExpr σ || b.isConstExpr σ then none
      else some (fail k 1 "a product with no constant expression as a factor")

/-- Conditions 1 and 2 on a row's operands. -/
def termsFailure (σ : RelSetting) (ctx : PlaceCtx σ) (k : PlaceKind) (bound : List String) : Terms → Option Failure
  | .nil => none
  | .cons t r =>
    match termFailure σ ctx k bound t with
    | some e => some e
    | none => termsFailure σ ctx k bound r

end

-- spec REL-5 9da26687ac4480b3
-- spec REL-3 46d6edef4d5d15a0
-- spec REL-2 c791df6ec088b166
-- spec MSR-3 40c25f7548a22d8f
/-- Conditions 1 and 2 on a relation: a truth row applied to as many
relations as it takes; a comparison of two integers, or `==` and `!=` of two
values of one equality type that is not an integer; a domain atom of one
row of the operation table at its operands' types, the infix spelling's type
argument being its left operand's type, neither operand a bound variable or
an affine expression over one; a variant atom whose
operand is a value whose type has variants, V one of them; `unchanged` of a
read of a referent with two versions, in a postcondition, of any type; and a
domain query row applied to values, the one relation written as a value
alone, so that a value whose type is a truth value states a relation only as
the operand of a variant atom or as a side of a value equality. -/
def relFailure (σ : RelSetting) (ctx : PlaceCtx σ) (k : PlaceKind) (bound : List String) : Rel → Option Failure
  | .truth1 r a =>
    if r != .bnot then some (fail k 1 "a truth row that takes two relations applied to one")
    else relFailure σ ctx k bound a
  | .truth2 r a b =>
    if r == .bnot then some (fail k 1 "bnot applied to two relations")
    else
      match relFailure σ ctx k bound a with
      | some e => some e
      | none => relFailure σ ctx k bound b
  | .cmp op a b =>
    match termFailure σ ctx k bound a, termFailure σ ctx k bound b with
    | some e, _ => some e
    | none, some e => some e
    | none, none =>
      match typeOf σ (ctx.rootTy k bound) a, typeOf σ (ctx.rootTy k bound) b with
      | some ta, some tb =>
        if σ.isInteger ta && σ.isInteger tb then none
        else if op != .eq && op != .ne then
          some (fail k 1 "an ordered comparison of a side that is no integer, which is no form of REL-1")
        else if σ.sameTy ta tb && σ.isEquality ta then none
        else some (fail k 2 "a value equality of two sides of different types, or of no equality type")
      | _, _ => some (fail k 1 "a comparison of a term with no type")
  | .defined q a b =>
    if !σ.rowQuery q then some (fail k 1 s!"{q} is no domain query row")
    else
      match termFailure σ ctx k bound a, termFailure σ ctx k bound b with
      | some e, _ => some e
      | none, some e => some e
      | none, none =>
        if a.boundAffine bound || b.boundAffine bound then
          some (fail k 1 s!"an operand of {q} that is a bound variable or an affine expression over one")
        else
          match typeOf σ (ctx.rootTy k bound) a, typeOf σ (ctx.rootTy k bound) b with
          | some ta, some tb =>
            if (σ.rowType q [ta] [ta, tb]).isSome then none
            else some (fail k 1 s!"{q} is no row of the operation table at these operands")
          | _, _ => some (fail k 1 s!"the operands of {q} have no type")
  | .isV t _ v =>
    match termFailure σ ctx k bound t with
    | some e => some e
    | none =>
      match (typeOf σ (ctx.rootTy k bound) t).bind σ.variants with
      | some vs => if vs.contains v then none else some (fail k 2 s!"{v} is no variant of the type")
      | none => some (fail k 2 "a variant atom of a type with no variants")
  | .paired .. => some (fail k 2 "internal selection pair in a source relation")
  | .unchanged t =>
    if k != .postcondition then some (fail k 2 "unchanged outside a postcondition")
    else
      match t.root? with
      | some x =>
        if ctx.written.contains x && t.isRead && t.selectsReferent then termFailure σ ctx k bound t
        else some (fail k 2 s!"unchanged of a read of {x} with no two versions: no referent it writes")
      | none => some (fail k 2 "unchanged of no read")
  | .bare t =>
    match t with
    | .row q tys args =>
      if σ.rowQuery q then
        match termsFailure σ ctx k bound args with
        | some e => some e
        | none => rowFailure σ ctx k bound q tys args
      else some (fail k 1 "a value that is no relation")
    | _ => some (fail k 1 "a value that is no relation")

-- spec REL-5 e5e1dbcf3664dd20
/-- Condition 5's second half: no conclusion requires two variants at one
key or a variant its guards exclude. A conclusion requires the variant of
each payload selection in its own reads and its guards' reads and of each
guard `e is V`, and excludes the variant of each guard `e is not V`, keyed
by the value with variants; two keys are one exactly where
they are the same once each definition is expanded, as formation has done
here, and each named constant is replaced by its value (`consts`), in the
form formation gives a read, in which the entry former encloses its root
(`Term.norm`). -/
def impossibleConclusion (consts : List (String × Term)) (guards : List Rel) (c : Rel) : Bool :=
  let same : Term → Term → Bool := fun e e' => (e.substMany consts).beq (e'.substMany consts)
  let required := c.payloads ++ guards.flatMap Rel.payloads ++
    guards.filterMap fun g =>
      match g with
      | .isV e false v => some (e.norm, v)
      | _ => none
  let excluded := guards.filterMap fun g =>
    match g with
    | .isV e true v => some (e.norm, v)
    | _ => none
  required.any (fun (e, v) => required.any fun (e', v') => same e e' && v != v') ||
    required.any fun (e, v) => excluded.any fun (e', v') => same e e' && v == v'

/-- Each named integer constant of the place with the typed literal of its
value, but those a bound variable's name hides. -/
def constValues (σ : RelSetting) (ctx : PlaceCtx σ) (bound : List String) : List (String × Term) :=
  ctx.consts.filterMap fun x =>
    match σ.constant x with
    | some (ty, some z) =>
      if bound.contains x then none
      else
        (([8, 16, 32, 64].flatMap fun b => [(b, false), (b, true)]).find? fun (b, s) => σ.sameTy (σ.int b s) ty).map
          fun (b, s) => (x, .lit b s z)
    | _ => none

/-- Conditions 1 and 2 on a range clause's ranges, in order: each range's
ends formed with `inScope` and the bound variables before it in scope. -/
def rangesFailure (σ : RelSetting) (ctx : PlaceCtx σ) (k : PlaceKind) :
    List String → List Binder → Option Failure
  | _, [] => none
  | inScope, b :: bs =>
    match termFailure σ ctx k inScope b.lo, termFailure σ ctx k inScope b.hi with
    | some e, _ => some e
    | none, some e => some e
    | none, none => rangesFailure σ ctx k (b.var :: inScope) bs

-- spec REL-3 8f704866abb8bb24
-- spec REL-5 e5e1dbcf3664dd20
/-- Condition 5 and conditions 1 and 2 on a range clause: one or two bound
variables and at least one conclusion; each bound variable joins the roots,
in scope in the ranges after its own, in the guards and in the conclusions;
and no impossible conclusion. -/
def rangeFailure (σ : RelSetting) (ctx : PlaceCtx σ) (k : PlaceKind) (bound : List String) (c : RangeClause) : Option Failure :=
  if c.binders.length == 0 || c.binders.length > 2 then
    some (fail k 5 "a range clause with no bound variable, or with more than two")
  else if c.concl.isEmpty then some (fail k 5 "a range clause with no conclusion")
  else
    match rangesFailure σ ctx k bound c.binders with
    | some e => some e
    | none =>
      let all := c.binders.map (·.var) ++ bound
      match (c.guards ++ c.concl).findSome? (relFailure σ ctx k all) with
      | some e => some e
      | none =>
        if c.concl.any (impossibleConclusion (constValues σ ctx all) c.guards) then
          some (fail k 5 "a conclusion that requires two variants at one key, or one its guards exclude")
        else none

-- spec REL-5 6e052901f8b16e2f
-- spec REL-2 85ee313613d73ae3
/-- A relation written at a place is formed exactly when every condition
holds; the failure names the first condition a node fails. A relation is
formed over at most 4096 expression nodes once its definitions are
substituted, each end of a range, each guard and each conclusion of a range
clause being counted on its own. -/
def statedFailure (σ : RelSetting) (ctx : PlaceCtx σ) (k : PlaceKind) (s : Stated) : Option Failure :=
  match s with
  | .rel r =>
    if r.size > 4096 then some (fail k 1 "a relation of more than 4096 expression nodes")
    else relFailure σ ctx k [] r
  | .range c =>
    if c.binders.any (fun b => b.lo.size > 4096 || b.hi.size > 4096) then
      some (fail k 1 "an end of a range of more than 4096 expression nodes")
    else if (c.guards ++ c.concl).any (·.size > 4096) then
      some (fail k 1 "a guard or a conclusion of more than 4096 expression nodes")
    else rangeFailure σ ctx k [] c

-- spec REL-3 9adbf936ae5973b8
/-- A definition reads the roots of the requirement row and the earlier
definitions of its block, which are substituted before it is formed. -/
def defineFailure (σ : RelSetting) (ctx : PlaceCtx σ) (earlier : List Define) (d : Define) :
    Option Failure :=
  match d.rhs.expand earlier with
  | .bare (.row q tys args) =>
    if σ.rowQuery q then relFailure σ ctx .requirement [] (.bare (.row q tys args))
    else termFailure σ ctx .requirement [] (.row q tys args)
  | .bare t => termFailure σ ctx .requirement [] t
  | r => relFailure σ ctx .requirement [] r

-- spec REL-5 799873598e23b845
/-- Condition 3: a route names one result of the function whose type after
substitution has variants, one variant V of that type and distinct declared
fields of V, each bound to a fresh name; it may leave out the result's
binder exactly when one result has that type. A name is fresh where no
root of a postcondition and no definition of the block has it, since a
definition's name stands for its right-hand side in the clause. -/
def routeFailure (σ : RelSetting) (ctx : PlaceCtx σ) (rt : Route) : Option Failure :=
  let withVariant := ctx.results.filter fun (_, ty) =>
    match σ.variants ty with
    | some vs => vs.contains rt.variant
    | none => false
  let target : Option (String × σ.Ty) :=
    match rt.result with
    | some x => withVariant.find? (·.1 == x)
    | none => if withVariant.length == 1 then withVariant.head? else none
  match target with
  | none => some (fail .postcondition 3 s!"a route that names no one result with the variant {rt.variant}")
  | some (_, ty) =>
    let fields := rt.binds.map (·.field)
    if fields.eraseDups.length != fields.length then
      some (fail .postcondition 3 "a route that binds one field twice")
    else if rt.binds.any (fun b => (σ.payloadField ty rt.variant b.field).isNone) then
      some (fail .postcondition 3 "a route that binds a field the variant does not declare")
    else if rt.binds.any (fun b => (ctx.rootTy .postcondition [] b.bound).isSome ||
          ctx.defines.contains b.bound) ||
        (rt.binds.map (·.bound)).eraseDups.length != rt.binds.length then
      some (fail .postcondition 3 "a route that binds a name that is not fresh")
    else none

/-- The place context of a routed postcondition: the route's field binders in
place of its routed result binder. -/
def routedCtx (σ : RelSetting) (ctx : PlaceCtx σ) (rt : Route) : PlaceCtx σ :=
  let withVariant := ctx.results.filter fun (_, ty) =>
    match σ.variants ty with
    | some vs => vs.contains rt.variant
    | none => false
  let target : Option (String × σ.Ty) :=
    match rt.result with
    | some x => withVariant.find? (·.1 == x)
    | none => if withVariant.length == 1 then withVariant.head? else none
  match target with
  | some (x, ty) =>
    { ctx with
      results := ctx.results.filter (·.1 != x),
      routeFields := rt.binds.filterMap fun b =>
        (σ.payloadField ty rt.variant b.field).map fun (_, fty) => (b.bound, fty) }
  | none => ctx

-- spec REL-5 63057f1cffe9887a
/-- Condition 4: a type invariant's declaring type is not opaque and has each
field private or public and readonly, which the context's `declAdmits` says; its invariant names are
distinct; and its relation reads its binder, a range clause wherever it
reads it: in a range, a guard or a conclusion. -/
def typeInvariantFailure (σ : RelSetting) (ctx : PlaceCtx σ) (all : List TypeInvariant)
    (inv : TypeInvariant) : Option Failure :=
  let names := all.filterMap fun i =>
    match i with
    | .rel n _ _ => some n
    | .range _ c => some c.name
  if !ctx.declAdmits then
    some (fail .typeInvariant 4 "a type invariant of a type that admits none")
  else if names.eraseDups.length != names.length then
    some (fail .typeInvariant 4 "two type invariants of one name" (names := true))
  else
    match inv with
    | .rel _ b r =>
      if r.mentions b then statedFailure σ ctx .typeInvariant (.rel r)
      else some (fail .typeInvariant 4 "a type invariant that does not read its binder")
    | .range b c =>
      let inRanges := c.binders.any fun bd =>
        (bd.lo.reads ++ bd.hi.reads).any (·.root? == some b)
      if inRanges || (c.guards ++ c.concl).any (·.mentions b) then
        statedFailure σ ctx .typeInvariant (.range c)
      else some (fail .typeInvariant 4 "a type invariant that does not read its binder")

-- spec REL-5 1953e2ff89a92889
/-- Condition 6: a contract block holds at least one requirement or
postcondition. -/
def blockFailure (b : ContractBlock) : Option Failure :=
  if b.requires.isEmpty && b.ensures.isEmpty then
    some (fail .requirement 6 "a contract block with no requirement and no postcondition")
  else none

/-- A contract block's failure: condition 6, then each definition, each
requirement and each postcondition in written order, the block's definitions
among the names a route's binder must not have. -/
def blockFormed (σ : RelSetting) (ctx : PlaceCtx σ) (b : ContractBlock) : Option Failure :=
  let ctx := { ctx with defines := ctx.defines ++ b.defines.map (·.name) }
  match blockFailure b with
  | some e => some e
  | none =>
    let rec defs (earlier : List Define) : List Define → Option Failure
      | [] => none
      | d :: ds =>
        match defineFailure σ ctx earlier d with
        | some e => some e
        | none => defs (earlier ++ [d]) ds
    match defs [] b.defines with
    | some e => some e
    | none =>
      match b.requires.findSome? fun s => statedFailure σ ctx .requirement (s.expand b.defines) with
      | some e => some e
      | none =>
        b.ensures.findSome? fun e =>
          match e.route with
          | some rt =>
            match routeFailure σ ctx rt with
            | some f => some f
            | none => statedFailure σ (routedCtx σ ctx rt) .postcondition (e.body.expand b.defines)
          | none => statedFailure σ ctx .postcondition (e.body.expand b.defines)

/-- An exit of a body: the numbers of the variants its returned value may
hold, `none` when any. An error exit, which a caller continues from as from
any other, is `ExitInfo.propagated`. -/
structure ExitInfo where
  mayHold : Option (List Nat)

/-- A propagated error exit: its returned value holds the error variant, and
only it. -/
def ExitInfo.propagated (errorVariant : Nat) : ExitInfo :=
  { mayHold := some [errorVariant] }

/-- Whether an exit selects a postcondition: an unrouted one at every exit,
a routed one at each exit whose returned value may hold its variant. -/
def ExitInfo.selects (ex : ExitInfo) (variant : Option Nat) : Bool :=
  match variant, ex.mayHold with
  | none, _ => true
  | some _, none => true
  | some n, some ns => ns.contains n

-- spec REL-5 03ddb8ec3b9896d5
/-- Condition 7: at an instance whose entry state is not contradictory, each
written postcondition and each unrouted type invariant postcondition is
selected by at least one exit of the body. `variants` gives each written
postcondition's routed variant number, `none` for an unrouted one. -/
def selectionFailure (contradictory : Bool) (exits : List ExitInfo) (variants : List (Option Nat))
    (invariantPosts : Nat) : Option Failure :=
  if contradictory then none
  else if variants.any (fun v => !exits.any (·.selects v)) then
    some (fail .postcondition 7 "a postcondition no exit of the body selects")
  else if invariantPosts > 0 && exits.isEmpty then
    some (fail .typeInvariant 7 "a type invariant postcondition no exit of the body selects")
  else none

-- spec REL-3 4a404f549b5621e9
-- spec REL-3 258c2950cb8d4e3a
/-- The type invariant positions at a function boundary, judged on the
instance's types after substitution, each with the carried invariant it
owes or gives [INV-2]: as requirements, each parameter whose type, or whose
referent, carries an invariant; as postconditions, each result whose type
carries one and each written reference whose referent carries one, unless the build supplies the definition, which owes the requirements
and gains none of these. The exchange owes no requirement either. They are in parameter or result order, then in the
carried set's order. -/
def invariantPositions (σ : RelSetting) (ctx : PlaceCtx σ) :
    List (String × σ.Carried × PlaceKind) :=
  let viaRef := fun (ty : σ.Ty) => ((σ.referent ty).map σ.carries).getD []
  let reqs :=
    if ctx.exchange then []
    else
      ctx.params.flatMap fun (x, ty) =>
        (σ.carries ty ++ viaRef ty).map fun c => (x, c, PlaceKind.requirement)
  let posts :=
    if ctx.supplied then []
    else
      ctx.results.flatMap (fun (x, ty) => (σ.carries ty).map fun c => (x, c, PlaceKind.postcondition)) ++
        ctx.params.flatMap fun (x, ty) =>
          if ctx.written.contains x then (viaRef ty).map fun c => (x, c, PlaceKind.postcondition)
          else []
  reqs ++ posts

-- spec REL-3 408095560fcf49a8
/-- An instance at which a relation is formed, in a generic function and in a
type invariant of a type with type parameters: the symbolic instance, where
a value whose type is a type parameter is an integer, and each concrete
instance, where `==` over a type that is not an integer is
value equality. A concrete instance in which such a value's type is one its
use does not admit is inactive: it owes nothing and holds nowhere. -/
inductive Instance (Ty : Type) where
  | symbolic
  | concrete (tys : List Ty) (active : Bool)

/-- The obligations an instance owes: none at an inactive one. -/
def Instance.owes {Ty : Type} {α : Type} (i : Instance Ty) (os : List α) : List α :=
  match i with
  | .concrete _ false => []
  | _ => os

-- spec REL-6 4e37cfe44de95632
-- spec REL-6 2f172f6676399008
/-- An obligation: a relation that must be derived at one program point
[DER-1]. `defined` is the definedness of a read an instance owes; `holds` an
instance with its row's substitution made, with the certificate an
invariant writes, which part L10 checks with the same derivation
(`certified` in `Certificate.lean`);
`routed` a routed postcondition's instance, derived in the state where the
returned value holds the variant; `entails` a goal
derived from premises, which a certificate's step and an operation's domain
ask. -/
inductive Obligation where
  | defined (place : PlaceKind) (clause : Nat) (read : Term)
  | scopedDefined (place : PlaceKind) (clause : Nat) (binders : List Binder) (read : Term)
  | holds (place : PlaceKind) (clause : Nat) (stated : Stated) (certificate : Option (List ProofUse))
  | routed (clause : Nat) (variant : Nat) (stated : Stated)
  | entails (premises : List Stated) (goal : Stated)

def ScopedRead.obligation (place : PlaceKind) (i : Nat) (r : ScopedRead) : Obligation :=
  match r.binders with
  | [] => .defined place i r.term
  | bs => .scopedDefined place i bs r.term

/-- A definedness obligation and the use that needs its prefix. The
obligation itself retains its clause number, version and binder scope.
Only the caller of this traversal knows the parameter's declared type. -/
structure ExitOccurrence where
  obligation : Obligation
  lengthPrefix : Option (String × Bool)

namespace ExitOccurrence

def domain : Obligation → Option Term
  | .defined _ _ t | .scopedDefined _ _ _ t => some t
  | _ => none

/-- Consecutive domain checks can share a prefix only inside one clause
and under exactly the same preceding binders. -/
def sameScope : List Binder → List Binder → Bool
  | [], [] => true
  | a :: as, b :: bs =>
    a.var == b.var && a.lo == b.lo && a.hi == b.hi && sameScope as bs
  | _, _ => false

def sameClause : Obligation → Obligation → Bool
  | .defined k i _, .defined l j _ => decide (k = l) && i == j
  | .scopedDefined k i bs _, .scopedDefined l j cs _ =>
    decide (k = l) && i == j && sameScope bs cs
  | _, _ => false

/-- In formation order a direct measure follows its dereference immediately.
The dereference itself has a step, so filtering the reads by `hasStep`
keeps it. Every later direct measure has its own such predecessor, even
when it begins a new binder endpoint. A clause ends with its truth goal. -/
def ofList : List Obligation → List ExitOccurrence
  | [] => []
  | o :: rest =>
    let use : Option (String × Bool) := do
      let root ← (domain o).bind Term.throughParameter?
      let following ← rest.head?
      guard (sameClause o following)
      let next ← (domain following).bind Term.directLength?
      guard (root == next)
      pure root
    ⟨o, use⟩ :: ofList rest

theorem obligations (os : List Obligation) : (ofList os).map (·.obligation) = os := by
  induction os with
  | nil => rfl
  | cons o os ih => exact congrArg (List.cons o) ih

/-- Earlier reads, including repeated occurrences of the same term, cannot
change the purpose assigned at this position. -/
theorem drop_before (before rest : List Obligation) :
    (ofList (before ++ rest)).drop before.length = ofList rest := by
  induction before with
  | nil => rfl
  | cons o os ih =>
    rw [List.cons_append, List.length_cons, ofList, List.drop_succ_cons]
    exact ih

/-- A direct count contributes two successive domain checks at the same
scope. The first inherits the version of this count alone. -/
theorem count_pair (refl : ∀ t : Term, Term.beq t t = true)
    (bs : List Binder) (i : Nat) (t : Term) (p : String × Bool)
    (root : t.throughParameter? = some p) (rest : List Obligation) :
    let preCheck := ScopedRead.obligation .postcondition i ⟨bs, t⟩
    let upper := ScopedRead.obligation .postcondition i ⟨bs, .measure t "len"⟩
    ofList (preCheck :: upper :: rest) = ⟨preCheck, some p⟩ :: ofList (upper :: rest) := by
  have same : sameScope bs bs = true := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      have eq : ∀ u : Term, (u == u) = true := refl
      simp [sameScope, eq, ih]
  cases bs <;>
    simp [ScopedRead.obligation, ofList, domain, sameClause, same, Term.directLength?, root, guard]


end ExitOccurrence

-- spec REL-4 4c64d03e05a3b335
/-- The obligations a list of clauses owes at a point, clause by clause in
written order: the definedness of each read the clause owes, outside a range
clause and in a range clause's ranges, before the clause's own instance. -/
def owedFrom (k : PlaceKind) : Nat → List Stated → List Obligation
  | _, [] => []
  | i, s :: rest =>
    s.owedSelections.map (ScopedRead.obligation k i) ++ [.holds k i s none] ++ owedFrom k (i + 1) rest

/-- A function's contract as a call reads it: its parameters in order, its
result binder, and its clauses with its block's definitions substituted. -/
structure Contract where
  params : List String
  result : String
  requires : List Stated
  ensures : List Ensures

/-- The contract a block gives a function with these parameters and this
result binder. -/
def ContractBlock.contract (b : ContractBlock) (params : List String) (result : String) : Contract :=
  { params, result,
    requires := b.requires.map (·.expand b.defines),
    ensures := b.ensures.map fun e => { e with body := e.body.expand b.defines } }

-- spec REL-6 c2ff1bbd001b0b01
/-- What a call owes: each requirement of its callee, with the arguments'
values before the call substituted for the parameters, each on its own and
in written order, a contradictory one included. All are derived in the one
state before the call's transfer, so a requirement derived at the call adds
no fact for a later one, and nothing reaches the callee before all are. The
definedness of a requirement's reads is not owed here: REL-3's row proves it
in the function's entry state (`owedAtEntry`). -/
def owedAtCall (c : Contract) (args : List Term) : List Obligation :=
  (c.requires.map (·.substMany (c.params.zip args))).zipIdx.map fun (s, i) =>
    Obligation.holds .requirement i s none

-- spec REL-4 4c64d03e05a3b335
/-- What a function's body entry owes [REL-3, REL-4], each obligation with
the requirements its state holds as facts beyond the entry state, which
part L8 adds: the definedness of each read requirement i owes, in the
function's entry state after requirements 0 to i-1. A postcondition owes
nothing here, for its reads at the entry version either: REL-3's row proves
them in the selected exit's state (`owedAtExit`). -/
def owedAtEntry (c : Contract) : List (List Stated × Obligation) :=
  c.requires.zipIdx.flatMap fun (s, i) =>
    s.owedSelections.map fun t => (c.requires.take i, ScopedRead.obligation .requirement i t)

-- spec REL-6 ec2356111529ce18
-- spec REL-6 d7e9a688e7b3f8a0
/-- What an exit owes: the definedness of each read a selected postcondition
owes, a read at the entry version included, in written order, then the
instance. A read's version says which value it has [MSR-3], and the exit's
state proves its domain. Each unrouted postcondition is owed at every exit the caller
continues from, error exits included, and each routed postcondition at each
exit whose returned value may hold its variant, in the state where it holds
that variant, so at no exit whose returned value holds another, and a route
whose variant is the error variant at each error exit, whose returned value
holds it (`ExitInfo.propagated`). A function
whose definition the build supplies has no exit that owes them. Recursion,
forward calls and every concrete generic instance owe by this same rule.
`variantOf` gives a route's variant number. -/
def owedAtExit (c : Contract) (ex : ExitInfo) (supplied : Bool)
    (variantOf : Route → Option Nat) : List Obligation :=
  if supplied then []
  else
    let rec go : Nat → List Ensures → List Obligation
      | _, [] => []
      | i, e :: rest =>
        let here :=
          match e.route with
          | none =>
            e.body.owedSelections.map (ScopedRead.obligation .postcondition i) ++
              [.holds .postcondition i e.body none]
          | some rt =>
            match variantOf rt with
            | some n =>
              if ex.selects (some n) then
                e.body.owedSelections.map (ScopedRead.obligation .postcondition i) ++
                  [.routed i n e.body]
              else []
            | none => []
        here ++ go (i + 1) rest
    go 0 c.ensures

/-- A postcondition as a clause over its function's result binder: a routed
one reads each field its route binds as the field of the result's payload in
the route's variant, since the field binders stand in place of the routed
result binder [REL-3]; and the variant its route selects, `none` for an
unrouted one. -/
def Ensures.atResult (result : String) (e : Ensures) : Stated × Option String :=
  match e.route with
  | none => (e.body, none)
  | some rt =>
    (e.body.substMany (rt.binds.map fun b => (b.bound, Term.payload (.name result) rt.variant b.field)),
     some rt.variant)

-- spec REL-6 a66802e06f567aa7
/-- What binding an actual to a function formal owes: the obligations of one
call of the actual on the formal's parameters. First what that call owes in
the state before it (`owedAtCall`), then, for each of the formal's
postconditions, the variant its route selects, `none` for an unrouted one,
and what it owes at the call's exit where the result holds that variant: the
definedness of each of its reads, then its instance [REL-4]. A postcondition
reads its routed fields through the result (`Ensures.atResult`). What the two
states hold is `EntersBinding`'s and `LeavesBinding`'s; the obligations are
the same whatever the actual promises. The formal's requirements owe no
definedness here: its declaration owes that (`owedAtEntry`). -/
def bindingOwed (formal actual : Contract) : List Obligation × List (Option String × List Obligation) :=
  (owedAtCall actual (formal.params.map Term.name),
   formal.ensures.zipIdx.map fun (e, i) =>
     ((e.atResult formal.result).2, owedFrom .postcondition i [(e.atResult formal.result).1]))

/-- The local invariant's obligation at its point, with its certificate. -/
def owedAtInvariant (inv : LocalInvariant) : List Obligation :=
  let s := Stated.rel inv.rel
  s.owedSelections.map (ScopedRead.obligation .localInvariant 0) ++
    [.holds .localInvariant 0 s inv.certificate]

/-- The derivation of chapter 11, which parts L8 and L9 define: whether an
obligation is derived in a state, and STATE-1's meaning of a state, the
frames of the arrivals it describes. An obligation that carries a
certificate is judged by part L10's `certified`, built from a derivation
that is asked only obligations with none, and its rejection is L10's
`invariantRejection`. -/
structure Derivation (σ : RelSetting) where
  State : Type
  derives : State → Obligation → Bool
  models : State → RelFrame σ → Prop

/-- REL-4 checks a read under the same successive bindings as REL-1.
A failed endpoint is distinct from an empty range. -/
def definedFrom (σ : RelSetting) (t : Term) : RelFrame σ → List Binder → Prop
  | f, [] => t.definedIn σ f = true
  | f, b :: bs =>
    ∃ lo hi, evalInt σ f b.lo = some lo ∧ evalInt σ f b.hi = some hi ∧
      ∀ z, lo ≤ z → z < hi → definedFrom σ t (f.bind b.var z) bs

/-- Finite interpretation for checking concrete frames. The derivation
receives the binders themselves. -/
def decideDefinedFrom (σ : RelSetting) (t : Term) : RelFrame σ → List Binder → Bool
  | f, [] => t.definedIn σ f
  | f, b :: bs =>
    match evalInt σ f b.lo, evalInt σ f b.hi with
    | some lo, some hi =>
      (List.range (hi - lo).toNat).all fun k =>
        decideDefinedFrom σ t (f.bind b.var (lo + k)) bs
    | _, _ => false

/-- What an obligation says of a frame. -/
def ObligationHolds (σ : RelSetting) (f : RelFrame σ) : Obligation → Prop
  | .defined _ _ t => t.definedIn σ f = true
  | .scopedDefined _ _ bs t => definedFrom σ t f bs
  | .holds _ _ s _ => Holds σ f s
  | .routed _ _ s => Holds σ f s
  | .entails ps g => (∀ p ∈ ps, Holds σ f p) → Holds σ f g

/-- A derivation is sound when what it derives in a state holds in every
frame the state describes. -/
def DerivationSound (σ : RelSetting) (D : Derivation σ) : Prop :=
  ∀ (st : D.State) (o : Obligation) (f : RelFrame σ),
    D.derives st o = true → D.models st f → ObligationHolds σ f o

-- spec REL-6 f1ddeebb896af379
/-- The obligation a site's rejection names: the first not derived, in the
order the place's row gives, requirements before postconditions, so a site
lists its requirements' obligations first. -/
def firstUnderived {σ : RelSetting} (D : Derivation σ) (st : D.State) (os : List Obligation) :
    Option Obligation :=
  os.find? fun o => !D.derives st o

-- spec REL-6 21ab60044be41602
-- spec REL-6 82827c26fea01109
/-- A REL-6 rejection, judged in the semantic stage: at the site the place's
row names, or at the binding entry or the raw function argument for what a
binding owes (`bindingOwed`), the place, the clause, the instance and its first atom not
derived, and its disposition, which DIAG-1 defines. -/
structure Rejection6 where
  site : String
  obligation : Obligation
  stage : Modules.Stage := .semantic

/-- A site's rejection, if an obligation it owes is not derived. -/
def rejectAt {σ : RelSetting} (D : Derivation σ) (st : D.State) (site : String)
    (os : List Obligation) : Option Rejection6 :=
  (firstUnderived D st os).map fun o => { site, obligation := o }

end Kernel
