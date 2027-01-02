import Whitefoot.Contract
import Whitefoot.StateSetting
import Whitefoot.RelRead
import Whitefoot.State
import Fixtures.Provisional
import Fixtures.Fragment.Syntax

/-!
# The fragment's relations, read by parts L2 and L7

The conformance cases of the fragment write relations as
contract clauses, loop header invariants and invariant statements. Part L2's
derivation tree holds each one's node, `RelRead` reads it as part L7's tree,
and `fragmentSetting` gives the relation language what the fragment's types
give it: integer types, `Bool` with its two variants, and `Array<T, N>` with
its slots `0` to `N - 1` and its `len` measure, in the fragment reader's types,
which stand in for part L3's as the provisional parameters do. The fragment
has no named consts and no operation rows in its relations, so
those parts of the setting are empty, and every reference is valid. Its cases
have no references and declare no struct or enum; `fragmentSettingOf` also takes the ones a source
declares (`typeDeclsOf`), and the setting has the types of references (`refTy`) and of runs of
elements (`runTy`), for the state monitor's own programs, and of handles of
a shared object whose state is an integer or a declared type
(`sharedState`). A `let` declares no type, so the type of each binding is the
type of its initializer. `Runs.lean` uses these to judge the formation of every relation of the fragment's accept and run cases and to
evaluate each owed instance during their runs.
-/

namespace Fixture

open Kernel

/-- The fragment reader's integer types by name. -/
def intTyNames : List (String × Whitefoot.IntTy) :=
  [("i8", .i8), ("i16", .i16), ("i32", .i32), ("i64", .i64),
   ("u8", .u8), ("u16", .u16), ("u32", .u32), ("u64", .u64)]

/-- The fragment reader's integer type of a width and signedness. -/
def oldIntTy? (bits : Nat) (signed : Bool) : Option Whitefoot.IntTy :=
  (intTyNames.find? fun (_, t) => t.bits == bits && t.signed == signed).map (·.2)

/-- The type of a width and signedness. -/
def oldInt (bits : Nat) (signed : Bool) : Whitefoot.Ty :=
  match oldIntTy? bits signed with
  | some t => .int t
  | none => .named ["int", toString bits, toString signed]

/-- An integer type, `Bool` or `unit` of the fragment reader as part L3's type,
for the operation table's rows. -/
def kernelTy? : Whitefoot.Ty → Option Ty
  | .int t => some (.int t.bits t.signed)
  | .bool => some Ty.bool
  | .unit => some .unit
  | _ => none

/-- Part L3's integer type, `Bool` or `unit` as the fragment reader's type. -/
def oldTy? (t : Ty) : Option Whitefoot.Ty :=
  match t with
  | .int bits signed => (oldIntTy? bits signed).map Whitefoot.Ty.int
  | .unit => some .unit
  | _ => if t.beq Ty.bool then some .bool else none

/-- The struct and enum types a source declares, each field and payload
field with its type, in declared order. -/
structure TypeDecls where
  structs : List (String × List (String × Whitefoot.Ty)) := []
  enums : List (String × List (String × List (String × Whitefoot.Ty))) := []
  /-- Each function with what its effect row writes: a reference parameter and
  the fields' names on the way to the place below its referent. An entry that
  steps through anything else is taken as a write of the whole referent
  [EFF-1]. -/
  writes : List (String × List (String × List String)) := []
  /-- Each function with what its effect row reads: a reference parameter, the
  fields' names on the way to the place below its referent, and the measure of
  that place where the entry ends in one. An entry that steps through anything
  else is taken as a read of the whole referent [EFF-1]. -/
  reads : List (String × List (String × List String × Option String)) := []
  /-- Each type that carries an invariant [INV-2], with the clause over its
  binder. A tree declares none here: a fixture that needs one gives it. -/
  invariants : List (Whitefoot.Ty × String × Stated) := []

/-- A field's index among declared fields, with its type. -/
def fieldAmong (fs : List (String × Whitefoot.Ty)) (f : String) : Option (Nat × Whitefoot.Ty) :=
  fs.zipIdx.findSome? fun ((g, ty), i) => if g == f then some (i, ty) else none

/-- The declared type a constructor's name gives a value of: the struct of
that name, or the enum with a variant of it. -/
def TypeDecls.constructed (d : TypeDecls) (n : String) : Option String :=
  if (d.structs.lookup n).isSome then some n
  else (d.enums.find? fun (_, vs) => vs.any (·.1 == n)).map (·.1)

/-- The index and the type of a field of a declared struct. -/
def TypeDecls.field (d : TypeDecls) : Whitefoot.Ty → String → Option (Nat × Whitefoot.Ty)
  | .named [s], f => (d.structs.lookup s).bind fun fs => fieldAmong fs f
  | _, _ => none

/-- The index and the type of a payload field of a declared enum's variant. -/
def TypeDecls.payloadField (d : TypeDecls) : Whitefoot.Ty → String → String → Option (Nat × Whitefoot.Ty)
  | .named [e], v, f => ((d.enums.lookup e).bind fun vs => vs.lookup v).bind fun fs => fieldAmong fs f
  | _, _, _ => none

/-- The fields of a declared struct, or of the variants of a declared enum, as
declared, each with its type. -/
def TypeDecls.partSteps (d : TypeDecls) : Whitefoot.Ty → List (SStep × Whitefoot.Ty)
  | .named [n] =>
    match d.structs.lookup n, d.enums.lookup n with
    | some fs, _ => fs.map fun (f, ty) => (.field f, ty)
    | none, some vs => vs.flatMap fun (v, fs) => fs.map fun (f, ty) => (.payload v f, ty)
    | none, none => []
  | _ => []

/-- Whether a type is an equality type [OP-16]: an integer type, `Bool`, `unit`,
an array of integers or of such a declared type, or a declared struct or enum
whose parts all are. `fuel` bounds the nesting. -/
def TypeDecls.equality (d : TypeDecls) : Nat → Whitefoot.Ty → Bool
  | _, .int _ | _, .bool | _, .unit | _, .array .. => true
  | fuel + 1, .named ["Array", e, _] => d.equality fuel (.named [e])
  | fuel + 1, .named [n] =>
    ((d.structs.lookup n).isSome || (d.enums.lookup n).isSome) &&
      (d.partSteps (.named [n])).all fun (_, ty) => d.equality fuel ty
  | _, _ => false

/-- A type by the names that write it, which a type made of it begins or ends
with: an integer type by its own, an array of integers as `Array`, its element
and its length. A reference type and `Bool` have none here. -/
def typeNames : Whitefoot.Ty → Option (List String)
  | .int t => (intTyNames.find? (·.2 == t)).map fun (n, _) => [n]
  | .array t n => (intTyNames.find? (·.2 == t)).map fun (e, _) => ["Array", e, toString n]
  | .named ("&" :: _) => none
  | .named p => some p
  | _ => none

/-- The type `typeNames` names so. -/
def namedType : List String → Whitefoot.Ty
  | ["Array", e, n] =>
    match List.lookup e intTyNames, n.toNat? with
    | some t, some n => .array t n
    | _, _ => .named ["Array", e, n]
  | [n] => ((List.lookup n intTyNames).map Whitefoot.Ty.int).getD (.named [n])
  | p => .named p

/-- The type of a run of elements of a type, which the fragment's types do not
have: what a reference `&[T]` refers to [REF-4]. No type's name is `[]`. -/
def runTy (t : Whitefoot.Ty) : Whitefoot.Ty := .named ("[]" :: (typeNames t).getD [])

/-- The element type of a run's type. -/
def runElement : Whitefoot.Ty → Option Whitefoot.Ty
  | .named ("[]" :: e :: p) => some (namedType (e :: p))
  | _ => none

/-- The type of `n` elements of a type: the fragment's own where they are
integers, and elsewhere one named by the length and the element's names. -/
def arrayTy (t : Whitefoot.Ty) (n : Nat) : Option Whitefoot.Ty :=
  match t with
  | .int e => some (.array e n)
  | t => (typeNames t).map fun p => .named ("Array" :: toString n :: p)

/-- The length and the element type of an array that `arrayTy` names. -/
def namedArray : Whitefoot.Ty → Option (Nat × Whitefoot.Ty)
  | .named ("Array" :: n :: e :: p) => n.toNat?.map fun n => (n, namedType (e :: p))
  | _ => none

/-- The element type of a type a subscript selects in: an array's or a run's. -/
def elementTy : Whitefoot.Ty → Option Whitefoot.Ty
  | .array t _ => some (.int t)
  | ty => (runElement ty).or ((namedArray ty).map (·.2))

/-- The state's type of the object a handle's type names [SHARE-1]:
`Shared<T>` or `SharedRead<T>` of an integer type or a declared type `T`,
whose own type is its name and `T`'s. -/
def sharedState : Whitefoot.Ty → Option Whitefoot.Ty
  | .named ["Shared", e] | .named ["SharedRead", e] => some (if e == "Bool" then .bool else namedType [e])
  | _ => none

/-- The type of a reference to a value of a type, which the fragment's types
do not have: the referent's name after `&`, which begins no type's name. -/
def refTy (t : Whitefoot.Ty) : Option Whitefoot.Ty := (typeNames t).map fun p => .named ("&" :: p)

/-- The type of the value a reference type's references refer to. -/
def referentTy : Whitefoot.Ty → Option Whitefoot.Ty
  | .named ("&" :: p) => some (namedType p)
  | _ => none

/-- What the fragment's types and a source's own struct and enum types give
the relation language. -/
def fragmentSettingOf (d : TypeDecls) : RelSetting where
  Ty := Whitefoot.Ty
  sameTy a b := a == b
  named x :=
    if x == "bool" then some .bool
    else (List.lookup x intTyNames).map Whitefoot.Ty.int
  int := oldInt
  isInteger
    | .int _ => true
    | _ => false
  unsigned
    | .int t => !t.signed
    | _ => false
  isEquality := d.equality 16
  variants
    | .bool => (Inventory.of []).variantNames Kernel.Ty.bool
    | .named [e] => (d.enums.lookup e).map fun vs => vs.map (·.1)
    | _ => none
  field := d.field
  payloadField := d.payloadField
  accessible _ _ := true
  referent := referentTy
  element := elementTy
  slotsPath ty := if (runElement ty).isSome then [] else [Layout.slots]
  slot
    | .array _ n, _, z =>
      if decide (0 ≤ z) && decide (z < (n : Int)) then some z.toNat else none
    | ty, w, z =>
      let count := ((namedArray ty).map (·.1)).or ((runElement ty).map fun _ => w.partCount)
      if count.any fun n => decide (0 ≤ z) && decide (z.toNat < n) then some z.toNat else none
  hasMeasure ty m := (elementTy ty).isSome && m == "len"
  measure
    | .array _ n, "len", _ => some (n : Int)
    | ty, "len", w =>
      (((namedArray ty).map (·.1)).or ((runElement ty).map fun _ => w.partCount)).map Int.ofNat
    | _, _, _ => none
  History := Unit
  refValid _ _ := true
  rowType _ _ _ := none
  rowTotal _ _ := false
  rowQuery _ := false
  rowValue _ _ _ _ := none
  constant _ := none
  Carried := Nat
  carries ty := (List.range d.invariants.length).filter fun k => (d.invariants[k]?).any (·.1 == ty)

/-- The setting of the fragment's cases, which declare no struct or enum. -/
abbrev fragmentSetting : RelSetting := fragmentSettingOf {}

/-- The type a `type` node names: an integer type, `unit`, `Bool`,
`Array<T, N>`, `Shared<T>`, `SharedRead<T>`, or another type by its path.
The number bounds the nesting of arrays. -/
def tyOfNodeIn (depth : Nat) (n : Tree) : Whitefoot.Ty :=
  match n.kids with
  | [.leaf t] =>
    match List.lookup t.text intTyNames with
    | some it => .int it
    | none => if t.text == "unit" then .unit else if t.text == "Bool" then .bool else .named [t.text]
  | [.leaf t, ta] =>
    match t.text, ta.kids.filter (·.prod == "targ") with
    | "Array", [e, c] =>
      let element := match depth with
        | 0 => none
        | depth + 1 => (e.kids.find? (·.prod == "type")).map (tyOfNodeIn depth)
      match element, (RelRead.text c).toNat? with
      | some e, some k => (arrayTy e k).getD (.named [t.text])
      | _, _ => .named [t.text]
    | "Shared", [e] | "SharedRead", [e] => .named [t.text, RelRead.text e]
    | _, _ => .named [t.text]
  | _ => .named ((RelRead.text n).splitOn "::")

/-- The type a `type` node names, of arrays nested at most eight deep. -/
def tyOfNode (n : Tree) : Whitefoot.Ty := tyOfNodeIn 8 n

/-- The type of the first `type` among a node's children. -/
def typeAmong (kids : List Tree) : Option Whitefoot.Ty :=
  (kids.find? fun k => k.prod == "type" || k.prod == "rtype").map fun k =>
    if k.prod == "rtype" then ((k.kids.find? (·.prod == "type")).map tyOfNode).getD (tyOfNode k) else tyOfNode k

/-- The results a `fn_decl` node declares, with their types. -/
def resultTys (decl : Tree) : List (String × Whitefoot.Ty) :=
  (decl.kids.filter (·.prod == "result_binding")).filterMap fun r =>
    match r.kids with
    | .leaf x :: rest => (typeAmong rest).map (x.text, ·)
    | _ => none

/-- The type of the value a call of the function `name` gives, whose results
are `results`: its one result's type; for a list, a struct type of the
fragment's own, named after the function in parentheses, which begin no
type's name, with the results as its fields at their ordinals (`packResults`). -/
def callTy (name : String) : List (String × Whitefoot.Ty) → Option Whitefoot.Ty
  | [] => none
  | [(_, ty)] => some ty
  | _ => some (.named [s!"({name})"])

/-- The struct and enum types a tree's items declare, the struct type of each
result list (`callTy`), and what its functions write and read. -/
def typeDeclsOf (tree : Tree) : TypeDecls :=
  let decls := tree.kids.filterMap fun item => (item.kids.filter (·.prod != "")).head?
  let fields := fun (kids : List Tree) (prod : String) =>
    (kids.filter (·.prod == prod)).filterMap fun n =>
      match fieldName n, typeAmong n.kids with
      | some f, some ty => some (f, ty)
      | _, _ => none
  let structs := (decls.filter (·.prod == "struct_decl")).map fun s => (typeName s.kids, fields s.kids "field")
  -- The names on a path that goes through declared fields alone.
  let rec fieldSteps : List String → Option (List String)
    | [")"] => some []
    | "." :: f :: rest => if structs.any (·.2.any (·.1 == f)) then (fieldSteps rest).map (f :: ·) else none
    | _ => none
  let whole := fun (rest : List String) => (fieldSteps rest).getD []
  -- `len`, where no field has that name, is the measure of the place before it.
  let measured := fun (rest : List String) =>
    let before := rest.take (rest.length - 3)
    if rest.drop before.length == [".", "len", ")"] && !structs.any (·.2.any (·.1 == "len")) then
      match fieldSteps (before ++ [")"]) with
      | some fs => (fs, some "len")
      | none => ([], none)
    else (whole rest, none)
  let effects := fun (kind : String) => (decls.filter (·.prod == "fn_decl")).map fun f =>
    ((readFn f).name, (((f.kids.find? (·.prod == "effects")).toList.flatMap Tree.kids).filterMap fun e =>
      match e.prod, e.tokens.map (·.text) with
      | "effect", k :: _ :: x :: rest => if k == kind then some (x, rest) else none
      | _, _ => none))
  { structs := structs ++ (decls.filter (·.prod == "fn_decl")).filterMap fun f =>
      match resultTys f with
      | fs@(_ :: _ :: _) => some (s!"({(readFn f).name})", (readFn f).results.zip (fs.map (·.2)))
      | _ => none,
    enums := (decls.filter (·.prod == "enum_decl")).map fun e =>
      (typeName e.kids, (e.kids.filter (·.prod == "variant")).map fun v =>
        (typeName v.kids, match v.kids.find? (·.prod == "vfield_list") with
          | some fl => fields fl.kids "vfield"
          | none => [])),
    writes := (effects "writes").map fun (f, es) => (f, (es.map fun (x, rest) => (x, whole rest)).eraseDups),
    reads := (effects "reads").map fun (f, es) => (f, (es.map fun (x, rest) => (x, measured rest)).eraseDups) }

/-- The parameters a `fn_decl` node declares, with their types; a reference
to a run by the run's type, and one to a type `refTy` has no
reference type of by the name of no type. -/
def paramTys (decl : Tree) : List (String × Whitefoot.Ty) :=
  match decl.kids.find? (·.prod == "param_list") with
  | some pl =>
    (pl.kids.filter (·.prod == "param")).filterMap fun p =>
      match p.kids with
      | .leaf x :: rest =>
        let referent := typeAmong rest
        let referent :=
          if hasLeaf rest "[" then referent.bind fun t => (typeNames t).map fun _ => runTy t else referent
        if hasLeaf rest "&" then some (x.text, (referent.bind refTy).getD (.named ["reference"]))
        else (typeAmong rest).map (x.text, ·)
      | _ => none
  | none => []

/-- The type a place step selects from a type: an element, a field, a
payload field, a reference's referent, a run of elements, or the length of an
array or a run [MSR-1]. -/
def stepTy (d : TypeDecls) (t : Whitefoot.Ty) (s : Tree) : Option Whitefoot.Ty :=
  match t, s.kids with
  | _, [.leaf o, .leaf f] =>
    if o.text != "." then none
    else match d.field t f.text with
      | some (_, ty) => some ty
      | none => if (elementTy t).isSome && f.text == "len" then some (oldInt 64 false) else none
  | _, [.leaf o, .leaf v, .leaf _, .leaf f] =>
    if o.text == "." then (d.payloadField t v.text f.text).map (·.2) else none
  | _, [.leaf o] => if o.text == "^" then referentTy t else none
  | t, .leaf o :: more =>
    if o.text == "[" then (elementTy t).map fun e => if hasNode more "range_tail" then runTy e else e else none
  | _, _ => none

/-- The type of an atom, given the types of the bindings in scope by source
name: a literal's suffix type, or a binding's type through its steps, read,
moved or borrowed. -/
def atomTy (env : List (String × Whitefoot.Ty)) (a : Tree) (d : TypeDecls := {}) : Option Whitefoot.Ty :=
  let placeTy := fun (p : Tree) =>
    match p.kids with
    | .node "pbase" [.leaf x] :: steps =>
      steps.foldl (fun ty s => ty.bind fun t => stepTy d t s) (List.lookup x.text env)
    | _ => none
  match a.kids with
  | [.leaf t] =>
    match literalValue t with
    | .ok (.int bits signed _) => (oldIntTy? bits signed).map Whitefoot.Ty.int
    | .ok .unit => some .unit
    | _ => none
  | [.node "borrow_expr" [_, p]] => (placeTy p).bind refTy
  | [.leaf _, p] | [p] => placeTy p
  | _ => none

/-- The type of an initializer's expression, as the provisional parameters
compute its value: a comparison or a `defined` row gives `Bool`, any other
infix operation its left operand's type; a call its function's result or
result list (`callTy`), the exchange `unit`, the variants `True` and `False` `Bool`, a construction of a declared
type that type, `exit_status` an exit status, `array_filled::<T, N>` an array,
`shared_new::<T>` and `shared_share::<T>` a handle, and a row of the operation table the
Result type part L5's row gives at its written type arguments and operand
types. -/
def exprTy (src : Source) (results : List (String × Whitefoot.Ty)) (env : List (String × Whitefoot.Ty))
    (e : Tree) (d : TypeDecls := {}) : Option Whitefoot.Ty :=
  match e.kids with
  | [a, t] =>
    match t.prod, t.kids with
    | "infix_tail", [op, _] =>
      if op.prod == "compare_op" || (RelRead.text op).endsWith "defined" then some .bool else atomTy env a d
    | _, _ => none
  | [k] =>
    if k.prod == "atom" then atomTy env k d
    else if k.prod == "truth_apply" then some .bool
    else if k.prod == "call" then
      match k.kids.find? (·.prod == "callee") with
      | some c =>
        let path := calleePath (RelRead.fuelOf c) c
        if path == ["shared_new"] || path == ["shared_share"] then
          match callTargs k.kids with
          | [t] => some (.named ["Shared", t])
          | _ => none
        else
        match callee src path with
        | .function name => List.lookup name results
        | .construction _ _ =>
          if path == ["True"] || path == ["False"] then some .bool
          else
            -- A path of two names writes the variant's enum itself [TYPE-6].
            let named := match path with
              | [e, _] => if (d.enums.lookup e).isSome then some e else path.getLast?.bind d.constructed
              | _ => path.getLast?.bind d.constructed
            named.map fun n => .named [n]
        | .operation "std::process::exit_status" => some (.named ["std", "process", "ExitStatus"])
        | .operation "array_filled" =>
          match callTargs k.kids, callArgs k.kids with
          | [t, n], [(_, v)] =>
            match List.lookup t intTyNames, n.toNat? with
            | some it, some m => some (.array it m)
            -- Any other element type is the written value's.
            | none, some m => (atomTy env v d).bind (arrayTy · m)
            | _, _ => none
          | _, _ => none
        | .exchange => some .unit
        | .operation row =>
          match (callTargs k.kids).mapM numTyNamed?,
              (callArgs k.kids).mapM (fun (_, a) => (atomTy env a d).bind kernelTy?) with
          | some targs, some tys => (opRowType (Inventory.of []) [] row targs tys).bind oldTy?
          | _, _ => none
        | _ => none
      | none => none
    else none
  | _ => none

/-- A function of a case: its source function, its `fn_decl` node, its
parameters and results with their types, and the type of each binding its
statements bind, by binder name, onto its parameters'. -/
structure FnInfo where
  fn : SourceFn
  decl : Tree
  params : List (String × Whitefoot.Ty)
  results : List (String × Whitefoot.Ty)
  tys : List (String × Whitefoot.Ty)

/-- The types of the bindings in scope at a position, by source name, newest
first. -/
def FnInfo.scopeTys (fi : FnInfo) (pos : SPos) : List (String × Whitefoot.Ty) :=
  (scopeAt fi.fn pos).filterMap fun (x, b) => (List.lookup b fi.tys).map (x, ·)

/-- Each function of a source, from the `fn_decl` nodes of its tree. -/
def fnInfos (tree : Tree) (src : Source) (d : TypeDecls := {}) : List FnInfo :=
  let decls := (tree.kids.filterMap fun item => (item.kids.filter (·.prod != "")).head?).filter
    (·.prod == "fn_decl")
  let lists : List (String × List (String × Whitefoot.Ty)) := decls.map fun decl => ((readFn decl).name, resultTys decl)
  let results : List (String × Whitefoot.Ty) := lists.filterMap fun (f, rs) => (callTy f rs).map (f, ·)
  decls.map fun decl =>
    let f := readFn decl
    let params := paramTys decl
    let depth := (f.body.map (·.tokens.length)).sum + 1
    let tys := (positionsIn depth f.body []).foldl (init := params) fun acc pos =>
      match stmtAt f.body pos with
      | some s0 =>
        let s := s0.stmt
        let env := (scopeAt f pos).filterMap fun (n, b) => (List.lookup b acc).map (n, ·)
        if (formOf s).any (·.2 == "destructure") then
          -- A destructuring's binder has the type of the field it names.
          match s.kids with
          | _ :: .leaf t :: _ =>
            ((s.kids.filter (·.prod == "fieldbind_list")).flatMap Tree.kids).filterMap (fun fb =>
              match fb.kids with
              | [.leaf fld, _, .leaf b] => (d.field (.named [t.text]) fld.text).map fun (_, ty) => (binderName b.text pos, ty)
              | _ => none) ++ acc
          | _ => acc
        else if s.prod == "give_stmt" then
          -- A delivery gives its value initializer's binding its type [GIVE-2].
          match enclosingInit f.body pos, (s.kids.find? (·.prod == "expr")).bind (exprTy src results env · d) with
          | some (q, x), some ty => if (List.lookup (binderName x q) acc).isSome then acc else (binderName x q, ty) :: acc
          | _, _ => acc
        else if (formOf s).any (·.2 == "tuple") then
          -- A result list's names have the callee's result types by position.
          let path? := ((s.kids.find? (·.prod == "call")).bind fun c => c.kids.find? (·.prod == "callee")).map fun c =>
            calleePath (RelRead.fuelOf c) c
          match path?.map (callee src) with
          | some (.function g) =>
            ((bindsAfter s).zip ((lists.lookup g).getD [])).map (fun (x, _, ty) => (binderName x pos, ty)) ++ acc
          | _ => acc
        else if let some e := propagated? s then
          -- A propagation's name has the type of the success's payload [ERR-3].
          match s.kids, (exprTy src results env e d).bind fun ty => d.payloadField ty "Ok" "value" with
          | _ :: .leaf x :: _, some (_, ty) => (binderName x.text pos, ty) :: acc
          | _, _ => acc
        else if s.prod == "let_stmt" && (valueForm? s).isNone then
          match s.kids with
          | _ :: .leaf x :: _ =>
            let e? := (s.kids.find? (·.prod == "ordinary_let_rhs")).bind fun r => r.kids.find? (·.prod == "expr")
            match e?.bind (exprTy src results env · d) with
            | some ty => (binderName x.text pos, ty) :: acc
            | none => acc
          | _ => acc
        else if ["match_stmt", "value_match"].contains ((valueForm? s).getD s).prod then
          -- An arm's binder has its payload field's type, or is a reference
          -- to it where the scrutinee is one or is read through one [OWN-13].
          let e? := ((valueForm? s).getD s).kids.find? (·.prod == "expr")
          let through := (e?.bind scrutineeThrough?).isSome
          match e?.bind fun e => exprTy src results env (dispatchedExpr e) d with
          | some ty =>
            ((armsOf s).zipIdx.flatMap fun (a, k) =>
              (armBinders a).filterMap fun (fld, b) =>
                ((firstLeaf? a.kids).bind fun v => d.payloadField ty v.text fld).bind fun (_, t) =>
                  (if through then refTy t else some t).map (binderName b (pos ++ [k]), ·)) ++ acc
          | none => acc
        else if s.prod == "for_stmt" then
          (bindsIn s 0).map (fun x => (binderName x (pos ++ [0]), Whitefoot.Ty.int .u64)) ++ acc
        else if s.prod == "atomic_stmt" then
          -- Each binding of an atomic statement refers to its handle's state [SHARE-2].
          (atomicTargets s).filterMap (fun (x, target) =>
            (((atomTy env (.node "atom" [target]) d).bind sharedState).bind refTy).map
              (binderName x (pos ++ [0]), ·)) ++ acc
        else acc
      | none => acc
    { fn := f, decl, params, results := resultTys decl, tys }

/-- The byte at which a node begins. -/
def startOf (t : Tree) : Option Nat := t.tokens.head?.map (·.start)

/-- What `at?` finds first among the statements of a source's functions, given
the source's declared types, its functions, the function and the statement's
position. -/
def amongStatements {α : Type} (src : Source)
    (at? : TypeDecls → List FnInfo → FnInfo → SPos → Tree → Option α) : Option α :=
  let tree : Tree := .node "program" (src.decls.map fun d => .node "item" [d])
  let d := typeDeclsOf tree
  let fis := fnInfos tree src d
  fis.findSome? fun fi =>
    let depth := (fi.fn.body.map (·.tokens.length)).sum + 1
    (positionsIn depth fi.fn.body []).findSome? fun pos => (stmtAt fi.fn.body pos).bind (at? d fis fi pos)

/-- The type of the place a source's step is taken of. A source's steps are
told apart by the byte each begins at. -/
def stepBase (src : Source) (step : Tree) : Option (TypeDecls × Whitefoot.Ty) :=
  amongStatements src fun d _ fi pos s =>
    (ownNodes true (s.tokens.length * 4 + 8) s).findSome? fun p => do
      guard (p.prod == "place")
      let i ← p.kids.findIdx? (startOf · == startOf step)
      guard (0 < i)
      -- An atomic statement's guard reads the bindings of its targets [SHARE-2].
      let bound := (atomicTargets s.stmt).filterMap fun (x, _) =>
        (List.lookup (binderName x (pos ++ [0])) fi.tys).map (x, ·)
      return (d, ← atomTy (bound ++ fi.scopeTys pos) (.node "atom" [.node "place" (p.kids.take i)]) d)

/-- How the measure a place's step names is read [TYPE-12, OP-15], from the
type of the place the step is taken of. The array stores its type's length
at the length word. A run counts its elements. -/
def measureIn (src : Source) (step : Tree) : Option MeasureRead := do
  match (← stepBase src step).2 with
  | .array _ _ => some (.word [Layout.len])
  | ty => ((namedArray ty).map fun _ => .word [Layout.len]).or ((runElement ty).map fun _ => .elements)

/-- The path step of a field or payload field, by the type of the place it is
taken of. -/
def stepIn (src : Source) (step : Tree) : Option Nat := do
  let (d, ty) ← stepBase src step
  match step.kids with
  | [.leaf _, .leaf f] => (d.field ty f.text).map (·.1)
  | [.leaf _, .leaf v, .leaf _, .leaf f] => (d.payloadField ty v.text f.text).map (·.1)
  | _ => none

/-- The tag and the fields of the variant an arm names, in the enum its
scrutinee has: one the source declares, or else the prelude's. Where the
scrutinee has no type here, a variant some enum of the source has too gets no
answer. A source's arms are told apart by the byte each begins at. -/
def armIn (src : Source) (arm : Tree) : Option (Nat × List String) := do
  let v ← firstLeaf? arm.kids
  let among := fun (vs : List (String × List (String × Whitefoot.Ty))) =>
    vs.zipIdx.findSome? fun ((w, fs), i) => if w == v.text then some (i, fs.map (·.1)) else none
  amongStatements src fun d fis fi pos s => do
    guard ((armsOf s).any (startOf · == startOf arm))
    let e ← ((valueForm? s.stmt).getD s.stmt).kids.find? (·.prod == "expr")
    let results := fis.filterMap fun g => (callTy g.fn.name g.results).map (g.fn.name, ·)
    let ty := exprTy src results (fi.scopeTys pos) (dispatchedExpr e) d
    let declared := ty.bind fun
      | .named [n] => d.enums.lookup n
      | _ => none
    match declared with
    | some vs => among vs
    | none =>
      guard (ty.isSome || !d.enums.any fun (_, vs) => (among vs).isSome)
      preludeVariant v.text

/-- The provisional parameters. A field, a payload field and an arm's variant
are found by the type of what they are taken of. -/
def params : RowParams where
  operation := operation
  callee := callee
  release := fun _ _ _ => []
  -- What an assignment's target holds waits for the reading of #762. No type
  -- of these cases holds a handle, so the value an assignment displaces is
  -- overwritten here.
  displaced := fun _ _ _ => some .vacant
  copyResult := copyResult
  -- No type of these cases holds a handle, so nothing in what is left ends one.
  remaining := fun _ act ended => some (ended.map fun r => (Place.binding act r, fun _ => []))
  step := stepIn
  arm := armIn
  -- The fragment uses only direct offsets into array storage.
  subscript := fun _ _ => some directSubscript
  outcome := outcome
  constant := integerConst

/-- The code of a source under the provisional parameters. -/
def codeOf (src : Source) : SourceCode := { source := src, params }

/-- The provisional parameters with the measures of the fragment's types. -/
def measuring : RowParams :=
  { params with measure := fun src s => if s.tokens.any (·.text == "len") then measureIn src s else none }

/-- A relation of a case, where it is written: its function, the place, the
position of its loop or its invariant statement (the body for a contract
clause), its name or number there, and what it states as part L7's tree,
none where `RelRead` reads no tree from it. -/
structure Written where
  fn : FnInfo
  place : PlaceKind
  pos : SPos
  name : String
  stated : Option Stated

/-- The text that names a written relation in a report. -/
def Written.key (w : Written) : String :=
  let kind := match w.place with
    | .requirement => "requires"
    | .postcondition => "ensures"
    | .headerInvariant => "loop header invariant"
    | .localInvariant => "invariant statement"
    | .typeInvariant => "type invariant"
  s!"{w.fn.fn.name}: {kind} {w.name}" ++ (if w.pos.isEmpty then "" else s!" at {w.pos}")

/-- The name a header invariant has. -/
def headerName : HeaderInvariant → String
  | .rel x _ => x
  | .range c => c.name

/-- What a header invariant states. -/
def headerStated : HeaderInvariant → Stated
  | .rel _ r => .rel r
  | .range c => .range c

/-- Every relation a function writes: its requirements and postconditions,
each with the block's definitions substituted [REL-1], a routed postcondition
reading as none, then its loop header invariants and its invariant
statements in source order. -/
def fnRelations (fi : FnInfo) : List Written :=
  let contract : List Written :=
    match fi.decl.kids.find? (·.prod == "contract_block") with
    | none => []
    | some cb =>
      match RelRead.contractBlock cb with
      | none => [({ fn := fi, place := .requirement, pos := [], name := "block", stated := none } : Written)]
      | some b =>
        (b.requires.zipIdx.map fun (s, i) =>
            ({ fn := fi, place := .requirement, pos := [], name := toString i,
               stated := some (s.expand b.defines) } : Written)) ++
          (b.ensures.zipIdx.map fun (e, i) =>
            ({ fn := fi, place := .postcondition, pos := [], name := toString i,
               stated := if e.route.isSome then none else some (e.body.expand b.defines) } : Written))
  let depth := (fi.fn.body.map (·.tokens.length)).sum + 1
  let body : List Written := (positionsIn depth fi.fn.body []).flatMap fun pos =>
    match stmtAt fi.fn.body pos with
    | some s0 =>
      let s := s0.stmt
      if s.prod == "loop_stmt" || s.prod == "for_stmt" then
        (s.kids.filter (·.prod == "header_invariant")).zipIdx.map fun (h, i) =>
          match RelRead.headerInvariant h with
          | some hi =>
            ({ fn := fi, place := .headerInvariant, pos, name := headerName hi, stated := some (headerStated hi) } : Written)
          | none => ({ fn := fi, place := .headerInvariant, pos, name := toString i, stated := none } : Written)
      else if s.prod == "invariant_stmt" then
        match RelRead.localInvariant s with
        | some li => [({ fn := fi, place := .localInvariant, pos, name := li.name, stated := some (.rel li.rel) } : Written)]
        | none => [({ fn := fi, place := .localInvariant, pos, name := "?", stated := none } : Written)]
      else []
    | none => []
  contract ++ body

/-- What a written relation reads at its place: a requirement or a
postcondition its function's parameters and results; a loop header
invariant or an invariant statement the bindings live there, the
parameters among them apart, a counted loop's binder as its own. A name is a
parameter where no binding in scope declares it again. -/
def Written.ctx (w : Written) : PlaceCtx fragmentSetting :=
  match w.place with
  | .requirement | .postcondition => { params := w.fn.params, results := w.fn.results }
  | _ =>
    let binders := scopeAt w.fn.fn w.pos
    let isParam := fun (b : String × Whitefoot.Ty) =>
      List.lookup b.1 binders == some b.1 && w.fn.fn.params.contains b.1
    let scope := w.fn.scopeTys w.pos
    let counted : Option (String × Whitefoot.Ty) :=
      match stmtAt w.fn.fn.body w.pos with
      | some s =>
        if s.stmt.prod == "for_stmt" then ((bindsIn s 0).head?).map (·, Whitefoot.Ty.int .u64) else none
      | none => none
    { params := scope.filter isParam, live := scope.filter (!isParam ·), counted,
      pending := pendingAt w.fn.fn w.pos }

/-- The type of a root a written relation may read, its bound variables
apart. -/
def Written.rootTy (w : Written) (x : String) : Option Whitefoot.Ty :=
  let c := w.ctx
  ((c.params ++ c.results ++ c.live ++ c.counted.toList).find? (·.1 == x)).map (·.2)

/-- What a written relation states, with its measures read at its place. -/
def Written.resolved (w : Written) : Option Stated :=
  w.stated.map (Stated.measures fragmentSetting w.rootTy)

/-- Whether a written relation is formed at its place [REL-5], and the
failure if not. -/
def Written.formation (w : Written) : Except String Unit :=
  match w.resolved with
  | none => .error "no relation of part L7 is read from it"
  | some st =>
    match statedFailure fragmentSetting w.ctx w.place st with
    | none => .ok ()
    | some e => .error s!"condition {e.condition}: {e.form}"

end Fixture
