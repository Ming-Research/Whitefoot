import Whitefoot.ArrayRows
import Whitefoot.Constants
import Whitefoot.OpTable
import Whitefoot.Rows

/-!
# Provisional parameters for the construct table's rows

`Whitefoot/Rows.lean` runs the construct table's rows with what parts L4, L5,
L6 and L13 give as parameters (`Kernel.RowParams`). Part L5 gives its operations
(`tableOperation`); until parts L4, L6 and L13 give theirs, `params` here
stands in for them, so that the machine runs the conformance cases of the older
model's fragment through the front end and the rows of part L2 (`Runs.lean`).
It computes every operation of the table by part L5's rows, resolves a callee
by the aliases and functions of the source, the prelude's variants and the few
host and prelude functions those cases call, releases only what is left of a
binding a part moves out of, gives a field
its declared index, reads a propagated `Result`'s variant `Ok` as its success
[ERR-3] and takes the source's integer consts from part L3's evaluation
[CONST-2]. These fixture parameters stand in until those parts give the model
its own parameters.
-/

namespace Fixture

open Kernel

/-- The value of `std::process::ExitStatus` reporting a code. -/
def statusV (c : Int) : Owned := Owned.agg false 0 (.full (.int 8 false c) .nil)

/-- The code an exit status reports. -/
def statusOf : Held → Option Int
  | .owned (.agg _ _ (.full (.int _ _ c) .nil)) => some c
  | _ => none

/-- The provisional operation rows: the host function `exit_status` and the
prelude function `array_filled`, the model's stand-in
(`arrayFilledRow`, `Whitefoot/ArrayRows.lean`); every operation of the table is part L5's
(`tableOperation`). -/
def operation (row : String) (targs : List String) (xs : List Owned) : Except String Owned :=
  match row, targs, xs with
  | "std::process::exit_status", [], [.int 8 false c] => .ok (statusV c)
  | "array_filled", [t, n], [.int bits signed v] => arrayFilledRow [t, n] [.int bits signed v]
  | _, _, _ => tableOperation row targs xs

/-- Whether a name spells a value row of the operation table. -/
def isTableRow (n : String) : Bool :=
  match OpFamily.ofSpelling? n with
  | some (.op _) => true
  | _ => false

/-- The provisional resolution of a callee: a struct of the source, or a
variant of an enum of the source, named alone or after its enum; a function
of the source, after its aliases; the prelude's enum variants; the host function `exit_status`;
the prelude functions `array_filled` and `swap`; and any other name that
spells a value row of the operation table. -/
def callee (src : Source) (path : List String) : Callee :=
  let variant : List (String × List String) → String → Option Callee := fun vs v =>
    ((List.range vs.length).zip vs).find? (·.2.1 == v) |>.map fun (i, _, fs) => Callee.construction i fs
  let named : String → Callee := fun n =>
    if (src.fn? n).isSome then Callee.function n
    else if let some c := Prelude.constructor? n then
      .construction c.tag (c.variant.fields.map (·.name))
    else if n == "array_filled" then .operation "array_filled"
    else if n == "swap" && (Prelude.signature n).isSome then .exchange
    else if isTableRow n then .operation n
    else .unresolved s!"the callee {n} is outside the provisional resolution"
  match src.expand path with
  | [e, v] =>
    match src.enums.find? (·.1 == e) with
    | some (_, vs) => (variant vs v).getD (.unresolved s!"the enum {e} has no variant {v}")
    | none => .unresolved s!"the callee {e}::{v} is outside the provisional resolution"
  | [n] =>
    match src.structs.find? (·.1 == n), src.enums.findSome? (fun (_, vs) => variant vs n) with
    | some (_, fs), _ => .construction 0 fs
    | none, some c => c
    | none, none => named n
  | ["std", "process", "exit_status"] => .operation "std::process::exit_status"
  | p => .unresolved s!"the callee {"::".intercalate p} is outside the provisional resolution"

/-- Part L6 reads the prelude's `Result` tags on a propagation [ERR-3]. -/
def outcome (_ : Source) (v : Owned) : Except String (Bool × Owned) :=
  forwardOutcome Prelude.okTag Prelude.errTag v

/-- The path step of a field or a payload field: its index among the declared
fields. The rows give no type at a step, so a name declared at two indices
has none. -/
def declaredStep (src : Source) (s : FieldStep) : Option Nat :=
  let found : List Nat := match s with
    | .field f => src.structs.filterMap fun (_, fs) => fs.findIdx? (· == f)
    | .payload v f => src.enums.flatMap fun (_, vs) =>
        vs.filterMap fun (w, fs) => if w == v then fs.findIdx? (· == f) else none
  match found.eraseDups with
  | [i] => some i
  | _ => none

/-- The const items a source declares of an integer type, each written as a
literal or as the name of another const [CONST-2]. -/
def integerConsts (src : Source) : List ConstItem :=
  (src.decls.filter (·.prod == "const_decl")).filterMap fun d =>
    match d.kids with
    | [_, .leaf x, _, ty, _, .node "cvalue" [.leaf v], _] =>
      (intSuffixes.find? (·.1 == String.join (ty.tokens.map (·.text)))).bind fun (_, bits, signed) =>
        let value : Option CValue := match literalValue v with
          | .ok (.int b s z) => some (.num z (.int b s))
          | .ok _ => none
          | .error _ => if v.shape == .lower then some (.ident v.text) else none
        value.map fun value => ({ name := x.text, ty := .int bits signed, value } : ConstItem)
    | _ => none

/-- The value of an integer const of the source, as part L3 evaluates it. -/
def integerConst (src : Source) (x : String) : Option Owned :=
  ((evalConsts (Inventory.of []) [] (integerConsts src)).find? (·.1 == x)).map (·.2.2)

/-- Whether a declared result is taken back by a read: by the spelling of its
type, for the primitive types. A value of any other type is consumed, which
differs from a read only in what its hidden binding holds afterwards. -/
def copyResult (g : SourceFn) (i : Nat) : Option Bool :=
  (g.resultTypes[i]?).map fun t => t == "unit" || t == "Bool" || intSuffixes.any (·.1 == t)

/-- The provisional parameters. -/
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
  step := declaredStep
  -- The fragment uses only direct offsets into array storage.
  subscript := fun _ _ => some directSubscript
  outcome := outcome
  constant := integerConst

/-- The code of a source under the provisional parameters. -/
def codeOf (src : Source) : SourceCode := { source := src, params }

end Fixture
