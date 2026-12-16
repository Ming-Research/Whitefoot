import Whitefoot

/-!
# Provisional parameters for the construct table's rows

`Whitefoot/Rows.lean` runs the construct table's rows with what parts L4, L5,
L6 and L13 give as parameters (`Kernel.Params`). Part L5 gives its operations
(`tableOperation`); until parts L4, L6 and L13 give theirs, `params` here
stands in for them, so that the machine runs the conformance cases of the older
model's fragment through the front end and the rows of part L2 (`Runs.lean`).
It computes every operation of the table by part L5's rows, resolves a callee
by the aliases and functions of the source, the prelude's `Bool` and the few
host and prelude functions those cases call, releases nothing, gives no field
a path step and reads a propagated `Result`'s variant `Ok` as its success
[ERR-3]. None of this is
a definition of the specification; it lives outside the library `Whitefoot`
and goes when those parts give the parameters.
-/

namespace Fixture

open Kernel

/-- The value of `std::process::ExitStatus` reporting a code. -/
def statusV (c : Int) : Owned := Owned.agg false 0 (.full (.int 8 false c) .nil)

/-- The code an exit status reports. -/
def statusOf : Held → Option Int
  | .owned (.agg _ _ (.full (.int _ _ c) .nil)) => some c
  | _ => none

/-- The width and signedness an integer type's name spells. -/
def intWidth? (name : String) : Option (Nat × Bool) :=
  (intSuffixes.find? (·.1 == name)).map (·.2)

/-- The provisional operation rows: the host function `exit_status` and the
prelude function `array_filled`; every operation of the table is part L5's
(`tableOperation`), its NaN bits the canonical rule's. -/
def operation (row : String) (targs : List String) (xs : List Owned) : Except String Owned :=
  match row, targs, xs with
  | "std::process::exit_status", [], [.int 8 false c] => .ok (statusV c)
  | "array_filled", [t, n], [.int bits signed v] =>
    match intWidth? t, n.toNat? with
    | some (b, s), some count =>
      if b == bits && s == signed then
        .ok (Owned.fullArray (List.replicate count (.int bits signed v)))
      else .error "array_filled's value is not of its element type"
    | _, _ => .error "array_filled's type arguments are outside the provisional rows"
  | _, _, _ => tableOperation NanRule.canonical row targs xs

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

/-- The outcome of a propagated value, part L6's reading (`forwardOutcome`)
with provisional tags: the prelude's `Result` declares `Ok` first and `Err`
second (appendix A), tags 0 and 1, until #762 reads the program through part
L13's record view, where parts L3 and L13 resolve the enum. -/
def outcome (_ : Source) (v : Owned) : Except String (Bool × Owned) :=
  forwardOutcome 0 1 v

/-- The provisional parameters. -/
def params : Params where
  operation := operation
  callee := callee
  release := fun _ _ _ => []
  step := fun _ _ => none
  -- The fragment uses only direct offsets into array storage.
  subscript := fun _ _ => some { reads := false, injective := true, slot := fun _ _ i => i }
  outcome := outcome

/-- The code of a source under the provisional parameters. -/
def codeOf (src : Source) : SourceCode := { source := src, params }

end Fixture
