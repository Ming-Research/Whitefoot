import Whitefoot
import WhitefootProof.Interpreter

/-!
# Provisional parameters for the construct table's rows

`Whitefoot/Rows.lean` runs the construct table's rows with what parts L4, L5
and L13 will give as parameters (`Kernel.Params`). Until those parts exist,
`params` here stands in for them, so that the machine runs the conformance
cases of the older model's fragment through the front end and the rows of
part L2 (`Runs.lean`). It computes integer operations with the older model's
`evalInfix` and `evalOp`, `==` and `!=` by part L3's value equality
(`eqValue`), resolves a callee by the aliases and functions of
the source, the prelude's `Bool` and the few host and prelude functions those
cases call, releases nothing and gives no field a path step. None of this is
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

/-- The older model's integer type of a width and signedness. -/
def intTy? (bits : Nat) (signed : Bool) : Option Whitefoot.IntTy :=
  [Whitefoot.IntTy.i8, .i16, .i32, .i64, .u8, .u16, .u32, .u64].find? fun t =>
    t.bits == bits && t.signed == signed

/-- The width and signedness an integer type's name spells. -/
def intWidth? (name : String) : Option (Nat × Bool) :=
  (intSuffixes.find? (·.1 == name)).map (·.2)

/-- A scalar or `Bool` as the older model's value, for its operations. -/
def toValue : Owned → Option Whitefoot.Value
  | .int bits signed v => (intTy? bits signed).map fun t => Whitefoot.Value.int t v
  | .unit => some .unit
  | .agg false 0 .nil => some (.bool false)
  | .agg false 1 .nil => some (.bool true)
  | _ => none

/-- The older model's value as a machine value. -/
def ofValue : Whitefoot.Value → Owned
  | .int t v => .int t.bits t.signed v
  | .bool b => Owned.bool b
  | .unit => .unit
  | .array t es => Owned.agg false 0 (Parts.ofList (es.map fun e => some (Owned.int t.bits t.signed e)))
  | .status c => statusV c

/-- The older model's infix operation of a spelling. -/
def infixOf (s : String) : Option Whitefoot.InfixOp :=
  let mode : List Char → Option Whitefoot.Mode := fun m =>
    match charsText m with
    | "" => some Whitefoot.Mode.exact
    | "wrap" => some .wrap
    | "defined" => some .defined
    | _ => none
  match s.toList with
  | '+' :: m => (mode m).map fun md => Whitefoot.InfixOp.arith .add md
  | '-' :: m => (mode m).map fun md => Whitefoot.InfixOp.arith .sub md
  | '*' :: m => (mode m).map fun md => Whitefoot.InfixOp.arith .mul md
  | '/' :: m => (mode m).bind fun md => if md == Whitefoot.Mode.wrap then none else some (Whitefoot.InfixOp.divide .div md)
  | '%' :: m => (mode m).bind fun md => if md == Whitefoot.Mode.wrap then none else some (Whitefoot.InfixOp.divide .rem md)
  | ['=', '='] => some (.compare .eq)
  | ['!', '='] => some (.compare .ne)
  | ['<'] => some (.compare .lt)
  | ['<', '='] => some (.compare .le)
  | ['>'] => some (.compare .gt)
  | ['>', '='] => some (.compare .ge)
  | _ => none

/-- The older model's table operation of a name. -/
def tableOpOf : String → Option Whitefoot.TableOp
  | "ineg" => some (.unary .neg .exact)
  | "ineg.wrap" => some (.unary .neg .wrap)
  | "ineg.defined" => some (.unary .neg .defined)
  | "iabs" => some (.unary .abs .exact)
  | "iabs.defined" => some (.unary .abs .defined)
  | "band" => some .band
  | "bor" => some .bor
  | "bxor" => some .bxor
  | "bnot" => some .bnot
  | _ => none

/-- An older model's result as a row's result: outside its domain the step
is not defined. -/
def fromEval (e : Whitefoot.Eval Whitefoot.Value) : Except String Owned :=
  match e with
  | .ok v => .ok (ofValue v)
  | .error (.stuck _) => .error "the domain of the operation's row does not hold"
  | .error (.illFormed w) => .error w

/-- The value an infix operation gives: for `==` and `!=`, whose operands the
older model's row has found to agree, OP-16's value equality of the two
values; otherwise that row's value. -/
def infixResult (op : Whitefoot.InfixOp) (x y r : Owned) : Owned :=
  match op with
  | .compare .eq => Owned.bool (eqValue x y)
  | .compare .ne => Owned.bool (neqValue x y)
  | _ => r

/-- The provisional operation rows: the host function `exit_status`, the
prelude function `array_filled`, and the older model's integer and truth
operations, `==` and `!=` giving OP-16's value equality. -/
def operation (row : String) (targs : List String) (xs : List Owned) : Except String Owned :=
  match row, targs, xs with
  | "std::process::exit_status", [], [.int 8 false c] => .ok (statusV c)
  | "array_filled", [t, n], [.int bits signed v] =>
    match intWidth? t, n.toNat? with
    | some (b, s), some count =>
      if b == bits && s == signed then
        .ok (Owned.agg false 0 (Parts.ofList (List.replicate count (some (Owned.int bits signed v)))))
      else .error "array_filled's value is not of its element type"
    | _, _ => .error "array_filled's type arguments are outside the provisional rows"
  | _, _, _ =>
    match xs.mapM toValue with
    | none => .error "an operation on a value outside the provisional rows"
    | some vs =>
      match infixOf row, vs, xs with
      | some op, [x, y], [a, b] => (fromEval (Whitefoot.evalInfix op x y)).map (infixResult op a b)
      | _, _, _ =>
        match tableOpOf row with
        | some o => fromEval (Whitefoot.evalOp o vs)
        | none => .error s!"the operation {row} is outside the provisional rows"

/-- The provisional resolution of a callee: a struct of the source, or a
variant of an enum of the source, named alone or after its enum; a function
of the source, after its aliases; the prelude's `Bool` variants; the host function `exit_status`;
the prelude functions `array_filled` and `swap`; and any other name an
operation of the older model spells. -/
def callee (src : Source) (path : List String) : Callee :=
  let variant : List (String × List String) → String → Option Callee := fun vs v =>
    ((List.range vs.length).zip vs).find? (·.2.1 == v) |>.map fun (i, _, fs) => Callee.construction i fs
  let named : String → Callee := fun n =>
    if (src.fn? n).isSome then Callee.function n
    else if n == "False" then .construction 0 []
    else if n == "True" then .construction 1 []
    else if n == "array_filled" then .operation "array_filled"
    else if n == "swap" then .exchange
    else if (tableOpOf n).isSome then .operation n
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

/-- The provisional outcome of a propagated value: the variant `Ok` of the
prelude's `Result`, tag 0, is a success with its payload. -/
def outcome (_ : Source) (v : Owned) : Except String (Bool × Owned) :=
  match v with
  | .agg _ 0 (.full p .nil) => .ok (true, p)
  | .agg _ _ _ => .ok (false, v)
  | _ => .error "a propagated value that is no Result"

/-- The provisional parameters. -/
def params : Params where
  operation := operation
  callee := callee
  release := fun _ _ _ => []
  step := fun _ _ => none
  outcome := outcome

/-- The code of a source under the provisional parameters. -/
def codeOf (src : Source) : SourceCode := { source := src, params }

end Fixture
