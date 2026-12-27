import Fixtures.Fragment.Syntax

/-!
Expression types for the body views in `Fixtures/CallFragment.lean`.
A failure leaves the view without a type for that expression.
-/

namespace Whitefoot

/-- A rejection: the rule the checker cites and what fails. -/
structure Rejection where
  rule : String
  msg : String
  deriving DecidableEq, Repr

/-- A judgment that either succeeds or rejects the program. -/
abbrev Judge := Except Rejection

def rejectBy {α : Type} (rule msg : String) : Judge α := .error ⟨rule, msg⟩

namespace Static

/-- A written type with its alias resolved, so that two spellings of one type
compare equal. -/
def normTy (p : Program) : Ty → Ty
  | .named path => .named (p.expand path)
  | t => t

def exitStatusTy : Ty := .named ["std", "process", "ExitStatus"]

/-- The values in scope, innermost first: each name with its type. -/
abbrev Scope := List (String × Ty)

/-- The type of the value a name declares in scope; a name nothing in scope
declares does not resolve. -/
def lookup (sc : Scope) (x : String) : Judge Ty :=
  match sc.find? (·.1 == x) with
  | some (_, t) => .ok t
  | none => rejectBy "TYPE-6" s!"the name `{x}` is not in scope"

/-- A typed integer literal's value lies in its type [FORM-7]. The parser
already rejects a literal outside it; the checker judges the tree, which need
not come from the parser. -/
def literalOk (t : IntTy) (v : Int) : Judge Unit :=
  if decide (t.Mem v) then .ok () else rejectBy "FORM-7" s!"the literal {v} lies outside its type"

/-- An atom's type: a literal carries its type, a name has its binding's type,
and an element subscript selects an element of an `Array` by a `u64` offset. -/
def atomTy (sc : Scope) : Atom → Judge Ty
  | .int t v => do literalOk t v; .ok (.int t)
  | .unit => .ok .unit
  | .var x => lookup sc x
  | .index b off => do
    let bt ← lookup sc b
    let ot ← atomTy sc off
    match bt with
    | .array t _ =>
      if ot == .int .u64 then .ok (.int t)
      else rejectBy "TYPE-5" s!"the subscript of `{b}` is not a u64"
    | _ => rejectBy "OP-4" s!"`{b}` is not an Array"

/-- An infix operation's result type: an arithmetic row over two operands of
one integer type has that type and its `.defined` form `Bool`; a comparison
of two integers of one type, or `==` and `!=` of two `Bool`s, has type `Bool`.
-/
def infixTy (op : InfixOp) (ta tb : Ty) : Judge Ty :=
  match op, ta, tb with
  | .compare _, .int s, .int t =>
    if s == t then .ok .bool else rejectBy "TYPE-5" "a comparison of two integer types"
  | .compare .eq, .bool, .bool | .compare .ne, .bool, .bool => .ok .bool
  | .compare _, _, _ => rejectBy "TYPE-5" "a comparison of operands it does not take"
  | .divide _ .wrap, _, _ => rejectBy "OP-1" "there is no wrap division or remainder"
  | .arith _ m, .int s, .int t | .divide _ m, .int s, .int t =>
    if s != t then rejectBy "TYPE-5" "an operation on two integer types"
    else if m == .defined then .ok .bool else .ok (.int s)
  | _, _, _ => rejectBy "TYPE-5" "an integer operation on operands that are not integers"

/-- A table operation's result type: negation and absolute value take one
signed integer, `band`, `bor` and `bxor` two `Bool`s and `bnot` one. -/
def opTy (o : TableOp) (ts : List Ty) : Judge Ty :=
  match o, ts with
  | .unary _ m, [.int t] =>
    if !t.signed then rejectBy "OP-1" "negation or absolute value of an unsigned type"
    else if m == .defined then .ok .bool else .ok (.int t)
  | .unary _ _, [_] => rejectBy "TYPE-5" "negation or absolute value of a value that is not an integer"
  | .band, [.bool, .bool] | .bor, [.bool, .bool] | .bxor, [.bool, .bool]
  | .bnot, [.bool] => .ok .bool
  | .band, [_, _] | .bor, [_, _] | .bxor, [_, _] | .bnot, [_] =>
    rejectBy "TYPE-5" "a Boolean operation on operands that are not Bool"
  | _, _ => rejectBy "OP-1" "a table operation with the wrong number of operands"

/-- A call's arguments must be named as its callee names its parameters, in
declared order, each once [GRAM-11]. -/
def namedArgs (names : List String) (args : List (String × Atom)) : Judge Unit :=
  if args.map (·.1) == names then .ok ()
  else rejectBy "GRAM-11" s!"the arguments are not named ({", ".intercalate names}) in order"

/-- Each argument's type is its parameter's declared type exactly [TYPE-5]. -/
def argTypes (sc : Scope) (p : Program) : List (Atom × Ty) → Judge Unit
  | [] => .ok ()
  | (a, t) :: rest => do
    let ta ← atomTy sc a
    if ta != normTy p t then rejectBy "TYPE-5" "an argument's type is not its parameter's"
    argTypes sc p rest

/-- An expression's type. A call of a function of the program has its declared
result type, `exit_status` makes an `ExitStatus` from a `u8` code, and
`array_filled::<T, n>` an `Array<T, n>` from a value of type T. -/
def exprTy (p : Program) (sc : Scope) : Expr → Judge Ty
  | .atom a => atomTy sc a
  | .infix a op b => do infixTy op (← atomTy sc a) (← atomTy sc b)
  | .op o as => do opTy o (← as.mapM (atomTy sc))
  | .bool _ => .ok .bool
  | .call path targs as =>
    match p.callee? path, targs with
    | some (.fn f), [] => do
      namedArgs (f.params.map (·.name)) as
      argTypes sc p ((as.map (·.2)).zip (f.params.map (·.ty)))
      .ok (normTy p f.resultTy)
    | some .exitStatus, [] => do
      namedArgs ["code"] as
      argTypes sc p ((as.map (·.2)).zip [.int .u8])
      .ok exitStatusTy
    | some .arrayFilled, [.ty (.int t), .nat n] => do
      namedArgs ["value"] as
      argTypes sc p ((as.map (·.2)).zip [.int t])
      .ok (.array t n)
    | some (.fn _), _ => rejectBy "OP-1" "a nongeneric function takes no written argument"
    | _, _ => rejectBy "TYPE-6" s!"the callee `{"::".intercalate path}` does not resolve"

end Static

end Whitefoot
