import Fixtures.FragmentRelations
import Whitefoot.FirstCase

/-!
# Probes of the construct table's rows

Programs that reach the construct rows no conformance case of `lake exe
runs` reaches: a value match with arm binders, a statement match on an
integer, a counted loop with a continue, a value conditional chain, a struct
destructuring, a result list bound by name, a propagation on success and on
failure, a borrow read through its referent, the exchange, an in-place
update by an operation call with a truth application and a move, an ordinary
loop left by a break past an erased invariant with a proof block, and a
subscript of an array an operation fills. Each runs on
the machine under the provisional parameters, and its `#guard` fails the
build when it ends with another exit status. Then a subscript through a
range reference, one row on a store written by hand, whose elements are in
an order no borrow of an array forms. Last, a starting call's row, on a store written by
hand: it passes a value argument and is not defined for a reference.
-/

namespace RowProbe

open Kernel

/-- The exit status a source's execution ends with. -/
def exitOf (src : String) : Option Int :=
  match judgeRecord .source (bytesOf src) with
  | .derived t _ =>
    match Kernel.run (Fixture.codeOf (readSource t)) {} 100000 false with
    | .ended h _ => Fixture.resultStatus h
    | _ => none
  | _ => none

/-- The end of a `main` that exits with the value of `name`. -/
def exitWith (name : String) : String :=
  "  return std::process::exit_status(code: " ++ name ++ ");\n}\n"

-- `value_match` and `give`: the arm the tag selects binds its payload field.
#guard exitOf ("enum Pick {\n  One(v: u8);\n  Two();\n}\n\n" ++
  "fn main() -> status: std::process::ExitStatus pure {\n  let p = Pick::One(v: 7_u8);\n" ++
  "  let n = match p {\n    One(v: w) => {\n      give w;\n    }\n    Two() => {\n      give 0_u8;\n    }\n  }\n" ++
  exitWith "n") == some 7

-- `match_stmt` on an integer: the literal arm of the value, then the else arm.
def intMatch (x : String) : String :=
  "fn main() -> status: std::process::ExitStatus pure {\n  let x = " ++ x ++ ";\n  match x {\n" ++
  "    1_u8 => {\n      return std::process::exit_status(code: 10_u8);\n    }\n" ++
  "    2_u8 => {\n      return std::process::exit_status(code: 20_u8);\n    }\n" ++
  "    else => {\n      return std::process::exit_status(code: 30_u8);\n    }\n  }\n}\n"
#guard exitOf (intMatch "2_u8") == some 20
#guard exitOf (intMatch "9_u8") == some 30

-- `for_stmt`: four iterations, the third skipped by a continue to the update.
#guard exitOf ("fn main() -> status: std::process::ExitStatus pure {\n  let total = 0_u8;\n" ++
  "  for (i in 0_u64..4_u64) {\n    let skip = i == 2_u64;\n    if skip {\n      continue;\n    }\n" ++
  "    set total = total +wrap 3_u8;\n  }\n" ++ exitWith "total") == some 9

-- `for_stmt` whose lower endpoint is not below its upper one runs no iteration.
#guard exitOf ("fn main() -> status: std::process::ExitStatus pure {\n  let total = 5_u8;\n" ++
  "  for (i in 3_u64..3_u64) {\n    set total = 0_u8;\n  }\n" ++ exitWith "total") == some 5

-- `value_if`: an else-position conditional delivers to the chain's binding.
#guard exitOf ("fn main() -> status: std::process::ExitStatus pure {\n  let x = 3_u8;\n" ++
  "  let c1 = x == 1_u8;\n  let c3 = x == 3_u8;\n" ++
  "  let y = if c1 {\n    give 10_u8;\n  } else if c3 {\n    give 30_u8;\n  } else {\n    give 50_u8;\n  }\n" ++
  exitWith "y") == some 30

-- A struct destructuring binds the named fields of the moved place.
#guard exitOf ("struct Pt2 {\n  x: u8;\n  y: u8;\n}\n\n" ++
  "fn main() -> status: std::process::ExitStatus pure {\n  let p = Pt2(x: 4_u8, y: 5_u8);\n" ++
  "  let Pt2(x: a, y: b) = move p;\n  let s = a +wrap b;\n" ++ exitWith "s") == some 9

-- A result list binds each result to its name in order.
#guard exitOf ("fn two() -> (a: u8, b: u8) pure {\n  return 1_u8, 2_u8;\n}\n\n" ++
  "fn main() -> status: std::process::ExitStatus pure {\n  let (p, q) = two();\n  let s = p *wrap 10_u8;\n" ++
  "  let t = s +wrap q;\n" ++ exitWith "t") == some 12

-- `propagate`: a success binds its payload, a failure returns it.
#guard exitOf ("enum Res {\n  Ok(value: u8);\n  Err(error: u8);\n}\n\n" ++
  "fn get(flag: u8) -> r: Res pure {\n  let zero = flag == 0_u8;\n  if zero {\n    return Res::Ok(value: 5_u8);\n" ++
  "  } else {\n    return Res::Err(error: 9_u8);\n  }\n}\n\n" ++
  "fn bump(flag: u8) -> r: Res pure {\n  let v = propagate get(flag: flag);\n  let w = v +wrap 1_u8;\n" ++
  "  return Res::Ok(value: w);\n}\n\n" ++
  "fn main() -> status: std::process::ExitStatus pure {\n  let a = bump(flag: 0_u8);\n  let b = bump(flag: 1_u8);\n" ++
  "  let x = match a {\n    Ok(value: m) => {\n      give m;\n    }\n    Err(error: e) => {\n      give e;\n    }\n  }\n" ++
  "  let y = match b {\n    Ok(value: m) => {\n      give m;\n    }\n    Err(error: e) => {\n      give e;\n    }\n  }\n" ++
  "  let s = x *wrap 10_u8;\n  let t = s +wrap y;\n" ++ exitWith "t") == some 69

-- `borrow_expr` and the referent step: a reference names its place.
#guard exitOf ("fn main() -> status: std::process::ExitStatus pure {\n  let a = 40_u8;\n  let p = &a;\n" ++
  "  let v = p^ +wrap 2_u8;\n" ++ exitWith "v") == some 42

-- The exchange writes each of its two places.
#guard exitOf ("fn main() -> status: std::process::ExitStatus pure {\n  let x = 1_u8;\n  let y = 2_u8;\n" ++
  "  swap(left: &x, right: &y);\n  let s = x *wrap 10_u8;\n  let t = s +wrap y;\n" ++ exitWith "t") == some 21

-- OP-11 admits equal targets. Move both owners afterwards to observe both
-- the values and the liveness of the bindings, including the untouched one.
def exchangeOwners (second : String) : String :=
  "nocopy struct Ticket {\n  value: u8;\n}\n\n" ++
  "fn main() -> status: std::process::ExitStatus pure {\n" ++
  "  let x = Ticket(value: 1_u8);\n  let y = Ticket(value: 2_u8);\n" ++
  "  swap(first: &x, second: &" ++ second ++ ");\n" ++
  "  let Ticket(value: a) = move x;\n  let Ticket(value: b) = move y;\n" ++
  "  let s = a *wrap 10_u8;\n  let t = s +wrap b;\n" ++ exitWith "t"

#guard exitOf (exchangeOwners "y") == some 21
#guard exitOf (exchangeOwners "x") == some 12

-- Constructor tags must agree with conditions and the labels of match arms.
#guard exitOf ("fn main() -> status: std::process::ExitStatus pure {\n  let b = True();\n" ++
  "  let c = False();\n  let n = if b {\n    give 1_u8;\n  } else {\n    give 0_u8;\n  }\n" ++
  "  let v = if c {\n    give 0_u8;\n  } else {\n    give n;\n  }\n" ++ exitWith "v") == some 1
#guard exitOf ("fn main() -> status: std::process::ExitStatus pure {\n  let d = Open();\n" ++
  "  let s = Some<u8>(value: 7_u8);\n  let n = match s {\n    Some(value: x) => {\n" ++
  "      give x;\n    }\n    None() => {\n      give 0_u8;\n    }\n  }\n" ++
  "  let v = match d {\n    Open() => {\n      give n;\n    }\n" ++
  "    else => {\n      give 0_u8;\n    }\n  }\n" ++ exitWith "v") == some 7

-- An in-place `set` by an operation call, a truth application, and a `move`.
#guard exitOf ("fn main() -> status: std::process::ExitStatus pure {\n  let x = 5_i8;\n" ++
  "  set x = ineg.wrap(x);\n  let negated = x == -5_i8;\n  let small = x < 0_i8;\n" ++
  "  let both = band(negated, small);\n  let code = 1_u8;\n  let kept = move code;\n" ++
  "  if both {\n    return std::process::exit_status(code: kept);\n  } else {\n" ++
  "    return std::process::exit_status(code: 0_u8);\n  }\n}\n") == some 1

-- `loop_stmt` and `break_stmt`, past an `invariant_stmt` with a proof block,
-- which is erased.
#guard exitOf ("fn main() -> status: std::process::ExitStatus pure {\n  let n = 0_u8;\n  loop {\n" ++
  "    set n = n +wrap 1_u8;\n    invariant bounded: n <= 3_u8 {\n      use (n <= 3_u8);\n    }\n" ++
  "    let done = n == 3_u8;\n    if done {\n      break;\n    }\n  }\n" ++ exitWith "n") == some 3

-- A subscript step of an array a call of an operation row fills.
#guard exitOf ("fn main() -> status: std::process::ExitStatus pure {\n" ++
  "  let a = array_filled::<u8, 4>(value: 7_u8);\n  let v = a[2_u64];\n" ++ exitWith "v") == some 7

/-- The integer the binding `byte` holds after the row of
`let byte = source^[i];` runs with `source` holding a range reference whose
elements are elements 2 and 0 of the array `a`, in that order [REF-4]; or
why the row is stuck. A borrow of an array takes elements in the order they
are stored, so this store is written by hand. -/
def rangeRead (offset : String) : Except String Int :=
  let src := "fn pick(source: &[u8]) -> result: u8 reads(source) {\n  let byte = source^[" ++ offset ++
    "];\n  return byte;\n}\n"
  match judgeRecord .source (bytesOf src) with
  | .derived t _ =>
    let act : ActId := ([], 0)
    let a := Place.binding act "a"
    let elems := Owned.fullArray [.int 8 false 10, .int 8 false 20, .int 8 false 30]
    let store := ((({} : Store).beginActivation act).setRoot (.binding act "a") (some (.owned elems))).setRoot
      (.binding act "source") (some (.range a.run [{ a with path := [Layout.slots, 2] }, { a with path := [Layout.slots, 0] }]))
    match execRow {} (Code.rowAt (Fixture.codeOf (readSource t)) { fn := "pick", pos := [0] } act) store [] with
    | .ok s _ _ =>
      match s.get? (Place.binding act (binderName "byte" [0])) with
      | some (.owned (.int _ _ z)) => .ok z
      | _ => .error "the binding holds no integer"
    | .stuck why => .error why
  | _ => .error "the source does not derive"

/-- Whether a read gave the integer `z`. -/
def gives (r : Except String Int) (z : Int) : Bool :=
  match r with
  | .ok w => w == z
  | .error _ => false

/-- Whether a read was stuck for the reason `why`. -/
def stuckFor (r : Except String Int) (why : String) : Bool :=
  match r with
  | .error w => w == why
  | .ok _ => false

-- A subscript through a range reference selects its element at the offset in
-- the reference's order, not the base's: element 1 is `a[0]`.
#guard gives (rangeRead "1_u64") 10
#guard gives (rangeRead "0_u64") 30
-- An offset past the reference's elements selects none, though the base has
-- an element there.
#guard stuckFor (rangeRead "2_u64") "a subscript past the elements of a range reference"

/-- `main` of a program that starts `weigh`, whose one parameter is a value,
with the argument `arg`, after `let seed = 7_u8;`. -/
def startSource (arg : String) : String :=
  "fn weigh(weight: u8) -> result: u8 pure waits {\n  return weight;\n}\n\n" ++
    "fn main() -> status: std::process::ExitStatus pure waits {\n  let seed = 7_u8;\n" ++
    "  let weight = spawn weigh(weight: " ++ arg ++ ");\n" ++ exitWith "weight"

/-- The arguments the row of `main`'s starting call passes the context it
starts, run on a store where `seed` holds 7; or why the row is stuck. -/
def startArgs (arg : String) : Except String (List Held) :=
  match judgeRecord .source (bytesOf (startSource arg)) with
  | .derived t _ =>
    let act : ActId := ([], 0)
    let store := (({} : Store).beginActivation act).setRoot (.binding act (binderName "seed" [0]))
      (some (.owned (.int 8 false 7)))
    match execRow {} (Code.rowAt (Fixture.codeOf (readSource t)) { fn := "main", pos := [1] } act) store [] with
    | .ok _ _ (.start _ args _ _ _) => .ok (args.map (·.2))
    | .ok _ _ _ => .error "the row finishes with no start"
    | .stuck why => .error why
  | _ => .error "the source does not derive"

-- Chapter 12's judgments refuse neither program: the callee waits and has no
-- reference parameter [WAIT-3], and the model does not judge the argument's
-- type against the parameter's.
#guard match judgeRecord .source (bytesOf (startSource "&seed")) with
  | .derived t _ => (sourceRejections Fixture.params (readSource t) firstCaseTyping).isEmpty
  | _ => false
-- A starting call copies a value argument into the call [WAIT-3].
#guard match startArgs "seed" with
  | .ok hs => hs == [.owned (.int 8 false 7)]
  | .error _ => false
-- A reference cannot be moved or copied into the call, so the row of a
-- starting call whose argument evaluates to a reference is not defined
-- [WAIT-3]: no start passes a context a reference.
#guard match startArgs "&seed" with
  | .error why => why == "a starting call's argument that is a reference"
  | .ok _ => false

end RowProbe
