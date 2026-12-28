import Fixtures.UntypedInvariantReadings

/-!
# The types of the names an invariant reads, by scope

`Fixtures/UntypedInvariantReadings.lean` has one loop and one binding of each
name. The program here has names bound by each other form, and one name, `kept`,
bound to arrays of four types in scopes that end [TYPE-6]. The types expected
are written by hand from the specification: an initializer's type [TYPE-5], `u64` of a
counted loop's binder, in scope at its header and in its body [GRAM-13], a
payload's type, or a reference to it where the match selects through one
[OWN-13], a reference to the state of an atomic statement's object [SHARE-2],
what every delivery gives [GIVE-1], a field's of a destructuring and a result's
of a list.
-/

namespace InvariantTypesTesting

open Kernel Fixture UntypedInvariantReadings

def decls : String :=
  "enum Load {\n  Empty();\n  Full(cells: Array<u8, 3>, count: u32);\n}\n\n" ++
  "struct Row {\n  used: u32;\n  cells: Array<u16, 5>;\n}\n\n" ++
  "fn two() -> (left: Array<u64, 2>, right: Array<u8, 6>) pure {\n" ++
  "  let a = array_filled::<u64, 2>(value: 1_u64);\n  let b = array_filled::<u8, 6>(value: 1_u8);\n  return a, b;\n}\n\n"

/-- The statements of `many`, each at the position its comment gives. -/
def many : String :=
  "fn many(values: &Array<u64, 4>, load: Load, other: &Load, row: Row, shared: Shared<u8>) -> made: u64 " ++
    "reads(values), reads(other) waits {\n" ++
  -- 0
  "  let first = array_filled::<u64, 2>(value: 1_u64);\n" ++
  -- 1, with 0 and 1 in its block, and 0 in that of the inner loop
  "  for (\n    i in 0_u64..4_u64,\n    invariant a: i <= values^.len\n  ) {\n" ++
  "    let kept = array_filled::<u32, 6>(value: 1_u32);\n" ++
  "    for (\n      j in 0_u64..2_u64,\n      invariant b: j <= kept.len,\n      invariant c: i <= first.len\n    ) {\n" ++
  "      invariant d: j <= kept.len;\n    }\n  }\n" ++
  -- 2
  "  if 1_u64 == 1_u64 {\n    let kept = array_filled::<u8, 7>(value: 1_u8);\n    invariant e: 7_u64 <= kept.len;\n" ++
  "  } else {\n    let kept = array_filled::<i16, 9>(value: 1_i16);\n    invariant f: 9_u64 <= kept.len;\n  }\n" ++
  -- 3
  "  match load {\n    Empty() => {\n    }\n    Full(cells: c, count: n) => {\n      invariant g: 1_u64 <= c.len;\n    }\n  }\n" ++
  -- 4
  "  match other^ {\n    Empty() => {\n    }\n    Full(cells: q, count: m) => {\n      invariant h: 1_u64 <= q^.len;\n    }\n  }\n" ++
  -- 5
  "  atomic state = &shared {\n    let seen = state^;\n    set state^ = seen;\n  }\n" ++
  -- 6
  "  let picked = if 1_u64 == 1_u64 {\n    let kept = array_filled::<u64, 8>(value: 1_u64);\n    give kept;\n" ++
  "  } else {\n    give array_filled::<u64, 8>(value: 2_u64);\n  }\n" ++
  -- 7
  "  invariant k: 8_u64 <= picked.len;\n" ++
  -- 8, 9
  "  let Row(used: u, cells: cs) = row;\n  invariant l: 5_u64 <= cs.len;\n" ++
  -- 10, 11, 12
  "  let (x, y) = two();\n  invariant m: 6_u64 <= y.len;\n  return 0_u64;\n}\n\n"

def text : String := DeclaredPlaces.program (decls ++ many) []

/-- The type of `x` in the function `many` at the header of the loop at `pos`,
or at the statement there: none where there is no such statement. -/
def typeAt (header : Bool) (pos : SPos) (x : String) : Option (Option Whitefoot.Ty) :=
  (DeclaredPlaces.treeOf text).bind fun tree =>
    let src := readSource tree
    (src.fns.find? (·.name == "many")).bind fun f => (stmtAt f.body pos).map fun s =>
      scopeNameTy src DeclaredPlaces.params (DeclaredPlaces.declaredParams tree none) f
        (if header then headerScope f pos s else scopeAt f pos) x

def u64 : Whitefoot.Ty := .int .u64

/-- Names with the types they have at a header or a statement, none of a name
that is not in scope there. -/
def expected : List (Bool × SPos × String × Option Whitefoot.Ty) := [
  (true, [1], "i", some u64), (true, [1], "values", refTy (.array .u64 4)), (true, [1], "first", some (.array .u64 2)),
  (true, [1], "kept", none), (true, [1], "j", none), (false, [1], "i", none),
  (true, [1, 0, 1], "j", some u64), (true, [1, 0, 1], "i", some u64), (true, [1, 0, 1], "kept", some (.array .u32 6)),
  (false, [1, 0, 1], "j", none),
  (false, [1, 0, 1, 0, 0], "j", some u64), (false, [1, 0, 1, 0, 0], "kept", some (.array .u32 6)),
  (false, [2], "kept", none), (false, [2, 0, 1], "kept", some (.array .u8 7)), (false, [2, 1, 1], "kept", some (.array .i16 9)),
  (false, [3, 1, 0], "c", some (.array .u8 3)), (false, [3, 1, 0], "n", some (.int .u32)), (false, [3, 1, 0], "q", none),
  (false, [4, 1, 0], "q", refTy (.array .u8 3)), (false, [4, 1, 0], "m", refTy (.int .u32)), (false, [4, 1, 0], "c", none),
  (false, [5, 0, 1], "state", refTy (.int .u8)), (false, [5, 0, 1], "seen", some (.int .u8)),
  (false, [6], "picked", none), (false, [6], "state", none), (false, [6, 0, 1], "kept", some (.array .u64 8)),
  (false, [7], "picked", some (.array .u64 8)), (false, [7], "kept", none),
  (false, [9], "u", some (.int .u32)), (false, [9], "cs", some (.array .u16 5)),
  (false, [11], "x", some (.array .u64 2)), (false, [11], "y", some (.array .u8 6)), (false, [12], "row", some (.named ["Row"]))]

def differing : List String := expected.filterMap fun (header, pos, x, ty) =>
  if typeAt header pos x == some ty then none
  else some s!"{x} at {pos}{if header then " (header)" else ""}: {repr (typeAt header pos x)}, expected {repr ty}"

#eval show IO Unit from
  unless differing.isEmpty do throw (IO.userError ("\n".intercalate differing))

/-- What `check` says of the fixtures' own reading of the program, altered. -/
def judged (check : (d : TypeDecls) → Source → SourceStateParams (sourceStateSettingOf d) → Bool) : Option Bool :=
  (DeclaredPlaces.treeOf text).map fun tree =>
    check (typeDeclsOf tree) (readSource tree) (DeclaredPlaces.declaredParams tree none)

-- That reading, which finds the types its own way, meets both conditions, and
-- the same with no type known meets neither.
#guard judged (fun _ src sp => headersRead src DeclaredPlaces.params sp) == some true
#guard judged (fun _ src sp => localsRead src DeclaredPlaces.params sp) == some true
#guard judged (fun _ src sp => headersRead src DeclaredPlaces.params (atNoType sp)) == some false
#guard judged (fun _ src sp => localsRead src DeclaredPlaces.params (atNoType sp)) == some false

/-- Whether a relation's right side is a length read as a measure. -/
def lengthOnRight : Rel → Bool
  | .cmp _ _ (.measure _ "len") => true
  | _ => false

-- Each of the three header invariants and the eight statements has its length
-- read as a measure, so none of the comparisons above is of a field.
#guard judged (fun _ src sp => ((src.fns.flatMap fun f => (statementsOf f).flatMap fun x =>
  (sp.headerInvariants f x.1).filter fun h => match h with
    | .rel _ r => lengthOnRight r
    | _ => false).length == 3)) == some true
#guard judged (fun _ src sp => ((src.fns.flatMap fun f => (statementsOf f).filterMap fun x =>
  (sp.localInvariant f x.1).filter (lengthOnRight ·.rel)).length == 8)) == some true

end InvariantTypesTesting
