import Fixtures.DeclaredPlaces

/-!
# The result of a call that a row makes in place, where no root keeps it whole

The declarations here give four rows of the operation table a signature, so
that a call of each is a call [CALL-6] which the row of its statement carries
out (`declaredCall?`). A statement can take such a call's result apart, test it
or drop it: a propagation binds a success's payload alone and returns a failure
in a value of its own [ERR-3], a conditional and a `match` go by the result, an
assignment can put it below a root, and an expression statement leaves it. No
root's place holds the result then: the witness computes it from the call's
operands (`Wit.withApplied`), and does so where a root holds the whole result
too. Each run is compared with its symbolic code at every step, as
`DeclaredPlaces.lean` does. The control computes the result by another
operation, and the comparison finds it wherever the code reads the result.
-/

namespace InPlaceResults

open Kernel Fixture DeclaredPlaces

/-- The rows given a signature, each by the name a program calls it by. -/
def rows : List (String × String) := [("added", "+checked"), ("wrapped", "+wrap"), ("below", "<"),
  ("narrowed", "cvt.wrap")]

def params : RowParams :=
  { DeclaredPlaces.releasing ["keep"] with
    callee := fun src path =>
      match path with
      | [x] => match rows.lookup x with
        | some row => .operation row
        | none => DeclaredPlaces.params.callee src path
      | _ => DeclaredPlaces.params.callee src path
    -- The type of a scrutinee that calls one of `rows` is not one the fixture's reading finds.
    arm := fun src arm =>
      match (firstLeaf? arm.kids).map (·.text) with
      | some "Ok" => some (0, ["value"])
      | some "Err" => some (1, ["error"])
      | _ => DeclaredPlaces.params.arm src arm }

/-- The reading of a tree, with a declaration for each row of `rows`: two
`u64`, or one that the call converts to the type it writes, a result, and for
`+wrap` the postcondition that the word is at least 0. -/
def reading (tree : Tree) : SourceStateParams (sourceStateSettingOf (typeDeclsOf tree)) :=
  let sp := declaredParams tree none
  let word := Whitefoot.Ty.int .u64
  let taking := fun (params : List String) (ty : Whitefoot.Ty) (ensures : List Ensures) =>
    ({ params, contract := { params, result := "r", requires := [], ensures },
       resultTy := ty, ctx := { params := params.map (·, word), results := [("r", ty)] } } :
      DeclaredFn (sourceStateSettingOf (typeDeclsOf tree)))
  let made := taking ["a", "b"]
  { sp with declared := fun name =>
      if name == "+checked" then some (made (.named ["Sum"]) [])
      else if name == "+wrap" then
        some (made word [{ route := none, body := .rel (.cmp .le (.lit 64 false 0) (.name "r")) }])
      else if name == "<" then some (made .bool [])
      else if name == "cvt.wrap" then some (taking ["a"] (.int .u32) [])
      else sp.declared name }

/-- Another operation for each that the programs call in place, by its name with
the type arguments. -/
def otherRow (row : String) : String :=
  ([("+checked", "-checked"), ("+wrap", "-wrap"), ("<", ">="), ("cvt.wrap u64 u32", "cvt.wrap u64 u8")].lookup row).getD row

/-- What fails of a program's run where the witness computes the result of each
call made in place by another operation than the row's. -/
def mistaken (text : String) : List String :=
  match treeOf text with
  | none => ["no tree"]
  | some tree =>
    let c := Kernel.srcCode params (reading tree) (readSource tree)
    let arrivals := c.arrivals.map fun (key, xs) =>
      (key, xs.map fun x => { x with applied := x.applied.map fun (result, row, rest) => (result, otherRow row, rest) })
    runProblems tree { c with arrivals } params

/-- What fails of a program's run, and of its code. -/
def failures (text : String) : List String :=
  match treeOf text with
  | none => ["no tree"]
  | some tree =>
    let c := Kernel.srcCode params (reading tree) (readSource tree)
    (runProblems tree c params).take 3 ++ codeProblems params (readSource tree) c srcDerives

def attempt (n : Nat) (body : List String) : String :=
  program
    (sumDecl ++ "fn attempt(n: u64) -> made: Sum pure {\n" ++ String.join (body.map ("  " ++ · ++ "\n")) ++ "}\n\n")
    [s!"  let r = attempt(n: {n}_u64);", "  let k = 1_u64;"]

def most : Nat := 18446744073709551615

/-- A function that returns what its call gives, after `before`. -/
def returned (before : List String) : String :=
  program ("fn total(n: u64) -> made: u64 pure {\n" ++ String.join (before.map ("  " ++ · ++ "\n")) ++
    "  return wrapped(a: n, b: 1_u64);\n}\n\n") ["  let t = total(n: 4_u64);"]

/-- The same dispatch with a payload on success and no binders on overflow. -/
def scrutinee (n : Nat) : String :=
  program sumDecl [s!"  let k = {n}_u64;", "  match added(a: k, b: 2_u64) {", "    Ok(value: v) => {",
    "      let y = v;", "    }", "    Err(..) => {", "      let z = k;", "    }", "  }"]

/-- The first row moves the field into a binding of its own, and the second
takes it as an operand of the call. -/
def movedPart : String :=
  program pairDecl ["  let p = make_pair(first: 1_u64);", "  let x = wrapped(a: move p.left, b: 2_u64);", "  let y = x;"]

def programs : List (String × String) :=
  let taken := ["let v = propagate added(a: n, b: 1_u64);", "let w = v;", "return Ok(value: w);"]
  [("success", attempt 6 taken), ("failure", attempt most taken),
   ("success, with a release", attempt 6 ("let keep = 1_u64;" :: taken)),
   ("failure, with a release", attempt most ("let keep = 1_u64;" :: taken)),
   ("bound", program "" ["  let x = wrapped(a: 1_u64, b: 2_u64);", "  let y = x;"]),
   ("condition", program "" ["  let k = 1_u64;", "  if below(a: k, b: 2_u64) {", "    let y = k;", "  } else {",
     "    let z = k;", "  }"]),
   ("scrutinee", scrutinee 1),
   ("dropped", program "" ["  wrapped(a: 1_u64, b: 2_u64);", "  let y = 1_u64;"]),
   ("below a root", program pairDecl ["  let p = make_pair(first: 1_u64);",
     "  set p.left = wrapped(a: 1_u64, b: 2_u64);", "  let y = p.left;"]),
   ("a moved part", movedPart),
   ("a root", program "" ["  let k = 1_u64;", "  set k = wrapped(a: 1_u64, b: 2_u64);", "  let y = k;"]),
   ("a root the call reads", program "" ["  let k = 1_u64;", "  set k = wrapped(a: k, b: 2_u64);", "  let y = k;"]),
   ("a written type", program "" ["  let x = narrowed::<u64, u32>(a: 4294967301_u64);", "  let y = x;"]),
   ("returned", returned []), ("returned, with a release", returned ["let keep = 1_u64;"])]

/-- The programs whose code has the result in no root at an arrival: one drops
it, the row of two others ends the activation with it, and the last keeps it in
the hidden slot its return gives, which no root is. -/
def unread : List String := ["failure", "dropped", "returned", "returned, with a release"]

#eval show IO Unit from
  let found := programs.filterMap fun x => if (failures x.2).isEmpty then none else some (x.1, failures x.2)
  unless found.isEmpty do throw (IO.userError s!"{found}")

#eval show IO Unit from
  let unfound := (programs.filter fun x => (mistaken x.2).isEmpty).map (·.1)
  unless unfound == unread do throw (IO.userError s!"{unfound}")

/-- The names a witness that holds an earlier result `r` has values for after an
edge that makes the call `applied`, where the states are `state`. -/
def keptNames (state : SPt → Option (State sourceStateSetting)) (applied : Option (String × List String)) :
    List String :=
  let pt : SourcePt := { fn := "main", pos := [] }
  let w : Wit := { last := pt, own := [("r", .owned (.int 64 false 1)), ("k", .owned (.int 64 false 2))] }
  let x : Arrive sourceStateSetting :=
    { src := pt, choice := none, applied := applied.map fun (row, args) => ("r", row, args, (SPt.of pt, [])) }
  let value : Wit → SValuation := fun w =>
    { base := fun n => w.base.lookup n, own := fun n => w.own.lookup n, took := fun _ => none, place := fun _ => none }
  (w.withApplied state value x).own.map (·.1)

-- An edge passed again whose call now gives nothing leaves no result of the time before: the point has no state, an
-- argument has no content, or the operation gives nothing of its operands. An edge that makes no such call changes no
-- value.
#guard keptNames (fun _ => none) (some ("+wrap", [])) == ["k"]
#guard keptNames (fun _ => some {}) (some ("+wrap", ["k"])) == ["k"]
#guard keptNames (fun _ => some {}) (some ("+wrap", [])) == ["k"]
#guard keptNames (fun _ => some {}) none == ["r", "k"]

/-- The run of each program ends, so what is found of it is of its code's states. -/
def ends (text : String) : Bool :=
  !(failures text).any fun x => (x.splitOn "the run does not end").length > 1

#guard programs.all fun x => ends x.2

end InPlaceResults
