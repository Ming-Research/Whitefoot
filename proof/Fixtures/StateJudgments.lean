import Fixtures.DeclaredPlaces
import Fixtures.FirstCaseCorners
import Whitefoot.FirstCaseDivisionStuck
import Whitefoot.StateJudgments

/-!
# A refused and an accepted program for each judgment of a state

For each list `stateRejections` joins, a program whose one missing fact
refuses exactly that obligation, and the same program with the fact, which
nothing refuses. A program's lists are compared all nine at once, so a
refusal that another judgment gives fails the check too. The derivation is
the one derivation (`ObligationProblem.derives`).

The fragment's readers read no `type_invariant`, so a program's setting is
given the invariants of its types beside its text. An object's state is an
integer there, so the object programs give the integer type itself an
invariant.
-/

namespace StateJudgmentsProbe

open Kernel Fixture DeclaredPlaces

/-! ## A program's refusals -/

/-- How many refusals each judgment gives, in the order `stateRejections`
joins them. -/
structure Refusals where
  row : Nat := 0
  subscript : Nat := 0
  payload : Nat := 0
  range : Nat := 0
  exit : Nat := 0
  invariant : Nat := 0
  typeInvariant : Nat := 0
  entry : Nat := 0
  formation : Nat := 0
  deriving DecidableEq, Repr

/-- A program, the invariants of its types, the handles its scope ends
release and what its states refuse. -/
structure Judged where
  what : String
  text : String
  invariants : List (Whitefoot.Ty × String × Stated) := []
  handles : List (String × String) := []
  refused : Refusals := {}

/-- The first case's parameters with the provisional resolution of the
prelude's variants and of a propagation's outcome. -/
def paramsFor (handles : List (String × String)) : RowParams :=
  { FirstCaseCorners.releasing handles with
    measure := Fixture.measuring.measure
    callee := fun src path =>
      match firstCaseParams.callee src path with
      | .unresolved _ => Fixture.callee src path
      | c => c
    arm := Fixture.params.arm
    outcome := Fixture.outcome }

/-- What the states of a symbolic code refuse, by judgment. -/
def refusalsOf {σ : StateSetting} (sp : SourceStateParams σ) (src : Source) (c : SrcCode σ)
    (derives : State σ → Obligation → Bool) : Refusals :=
  { row := (rowRejections sp c derives).length
    subscript := (subscriptRejections c derives).length
    payload := (payloadRejections c derives).length
    range := (rangeRejections c derives).length
    exit := (exitRejections sp src c derives).length
    invariant := (invariantRejections c derives).length
    typeInvariant := (typeInvariantRejections c derives).length
    entry := (entryRejections c derives).length
    formation := (formationRejections src c derives).length }

/-- What differs from what a program names, and each point from which its
code does not go on. -/
def Judged.problems (j : Judged) : List String :=
  match treeOf j.text with
  | none => [s!"{j.what}: the text derives no tree"]
  | some tree =>
    let src := readSource tree
    let d := { typeDeclsOf tree with invariants := j.invariants }
    let prm := paramsFor j.handles
    let sp := sourceParams src (fnInfos tree src d) d
    let c := Kernel.srcCode prm sp src
    let states := statesOf c srcDerives
    let got := refusalsOf sp src c srcDerives
    (if got == j.refused then [] else [s!"{j.what}: {reprStr got} for {reprStr j.refused}"]) ++
      (if (stateRejections sp src c srcDerives).isEmpty == (j.refused == {}) then []
        else [s!"{j.what}: the joined list differs"]) ++
      (incompleteFlow prm src c states).map (fun p => s!"{j.what}: {p.fn} at {p.pos}, phase {p.phase}: the code does not go on") ++
      (missingCalls prm sp src c).map (fun _ => s!"{j.what}: a call is missing")

/-! ## Functions with and without the fact -/

/-- A program of a function with the signature `sig`, the contract clauses
`clauses` and the body `body`. -/
def fnProgram (sig : String) (clauses body : List String) (decls : String := "") : String :=
  let head := if clauses.isEmpty then [s!"fn {sig} \{"]
    else [s!"fn {sig} contract \{"] ++ clauses.map (s!"  {·};") ++ ["} {"]
  program (decls ++ FirstCaseCorners.textOf (head ++ body.map ("  " ++ ·) ++ ["}", ""])) []

/-- The program without the clauses `fact`, refused as `refused` says, and
the one with them, which nothing refuses. -/
def withAndWithout (what sig : String) (fact body : List String) (refused : Refusals) (always : List String := [])
    (decls : String := "") (invariants : List (Whitefoot.Ty × String × Stated) := []) : List Judged :=
  [{ what := what ++ " refused", text := fnProgram sig always body decls, invariants, refused },
   { what := what ++ " accepted", text := fnProgram sig (fact ++ always) body decls, invariants }]

def u64s : String := "pick(v: &Array<u64, 4>, i: u64) -> r: u64 reads(v)"

/-- `p.left <= 3` of each `Pair`. -/
def smallLeft : List (Whitefoot.Ty × String × Stated) :=
  [(.named ["Pair"], "p", .rel (.cmp .le (.field (.name "p") "left") (.lit 64 false 3)))]

/-- `p.left <= most` of each `Pair`. -/
def leftBelow (most : Term) : List (Whitefoot.Ty × String × Stated) :=
  [(.named ["Pair"], "p", .rel (.cmp .le (.field (.name "p") "left") most))]

/-- `p.left * p.left <= p.left * p.left` of each `Pair`. -/
def leftSquared : List (Whitefoot.Ty × String × Stated) :=
  let left : Term := .field (.name "p") "left"
  [(.named ["Pair"], "p", .rel (.cmp .le (.mul left left) (.mul left left)))]

def pairOnly : String := "struct Pair {\n  left: u64;\n  right: u64;\n}\n\n"

/-- A function that makes a `Pair` of its parameter. -/
def leftOf : String :=
  fnProgram "left_of(a: u64) -> r: u64 pure" [] ["let p = Pair(left: a, right: 9_u64);", "let left = p.left;", "return left;"] pairOnly

/-- A part, up to `hi`, of a run whose reference is bound again, which the
code forms from the reference's value alone (`Act.slice`): the second run has
two elements. -/
def resliced (hi : Nat) : String :=
  fnProgram "part_of(v: &Array<u64, 4>) -> r: u64 reads(v)" []
    ["let part = &v^[0_u64..1_u64];", "set part = &v^[1_u64..3_u64];", s!"let sub = &part^[0_u64..{hi}_u64];",
     "return 0_u64;"]

/-- A subscript through the reference of a run, whose length the judgment
asks as the value the reference carries. `between` stands between the run and
the subscript. -/
def throughRun (sig : String) (between : List String) (i : Nat) : String :=
  fnProgram sig [] (["let part = &v^[1_u64..3_u64];"] ++ between ++ [s!"return part^[{i}_u64];"])

def runPart : String := "pick(v: &Array<u64, 4>) -> r: u64 reads(v)"
def runPartWritten : String := "pick(v: &Array<u64, 4>) -> r: u64 reads(v), writes(v)"

#guard (treeOf (resliced 2)).any fun tree =>
  ((symOf tree).transfers srcDerives).any fun (_, _, acts) => acts.any fun
    | .slice .. => true
    | _ => false

/-- A loop whose invariant binds the variable `x`, in a function with a
parameter `k`. -/
def counted (x : String) : String :=
  fnProgram "count(k: u64) -> r: u64 pure" []
    ["for (", "  i in 0_u64..2_u64,", s!"  invariant forall low({x} in 0_u64..2_u64): {x} <= 2_u64", ") {",
     "  let t = 1_u64;", "}", "return k;"]

/-- A run up to `hi` of the array a reference bound again names, whose place
the code does not know: formed from the reference's value as `resliced`'s, it
has the four elements of the array to select among [REF-4]. -/
def ofRebound (hi : Nat) : String :=
  fnProgram "part_of(a: &Array<u64, 4>, b: &Array<u64, 4>) -> r: u64 reads(a), reads(b)" []
    ["let slot = a;", "set slot = b;", s!"let sub = &slot^[0_u64..{hi}_u64];", "return 0_u64;"]

/-- The same of an element of a run the function forms. -/
def ofElement (hi : Nat) : String :=
  fnProgram "part_of(v: &Array<Array<u64, 4>, 2>) -> r: u64 reads(v)" []
    ["let run = &v^[0_u64..2_u64];", s!"let sub = &run^[1_u64][0_u64..{hi}_u64];", "return 0_u64;"]

#guard [ofRebound 4, ofElement 4].all fun text => (treeOf text).any fun tree =>
  ((symOf tree).transfers srcDerives).any fun (_, _, acts) => acts.any fun
    | .slice .. => true
    | _ => false

-- Both inequalities follow from the construction. Only the second
-- clause changes its root, which [REL-3, REL-5] check for each clause.
private def secondRoot (external : Bool) : Judged :=
  let rhs : Term := if external then .name "a" else .field (.name "q") "left"
  { what := if external then "second clause reads a parameter" else "two distinct binders"
    text := fnProgram "make(a: u64) -> r: u64 pure" []
      ["let p = Pair(left: a, right: a);", "return a;"] pairOnly
    invariants := [
      (.named ["Pair"], "p", .rel (.cmp .le (.field (.name "p") "left") (.field (.name "p") "right"))),
      (.named ["Pair"], "q", .rel (.cmp .le (.field (.name "q") "right") rhs))]
    refused := { typeInvariant := if external then 1 else 0 } }

#eval FirstCaseCorners.expectNone "each carried relation has its own scope"
  ([false, true].flatMap fun external => (secondRoot external).problems)

def functions : List Judged :=
  withAndWithout "a division by a divisor that may be zero" "half(a: u64, b: u64) -> r: u64 pure"
    ["requires b >= 1_u64"] ["return a / b;"] { row := 1 } ++
  withAndWithout "a division a binding takes" "half(a: u64, b: u64) -> r: u64 pure"
    ["requires b >= 1_u64"] ["let q = a / b;", "return q;"] { row := 1 } ++
  withAndWithout "a subscript" u64s ["requires i <= 3_u64"] ["return v^[i];"] { subscript := 1 } ++
  withAndWithout "an assignment's subscript" "place(v: &Array<u64, 4>, i: u64) -> r: unit writes(v)"
    ["requires i <= 3_u64"] ["set v^[i] = 1_u64;", "return unit;"] { subscript := 1 } ++
  withAndWithout "a run's upper endpoint" "part_of(v: &Array<u64, 4>, hi: u64) -> r: u64 reads(v)"
    ["requires hi <= 4_u64"] ["let part = &v^[1_u64..hi];", "return 0_u64;"] { range := 1 }
    (always := ["requires hi >= 1_u64"]) ++
  withAndWithout "a run's endpoints' order" "part_of(v: &Array<u64, 4>, hi: u64) -> r: u64 reads(v)"
    ["requires hi >= 1_u64"] ["let part = &v^[1_u64..hi];", "return 0_u64;"] { range := 1 }
    (always := ["requires hi <= 4_u64"]) ++
  [{ what := "a run past a run bound again", text := resliced 3, refused := { range := 1 } },
   { what := "a run in a run bound again", text := resliced 2 },
   { what := "a run past an array a rebound reference names", text := ofRebound 5, refused := { range := 1 } },
   { what := "a run of an array a rebound reference names", text := ofRebound 4 },
   { what := "a run past an element", text := ofElement 5, refused := { range := 1 } },
   { what := "a run of an element", text := ofElement 4 },
   { what := "a subscript past a local run", text := throughRun runPart [] 2, refused := { subscript := 1 } },
   { what := "a subscript in a local run", text := throughRun runPart [] 1 },
   { what := "a subscript past a local run after a write",
     text := throughRun runPartWritten ["set v^[0_u64] = 1_u64;"] 2, refused := { subscript := 1 } },
   { what := "a subscript in a local run after a write",
     text := throughRun runPartWritten ["set v^[0_u64] = 1_u64;"] 1 }] ++
  withAndWithout "a subscript through a parameter of a run" "pick(v: &[u64], i: u64) -> r: u64 reads(v)"
    ["requires i <= 1_u64"] ["return v^[i];"] { subscript := 1 } (always := ["requires v^.len >= 2_u64"]) ++
  withAndWithout "a subscript below the length of a parameter of a run" "pick(v: &[u64], i: u64) -> r: u64 reads(v)"
    ["requires i < v^.len"] ["return v^[i];"] { subscript := 1 } ++
  withAndWithout "a postcondition" "same(a: u64) -> r: u64 pure" ["requires a <= 3_u64"] ["return a;"] { exit := 1 }
    (always := ["ensures r <= 3_u64"]) ++
  withAndWithout "an invariant statement" "same(a: u64) -> r: u64 pure" ["requires a <= 3_u64"]
    ["let k = a;", "invariant small: k <= 3_u64;", "return k;"] { invariant := 1 } ++
  withAndWithout "a constructed value's invariant" "left_of(a: u64) -> r: u64 pure" ["requires a <= 3_u64"]
    ["let p = Pair(left: a, right: 9_u64);", "let left = p.left;", "return left;"] { typeInvariant := 1 }
    (decls := pairOnly) (invariants := smallLeft) ++
  -- A type invariant reads its binder and named constants alone, and has no
  -- product of two names, though each of these is derived of the value [REL-5].
  [{ what := "a constructed value's invariant that reads a parameter", refused := { typeInvariant := 1 },
     invariants := leftBelow (.name "a"), text := leftOf },
   { what := "a constructed value's invariant with a product of two reads", refused := { typeInvariant := 1 },
     invariants := leftSquared, text := leftOf },
   { what := "a constructed value's invariant that reads its binder", invariants := leftBelow (.field (.name "p") "left"),
     text := leftOf }] ++
  withAndWithout "a requirement's read" u64s ["requires i <= 3_u64"] ["return 0_u64;"] { entry := 1 }
    (always := ["requires v^[i] <= 3_u64"]) ++
  -- Only a postcondition reads a parameter at entry by the former [MSR-3].
  -- REL-1 admits no product of two names, though this one is derived.
  [{ what := "a product of two names", refused := { formation := 1 },
     text := fnProgram "both(a: u64, b: u64) -> r: u64 pure" [] ["invariant same: a * b <= a * b;", "return a;"] },
   { what := "an invariant statement's entry former", refused := { formation := 1 },
     text := fnProgram "reset(p: &u64) -> r: u64 writes(p)" ["requires p^ <= 3_u64"]
      ["invariant kept: entry(p)^ <= 3_u64;", "set p^ = 1_u64;", "return 0_u64;"] },
   { what := "the same without the former",
     text := fnProgram "reset(p: &u64) -> r: u64 writes(p)" ["requires p^ <= 3_u64"]
      ["invariant kept: p^ <= 3_u64;", "set p^ = 1_u64;", "return 0_u64;"] },
   { what := "a loop's entry former", refused := { formation := 1 },
     text := fnProgram "reset(p: &u64) -> r: u64 writes(p)" ["requires p^ <= 3_u64"]
      ["for (", "  i in 0_u64..2_u64,", "  invariant kept: entry(p)^ <= 3_u64", ") {", "  set p^ = 1_u64;", "}", "return 0_u64;"] },
   { what := "a loop's invariant on its counter and a parameter",
     text := fnProgram "reset(p: &u64) -> r: u64 writes(p)" ["requires p^ <= 3_u64"]
      ["for (", "  i in 0_u64..2_u64,", "  invariant low: i <= 2_u64,", "  invariant kept: p^ <= 3_u64", ") {", "  set p^ = 1_u64;", "}",
       "return 0_u64;"] },
   -- A bound variable may not have the name of a binding in scope [TYPE-6].
   { what := "a bound variable with a parameter's name", refused := { formation := 1 }, text := counted "k" },
   { what := "a bound variable with a name of its own", text := counted "j" }] ++
  -- A requirement after the read does not define it [REL-4].
  [{ what := "a requirement's read before its bound", refused := { entry := 1 },
     text := fnProgram u64s ["requires v^[i] <= 3_u64", "requires i <= 3_u64"] ["return 0_u64;"] }]

/-! ## The invariant of a shared object's state [SHARE-1, SHARE-2] -/

/-- `x <= 4` of each `u32`. -/
def smallState : List (Whitefoot.Ty × String × Stated) :=
  [(.int .u32, "x", .rel (.cmp .le (.name "x") (.lit 32 false 4)))]

/-- A program whose `main` makes an object of `made` and runs `body`. -/
def objectProgram (what : String) (made : List String) (body : List String) (refused : Nat) : Judged :=
  let before := made.dropLast
  { what, invariants := smallState, handles := [("main", binderName "cell" [before.length])],
    refused := { typeInvariant := refused },
    text := FirstCaseCorners.textOf (["fn main() -> status: std::process::ExitStatus pure waits {"] ++
      before.map ("  " ++ ·) ++ [s!"  let cell = shared_new::<u32>(value: {made.getLast?.getD ""});"] ++
      body.map ("  " ++ ·) ++ ["  return std::process::exit_status(code: 0_u8);", "}"]) }

def bumped : List String := ["let old = value^;", "set value^ = old +wrap 1_u32;"]

/-- Both runs store 6 while the statement holds the object. Only the
first repairs the invariant before handing the state back. -/
def handback (repair : Bool) : Judged :=
  objectProgram (if repair then "repair 6 before handback" else "hand back 6") ["3_u32"]
    (["atomic value = &cell {", "  let old = value^;", "  set value^ = old +wrap 3_u32;"] ++
      (if repair then ["  set value^ = 2_u32;"] else []) ++ ["}"]) (if repair then 0 else 1)

open FirstCaseCorners in
#eval expectNone "state inside and after the atomic block" <|
  [true, false].flatMap fun repair =>
    let j := handback repair
    match codeFor j.text (paramsFor j.handles) with
    | none => [j.what ++ " did not parse"]
    | some c =>
      let ms := picked c {} 100 (Machine.start c)
      let o : ObjId := ([], 0)
      let atValue := fun (m : Machine SourcePt) (n : Int) =>
        m.store.get? ⟨.state o, []⟩ == some (.owned (.int 32 false n))
      let held := fun (m : Machine SourcePt) => m.strands.any fun st => st.holding.contains o
      let after := ms.dropWhile fun m => !(held m && atValue m 6)
      problem (after.any fun m => !held m && atValue m (if repair then 2 else 6)) j.what

/-- The second result has its own row. The invariant must be checked at
that row, even though the handle goes into a hidden result slot. -/
def madeInList : String :=
  fnProgram "pair() -> (mark: u8, cell: Shared<u32>) pure waits" []
    ["return 1_u8, shared_new::<u32>(value: 3_u32);"]

#eval FirstCaseCorners.expectNone "creation in the second result" <|
  match treeOf madeInList with
  | none => ["the result list did not parse"]
  | some tree =>
    let src := readSource tree
    let d := typeDeclsOf tree
    let sp := sourceParams src (fnInfos tree src d) d
    let c := Kernel.srcCode (paramsFor []) sp src
    FirstCaseCorners.problem
      (c.objects.any fun (p, _, _) => p.fn == "pair" && p.phase == afterListed 2 0)
      "no object at the second result's point"

def objects : List Judged := [
  handback true, handback false,
  objectProgram "an object's state left above its bound" ["3_u32"]
    (["atomic value = &cell {"] ++ bumped.map ("  " ++ ·) ++ ["}"]) 1,
  objectProgram "an object's state left at a constant" ["3_u32"] ["atomic value = &cell {", "  set value^ = 2_u32;", "}"] 0,
  objectProgram "an object's state repaired before the block ends" ["3_u32"]
    (["atomic value = &cell {"] ++ (bumped ++ ["set value^ = 2_u32;"]).map ("  " ++ ·) ++ ["}"]) 0,
  objectProgram "an object's state left by a break" ["3_u32"]
    (["loop {", "  atomic value = &cell {"] ++ bumped.map ("    " ++ ·) ++ ["    break;", "  }", "}"]) 1,
  objectProgram "an object made of a value above its bound" ["let sum = 3_u32 +wrap 3_u32;", "sum"] [] 1,
  objectProgram "an object made of a constant" ["let sum = 3_u32;", "sum"] [] 0,
  -- The literal is refused where it is formed and again where the object is made.
  { objectProgram "an object made at a type whose invariant has a product of two reads" ["let sum = 3_u32;", "sum"] [] 2 with
    invariants := [(.int .u32, "x", .rel (.cmp .le (.mul (.name "x") (.name "x")) (.mul (.name "x") (.name "x"))))] }]

/-! ## A guard that divides [SHARE-3]

A guard is judged on the statement's one entry edge, from the state that
knows nothing of the object's value, while an execution evaluates it each
time the strand is chosen there. The table has no row of a truth value whose
Domain is not always, so the guard of this program gives a `u8`: the source
is refused at its typing too, and the row's own judgment is what is shown. -/

def guardText (divisor : String) : String := FirstCaseCorners.textOf [
  "fn main() -> status: std::process::ExitStatus pure waits {", "  let cell = shared_new::<u8>(value: 0_u8);",
  s!"  atomic value = &cell when 6_u8 / {divisor} \{", "    set value^ = 1_u8;", "  }",
  "  return std::process::exit_status(code: 0_u8);", "}"]

def guards : List Judged :=
  let handles := [("main", binderName "cell" [0])]
  [{ what := "a guard that divides by the state", text := guardText "value^", handles, refused := { row := 1 } },
   { what := "a guard that divides by a constant", text := guardText "2_u8", handles }]

/-- Whether a run of a program stops at a division's Domain. -/
def stopsAtDivision (j : Judged) : Bool :=
  match FirstCaseCorners.runText j.text (paramsFor j.handles) with
  | some (.stopped stops _) => stops.any (·.2 == .stuck divisionDomainFails)
  | _ => false

#eval FirstCaseCorners.expectNone "a guard's division" <|
  FirstCaseCorners.problem (guards.map stopsAtDivision == [true, false]) "the runs stop otherwise"

/-! ## Payload steps

A payload step newly written needs the variant [REF-1]. -/

/-- A program of a function with a parameter `p` or more, over an enum. -/
def ofChoice (sig : String) (body : List String) : String := fnProgram sig [] body (decls := choiceDecl)

/-- `match` on `e`, the arm `Taken` running `taken`, the other returning. -/
def whereTaken (e : String) (taken : List String) (binders : String := "..") : List String :=
  [s!"match {e} \{", "  Missing() => {", "    return 0_u64;", "  }", s!"  Taken({binders}) => \{"] ++ taken.map ("    " ++ ·) ++ ["  }", "}"]

def byValue := "of(c: Choice) -> r: u64 pure"
def byRef := "of(p: &Choice) -> r: u64 reads(p)"
def written := "of(p: &Choice) -> r: u64 reads(p), writes(p)"

def payloads : List Judged := [
  { what := "a payload read with no variant known", text := ofChoice byValue ["return c.Taken.amount;"], refused := { payload := 1 } },
  { what := "a payload read in the arm", text := ofChoice byValue (whereTaken "c" ["return c.Taken.amount;"] ++ []) },
  { what := "a payload read in the other arm",
    text := ofChoice byValue ["match c {", "  Missing() => {", "    return c.Taken.amount;", "  }", "  Taken(..) => {", "    return 0_u64;", "  }", "}"],
    refused := { payload := 1 } },
  { what := "a payload read after the match", text := ofChoice byValue (whereTaken "c" [] ++ ["return c.Taken.amount;"]) },
  { what := "a payload of a referent with no variant known", text := ofChoice byRef ["return p^.Taken.amount;"], refused := { payload := 1 } },
  { what := "a payload of a referent in the arm", text := ofChoice byRef (whereTaken "p^" ["return p^.Taken.amount;"]) },
  { what := "a payload borrowed in the arm", text := ofChoice byRef (whereTaken "p^" ["let x = &p^.Taken.amount;", "return x^;"]) },
  { what := "an arm's reference read in the arm", text := ofChoice byRef (whereTaken "p^" ["return a^;"] "amount: a, ..") },
  { what := "a payload written, then another read",
    text := ofChoice written (whereTaken "p^" ["set p^.Taken.amount = 1_u64;", "return p^.Taken.spare;"]) },
  { what := "a payload read after its enum is written",
    text := ofChoice written (whereTaken "p^" ["set p^ = Missing();", "return p^.Taken.spare;"]), refused := { payload := 1 } },
  { what := "a payload read in a loop in the arm",
    text := ofChoice byRef (whereTaken "p^" ["let k = 0_u64;", "for (i in 0_u64..2_u64) {", "  set k = p^.Taken.amount;", "}", "return k;"]) },
  -- The backedge write ends the outer match's refinement at the header [STATE-5, REF-1].
  { what := "a payload written in a loop in the arm",
    text := ofChoice written (whereTaken "p^" ["for (i in 0_u64..2_u64) {", "  set p^.Taken.amount = i;", "}", "return 0_u64;"]),
    refused := { payload := 1 } },
  { what := "a payload written after matching again inside the loop",
    text := ofChoice written (["for (i in 0_u64..2_u64) {"] ++
      (whereTaken "p^" ["set p^.Taken.amount = i;"]).map ("  " ++ ·) ++ ["}", "return 0_u64;"]) },
  { what := "a payload of an element", text := ofChoice "of(v: &Array<Choice, 2>, i: u64) -> r: u64 reads(v)"
      (["if i >= 2_u64 {", "  return 0_u64;", "}"] ++ whereTaken "v^[i]" ["return v^[i].Taken.amount;"]) },
  { what := "matching one element gives no variant for its neighbour",
    text := ofChoice "of(v: &Array<Choice, 2>) -> r: u64 reads(v)"
      (whereTaken "v^[0_u64]" ["return v^[1_u64].Taken.amount;"]), refused := { payload := 1 } },
  { what := "a payload through a reference bound again", text := ofChoice "of(p: &Choice, q: &Choice) -> r: u64 reads(p), reads(q)"
      (["let x = p;", "set x = q;"] ++ whereTaken "x^" ["return x^.Taken.amount;"]) },
  { what := "a payload through a reference to either of two",
    text := ofChoice "of(p: &Choice, q: &Choice, k: u64) -> r: u64 reads(p), reads(q)"
      (["let x = p;", "if k >= 1_u64 {", "  set x = q;", "}"] ++ whereTaken "x^" ["return x^.Taken.amount;"]) }]

#eval FirstCaseCorners.expectNone "what a payload step asks" (payloads.flatMap (·.problems))

#eval FirstCaseCorners.expectNone "what a state refuses" ((functions ++ objects ++ guards).flatMap (·.problems))

/-! ## What is not read is refused -/

/-- The refusals of the accepted division when its row is not read, and when
the point the row is applied from has no state. -/
def unreadable : Option (List SiteFault × List SiteFault) := do
  let tree ← treeOf (fnProgram "half(a: u64, b: u64) -> r: u64 pure" ["requires b >= 1_u64"] ["return a / b;"])
  let src := readSource tree
  let d := typeDeclsOf tree
  let sp := sourceParams src (fnInfos tree src d) d
  let c := Kernel.srcCode DeclaredPlaces.params sp src
  let faults := fun (sp : SourceStateParams (sourceStateSettingOf d)) (c : SrcCode (sourceStateSettingOf d)) =>
    (rowRejections sp c srcDerives).map (·.fault)
  return (faults { sp with rowReading := fun _ _ _ => none } c,
    faults sp { c with order := c.order.filter (·.fn != "half") })

#guard match unreadable with
  | some ([.unread _], [.noState]) => true
  | _ => false

/-! ## A measure only a requirement knows [OP-4]

`requires i < r^.len` publishes the length of the referent's version and not its
elements, so the version's measure is known where its value is not read. The same
holds for the count of a window's pages, `pages.len`. The setting is the source's
with no length fixed by a type, so an array stands there as a window does: its
length is its value's own, and it has a page count too. -/

/-- The setting in which no measure is fixed by its type and each type with a
length has a page count. -/
def windows : StateSetting :=
  let source := sourceStateSettingOf {}
  { source with
    measureFacts := fun _ _ _ _ => []
    hasMeasure := fun ty m => source.hasMeasure ty "len" && (m == "len" || m == "pages.len") }

/-- What the function requires of the measure `m` of `r^`: that `i` is below
it, that it is not zero, which makes it known and does not bound `i`, or
nothing. -/
inductive WindowRequirement where
  | bound
  | nonempty
  | nothing

def WindowRequirement.clauses (m : String) : WindowRequirement → List Stated
  | .bound => [.rel (.cmp .lt (.name "i") (.measure (.deref (.name "r")) m))]
  | .nonempty => [.rel (.cmp .lt (.lit 64 false 0) (.measure (.deref (.name "r")) m))]
  | .nothing => []

inductive WindowVerdict where
  | accepted
  | missingBound
  | unread
  | other
  deriving DecidableEq, Repr

/-- What `judge` finds in the entry state of a function whose row is pure and
that has the requirement, with whether the state reads the referent's value and
whether it knows the measure. The one missing bound is a strict bound by `m`. -/
def windowVerdict (m : String) (judge : State windows → List SiteFault) (required : WindowRequirement) :
    Option (Bool × Bool × WindowVerdict) := do
  let ref ← refTy (.array .u64 3)
  let sig : EntrySig windows :=
    { fn := "f", params := [("r", ref, true), ("i", Whitefoot.Ty.int .u64, false)], ctx := {},
      contract := { params := ["r", "i"], result := "result", ensures := [],
                    requires := required.clauses m } }
  let st := stateAtEntry windows sig
  let verdict : WindowVerdict := match judge st with
    | [] => .accepted
    | [.obligation (.entails [] (.rel (.cmp .lt _ (.measure _ k))))] => if k == m then .missingBound else .other
    | [.unread _] => .unread
    | _ => .other
  return (st.versionRead "r^" [], st.measureKnown "r^" [] m, verdict)

/-- The subscript of `r^` by the parameter `i`. -/
def windowSubscript : WindowRequirement → Option (Bool × Bool × WindowVerdict) :=
  windowVerdict "len" fun st =>
    judgeSubscripts (ObligationProblem.derives (σ := windows)) st [.read "k" "i" []]
      ⟨.root "r^", [.index "k"]⟩

/-- The same subscript through `p`, a local copy of the reference `r`. -/
def referenceSubscript : WindowRequirement → Option (Bool × Bool × WindowVerdict) :=
  windowVerdict "len" fun st =>
    judgeSubscripts (ObligationProblem.derives (σ := windows)) st [.read "p" "r" [], .read "k" "i" []]
      ⟨.through "p", [.index "k"]⟩

/-- The page of `r^` that the parameter `i` selects. -/
def pageSelection : WindowRequirement → Option (Bool × Bool × WindowVerdict) :=
  windowVerdict "pages.len" fun st =>
    judgeRange (ObligationProblem.derives (σ := windows)) (st.applyAll [.read "k" "i" []]) "r^" [] (.page "k")

/-- The problems of a use that is accepted where its bound is required, that
owes exactly this bound where the measure is known and does not bound the
index, and whose verdict is `unknown` where nothing names the measure. -/
def windowProblems (what : String) (unknown : WindowVerdict)
    (use : WindowRequirement → Option (Bool × Bool × WindowVerdict)) : List String :=
  FirstCaseCorners.problem (use .bound == some (false, true, .accepted))
    s!"{what}, bound required: {repr (use .bound)}" ++
  FirstCaseCorners.problem (use .nonempty == some (false, true, .missingBound))
    s!"{what}, only the measure known: {repr (use .nonempty)}" ++
  FirstCaseCorners.problem (use .nothing == some (false, false, unknown))
    s!"{what}, nothing required: {repr (use .nothing)}"

#eval FirstCaseCorners.expectNone "a length only a requirement knows"
  (windowProblems "a subscript" .missingBound windowSubscript)

-- A read through a reference has no value where the state knows nothing of the
-- place it names, so nothing states the bound there and the use is refused as
-- unread.
#eval FirstCaseCorners.expectNone "a length only a requirement knows, through a reference"
  (windowProblems "a subscript through a reference" .unread referenceSubscript)

#eval FirstCaseCorners.expectNone "a page count only a requirement knows"
  (windowProblems "a page selection" .missingBound pageSelection)

/-! ## The two sides of a self call [FN-10, REL-3, REL-6, CALL-6] -/

/-- With a = &3 and b = &7, exchanging the arguments can neither prove
the next requirement about 7 nor use a promise about 7 to return 3.
Keep an identity call in a sibling branch to check the two sites separately. -/
private def exchangeProblems (mark : String) (swap : Bool) : List String := Id.run do
  let args := if swap then "a: b, b: a" else "a: a, b: b"
  let what := s!"{mark}pick, swap = {swap}"
  let text := fnProgram "pick(n: u64, a: &u8, b: &u8) -> r: u8 reads(a), reads(b)"
    ["requires a^ == 3_u8", "ensures r == a^"]
    ["if n == 0_u64 {", "  return a^;", "}",
     "if n == 1_u64 {", s!"  return {mark}pick(n: 0_u64, a: a, b: b);", "}",
     s!"return {mark}pick(n: 0_u64, {args});"]
  let some tree := treeOf text | return [s!"{what} did not parse"]
  let src := readSource tree
  let d := typeDeclsOf tree
  let sp := sourceParams src (fnInfos tree src d) d
  let prm := paramsFor []
  let c := Kernel.srcCode prm sp src
  let states := statesOf c srcDerives
  let missing := missingCalls prm sp src c
  let stopped := incompleteFlow prm src c states
  let req := (callRejections c srcDerives).length
  let got := refusalsOf sp src c srcDerives
  let expected := if swap then 1 else 0
  return FirstCaseCorners.problem (missing.isEmpty && stopped.isEmpty)
      s!"{what} missing {missing.length}, stopped {stopped.length}" ++
    FirstCaseCorners.problem (req == expected && got == { exit := expected })
      s!"{what} requirements {req}, refusals {reprStr got}"

#eval FirstCaseCorners.expectNone "ordinary reference substitution"
  (exchangeProblems "" false ++ exchangeProblems "" true)
#eval FirstCaseCorners.expectNone "self transfer reference substitution"
  (exchangeProblems "musttail " false ++ exchangeProblems "musttail " true)

/-- Check that the marked occurrence was found but gained no call edge
in a result list [FN-10] or inside an atomic block (the L8 boundary). -/
private def missingPick (body : List String) (pos : SPos) : Bool := Id.run do
  let some tree := treeOf (fnProgram "pick(n: u64) -> r: u64 pure" [] body) | return false
  let src := readSource tree
  let d := typeDeclsOf tree
  let sp := sourceParams src (fnInfos tree src d) d
  let prm := paramsFor []
  let c := Kernel.srcCode prm sp src
  return (missingCalls prm sp src c).any fun (p, g) =>
    p.fn == "pick" && p.pos == pos && g == "pick"

#guard missingPick ["return musttail pick(n: n), n;"] [0]
#guard missingPick ["let cell = shared_new::<u64>(value: n);", "atomic value = &cell {",
  "  return musttail pick(n: n);", "}"] [1, 0, 0]

end StateJudgmentsProbe
