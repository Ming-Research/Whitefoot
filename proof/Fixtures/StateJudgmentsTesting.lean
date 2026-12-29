import Fixtures.StateJudgments

/-!
# Obligations of a state in places the first programs leave out

Each program is one function, and the judgments that must refuse it are read
from the specification alone: OP-17's Domain column, OP-4 and REF-4 for
subscripts and runs, REL-3's place table with REL-6 for ends, invariants and
requirements, MSR-3 for the version a postcondition reads, and INV-2 for the
types that carry an invariant. Beside `StateJudgments.lean`: the other
operation rows; an operation in a result list, a delivery, a loop, a branch,
after a join and in an atomic block; a subscript of a run, whose length is not
the array's; a run taken of a run, and of a reference that names one of several; ends reached by a propagated failure, on
one branch, or out of an atomic block; a routed postcondition; and the
invariant of a returned value and of a written referent.
-/

namespace StateJudgmentsTesting

open Kernel Fixture DeclaredPlaces StateJudgmentsProbe

/-- A program and the judgments that refuse it. -/
structure Asked where
  what : String
  text : String
  refused : List String
  invariants : List (Whitefoot.Ty × String × Stated) := []
  handles : List (String × String) := []
  /-- Routed postconditions, by function: the fixture's reader leaves them out. -/
  routed : List (String × Ensures) := []

def namesOf (r : Refusals) : List String :=
  [("row", r.row), ("subscript", r.subscript), ("range", r.range), ("exit", r.exit), ("invariant", r.invariant),
    ("type invariant", r.typeInvariant), ("entry", r.entry), ("formation", r.formation)].filterMap fun (n, k) => if k == 0 then none else some n

/-- The fixture's reading, with what it leaves out: the reference parameters
each row writes [EFF-1], the place context an entry reads [STATE-6], and the
routed postconditions. -/
def readingOf (a : Asked) (src : Source) (tree : Tree) (d : TypeDecls) :
    SourceStateParams (sourceStateSettingOf d) :=
  let sp := sourceParams src (fnInfos tree src d) d
  let more := fun (f : String) (c : Contract) =>
    { c with ensures := c.ensures ++ (a.routed.filter (·.1 == f)).map (·.2) }
  let declared := fun (f : String) => (sp.declared f).map fun x =>
    { x with contract := more f x.contract, ctx := { x.ctx with written := ((d.writes.lookup f).getD []).map (·.1) } }
  { sp with
    declared
    entry := fun f => (sp.entry f).map fun sig =>
      { sig with contract := more f.name sig.contract, ctx := ((declared f.name).map (·.ctx)).getD {} } }

def Asked.problems (a : Asked) : List String :=
  match treeOf a.text with
  | none => [s!"{a.what}: the text derives no tree"]
  | some tree =>
    let src := readSource tree
    let d := { typeDeclsOf tree with invariants := a.invariants }
    let prm := paramsFor a.handles
    let sp := readingOf a src tree d
    let c := Kernel.srcCode prm sp src
    let got := namesOf (refusalsOf sp src c srcDerives)
    (if got == a.refused then [] else [s!"{a.what}: refused by {got}, not by {a.refused}"]) ++
      (incompleteFlow prm src c (statesOf c srcDerives)).map (fun p => s!"{a.what}: {p.fn} at {p.pos}, phase {p.phase}: the code does not go on")

/-- A function with a contract, refused by the judgments named. -/
def asked (what sig : String) (clauses body refused : List String) (decls : String := "")
    (invariants : List (Whitefoot.Ty × String × Stated) := []) (handles : List (String × String) := [])
    (routed : List (String × Ensures) := []) : Asked :=
  { what, text := fnProgram sig clauses body decls, refused, invariants, handles, routed }

/-! ## Operations [OP-17] -/

def two (t : String) : String := s!"of(a: {t}, b: {t}) -> r: {t} pure"

def rows : List Asked := [
  asked "a remainder" (two "u64") [] ["return a % b;"] ["row"],
  asked "a remainder by a positive divisor" (two "u64") ["requires b >= 1_u64"] ["return a % b;"] [],
  asked "a sum" (two "u64") [] ["return a + b;"] ["row"],
  asked "a sum of small values" (two "u64") ["requires a <= 3_u64", "requires b <= 3_u64"] ["return a + b;"] [],
  asked "a sum at the type's end" "of(a: u8) -> r: u8 pure" ["requires a <= 254_u8"] ["return a + 1_u8;"] [],
  asked "a sum past the type's end" "of(a: u8) -> r: u8 pure" ["requires a >= 1_u8"] ["return a + 1_u8;"] ["row"],
  asked "a difference" (two "u64") ["requires a >= 2_u64", "requires b <= 3_u64"] ["return a - b;"] ["row"],
  asked "a difference above 0" (two "u64") ["requires a >= 3_u64", "requires b <= 3_u64"] ["return a - b;"] [],
  asked "a product" (two "u64") [] ["return a * b;"] ["row"],
  -- The least value divided by -1 is not a value of the type.
  asked "a signed quotient by a negative divisor" (two "i64") ["requires b <= -1_i64"] ["return a / b;"] ["row"],
  asked "a negation" "of(a: i64) -> r: i64 pure" [] ["return ineg(a);"] ["row"],
  asked "a shift by the type's width" "of(a: u64, b: u32) -> r: u64 pure" ["requires b <= 64_u32"] ["return ishl(a, b);"] ["row"],
  asked "a shift below the type's width" "of(a: u64, b: u32) -> r: u64 pure" ["requires b <= 63_u32"] ["return ishl(a, b);"] [],
  asked "a wrapping sum" (two "u64") [] ["return a +wrap b;"] []]

def places : List Asked :=
  let list := "of(a: u64, b: u64) -> (p: u64, q: u64) pure"
  [asked "a quotient in a result list" list [] ["return 4_u64, a / b;"] ["row"],
   asked "a quotient in a result list, defined" list ["requires b >= 1_u64"] ["return 4_u64, a / b;"] [],
   asked "an assigned quotient" (two "u64") [] ["let q = 0_u64;", "set q = a / b;", "return q;"] ["row"],
   asked "a delivered quotient" (two "u64") []
     ["let q = if a >= 1_u64 {", "  give a / b;", "} else {", "  give 0_u64;", "}", "return q;"] ["row"],
   asked "a quotient where a branch bounds the divisor" (two "u64") []
     ["if b >= 1_u64 {", "  return a / b;", "}", "return 0_u64;"] [],
   asked "a quotient where a branch leaves the divisor 0" (two "u64") []
     ["if b >= 1_u64 {", "  return 0_u64;", "}", "return a / b;"] ["row"],
   asked "a quotient by what one arm sets to 0" (two "u64") []
     ["let d = 1_u64;", "if a >= 1_u64 {", "  set d = 0_u64;", "}", "return a / d;"] ["row"],
   asked "a quotient by what both ways leave positive" (two "u64") []
     ["let d = 1_u64;", "if a >= 1_u64 {", "  set d = 2_u64;", "}", "return a / d;"] [],
   -- The first pass divides by 1 and the second by 0 [STATE-5].
   asked "a quotient by what the loop sets to 0 after it" (two "u64") []
     ["let d = 1_u64;", "for (i in 0_u64..3_u64) {", "  let q = a / d;", "  set d = 0_u64;", "}", "return a;"] ["row"],
   asked "a quotient by what no pass changes" (two "u64") []
     ["let d = 1_u64;", "for (i in 0_u64..3_u64) {", "  let q = a / d;", "}", "return a;"] [],
   asked "a quotient by a binder from 0" (two "u64") [] ["for (i in 0_u64..3_u64) {", "  let q = a / i;", "}", "return a;"] ["row"],
   asked "a quotient by a binder from 1" (two "u64") [] ["for (i in 1_u64..3_u64) {", "  let q = a / i;", "}", "return a;"] [],
   asked "a quotient returned out of an atomic block" "of(cell: Shared<u64>, a: u64, b: u64) -> r: u64 pure waits" []
     ["atomic value = &cell {", "  return a / b;", "}", "return 1_u64;"] ["row"] (handles := [("of", "cell")])]

/-! ## Subscripts and runs [OP-4, REF-4] -/

def arrayOnly : String := "of(v: &Array<u64, 4>) -> r: u64 reads(v)"

def sameDecl : String := "fn same(x: u64) -> r: u64 pure {\n  return x;\n}\n\n"

def subscripts : List Asked := [
  -- Offset 2 is in the array and past the run's two elements.
  asked "a subscript past a run" arrayOnly [] ["let part = &v^[1_u64..3_u64];", "return part^[2_u64];"] ["subscript"],
  asked "a subscript in a run" arrayOnly [] ["let part = &v^[1_u64..3_u64];", "return part^[1_u64];"] [],
  asked "a run past the run it is taken of" arrayOnly []
    ["let part = &v^[1_u64..3_u64];", "let sub = &part^[0_u64..3_u64];", "return 0_u64;"] ["range"],
  asked "a run in the run it is taken of" arrayOnly []
    ["let part = &v^[1_u64..3_u64];", "let sub = &part^[0_u64..2_u64];", "return 0_u64;"] [],
  asked "a subscript of a received run" "of(xs: &[u64], i: u64) -> r: u64 reads(xs)" [] ["return xs^[i];"] ["subscript"],
  asked "a subscript by a binding set since" u64s ["requires i <= 3_u64"] ["let k = i;", "set k = 9_u64;", "return v^[k];"]
    ["subscript"],
  asked "a subscript in a condition" u64s [] ["if v^[i] == 0_u64 {", "  return 1_u64;", "}", "return 0_u64;"] ["subscript"],
  asked "a subscript in an argument" u64s [] ["let x = same(x: v^[i]);", "return x;"] ["subscript"] (decls := sameDecl),
  asked "a subscript in an argument, in bounds" u64s ["requires i <= 3_u64"] ["let x = same(x: v^[i]);", "return x;"] []
    (decls := sameDecl),
  asked "a borrowed element" u64s [] ["let e = &v^[i];", "return 0_u64;"] ["subscript"],
  asked "a subscript in a loop's endpoint" u64s [] ["for (k in 0_u64..v^[i]) {", "  let z = k;", "}", "return 0_u64;"] ["subscript"]]

/-! ## Invariant statements [REL-3, REL-4, REL-6] -/

def invariants : List Asked := [
  asked "an invariant of a value set since" "of(a: u64) -> r: u64 pure" ["requires a <= 3_u64"]
    ["let k = a;", "set k = 9_u64;", "invariant small: k <= 3_u64;", "return k;"] ["invariant"],
  asked "an invariant whose read is not defined" u64s [] ["invariant same: v^[i] <= v^[i];", "return 0_u64;"] ["invariant"],
  asked "an invariant whose read is defined" u64s ["requires i <= 3_u64"] ["invariant same: v^[i] <= v^[i];", "return 0_u64;"] [],
  asked "an invariant at a loop body's end" "of(a: u64) -> r: u64 pure" []
    ["for (i in 0_u64..4_u64) {", "  let k = i;", "  invariant low: k <= 2_u64;", "}", "return a;"] ["invariant"],
  asked "an invariant at a loop body's end, derived" "of(a: u64) -> r: u64 pure" []
    ["for (i in 0_u64..3_u64) {", "  let k = i;", "  invariant low: k <= 2_u64;", "}", "return a;"] []]

/-! ## Ends [REL-3, REL-6, MSR-3, ERR-3, INV-2] -/

/-- `m <= 3` of the `amount` a returned `Taken` holds. -/
def smallAmount : List (String × Ensures) :=
  [("of", { route := some { result := none, variant := "Taken", binds := [{ bound := "m", field := "amount" }] },
            body := .rel (.cmp .le (.name "m") (.lit 64 false 3)) })]

/-- A function that writes `first` through `x`, passes on a failure of `s`,
and writes 1 before its return. -/
def failing (what : String) (first : Nat) (refused : List String) : Asked :=
  asked what "of(x: &u64, s: Sum) -> r: Sum writes(x)" ["ensures x^ <= 3_u64"]
    [s!"set x^ = {first}_u64;", "let v = propagate s;", "set x^ = 1_u64;", "return Ok(value: v);"] refused (decls := sumDecl)

/-- `x <= 4` of each `u64`. -/
def smallWord : List (Whitefoot.Ty × String × Stated) :=
  [(.int .u64, "x", .rel (.cmp .le (.name "x") (.lit 64 false 4)))]

def ends : List Asked := [
  asked "one of two ends above its bound" "of(a: u64) -> r: u64 pure" ["ensures r <= 3_u64"]
    ["if a >= 1_u64 {", "  return 9_u64;", "}", "return 1_u64;"] ["exit"],
  asked "two ends at their bound" "of(a: u64) -> r: u64 pure" ["ensures r <= 3_u64"]
    ["if a >= 1_u64 {", "  return 3_u64;", "}", "return 1_u64;"] [],
  asked "an end out of an atomic block" "of(cell: Shared<u64>) -> r: u64 pure waits" ["ensures r <= 3_u64"]
    ["atomic value = &cell {", "  return 9_u64;", "}", "return 1_u64;"] ["exit"] (handles := [("of", "cell")]),
  asked "a referent written above its bound" "of(x: &u64) -> r: unit writes(x)" ["ensures x^ <= 3_u64"]
    ["set x^ = 9_u64;", "return unit;"] ["exit"],
  asked "a referent written at its bound" "of(x: &u64) -> r: unit writes(x)" ["ensures x^ <= 3_u64"]
    ["set x^ = 3_u64;", "return unit;"] [],
  -- A postcondition reads a parameter at its value at entry.
  asked "a parameter set after entry" "of(a: u64) -> r: u64 pure" ["requires a <= 3_u64", "ensures a <= 3_u64"]
    ["set a = 9_u64;", "return 0_u64;"] [],
  asked "a postcondition's read that is not defined" u64s ["ensures v^[i] <= v^[i]"] ["return 0_u64;"] ["exit"],
  failing "a failure passed on above the bound" 9 ["exit"],
  failing "a failure passed on at the bound" 3 [],
  asked "a routed postcondition its variant breaks" "of(a: u64) -> r: Choice pure" [] ["return Taken(amount: 9_u64, spare: 1_u64);"]
    ["exit"] (decls := choiceDecl) (routed := smallAmount),
  asked "a routed postcondition of another variant" "of(a: u64) -> r: Choice pure" [] ["return Missing();"]
    [] (decls := choiceDecl) (routed := smallAmount),
  asked "a returned value whose field was set above its invariant" "of(a: u64) -> r: Pair pure" []
    ["let p = Pair(left: 1_u64, right: 2_u64);", "set p.left = 9_u64;", "return p;"] ["exit"]
    (decls := pairOnly) (invariants := smallLeft),
  asked "a written referent left above its invariant" "of(p: &Pair) -> r: unit writes(p)" []
    ["set p^.left = 9_u64;", "return unit;"] ["exit"] (decls := pairOnly) (invariants := smallLeft),
  asked "a written referent whose field is left at its invariant" "of(p: &Pair) -> r: unit writes(p)" []
    ["set p^.left = 3_u64;", "return unit;"] [] (decls := pairOnly) (invariants := smallLeft),
  asked "a written referent left a value at its invariant" "of(p: &Pair) -> r: unit writes(p)" []
    ["set p^ = Pair(left: 3_u64, right: 2_u64);", "return unit;"] [] (decls := pairOnly) (invariants := smallLeft),
  -- The entry's invariant says nothing of the value a wrapping sum leaves.
  asked "a written referent whose field is left a sum" "of(p: &Pair) -> r: unit writes(p)" []
    ["let old = p^.left;", "set p^.left = old +wrap 1_u64;", "return unit;"] ["exit"] (decls := pairOnly)
    (invariants := smallLeft),
  -- A literal is itself owed the invariant where it is formed, and a sum is not.
  asked "a written word left above its invariant" "of(x: &u64) -> r: unit writes(x)" []
    ["let old = x^;", "set x^ = old +wrap 1_u64;", "return unit;"] ["exit"] (invariants := smallWord),
  asked "a written word left at its invariant" "of(x: &u64) -> r: unit writes(x)" []
    ["set x^ = 4_u64;", "return unit;"] [] (invariants := smallWord)]

/-! ## A shared object's state on each way out of the block [SHARE-2] -/

def leavings : List Asked := [
  asked "an object's state left above its bound by a return" "of(cell: Shared<u64>) -> r: u8 pure waits" []
    ["atomic value = &cell {", "  let old = value^;", "  set value^ = old +wrap 1_u64;", "  return 1_u8;", "}", "return 0_u8;"]
    ["type invariant"] (invariants := smallWord) (handles := [("of", "cell")]),
  asked "an object's state left above its bound by a continue" "of(cell: Shared<u64>) -> r: u8 pure waits" []
    ["for (i in 0_u64..2_u64) {", "  atomic value = &cell {", "    let old = value^;", "    set value^ = old +wrap 1_u64;",
     "    continue;", "  }", "}", "return 0_u8;"]
    ["type invariant"] (invariants := smallWord) (handles := [("of", "cell")]),
  asked "an object's state left at a constant by a return" "of(cell: Shared<u64>) -> r: u8 pure waits" []
    ["atomic value = &cell {", "  set value^ = 2_u64;", "  return 1_u8;", "}", "return 0_u8;"]
    [] (invariants := smallWord) (handles := [("of", "cell")])]

/-! ## A part of a run whose reference names one of several runs [REF-4]

The reference was bound again, so the part is formed from its value alone, and
its endpoints are judged against the length of whichever run it names. -/

/-- A body that binds `part` to a run of two elements, again to the run `again`
where `a` is positive, and goes on with `rest`. -/
def eitherRun (again : String) (rest : List String) : List String :=
  ["let part = &v^[1_u64..3_u64];", "if a >= 1_u64 {", s!"  set part = &v^[{again}];", "}"] ++ rest ++ ["return 0_u64;"]

def arrayAnd : String := "of(v: &Array<u64, 4>, a: u64) -> r: u64 reads(v)"

/-- A run of two elements the reference was bound to after one of four. -/
def second (rest : List String) : List String :=
  ["let part = &v^[0_u64..4_u64];", "set part = &v^[1_u64..3_u64];"] ++ rest

def parts : List Asked := [
  asked "a part past the shorter of two runs" arrayAnd [] (eitherRun "0_u64..1_u64" ["let sub = &part^[0_u64..2_u64];"]) ["range"],
  asked "a part past the run bound first of two" arrayAnd [] (eitherRun "0_u64..3_u64" ["let sub = &part^[0_u64..3_u64];"]) ["range"],
  asked "a part whose endpoints are in the wrong order" arrayOnly [] (second ["let sub = &part^[2_u64..1_u64];", "return 0_u64;"])
    ["range"],
  asked "a part past the second run and in the first" arrayOnly [] (second ["let sub = &part^[0_u64..3_u64];", "return 0_u64;"])
    ["range"],
  asked "an empty part at the end of a run" arrayOnly [] (second ["let sub = &part^[2_u64..2_u64];", "return 0_u64;"]) [],
  -- Offset 1 is in the run the part is taken of and past the part.
  asked "a subscript past a part" arrayOnly [] (second ["let sub = &part^[0_u64..1_u64];", "return sub^[1_u64];"]) ["subscript"],
  asked "a subscript in a part" arrayOnly [] (second ["let sub = &part^[0_u64..1_u64];", "return sub^[0_u64];"]) [],
  -- The second pass takes the part of a run of one element [STATE-5].
  asked "a part of a run the loop makes shorter after it" arrayOnly []
    ["let part = &v^[0_u64..3_u64];", "for (i in 0_u64..2_u64) {", "  let sub = &part^[0_u64..2_u64];",
     "  set part = &v^[0_u64..1_u64];", "}", "return 0_u64;"] ["range"]]

#eval FirstCaseCorners.expectNone "what a state refuses" <|
  (rows ++ places ++ subscripts ++ invariants ++ ends ++ leavings ++ parts).flatMap (·.problems)

/-! ## The length of a formed run [REF-4]

The one measure `len` of a run's reference equals its endpoints' difference. -/

/-- What the state at the end of a function `of` with this body says of
`part^.len`: whether it derives that it is `n`, and the facts that name the
value the read stands for. -/
def partLength (body : List String) (n : Int) : List String :=
  match treeOf (fnProgram arrayOnly [] body) with
  | none => ["the text derives no tree"]
  | some tree =>
    let src := readSource tree
    let d := typeDeclsOf tree
    let c := Kernel.srcCode (paramsFor []) (sourceParams src (fnInfos tree src d) d) src
    match (statesOf c srcDerives).lookup { fn := "of", pos := [body.length - 1] } with
    | none => ["no state"]
    | some st =>
      let len : Term := .measure (.deref (.name "part")) "len"
      let is := fun op => Stated.rel (.cmp op len (.lit 64 false n))
      if srcDerives st (.entails [] (is .le)) && srcDerives st (.entails [] (is .ge)) then []
      else
        let (view, m) := st.valuesFor ["part"] (requests := some (is .le).readUses)
        let named := (view.facts.filter fun f => (m.length "part").any f.stated.names.contains).map (·.id)
        [s!"part^.len is not derived to be {n}: it reads {m.length "part"}, which the facts {named} name; formation gives " ++
          s!"{(st.facts.filter (·.source == .formation)).map fun f => (f.id, f.stated.names)}"]

#eval FirstCaseCorners.expectNone "a run's length" <|
  partLength ["let part = &v^[1_u64..3_u64];", "return 0_u64;"] 2 ++
  partLength ["let whole = &v^[0_u64..4_u64];", "let part = &whole^[1_u64..2_u64];", "return 0_u64;"] 1

/-! ## Lengths read as expressions at the formation of a run -/

namespace RunLengths

open FirstCaseCorners (problem)

private def passed := include_str "RunLengths/06-passed-A.wf"

/-- Only the upper bound of the range may fail, with both operands available. -/
private def upperOnly : List SiteRejection → Bool
  | [⟨p, .obligation (.entails [] (.rel (.cmp .le (.name hi) (.name len))))⟩] =>
    p.fn == "outer" && p.pos == [0] && hi == "the upper endpoint" && len == "the length"
  | _ => false

/-- A missing state would also reject requirement zero. Check the actual call
and the substituted requirement independently of its verdict. -/
private def forwarding {σ : StateSetting} (c : SrcCode σ) (derive : State σ → Obligation → Bool)
    (short : Bool) : Bool :=
  match c.owedCalls.filter (fun (p, _, _) => p.fn == "outer") with
  | [(p, before, info)] =>
    p.pos == [0] && info.callee == "inner" && (stateAt c derive p).any fun st =>
      let (_, args) := callArgView (st.applyAll before) info
      let expected := fun (o : Obligation) => match o with
        | .holds .requirement 0 (.rel (.cmp .lt (.name i) (.measure (.deref (.name x)) "len"))) none =>
          i == "call argument i" && x == "call argument p"
        | _ => false
      (info.owed args).any expected && match callRejections c derive with
      | [] => !short
      | [r] => short && r.site == info.site && expected r.obligation
      | _ => false
  | _ => false

/-- Record only formed acts with a state. The statement position distinguishes
the endpoint from the later read through the newly bound reference. -/
private def events {σ : StateSetting} (c : SrcCode σ) (derive : State σ → Obligation → Bool)
    (fn : String) : List (SPos × String) :=
  (c.transfers derive).flatMap fun (p, here, acts) =>
    if p.fn != fn then [] else here.toList.flatMap fun st =>
      (st.walkActs acts).filterMap fun (s, a) => do
        guard (a.formedIn s)
        let kind ← match a with
          | .lengthOf .. => some "length"
          | .slice .. | .formRange .. => some "range"
          | .form _ _ [.index _] .. | .refPart _ _ [.index _] .. => some "element"
          | .readThrough _ _ [] => some "deref"
          | .through .. | .write .. => some "write"
          | .readThrough _ _ (.index _ :: _) | .read _ _ (.index _ :: _) => some "indexed read"
          | _ => none
        return (p.pos, kind)

private def check (what text : String) (required : List (SPos × String))
    (past := false) (short := false) (forward := false) (cursor := false) : List String :=
  match treeOf text with
  | none => [s!"{what}: no tree"]
  | some tree =>
    let src := readSource tree
    let d := typeDeclsOf tree
    let prm := paramsFor []
    let sp := sourceParams src (fnInfos tree src d) d
    let c := Kernel.srcCode prm sp src
    let got := refusalsOf sp src c srcDerives
    let seen := events c srcDerives (if cursor then "probe" else "outer")
    let calls := callRejections c srcDerives
    let ok := if forward then forwarding c srcDerives short else calls.isEmpty
    let cursorOk := !cursor || (seen.countP (·.2 == "range") >= 2 &&
      seen.any (·.2 == "write") && seen.any (·.2 == "indexed read"))
    (codeProblems prm src c srcDerives ++
      problem (missingCalls prm sp src c).isEmpty "missing call" ++
      problem (got == { range := if past then 1 else 0 }) s!"refused {repr got}" ++
      problem (!past || upperOnly (rangeRejections c srcDerives)) "expected the upper bound alone" ++
      problem ok s!"unexpected call or requirement at {calls.map (·.site)}" ++
      problem (cursorOk && required.all (seen.contains ·)) s!"formed acts {repr seen}").map (s!"{what}: " ++ ·)

private def pass (arg : String) (short : Bool) : List String :=
  let slice := "&q^[0_u64..q^.len]"
  let text := passed.replace slice arg
  let required := [([1], "element"), ([2], "deref")]
  let atCall := if arg == "q" then [] else if short then [([0], "range")]
    else [([0], "length"), ([0], "range")]
  problem ((passed.splitOn slice).length == 2 && (arg == slice || text != passed)) "forwarded argument" ++
    check arg text (atCall ++ required) (forward := true) (short := short)

#eval FirstCaseCorners.expectNone "captured lengths" <|
  check "direct" (include_str "RunLengths/06-up-to-len-A.wf")
    [([0], "length"), ([0], "range"), ([1], "length")] ++
  check "bound" (include_str "RunLengths/06-up-to-n-A.wf")
    [([0], "length"), ([1], "range"), ([2], "length")] ++
  check "past" (include_str "RunLengths/06-past-len-R.wf")
    [([0], "range"), ([1], "length")] (past := true) ++
  pass "&q^[0_u64..q^.len]" false ++ pass "q" false ++ pass "&q^[0_u64..i]" true ++
  check "cursor" (include_str "../../tests/conformance/cases/ref4-pos-loop-cursor-length-kept-across-a-field-write.wf")
    [([0], "length"), ([0], "range")] (cursor := true)

end RunLengths

/-! ## An invariant beside a named constant [REL-2, REL-3, TYPE-6]

The fragment's setting folds no named constant, so these relations are judged in
a state with no binding, under a setting with the constant `limit` of value 3. -/

def limited : StateSetting :=
  { sourceStateSettingOf {} with
    constant := fun x => if x == "limit" then some (.int .u64, some 3) else none }

/-- How many faults the formation finds in an invariant at each place. -/
def beside (s : Stated) : List Nat :=
  [PlaceKind.headerInvariant, .localInvariant].map fun k =>
    (unformedAt (σ := limited) [({ fn := "f", pos := [0] }, k, some {}, [s])]).length

/-- `forall (x in 0..hi): x <= 3`. -/
def upTo (x : String) (hi : Term) : Stated :=
  .range { name := "low", binders := [⟨x, .lit 64 false 0, hi⟩], guards := []
           concl := [.cmp .le (.name x) (.lit 64 false 3)] }

-- The constant is a value of a relation at every place [REL-2], and a name
-- nothing declares is none.
#guard beside (.rel (.cmp .le (.name "limit") (.lit 64 false 3))) == [0, 0]
#guard beside (.rel (.cmp .le (.name "other") (.lit 64 false 3))) == [1, 1]
#guard beside (upTo "k" (.name "limit")) == [0, 0]
-- A bound variable may not have its name [TYPE-6].
#guard beside (upTo "k" (.lit 64 false 2)) == [0, 0]
#guard beside (upTo "limit" (.lit 64 false 2)) == [1, 1]

end StateJudgmentsTesting
