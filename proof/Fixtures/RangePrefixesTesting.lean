import Fixtures.RangePrefixes

/-!
# Ranges and elements that the first programs of a range's prefix leave out

`RangePrefixes.lean` holds the first range at a constant, the element an
integer, the reference one that is never bound again, and the loop's body
empty. Here the first range ends at the length itself or is empty, the element
is read in the lower end, in another range, or below a structure or an array,
the reference is joined or bound again, and the body writes. Each verdict is
worked out from REL-4 with TYPE-12 for the elements, REF-4 for the length of a
range, MSR-3 for the version a postcondition reads, and REF-2 for when a
reference ends; `whitefootc --check` gives the same ones.
-/

namespace RangePrefixesTesting

open Kernel Fixture DeclaredPlaces StateJudgmentsProbe RangePrefixes

/-- `i in first, j in second`. -/
def over (first second : String) (says : String := "i <= j") : String :=
  s!"forall over(i in {first}, j in {second}): {says}"

def writing : String := "of(r: &[u64]) -> made: u64 writes(r)"
def ofPairs : String := "of(r: &[Pair]) -> made: u64 pure"
def ofArrays : String := "of(r: &[Array<u64, 3>]) -> made: u64 pure"
def besideQ : String := "of(q: &[u64], r: &[u64]) -> made: u64 pure"

/-- Every `i` of the first range is an offset of `r`, whatever its length. -/
def whole : String := over "0_u64..r^.len" "i..r^[i]"

/-- `before`, then a loop whose header states `clause` and whose body is `body`. -/
def around (before : List String) (clause : String) (body : List String := ["let t = 1_u64;"]) : List String :=
  before ++ ["for (", "  k in 0_u64..2_u64,", s!"  invariant {clause}", ") {"] ++ body.map ("  " ++ ·) ++ ["}", "return 4_u64;"]

def body_ (what sig : String) (clauses body : List String) (refused : List String := []) (decls : String := "") : Case :=
  { what, text := fnProgram sig clauses body decls, refused }

def loop_ (what sig : String) (clauses body : List String) (refused : List String := []) : Case :=
  { what, text := fnProgram sig clauses body, refused, header := true }

/-! ## Defined [REL-4, TYPE-12] -/

#eval report "a later endpoint that is defined" [
  at_ "a requirement's element below the length" range ["requires " ++ whole],
  at_ "a postcondition's element below the length" range ["ensures " ++ whole],
  header "a header's element below the length" range [] whole,
  -- No `i` is in the first range, so no element is read.
  at_ "a requirement's element under an empty range" range ["requires " ++ over "0_u64..0_u64" "i..r^[i]"],
  at_ "an element as the lower end" range [two, "ensures " ++ over "0_u64..1_u64" "r^[i]..r^.len" "j <= 1_u64"],
  at_ "an element below another range's length" besideQ
    ["requires q^.len <= r^.len", "requires " ++ over "0_u64..q^.len" "q^[i]..r^[i]"],
  at_ "the element after the first variable's" range ["requires r^.len == 3_u64", "ensures " ++ over "0_u64..2_u64" "i..r^[i + 1_u64]"],
  body_ "a field of an element" ofPairs [two, "requires " ++ over "0_u64..1_u64" "i..r^[i].left"] plainly (decls := pairDecl),
  at_ "an element of an element" ofArrays [two, "requires " ++ over "0_u64..1_u64" "i..r^[i][2_u64]"],
  at_ "the length of an element" ofArrays [two, "ensures " ++ over "0_u64..1_u64" "i..r^[i].len"]]

#eval report "the version a later endpoint reads" [
  body_ "an element at entry, written since" writing [two, "ensures " ++ over "0_u64..1_u64" "i..entry(r)^[i]"]
    ["set r^[0_u64] = 1_u64;", "return 4_u64;"],
  body_ "an element at the exit, written" writing [two, "ensures " ++ over "0_u64..1_u64" "i..r^[i]" "j <= 6_u64"]
    ["set r^[0_u64] = 7_u64;", "return 4_u64;"],
  -- MSR-3: the clause reads the argument, which has two elements; the body's new binding has one.
  body_ "an element of a parameter bound again" range [two, "ensures " ++ over "0_u64..2_u64" "i..r^[i]"]
    ["let part = &r^[0_u64..1_u64];", "set r = part;", "return 4_u64;"]]

def part (to : Nat) : String := s!"let part = &r^[0_u64..{to}_u64];"

#eval report "a header's later endpoint" [
  loop_ "an element the body writes" writing [two] (around [] (over "0_u64..1_u64" "i..r^[i]") ["set r^[0_u64] = 1_u64;"]),
  loop_ "a range of the range" range [two] (around [part 1] (over "0_u64..1_u64" "i..part^[i]")),
  loop_ "a range one arm binds again" "of(r: &[u64], n: u64) -> made: u64 pure" [two]
    (around [part 1, "if n == 0_u64 {", "  set part = &r^[0_u64..2_u64];", "}"] (over "0_u64..1_u64" "i..part^.len")),
  loop_ "a range the body binds again" range [two]
    (around [part 2] (over "0_u64..1_u64" "i..part^.len") ["set part = &r^[1_u64..2_u64];"])]

/-! ## Not defined, or not so -/

def nextElement : Term := .index r (.add (.name "i") (.lit 64 false 1))

#eval report "a later endpoint that is refused" [
  at_ "an element within another range's length alone" besideQ ["requires " ++ over "0_u64..q^.len" "i..r^[i]"]
    ["state " ++ undefined 1 element],
  at_ "the element after the last" range [two, "ensures " ++ over "0_u64..2_u64" "i..r^[i + 1_u64]"]
    ["state " ++ undefined 1 nextElement],
  -- `r` has an element there and the range taken of it has none.
  loop_ "an element past a range of the range" range [two] (around [part 1] (over "0_u64..2_u64" "i..part^[i]"))
    ["header " ++ undefined 1 (.index (.deref (.name "part")) (.name "i"))],
  header "a false claim up to the length" range [two] (over "0_u64..1_u64" "i..r^.len" "j <= i") ["header a clause"],
  body_ "a false claim up to an element" writing [two, "ensures " ++ over "0_u64..1_u64" "i..r^[i]" "j <= 5_u64"]
    ["set r^[0_u64] = 7_u64;", "return 4_u64;"] ["state a clause"]]

/-! ## When the reference has ended [REF-2] -/

/-- A range of `a`, a loop whose header reads it, and where `a` is replaced. -/
def replacing (before body after hi : String) : String :=
  "fn of(n: u64) -> made: u64 pure { let a = array_filled::<u64, 3>(value: 1_u64); let r = &a[0_u64..2_u64]; " ++
  "let fresh = array_filled::<u64, 3>(value: 9_u64); " ++ before ++ " for (k in 0_u64..2_u64, invariant " ++
  over "0_u64..1_u64" s!"i..{hi}" ++ ") { let t = 1_u64; " ++ body ++ " } " ++ after ++ " return 4_u64; } "

#eval FirstCaseCorners.expectNone "where the array of a header's range is replaced" <|
  ["r^.len", "r^[i]"].flatMap fun hi => [
    ("in the body", "", "set a = fresh;", "", ["REF-2"]),
    ("in one arm before the loop", "if n == 0_u64 { set a = fresh; }", "", "", ["REF-2"]),
    ("before the range is formed again", "set a = fresh; set r = &a[0_u64..2_u64];", "", "", []),
    ("in the body, and the range formed again", "", "set a = fresh; set r = &a[0_u64..2_u64];", "", []),
    ("after the loop", "", "", "set a = fresh;", []),
    ("one element alone, in the body", "", "set a[0_u64] = 9_u64;", "", [])].filterMap fun (what, before, body, after, rules) =>
      let got := ReadBodies.Fixtures.verdictOf (replacing before body after hi)
      if got == rules then none else some s!"{hi}, {what}: {got}, not {rules}"

/-! ## After a division, judged as a parallel member is

These states hold the quotient's row, whose instances a question selects. -/

/-- What the calls and the headers of `of` are refused for there. The callee
`g` requires `clause` of `s` with `length` elements; `of` passes it a range it
received or one of its own array, and its header states `clause` of it. -/
def afterDivision (own : Bool) (calls : Bool) (clause : String → String) : Option (List String) := do
  let src := SiteStates.programOf <|
    ["fn g(s: &[u64]) -> made: u64 pure contract {", "  requires s^.len == 2_u64;", s!"  requires {clause "s"};", "} {",
      "  return 1_u64;", "}", s!"fn of({if own then "x" else "r"}: &[u64], n: u64, d: u64) -> made: u64 pure contract \{",
      "  requires 1_u64 <= d;"] ++
      (if own then [] else [s!"  {two};"]) ++ ["} {"] ++
      (if own then ["  let a = array_filled::<u64, 3>(value: 1_u64);", "  let r = &a[0_u64..2_u64];"] else []) ++
      ["  let q = n / d;"] ++
      (if calls then ["  let m = g(s: r);", "  return m;"] else (around [] (clause "r")).map ("  " ++ ·)) ++ ["}"]
  let f ← src.fn? "of"
  let c := siteSym secondCaseParams src f
  let derives := siteDerivationFor src c
  let states := siteStatesOf c derives
  let divided := fun (st : SiteState src) => st.facts.any fun f => (rowFamily f).isSome
  if calls then
    guard (c.owedCalls.any fun x => x.2.2.callee == "g")
    let found ← (c.owedCalls.filter (·.2.2.callee == "g")).mapM fun (p, before, info) => do
      let st ← states.lookup p
      guard (divided st)
      return (callRejection derives (some (siteActs st before)) [] info).map (owedText ·.obligation)
    return found.filterMap id
  else
    let heads := c.table.filterMap fun (q, i) => match i with
      | .header e acts h => some (q, e, acts, h)
      | _ => none
    guard (!heads.isEmpty && heads.all fun (_, _, _, h) => !h.invariants.isEmpty)
    let found ← heads.mapM fun (q, e, acts, h) => do
      let st ← states.lookup e
      guard (divided st)
      let nexts ← ((c.nexts.lookup q).getD []).mapM fun (p, back) => (states.lookup p).map fun s => siteActs s back
      return (headerRejection derives h (siteActs st acts) nexts).map (owedText ·.obligation)
    return found.filterMap id

#eval FirstCaseCorners.expectNone "what is owed after a division" <|
  [false, true].flatMap fun own => [
    ("a call up to the length", true, fun (s : String) => over "0_u64..1_u64" s!"i..{s}^.len", []),
    ("a call over the whole range", true, fun s => over s!"0_u64..{s}^.len" s!"i..{s}^.len", []),
    ("a call up to an element", true, fun s => over "0_u64..1_u64" s!"i..{s}^[i]", []),
    ("a false call", true, fun s => over "0_u64..1_u64" s!"i..{s}^.len" "j <= i", ["a clause"]),
    ("a header over the whole range", false, fun s => over s!"0_u64..{s}^.len" s!"i..{s}^.len", []),
    ("a header up to an element", false, fun s => over "0_u64..1_u64" s!"i..{s}^[i]", []),
    ("a header up to an element past the range", false, fun s => over "0_u64..3_u64" s!"i..{s}^[i]",
      [undefined 1 element]),
    ("a false header", false, fun s => over "0_u64..1_u64" s!"i..{s}^.len" "j <= i", ["a clause"])].filterMap
      fun (what, calls, clause, want) =>
        let got := afterDivision own calls clause
        if got == some want then none else some s!"{what}, of its own array {own}: {got}, not {want}"

end RangePrefixesTesting
