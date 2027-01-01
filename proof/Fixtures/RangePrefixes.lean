import Fixtures.ReadBodies
import Fixtures.SiteStates
import Fixtures.StateJudgmentsTesting

/-!
# A later range's endpoint that reads through a reference [REL-4, REF-2]

REL-4 owes each read of a range's endpoints under the ranges before it, a
read's prefixes first, and a referent selection is defined where its reference
is valid. So the prefix `r^` of `r^.len` or of `r^[i]` is owed by itself, and
what follows it does not decide it. The programs write such an endpoint where a
clause may have one: a requirement, a postcondition and a loop's header. Their
verdicts are the specification's, and the compiler's agree
(`research/investigations/spec-redesign/S5-PREMISES/2451.md`).
-/

namespace RangePrefixes

open Kernel Fixture DeclaredPlaces StateJudgmentsProbe StateJudgmentsTesting

/-! ## The programs -/

def range : String := "of(r: &[u64]) -> made: u64 pure"
def array : String := "of(r: &Array<u64, 4>) -> made: u64 pure"
def two : String := "requires r^.len == 2_u64"
def plainly : List String := ["return 4_u64;"]

/-- `i in 0..last, j in i..hi`. -/
def ordered (hi : String) (last : String := "1_u64") : String :=
  s!"forall ordered(i in 0_u64..{last}, j in i..{hi}): i <= j"

/-- No two positions hold the same element. -/
def distinct : String :=
  "forall distinct(p in 0_u64..r^.len, q in 0_u64..r^.len) when r^[p] == r^[q]: p == q"

/-- A loop whose header states `clause`, then the return. -/
def looping (clause : String) : List String :=
  ["for (", "  k in 0_u64..2_u64,", s!"  invariant {clause}", ") {", "  let t = 1_u64;", "}", "return 4_u64;"]

/-- A definedness obligation, as its number of binders and its term, or what
else a place is refused for. -/
def owedText : Obligation → String
  | .defined _ _ t => s!"0: {t.key}"
  | .scopedDefined _ _ bs t => s!"{bs.length}: {t.key}"
  | _ => "a clause"

/-- The definedness of `t` under `n` binders. -/
def undefined (n : Nat) (t : Term) : String := s!"{n}: {t.key}"

/-- What each place of a program is refused for: the states' judgments and the
loops' headers, which are judged apart from them. -/
def refusals (text : String) : List String :=
  match treeOf text with
  | none => ["no tree"]
  | some tree =>
    let src := readSource tree
    let d := typeDeclsOf tree
    let prm := paramsFor []
    let sp := readingOf { what := "", text, refused := [] } src tree d
    let c := Kernel.srcCode prm sp src
    let judged := (stateRejections sp src c srcDerives).map fun x => match x.fault with
      | .obligation o => "state " ++ owedText o
      | _ => "state, no obligation"
    let headers := c.table.filterMap fun (q, i) => match i with
      | .header e acts h =>
        match stateAt c srcDerives e with
        | none => some "header without a state"
        | some st => (headerRejection srcDerives h (st.applyAll acts)
            ((SymCode.nextInputs c q).filterMap fun (p, acts) => (stateAt c srcDerives p).map (·.applyAll acts))).map
              fun x => "header " ++ owedText x.obligation
      | _ => none
    judged ++ headers ++
      (incompleteFlow prm src c (statesOf c srcDerives)).map fun p => s!"no way on at {p.pos}"

/-- Whether a header of the program owes an invariant: a header that owes none
refuses none. -/
def owesAtHeader (text : String) : Bool :=
  (treeOf text).any fun tree => (symOf tree).table.any fun (_, i) => match i with
    | .header _ _ h => !h.invariants.isEmpty
    | _ => false

def r : Term := .deref (.name "r")
def element : Term := .index r (.name "i")

structure Case where
  what : String
  text : String
  refused : List String := []
  header : Bool := false

def at_ (what sig : String) (clauses : List String) (refused : List String := []) : Case :=
  { what, text := fnProgram sig clauses plainly, refused }

def header (what sig : String) (clauses : List String) (clause : String) (refused : List String := []) : Case :=
  { what, text := fnProgram sig clauses (looping clause), refused, header := true }

def Case.problems (c : Case) : List String :=
  let got := refusals c.text
  (if got == c.refused then [] else [s!"{c.what}: refused for {got}, not for {c.refused}"]) ++
    (if c.header && !owesAtHeader c.text then [s!"{c.what}: no header owes an invariant"] else [])

def report (what : String) (cases : List Case) : IO Unit :=
  FirstCaseCorners.expectNone what (cases.flatMap Case.problems)

/-! ## Where the reference is valid -/

#eval report "a range's prefix in a later endpoint" [
  at_ "a requirement's length" range ["requires " ++ ordered "r^.len"],
  at_ "a requirement on two positions" range ["requires " ++ distinct],
  at_ "a requirement's element" range [two, "requires " ++ ordered "r^[i]"],
  at_ "a postcondition's length" range ["ensures " ++ ordered "r^.len"],
  at_ "a postcondition's element" range [two, "ensures " ++ ordered "r^[i]"],
  { what := "a postcondition's length at entry"
    text := fnProgram "of(r: &[u64]) -> made: u64 writes(r)"
      ["requires 1_u64 <= r^.len", "ensures " ++ ordered "entry(r)^.len"] ["set r^[0_u64] = 1_u64;", "return 4_u64;"] },
  header "a header's length" range [two] (ordered "r^.len"),
  header "a header's element" range [two] (ordered "r^[i]")]

-- One array is a single value, which the comparison of `r^` with itself finds.
#eval report "an array's prefix in a later endpoint" [
  at_ "a requirement's length" array ["requires " ++ ordered "r^.len"],
  at_ "a postcondition's element" array ["ensures " ++ ordered "r^[i]"],
  header "a header's element" array [] (ordered "r^[i]")]

/-! ## What follows the prefix is owed by itself -/

#eval report "an element out of the range" [
  at_ "a requirement's element" range ["requires " ++ ordered "r^[i]" "9_u64"] ["state " ++ undefined 1 element],
  at_ "a postcondition's element" range ["ensures " ++ ordered "r^[i]" "9_u64"] ["state " ++ undefined 1 element],
  header "a header's element" range [two] (ordered "r^[i]" "9_u64") ["header " ++ undefined 1 element]]

/-! ## A reference that has ended [REF-2]

The states say where a reference points. Whether it still may be read is the
ownership judgment's, which reads what each header states. -/

def afterwards (changed : Bool) (clause : String) : String :=
  "fn of() -> made: u64 pure { let a = array_filled::<u64, 3>(value: 1_u64); let r = &a[0_u64..2_u64]; " ++
  "let fresh = array_filled::<u64, 3>(value: 9_u64); " ++ (if changed then "set a = fresh; " else "") ++
  "for (k in 0_u64..2_u64, invariant " ++ clause ++ ") { let t = 1_u64; } return 4_u64; } "

#eval FirstCaseCorners.expectNone "a header that reads an ended reference" <|
  ["r^.len", "r^[i]"].flatMap fun hi => [false, true].filterMap fun changed =>
    let got := ReadBodies.Fixtures.verdictOf (afterwards changed (ordered hi))
    if got == (if changed then ["REF-2"] else []) then none else some s!"{hi}, changed {changed}: {got}"

/-! ## One derivation, asked directly -/

def zero : Term := .lit 64 false 0
def first : Binder := { var := "i", lo := zero, hi := .lit 64 false 1 }

/-- The bound of a quotient `q` by each `m`, as an operation's row gives it. -/
def quotientRow : Fact :=
  let m : Term := .name "m"
  { id := "quotient", cond := [], source := .row
    stated := .range { name := "", binders := [{ var := "m", lo := zero, hi := .lit 64 false (2 ^ 63) }],
                       guards := [.cmp .le (.name "n") m], concl := [.cmp .le (.name "n") m] } }

/-- What the state at the function's exit answers of some questions. -/
def answers : Except String (List (String × Bool × Bool)) := do
  let text := fnProgram "of(r: &[u64], n: u64) -> made: u64 pure" ["ensures " ++ ordered "r^.len"] plainly
  let some tree := treeOf text | throw "no tree"
  let src := readSource tree
  let d := typeDeclsOf tree
  let sp := readingOf { what := "", text, refused := [] } src tree d
  let c := Kernel.srcCode (paramsFor []) sp src
  let some sig := (src.fn? "of").bind sp.entry | throw "no entry"
  let [x] := c.exits.filter (·.point.fn == "of") | throw "expected one exit"
  let some st := stateAt c srcDerives x.point | throw "no state at the exit"
  let st := exitView sig st (st.canon x.value)
  let under := fun (bs : List Binder) (t : Term) => Obligation.scopedDefined .postcondition 0 bs t
  let derive := fun (s : State (sourceStateSettingOf d)) (o : Obligation) => ObligationProblem.derives s o
  let withRow := { st with facts := st.facts ++ [quotientRow] }
  unless withRow.facts.any (fun f => (rowFamily f).isSome) && !(st.facts.any fun f => (rowFamily f).isSome) do
    throw "the row's fact is no quotient family"
  return [
    ("the prefix", derive st (under [first] r), true),
    ("the prefix at entry", derive st (under [first] (.deref (.entry (.name "r")))), true),
    ("the prefix under two ranges", derive st (under [first, { var := "j", lo := .name "i", hi := .measure r "len" }] r), true),
    ("a binder of the reference's name", derive st (under [{ first with var := "r" }] r), false),
    ("an earlier endpoint with no value", derive st (under [{ first with hi := .index r zero }] r), false),
    ("a name the state does not know", derive st (under [first] (.deref (.name "s"))), false),
    ("a state without the reference", derive { st with names := st.names.filter (·.1 != "r") } (under [first] r), false),
    ("the element beside the prefix", derive st (under [first] (.index r zero)), false),
    -- Definedness gives a range no value.
    ("a range compared with itself", derive st (.holds .postcondition 0 (.rel (.paired r r)) none), false),
    ("the same under a range", derive st
      (.holds .postcondition 0 (.range { name := "", binders := [first], guards := [], concl := [.paired r r] }) none), false),
    ("the prefix beside a quotient's row", rowDerives withRow (.defined .postcondition 0 r), true),
    ("the same under a range", rowDerives withRow (under [first] r), true),
    ("the length beside a quotient's row", rowDerives withRow (under [first] (.measure r "len")), true),
    ("the element beside a quotient's row", rowDerives withRow (under [first] (.index r zero)), false),
    ("a hidden reference beside a quotient's row", rowDerives withRow (under [{ first with var := "r" }] r), false)]

#eval show IO Unit from do
  match answers with
  | .error e => throw (IO.userError e)
  | .ok xs => FirstCaseCorners.expectNone "the definedness of a prefix" <|
      xs.filterMap fun (what, got, want) => if got == want then none else some s!"{what}: {got}"

/-! ## A loop after a division, judged as a parallel member is -/

/-- What the loops' headers of `of` are refused for in the states of the sites.
`r` is the parameter, which they read as a reference to one value, or a range the
body forms, which has none. -/
def siteHeaders (local_ divides : Bool) (hi : String) : Option (List String) := do
  let src := SiteStates.programOf <|
    [s!"fn of({if local_ then "s" else "r"}: &[u64], n: u64, d: u64) -> made: u64 pure contract \{", "  requires 1_u64 <= d;"] ++
      (if local_ then [] else [s!"  {two};"]) ++ ["} {"] ++
      (if local_ then ["  let a = array_filled::<u64, 3>(value: 1_u64);", "  let r = &a[0_u64..2_u64];"] else []) ++
      (if divides then ["  let q = n / d;"] else []) ++ (looping (ordered hi)).map ("  " ++ ·) ++ ["}"]
  let f ← src.fn? "of"
  let c := siteSym secondCaseParams src f
  let derives := siteDerivationFor src c
  let states := siteStatesOf c derives
  let heads := c.table.filterMap fun (q, i) => match i with
    | .header e acts h => some (q, e, acts, h)
    | _ => none
  guard (!heads.isEmpty && heads.all fun (_, _, _, h) => !h.invariants.isEmpty)
  let found ← heads.mapM fun (q, e, acts, h) => do
    let st ← states.lookup e
    guard ((st.facts.any fun f => (rowFamily f).isSome) == divides)
    let nexts ← ((c.nexts.lookup q).getD []).mapM fun (p, back) => (states.lookup p).map fun s => siteActs s back
    return (headerRejection derives h (siteActs st acts) nexts).map fun x => owedText x.obligation
  return found.filterMap id

#eval FirstCaseCorners.expectNone "a header after a division" <|
  [false, true].flatMap fun divides => [(false, "r^.len"), (false, "r^[i]"), (true, "r^.len")].filterMap fun (local_, hi) =>
    let got := siteHeaders local_ divides hi
    if got == some [] then none else some s!"{hi}, formed in the body {local_}, after a division {divides}: {got}"

end RangePrefixes
