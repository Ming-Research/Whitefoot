import Fixtures.DeclaredPlaces
import Fixtures.FirstCaseCorners
import Whitefoot.FirstCaseState

/-!
# Runs of result lists, propagations, starts, exchanges, const arms and made objects (#1785)

Each run is compared with its symbolic code at every step, and the code is
checked beside it: its transfers are formed, and it goes on from every point a
run may reach, those of the runs not taken among them (`codeProblems`). What a
run holds is read off the draft: a call gives its results by position [FN-1],
a propagation binds a success's payload and returns a failure [ERR-3], a
function joins the calls it started as whole statements before it returns
[WAIT-3], an exchange writes both of its places [OP-11], an arm labelled by a
const is selected by its value [GRAM-12, CONST-2], and a call that makes an
object gives its handle to whatever takes the call's value [EXEC-2].

The programs with shared objects run under the first concurrent case's
setting, whose types have handles, and the others under the fragment's. The
stand-in derivation reads no value past a write beside it and no field of a
call's result (`IntervalTheory.readTerm`), so what a postcondition says of one
result, and which places an exchange leaves alone, are read from the state. Each
control changes one step of the code, or drops one edge of it, and is found.
-/

namespace DeclaredPlaces.StatementStepsTesting

open Kernel Fixture

/-- A program, the bindings that own a value a release takes, the values
bindings of `main` hold in its run, each by its name and its statement, and
values the state at a statement does not derive for a binding. -/
private structure Trial where
  what : String
  text : String
  owned : List String := []
  holds : List (String × SPos × Int) := []
  stale : List (SPos × String × Int) := []

private def Trial.failures (t : Trial) : List String :=
  problems t.what t.text (prm := releasing t.owned) ++ unfinished t.what t.text (releasing t.owned) ++
    (t.holds.filterMap fun (x, pos, n) =>
      if endHolds t.text x pos n then none else some s!"{t.what}: {x} never holds {n}") ++
    t.stale.filterMap fun (pos, x, n) =>
      if (derivedValues t.text pos x [n]).isEmpty then none else some s!"{t.what}: the state at {pos} derives {x} = {n}"

private def report (what : String) (ts : List Trial) : IO Unit := do
  let bad := ts.flatMap Trial.failures
  unless bad.isEmpty do throw (IO.userError (what ++ ": " ++ " | ".intercalate bad))

private def expect (what : String) (holds : Bool) : List String := if holds then [] else [what]

private def tokenDecl := "nocopy struct Token {\n  number: u64;\n  mark: u64;\n}\n\n"

/-- A function's text: its header, then its body's lines. -/
private def fnText (header : String) (body : List String) : String :=
  s!"fn {header} \{\n" ++ String.join (body.map ("  " ++ · ++ "\n")) ++ "}\n\n"

private def keep := "let keep = Token(number: n, mark: 2_u64);"

/-! ## Result lists [FN-1] -/

private def halvesDecl := fnText "halves(n: u64) -> (a: u64, b: u64) pure" ["return n, 4_u64;"]

private def listUsed := program halvesDecl ["  let (a, b) = halves(n: 6_u64);", "  let c = a +wrap b;", "  let y = c;"]

private def ensured := program
  "fn halves(n: u64) -> (a: u64, b: u64) pure contract {\n  ensures b == 4_u64;\n} {\n  return n, 4_u64;\n}\n\n"
  ["  let (c, d) = halves(n: 6_u64);", "  let y = d;"]

private def lists : List Trial := [
  { what := "results used in an operation", text := listUsed, holds := [("a", [0], 6), ("b", [0], 4), ("y", [2], 10)] },
  { what := "postcondition on the second result"
    text := ensured
    holds := [("y", [1], 4)], stale := [([1], "c", 4)] },
  { what := "list returned with a release", owned := ["keep"]
    text := program (tokenDecl ++ fnText "kept(n: u64) -> (a: u64, b: u64) pure"
        [keep, "let m = keep.mark;", "return n +wrap 1_u64, m;"])
      ["  let (a, b) = kept(n: 6_u64);", "  let y = a;", "  let z = b;"]
    holds := [("y", [1], 7), ("z", [2], 2)] },
  { what := "list bound in a loop"
    text := program halvesDecl ["  let k = 0_u64;", "  for (i in 0_u64..2_u64) {", "    let (a, b) = halves(n: i);",
      "    set k = k +wrap b;", "  }", "  let y = k;"]
    holds := [("y", [2], 8)] },
  { what := "list bound last in a block"
    text := program halvesDecl ["  for (i in 0_u64..2_u64) {", "    let (a, b) = halves(n: i);", "  }", "  let y = 1_u64;"]
    holds := [("b", [0, 0, 0], 4), ("y", [1], 1)] }]

#eval report "result lists" lists

/-- The state at a statement of `main`. -/
private def stateAt (tree : Tree) (pos : SPos) : Option (State (sourceStateSettingOf (typeDeclsOf tree))) :=
  (Kernel.statesOf (symOf tree) srcDerives).lookup { fn := "main", pos }

/-- The numbers the facts of the state at `pos` make a field of a call's
result equal to, where the binding `x` holds the value read from that field. -/
private def statedOf (text : String) (pos : SPos) (x : String × SPos) : List Int :=
  (treeOf text).toList.flatMap fun tree => (stateAt tree pos).toList.flatMap fun st =>
    let field : Option (String × String) := do
      let ver ← st.rootVer (binderName x.1 x.2)
      let .ver (.value v) := (← st.node? ver).kind | none
      let .val (.read list [.field f]) := (← st.node? (st.canon v)).kind | none
      let .ver (.value given) := (← st.node? list).kind | none
      return (st.canon given, f)
    st.facts.filterMap fun a =>
      match a.stated with
      | .rel (.cmp .eq (.field (.name given) f) (.lit _ _ n)) => if a.plain && field == some (given, f) then some n else none
      | _ => none

-- The postcondition `b == 4` is a fact about the second binding's value alone.
#guard statedOf ensured [1] ("d", [0]) == [4]
#guard statedOf ensured [1] ("c", [0]) == []

/-! ## Propagations [ERR-3] -/

private def checkedDecl := sumDecl ++ fnText "checked(n: u64) -> made: Sum pure"
  ["if n == 0_u64 {", "  let o = Overflow();", "  return Err(error: o);", "}", "return Ok(value: n);"]

/-- `main` calls `attempt` with `n` and tells a success's payload, or 9 for a
failure. -/
private def attempted (decls : String) (n : Nat) (body : List String) (waits : Bool := false) : String :=
  let text := program (tokenDecl ++ checkedDecl ++ decls ++
      fnText s!"attempt(n: u64) -> made: Sum pure{if waits then " waits" else ""}" body)
    [s!"  let r = attempt(n: {n}_u64);", "  let y = match r {", "    Ok(value: v) => {", "      give v;", "    }",
      "    Err(error: o) => {", "      give 9_u64;", "    }", "  }", "  let z = y;"]
  if waits then text.replace "ExitStatus pure {" "ExitStatus pure waits {" else text

private def ofCall := ["let v = propagate checked(n: n);", "let w = v +wrap 1_u64;", "return Ok(value: w);"]
private def ofBinding := ["let c = checked(n: n);", "let v = propagate c;", "let w = v +wrap 1_u64;", "return Ok(value: w);"]

private def propagations : List Trial :=
  ([(6, 7), (0, 9)] : List (Nat × Int)).flatMap (fun (n, y) => [
    { what := s!"propagated call from {n}", text := attempted "" n ofCall, holds := [("z", [2], y)] },
    { what := s!"propagated binding from {n}", text := attempted "" n ofBinding, holds := [("z", [2], y)] },
    { what := s!"propagated call from {n}, with a release", text := attempted "" n (keep :: ofCall), owned := ["keep"],
      holds := [("z", [2], y)] },
    { what := s!"propagated binding from {n}, with a release", text := attempted "" n (keep :: ofBinding), owned := ["keep"],
      holds := [("z", [2], y)] }]) ++
  ([(1, 6), (0, 9)] : List (Nat × Int)).map fun (first, y) =>
    { what := s!"propagation in a loop from {first}", owned := ["keep"], holds := [("z", [2], y)]
      text := attempted "" 4 [keep, "let t = 0_u64;", s!"for (i in {first}_u64..n) \{", "  let v = propagate checked(n: i);",
        "  set t = t +wrap v;", "}", "return Ok(value: t);"] }

#eval report "propagations" propagations

/-! ## Calls started as whole statements [WAIT-3] -/

private def renewDecl := fnText "renew(n: u64) -> made: u64 pure waits" ["return n;"]

private def waiting (decls : String) (body : List String) : String :=
  (program decls body).replace "ExitStatus pure {" "ExitStatus pure waits {"

private def worked (body : List String) : String :=
  waiting (tokenDecl ++ renewDecl ++ fnText "work(n: u64) -> made: u64 pure waits" body) ["  let x = work(n: 6_u64);", "  let y = x;"]

private def starts : List Trial := [
  { what := "one start", text := waiting renewDecl ["  spawn renew(n: 6_u64);", "  let y = 1_u64;"], holds := [("y", [1], 1)] },
  { what := "two starts", holds := [("y", [3], 5)]
    text := waiting renewDecl ["  spawn renew(n: 6_u64);", "  let k = 5_u64;", "  spawn renew(n: k);", "  let y = k;"] },
  { what := "start given a part", holds := [("y", [2], 1)]
    text := waiting (purseDecl ++ fnText "eat(token: Token) -> made: u64 pure waits" ["return token.number;"])
      ["  let s = make_purse(first: 6_u64);", "  spawn eat(token: move s.token);", "  let y = 1_u64;"] },
  { what := "start last in a block that binds", holds := [("y", [2], 5)]
    text := waiting renewDecl ["  let k = 5_u64;", "  if k == 5_u64 {", "    let w = 2_u64;", "    spawn renew(n: w);", "  }",
      "  let y = k;"] },
  { what := "starts in a loop", holds := [("y", [1], 1)]
    text := waiting renewDecl ["  for (i in 0_u64..2_u64) {", "    spawn renew(n: i);", "  }", "  let y = 1_u64;"] },
  { what := "start before a returned value", text := worked ["spawn renew(n: n);", "return n;"], holds := [("y", [1], 6)] },
  { what := "start before a returned value, with a release", owned := ["keep"], holds := [("y", [1], 6)]
    text := worked [keep, "spawn renew(n: n);", "return n;"] },
  { what := "start before a returned call, with a release", owned := ["keep"], holds := [("y", [1], 6)]
    text := worked [keep, "spawn renew(n: n);", "return renew(n: n);"] }] ++
  ([(6, 7), (0, 9)] : List (Nat × Int)).map fun (n, y) =>
    { what := s!"propagation from {n} after a start, with a release", owned := ["keep"], holds := [("z", [2], y)]
      text := attempted renewDecl n (keep :: "spawn renew(n: n);" :: ofCall) true }

#eval report "whole-statement starts" starts

/-! ## The exchange [OP-11]

Most trials exchange numbers, each read after it. OP-11 rejects an exchange of
copy places, which neither the rows nor the code judges, and their steps are
those of owned places, which the first trial exchanges. -/

private def swapped (place other : String) := s!"  swap(first: &{place}, second: &{other});"
private def scalars := ["  let a = 1_u64;", "  let b = 2_u64;"]
private def reads (x y : String) := [s!"  let y = {x};", s!"  let z = {y};", "  let w = z;"]
private def thrice (body : List String) := ["  for (i in 0_u64..3_u64) {"] ++ body.map ("  " ++ ·) ++ ["  }"]

private def threeDecl := "struct Three {\n  left: u64;\n  mid: u64;\n  right: u64;\n}\n\n"
private def three := "  let p = Three(left: 1_u64, mid: 7_u64, right: 2_u64);"
private def array := ["  let v = array_filled::<u64, 3>(value: 1_u64);", "  set v[1_u64] = 7_u64;", "  set v[2_u64] = 2_u64;"]

/-- What two exchanged places at the statements `i` and `i + 1` hold, 2 and
then 1, and that neither is still derived to hold what it held before. -/
private def crossed (what text : String) (i : Nat) : Trial :=
  { what, text, holds := [("y", [i], 2), ("z", [i + 1], 1)], stale := [([i + 1], "y", 1), ([i + 2], "z", 2)] }

private def fieldsInLoop := program threeDecl ([three] ++ thrice [swapped "p.left" "p.right"] ++ reads "p.left" "p.right" ++
  ["  let m = p.mid;", "  let e = m;"])
private def elementsInLoop := program "" (array ++ thrice [swapped "v[0_u64]" "v[2_u64]"] ++ reads "v[0_u64]" "v[2_u64]")
private def fields := program threeDecl ([three, swapped "p.left" "p.right"] ++ reads "p.left" "p.right" ++
  ["  let m = p.mid;", "  let e = m;"])

private def elements := program "" (array ++ [swapped "v[0_u64]" "v[2_u64]"] ++ reads "v[0_u64]" "v[2_u64]" ++
  ["  let m = v[1_u64];", "  let e = m;"])

private def exchanges : List Trial := [
  crossed "two owned bindings" (program tokenDecl (["  let a = Token(number: 1_u64, mark: 3_u64);",
    "  let b = Token(number: 2_u64, mark: 4_u64);", swapped "a" "b"] ++ reads "a.number" "b.number")) 3,
  crossed "two bindings" (program "" (scalars ++ [swapped "a" "b"] ++ reads "a" "b")) 3,
  crossed "two bindings, the exchange bound" (program "" (scalars ++ ["  let u = swap(first: &a, second: &b);"] ++ reads "a" "b")) 3,
  crossed "two bindings, the exchange delivered" (program "" (scalars ++ ["  let u = if a == 1_u64 {",
    "    give swap(first: &a, second: &b);", "  } else {", "    give unit;", "  }"] ++ reads "a" "b")) 3,
  crossed "two bindings in a loop" (program "" (scalars ++ thrice [swapped "a" "b"] ++ reads "a" "b")) 3,
  crossed "fields through references" (program pairDecl (["  let p = Pair(left: 1_u64, right: 5_u64);",
    "  let q = Pair(left: 2_u64, right: 5_u64);", "  let r = &p.left;", "  let t = &q.left;", "  swap(first: r, second: t);"] ++
    reads "p.left" "q.left")) 5,
  { what := "one place twice", holds := [("y", [2], 1)]
    text := program "" ["  let a = 1_u64;", swapped "a" "a", "  let y = a;", "  let w = y;"] },
  crossed "two fields of one struct" fields 2,
  crossed "two fields of one struct in a loop" fieldsInLoop 2,
  crossed "two elements" elements 4,
  crossed "two elements in a loop" elementsInLoop 4]

#eval report "exchanges" exchanges

/-- The places of a root the calls before a statement of `main` give new
values, a literal subscript as its number. -/
private def callsWrite (text : String) (pos : SPos) (root : String) : List (List String) :=
  (treeOf text).toList.flatMap fun tree => (stateAt tree pos).toList.flatMap fun st =>
    st.nodes.filterMap fun n =>
      match n.kind with
      | .ver (.region _ _ src row) =>
        if src.root != root || row.selection != .whole then none
        else (st.singleTarget src.ref).map fun t => pathText ((t.path ++ row.path ++ row.suffix).map fun (s : SStep) =>
          match s with
          | .index i => (match st.termOf i with | .lit _ _ z => .index (toString z) | _ => .index i)
          | s => s)
      | _ => none

-- An exchange in a straight program writes its two places and no third place
-- of their root, whose value stays the one it held [OP-11, STATE-3].
#eval show IO Unit from do
  let only := fun (what text : String) (pos : SPos) (root : String) (places : List (List String)) =>
    let got := callsWrite text pos root
    expect s!"{what}: the exchange writes {got}, not {places}" (got.length == places.length && places.all got.contains)
  let bad := only "two fields of one struct" fields [2] (binderName "p" [0]) [[".left"], [".right"]] ++
    only "two elements" elements [4] (binderName "v" [0]) [["[0]"], ["[2]"]]
  unless bad.isEmpty do throw (IO.userError (" | ".intercalate bad))

#eval show IO Unit from do
  let listed := fun (text : String) (loop : SPos) (writes : List (String × List String)) =>
    let got := (headerWrites text loop).getD []
    expect s!"the header at {loop} lists {got}, not {writes}" (got.length == writes.length && writes.all got.contains)
  let bad := listed fieldsInLoop [1] [(binderName "p" [0], [".left"]), (binderName "p" [0], [".right"])] ++
    listed elementsInLoop [3] [(binderName "v" [0], ["[*]"])]
  unless bad.isEmpty do throw (IO.userError (" | ".intercalate bad))

/-! ## Arms labelled by a const [GRAM-12, CONST-2] -/

private def constDecls := "const low: u64 = 3_u64;\n\nconst high: u64 = 7_u64;\n\nconst third: u64 = low;\n\n"

private def armed (k : Nat) (first : String) := program constDecls [s!"  let k = {k}_u64;", "  let e = 0_u64;", "  match k {",
  s!"    {first} => \{", "      set e = 1_u64;", "    }", "    high => {", "      set e = 2_u64;", "    }", "    else => {",
  "      set e = 5_u64;", "    }", "  }", "  let y = e;"]

private def armedValue (k : Nat) := program constDecls [s!"  let k = {k}_u64;", "  let e = match k {",
  "    low => {", "      give 1_u64;", "    }", "    high => {", "      give 2_u64;", "    }", "    else => {",
  "      give 5_u64;", "    }", "  }", "  let y = e;"]

private def constArms : List Trial :=
  ([(3, 1), (7, 2), (9, 5)] : List (Nat × Int)).flatMap fun (k, y) => [
    { what := s!"const arms from {k}", text := armed k "low", holds := [("y", [3], y)] },
    { what := s!"const arms from {k}, one named by another const", text := armed k "third", holds := [("y", [3], y)] },
    { what := s!"const arms of a value from {k}", text := armedValue k, holds := [("y", [2], y)] }]

#eval report "const arms" constArms

/-! ## Objects made outside a binding [EXEC-2] -/

/-- A program of the first concurrent case's setting, whose `main` binds `k`
to 3 first, and the handles its scopes release. -/
private structure Made where
  what : String
  text : String
  handles : List (String × String)

private def made (what : String) (decls : String) (body : List String) (handles : List (String × String)) : Made :=
  { what, handles
    text := decls ++ "fn main() -> status: std::process::ExitStatus pure {\n  let k = 3_u64;\n" ++
      String.join (body.map ("  " ++ · ++ "\n")) ++ "  return std::process::exit_status(code: 0_u8);\n}\n" }

private def Made.params (t : Made) : RowParams := FirstCaseCorners.releasing t.handles

private def Made.sym (t : Made) (src : Source) : SrcCode firstCaseStateSetting :=
  srcCode t.params (stateParamsOf t.params src) src

private def Made.run (t : Made) (src : Source) (c : SrcCode firstCaseStateSetting) : List String :=
  runProblemsOf { source := src, params := t.params }
    ({ src, sym := c, derives := firstCaseDerives, hist := fun _ => (), referent := referentBinding } :
      FactsSpec firstCaseStateSetting)

private def Made.failures (t : Made) : List String :=
  (match treeOf t.text with
    | none => ["the text derives no tree"]
    | some tree =>
      let src := readSource tree
      let c := t.sym src
      (t.run src c).take 2 ++ codeProblems t.params src c firstCaseDerives).map (s!"{t.what}: " ++ ·)

private def newCell (n : String) := s!"shared_new::<u64>(value: {n})"
private def shareOf (x : String) := s!"shared_share::<u64>(shared: &{x})"
private def named (x : String) := [s!"atomic s = &{x} \{", "  set s^ = 5_u64;", "}"]
private def inMain (xs : List (String × Nat)) : List (String × String) := xs.map fun (x, i) => ("main", binderName x [i])

private def deliveredNew := made "object delivered" ""
  (["let cell = if k == 3_u64 {", s!"  give {newCell "k"};", "} else {", s!"  give {newCell "1_u64"};", "}",
    s!"let twin = {shareOf "cell"};"] ++ named "twin") (inMain [("cell", 1), ("twin", 2)])

private def setNew := made "object assigned" ""
  ([s!"let cell = {newCell "0_u64"};", "let other = move cell;", s!"set cell = {newCell "k"};"] ++ named "cell")
  (inMain [("cell", 1), ("other", 2)])

private def objects : List Made := [
  deliveredNew,
  made "handle delivered" ""
    ([s!"let cell = {newCell "0_u64"};", "let twin = if k == 3_u64 {", s!"  give {shareOf "cell"};", "} else {",
      s!"  give {newCell "1_u64"};", "}"] ++ named "twin" ++ named "cell") (inMain [("cell", 1), ("twin", 2)]),
  setNew,
  made "handle assigned" ""
    ([s!"let cell = {newCell "0_u64"};", s!"let twin = {newCell "1_u64"};", "let other = move twin;",
      s!"set twin = {shareOf "cell"};"] ++ named "twin") (inMain [("cell", 1), ("twin", 2), ("other", 3)]),
  made "object returned" (fnText "fresh(n: u64) -> made: Shared<u64> pure" [s!"return {newCell "n"};"])
    (["let cell = fresh(n: k);"] ++ named "cell") (inMain [("cell", 1)]),
  made "handle returned with a release" (fnText "fresh(n: u64) -> made: Shared<u64> pure"
      [s!"let keep = {newCell "n"};", s!"return {shareOf "keep"};"])
    (["let cell = fresh(n: k);"] ++ named "cell") (("fresh", binderName "keep" [0]) :: inMain [("cell", 1)])]

#eval show IO Unit from do
  let bad := objects.flatMap Made.failures
  unless bad.isEmpty do throw (IO.userError ("made objects: " ++ " | ".intercalate bad))

/-! ## Controls -/

/-- Whether the comparison finds a run whose code's acts `change` changes. -/
private def finds (text : String) (change : (d : TypeDecls) → Act (sourceStateSettingOf d) → Act (sourceStateSettingOf d)) : Bool :=
  (treeOf text).any fun tree => !(runProblems tree (changed tree fun a => some (change (typeDeclsOf tree) a))).isEmpty

/-- Whether the comparison finds a run whose exchange writes only the place
of its operand `kept`, twice. -/
private def findsExchangeOf (kept text : String) : Bool :=
  (treeOf text).any fun tree =>
    let c := symOf tree
    let c' := { c with table := c.table.map fun (q, i) => (q, match i with
      | .continuation p before info after =>
        if info.callee != "swap" then i
        else .continuation p before { info with refs := info.refs.map fun (x, v) => (x, (info.refs.lookup kept).getD v) } after
      | i => i) }
    !(runProblems tree c').isEmpty

/-- The points `incompleteFlow` names once the edges of a program that
`dropped` names, by source and choice, are gone. -/
private def flowWithout (text : String) (owned : List String) (dropped : SourcePt × Nat) : List SourcePt :=
  (treeOf text).toList.flatMap fun tree =>
    let prm := releasing owned
    let c := symOf tree none prm
    let c' := { c with arrivals := c.arrivals.map fun (key, es) =>
      (key, if key.1 == dropped.1 then es.filter (·.choice != some dropped.2) else es) }
    incompleteFlow prm (readSource tree) c' (Kernel.statesOf c srcDerives)

/-- Whether the comparison finds a run in which another root than the one
that takes it is said to hold a made object. -/
private def findsHolder (t : Made) : Bool :=
  (treeOf t.text).any fun tree =>
    let src := readSource tree
    let c := t.sym src
    let wrong := fun (n : String) => n.endsWith " object" || n.endsWith " result"
    let c' := { c with arrivals := c.arrivals.map fun (key, es) =>
      (key, es.map fun e => { e with owns := e.owns.map fun (n, r) => (n, if wrong n then binderName "k" [0] else r) }) }
    !(t.run src c').isEmpty

/-- The points `incompleteFlow` names in a program whose bindings of a number
an atomic statement opens as handles of an object holding one: the setting
has no shared objects, and the check reads the edges alone. -/
private def flowOpening (text : String) : List SourcePt :=
  (treeOf text).toList.flatMap fun tree =>
    let src := readSource tree
    let d := typeDeclsOf tree
    let c := Kernel.srcCode params { sourceParams src (fnInfos tree src d) d with stateOf := some } src
    incompleteFlow params src c (Kernel.statesOf c srcDerives)

-- A propagation in an atomic block has no edge for its outcomes, and a return
-- there none, as the rows do not leave the block by a return. The check names
-- the point of each.
#eval show IO Unit from do
  let only := fun (what : String) (body : List String) (p : SourcePt) =>
    let named := flowOpening (attempted "" 6 body)
    expect s!"{what} in an atomic block: {named.map fun p => (p.fn, p.pos, p.phase)}" (named == [p])
  let bad := only "a propagated call" ["let c = n;", "atomic s = &c {", "  let v = propagate checked(n: n);", "  let w = v +wrap 1_u64;",
      "}", "return Ok(value: n);"] { fn := "attempt", pos := [1, 0, 0], phase := 1 } ++
    only "a propagated binding" ["let c = n;", "let r = checked(n: n);", "atomic s = &c {", "  let v = propagate r;",
      "  let w = v +wrap 1_u64;", "}", "return Ok(value: n);"] { fn := "attempt", pos := [2, 0, 0] } ++
    only "a return" ["let c = n;", "atomic s = &c {", "  return Ok(value: n);", "}", "return Ok(value: n);"]
      { fn := "attempt", pos := [1, 0, 0] }
  unless bad.isEmpty do throw (IO.userError (" | ".intercalate bad))

private def pickedText := program (tokenDecl ++ fnText "picked(n: u64) -> made: u64 pure"
  [keep, "if n == 0_u64 {", "  return 1_u64;", "}", "return n;"]) ["  let x = picked(n: 6_u64);", "  let y = x;"]

#eval show IO Unit from do
  let bad :=
    expect "exchanged result fields are not found" (finds listUsed fun _ => fun
      | .read n r [.field "a"] => .read n r [.field "b"]
      | .read n r [.field "b"] => .read n r [.field "a"]
      | a => a) ++
    expect "exchanged outcomes are not found" (finds (attempted "" 6 ofCall) fun _ => fun
      | .arm v [.variant "Ok", .variant "Err"] k site => .arm v [.variant "Ok", .variant "Err"] (1 - k) site
      | a => a) ++
    expect "another value of a const is not found" ((treeOf (armed 3 "low")).any fun tree =>
      !(runProblems tree (symOf tree none { params with
        constant := fun src x => if x == "low" then some (.int 64 false 4) else params.constant src x })).isEmpty) ++
    expect "a delivered object in another root is not found" (findsHolder deliveredNew) ++
    expect "an assigned object in another root is not found" (findsHolder setNew) ++
    expect "an exchange that leaves its second place is not found" (findsExchangeOf "first" fields) ++
    expect "an exchange that leaves its first place is not found" (findsExchangeOf "second" fields) ++
    (let test : SourcePt := { fn := "attempt", pos := [1], phase := 1 }
     let named := flowWithout (attempted "" 6 (keep :: ofCall)) ["keep"] (test, 1)
     expect s!"a propagation without its failure's edge: {named.map fun p => (p.fn, p.pos, p.phase)}" (named == [test])) ++
    (let ret : SourcePt := { fn := "picked", pos := [1, 0, 0] }
     let named := flowWithout pickedText ["keep"] (ret, 0)
     expect s!"a return not taken, without its edge: {named.map fun p => (p.fn, p.pos, p.phase)}" (named == [ret])) ++
    (let joined : SourcePt := { fn := "work", pos := [2], phase := 9 }
     let named := flowWithout (worked [keep, "spawn renew(n: n);", "return n;"]) ["keep"] (joined, 0)
     expect s!"a join of started calls without its edge: {named.map fun p => (p.fn, p.pos, p.phase)}" (named == [joined]))
  unless bad.isEmpty do throw (IO.userError ("controls: " ++ " | ".intercalate bad))

end DeclaredPlaces.StatementStepsTesting
