import Fixtures.FirstCaseExecution
import Fixtures.SourceStates
import Whitefoot.FactsStep
import Whitefoot.SourceSites
import Whitefoot.StateAcceptance

/-!
# Runs over field places, payload places and payload binders (#1678)

Programs over struct and enum types they declare, beside the probes of
`Runs.lean`: fields mixed with subscripts,
matches in matches, arms that leave by `break`, `continue` and `return`,
arms of different payloads, an operation's result as the scrutinee, and an
empty arm before an invariant and at a loop's end. Each run is checked by
the library's own check of an execution against a symbolic code
(`factsFrom`), which decides STATE-1 with `checkCovers` at every machine and
reports an arrival over no edge. The orders in which bindings leave scope are
those STOR-3 states: innermost scope first, and in reverse declaration order
within each scope.
-/

namespace DeclaredPlaces

open Kernel Fixture

/-- The parameters of these programs' rows, which read an array's or a run's
length. -/
def params : RowParams := measuring

/-! ## Programs -/

def choiceDecl := "enum Choice {\n  Missing();\n  Taken(amount: u64, spare: u64);\n}\n\n" ++
  "fn choose(count: u64) -> made: Choice pure {\n  if count == 0_u64 {\n    return Missing();\n  }\n" ++
  "  return Taken(amount: count, spare: 2_u64);\n}\n\n"

def pairDecl := "struct Pair {\n  left: u64;\n  right: u64;\n}\n\n" ++
  "fn make_pair(first: u64) -> made: Pair pure {\n  return Pair(left: first, right: 3_u64);\n}\n\n"

def purseDecl := "nocopy struct Token {\n  number: u64;\n  mark: u64;\n}\n\n" ++
  "nocopy struct Purse {\n  count: u64;\n  token: Token;\n}\n\n" ++
  "fn make_purse(first: u64) -> made: Purse pure {\n" ++
  "  let made_token = Token(number: first, mark: 4_u64);\n  return Purse(count: 8_u64, token: move made_token);\n}\n\n"

def folderDecl := "nocopy enum Ticket {\n  Blank();\n  Issued(serial: u64, seat: u64);\n}\n\n" ++
  "nocopy struct Folder {\n  label: u64;\n  ticket: Ticket;\n}\n\n" ++
  "fn make_ticket(first: u64) -> made: Ticket pure {\n  return Issued(serial: first, seat: 7_u64);\n}\n\n" ++
  "fn make_folder(first: u64) -> made: Folder pure {\n  if first == 0_u64 {\n" ++
  "    let none = Blank();\n    return Folder(label: 1_u64, ticket: move none);\n  }\n" ++
  "  let some = Issued(serial: first, seat: 7_u64);\n  return Folder(label: 1_u64, ticket: move some);\n}\n\n"

def stockDecl := "nocopy struct Shelf {\n  items: Array<u64, 3>;\n}\n\n" ++
  "nocopy struct Stock {\n  count: u64;\n  shelf: Shelf;\n}\n\n" ++
  "fn make_stock(first: u64) -> made: Stock pure {\n  let items = array_filled::<u64, 3>(value: first);\n" ++
  "  let shelf = Shelf(items: items);\n  return Stock(count: 3_u64, shelf: move shelf);\n}\n\n"

private def rowDecl := "struct Row {\n  used: u64;\n  cells: Array<u64, 3>;\n}\n\n" ++
  "fn make_row(first: u64) -> made: Row pure {\n  let zeros = array_filled::<u64, 3>(value: first);\n" ++
  "  return Row(used: 2_u64, cells: zeros);\n}\n\n"

def deepDecl := "enum Deep {\n  Flat();\n  Nested(inner: Choice, pair: Pair);\n}\n\n" ++
  "fn deepen(count: u64) -> made: Deep pure {\n  let c = choose(count: count);\n" ++
  "  let p = make_pair(first: 5_u64);\n  return Nested(inner: c, pair: p);\n}\n\n"

private def sideDecl := "enum Side {\n  Near(gap: u64, dist: u64);\n  Far(span: u64);\n}\n\n" ++
  "fn side(count: u64) -> made: Side pure {\n  if count == 0_u64 {\n    return Near(gap: 1_u64, dist: 2_u64);\n  }\n" ++
  "  return Far(span: count);\n}\n\n"

-- What the prelude's `Result` is to an operation on `u64`, not generic.
def sumDecl := "enum Overflowed {\n  Overflow();\n}\n\n" ++
  "enum Sum {\n  Ok(value: u64);\n  Err(error: Overflowed);\n}\n\n"

/-- A program with these declarations whose `main` runs `body` and returns. -/
def program (decls : String) (body : List String) : String :=
  decls ++ "fn main() -> status: std::process::ExitStatus pure {\n" ++ "".intercalate (body.map (· ++ "\n")) ++
    "  return std::process::exit_status(code: 0_u8);\n}\n"

def treeOf (text : String) : Option Tree :=
  match judgeRecord .source (text.toUTF8.toList.map (·.toNat)) with
  | .derived tree _ => some tree
  | _ => none

/-! ## The check of a run -/

/-- The provisional parameters with a release of each binding `names` holds,
wherever it leaves scope [STOR-3]: the stand-in for part L4's releases, whose
values here hold no handle. -/
def releasing (names : List String) : RowParams :=
  { params with release := fun _ act gone =>
      (gone.filter fun b => names.contains (b.takeWhile (· != '@')).toString).map fun b =>
        (Place.binding act b, fun _ => []) }

/-- The provisional parameters where `array_filled` leaves the last slot of the
array without a value: the stand-in for a list with spare capacity. -/
def sparing : RowParams :=
  { params with operation := fun row targs xs =>
      (params.operation row targs xs).map fun v =>
        match row, v with
        | "array_filled", .agg heap tag (.full x (.full y (.full _ .nil))) =>
          .agg heap tag (.full x (.full y (.vacant .nil)))
        | _, v => v }

/-- The provisional parameters with the first case's operations on `Shared`
objects and the releases of the handles of `gaveUp`. -/
def handling : RowParams :=
  { params with
    callee := fun src path =>
      match firstCaseParams.callee src path with
      | .unresolved _ => params.callee src path
      | c => c
    release := fun pt act gone =>
      (gone.filter fun b => pt.fn == "main" && [binderName "cell" [0], binderName "h" [2]].contains b).map fun b =>
        (Place.binding act b, Owned.handles) }

/-- A returned list whose first expression is a part of `p`, which the row ends,
and whose second makes a handle. `r` refers into `p`, and `q` to a binding that
stays. -/
def gaveUp : String := program (purseDecl ++
    "fn give_up(cell: &Shared<u64>, p: Purse) -> (t: Token, h: Shared<u64>) pure {\n  let k = 1_u64;\n  let q = &k;\n" ++
    "  let r = &p.count;\n  return move p.token, shared_share::<u64>(shared: cell);\n}\n\n")
  ["  let cell = shared_new::<u64>(value: 3_u64);", "  let p = make_purse(first: 6_u64);",
   "  let (t, h) = give_up(cell: &cell, p: move p);", "  let n = t.number;"]

/-- What the setting's code of a tree is made from. `checkedTy` types an infix
expression of a checked row, whose result is an enum the fixture's typing has
no name for. -/
def declaredParams (tree : Tree) (checkedTy : Option Whitefoot.Ty) :
    SourceStateParams (sourceStateSettingOf (typeDeclsOf tree)) :=
  let src := readSource tree
  let d := typeDeclsOf tree
  let sp := sourceParams src (fnInfos tree src d) d
  { sp with
    exprTy := fun f pos e =>
      if e.tokens.any (·.text == "+checked") then checkedTy else sp.exprTy f pos e }

/-- The setting's code of a tree. -/
def symOf (tree : Tree) (checkedTy : Option Whitefoot.Ty := none) (prm : RowParams := params) :
    SrcCode (sourceStateSettingOf (typeDeclsOf tree)) :=
  Kernel.srcCode prm (declaredParams tree checkedTy) (readSource tree)

/-- The run's machines, from its start. -/
def machines (code : SourceCode) : List (Machine SourcePt) :=
  FirstCaseProbe.picked code {} 900 (Machine.start code)

/-- A call's result is a value of its own [CALL-6]: read it from the
returning row, as `SecondCaseWalk.advance` does. -/
def returnedWitness {C : Type} [Code C SourcePt] {σ : StateSetting} (code : C) (c : SrcCode σ) (k : FactsCarry)
    (sa : StepArrival SourcePt) : Option (ActId × Wit) := do
  let .back := sa.how | none
  let act := sa.frame.act
  let w ← k.wits.lookup act
  let [edge] := c.arrive w.last sa.frame.point | none
  let name ← edge.result
  let f ← sa.stepped
  let st ← k.prev.strand? sa.strand
  let .ok _ _ (.ret vs) := execRow st.reach (Code.rowAt code f.point f.act) k.prev.store [] | none
  return (act, { w with own := (name, .owned (packResults vs)) :: w.own.filter (·.1 != name) })

/-- The witnesses before a step's arrivals, with the result of each call that
returns in it. -/
def withReturns {σ : StateSetting} (code : SourceCode) (c : SrcCode σ) (k : FactsCarry)
    (arrivals : List (StepArrival SourcePt)) : List (ActId × Wit) :=
  let results := arrivals.filterMap (returnedWitness code c k)
  results ++ k.wits.filter fun w => (results.lookup w.1).isNone

/-- What fails of STATE-1, and of the summaries of the headers passed
(`Arrive.summariesHold`), at the machines `ms` of a run of a code. -/
def coverProblems {σ : StateSetting} (code : SourceCode) (F : FactsSpec σ) (ms : List (Machine SourcePt)) : List String :=
  match ms with
  | [] => ["no starting machine"]
  | m :: rest =>
    let last := rest.foldl (init := factsStart F m) fun k next =>
      let arrivals := stepArrivals k.prev next
      let wits := withReturns code F.sym k arrivals
      let after := factsFrom F k.records wits k.problems arrivals next
      let unheld : List FactsProblem := arrivals.filterMap fun sa => do
        let [x] := F.sym.arrive (← wits.lookup sa.frame.act).last sa.frame.point | none
        let a := arrivalRead σ F.hist F.referent (some after.records) sa.strand sa.frame next
        let v := witnessValuation F.src a sa.frame.act sa.frame.point (← after.wits.lookup sa.frame.act)
        guard !(x.summariesHold (stateAt F.sym F.derives) a v)
        return { point := sa.frame.point, strand := sa.strand, arrived := true,
                 text := "a header's summary does not hold" }
      { after with problems := after.problems ++ unheld }
    last.problems.map fun p => s!"{p.point.fn} at {p.point.pos}, phase {p.point.phase}: {p.text}"

/-- What fails along the run of a code's `main` (`coverProblems`), at the run's
machines as `alter` gives them, and whether it ends well. -/
def runProblemsOf {σ : StateSetting} (code : SourceCode) (F : FactsSpec σ)
    (alter : Machine SourcePt → Machine SourcePt := id) : List String :=
  let ms := (machines code).map alter
  let ended := if (ms.getLast?.bind (·.ended)).any (fun v => resultStatus v == some 0) then []
    else ["the run does not end with status 0"]
  ended ++ coverProblems code F ms

/-- What fails of STATE-1 along the run of `main` under a symbolic code, at
the run's machines as `alter` gives them. -/
def runProblems (tree : Tree) (c : SrcCode (sourceStateSettingOf (typeDeclsOf tree))) (prm : RowParams := params)
    (alter : Machine SourcePt → Machine SourcePt := id) : List String :=
  let src := readSource tree
  runProblemsOf { source := src, params := prm }
    ({ src, sym := c, derives := srcDerives, hist := fun _ => (), referent := referentBinding } :
      FactsSpec (sourceStateSettingOf (typeDeclsOf tree))) alter

/-- What fails of a symbolic code beside its run: the first two of its
transfers that are not formed (`SrcCode.premiseProblems`), which
`StepStaysCovered` takes as a premise and the comparison of a run alone does
not see, each input a header's summary does not describe (`summaryGaps`), and
each point a run may reach from which the code does not go on
(`incompleteFlow`), the runs not taken among them. -/
def codeProblems {σ : StateSetting} (prm : RowParams) (src : Source) (c : SrcCode σ)
    (derives : State σ → Obligation → Bool) : List String :=
  let states := Kernel.statesOf c derives
  (c.premiseProblems derives fun q => states.lookup q).1.take 2 ++ summaryGaps c (fun q => states.lookup q) ++
    (incompleteFlow prm src c states).map fun p => s!"{p.fn} at {p.pos}, phase {p.phase}: the code does not go on"

/-- The first two problems of a run, so that a report names every program. -/
def problems (what text : String) (checkedTy : Option Whitefoot.Ty := none) (prm : RowParams := params) : List String :=
  match treeOf text with
  | some tree => ((runProblems tree (symOf tree checkedTy prm) prm).take 2).map (s!"{what}: " ++ ·)
  | none => [s!"{what}: part L2's syntactic stages reject its source"]

/-- A program's `codeProblems`. -/
def unfinished (what text : String) (prm : RowParams := params) : List String :=
  (treeOf text).toList.flatMap fun tree =>
    (codeProblems prm (readSource tree) (symOf tree none prm) srcDerives).map (s!"{what}: " ++ ·)

/-! ## The runs -/

/-- An element below a field, its offset a literal, a binding and a field. -/
private def fieldElement := program rowDecl ["  let r = make_row(first: 1_u64);", "  let j = 1_u64;",
  "  set r.cells[0_u64] = 5_u64;", "  let x = r.cells[0_u64];", "  set r.cells[j] = x;",
  "  set r.cells[r.used] = 9_u64;", "  let y = r.cells[r.used];", "  let z = r.cells[j];", "  let u = r.used;"]

/-- The same place set by a counted loop's binder, and read after it. -/
private def fieldElementLoop := program rowDecl ["  let r = make_row(first: 1_u64);", "  for (i in 0_u64..3_u64) {",
  "    set r.cells[i] = i;", "    let x = r.cells[i];", "  }", "  let u = r.used;", "  let y = r.cells[1_u64];"]

/-- A match on a payload binder in an arm, its binding arm empty and last, and
one on the same payload by its place [OWN-13, STOR-3]. -/
private def nested (first scrutinee : String) := program (choiceDecl ++ pairDecl ++ deepDecl)
  [s!"  let d = deepen(count: {first});", "  let k = 0_u64;", "  match d {", "    Flat() => {", "      set k = 1_u64;",
   "    }", "    Nested(inner: c, pair: q) => {", "      let z = q.left;", s!"      match {scrutinee} \{",
   "        Missing() => {", "          set k = d.Nested.pair.right;", "        }",
   "        Taken(amount: a, spare: b) => {", "        }", "      }", "    }", "  }", "  set k = 3_u64;"]

/-- Arms that bind and leave by `continue`, by falling through and, in the
other arm, by `break`: the run takes each once. -/
private def exits := program choiceDecl ["  let m = choose(count: 6_u64);", "  loop {", "    let h = 1_u64;",
  "    match m {", "      Missing() => {", "        break;", "      }", "      Taken(amount: a, spare: b) => {",
  "        if a == 0_u64 {", "          set m = choose(count: a);", "          continue;", "        }",
  "        set m.Taken.amount = 0_u64;", "      }", "    }", "  }"]

/-- A binding arm that leaves the loop, with a binding of its own. -/
private def breaks := program choiceDecl ["  let m = choose(count: 6_u64);", "  let k = 0_u64;", "  loop {",
  "    let h = 1_u64;", "    match m {", "      Missing() => {", "        set k = h;", "      }",
  "      Taken(amount: a, spare: b) => {", "        let w = b;", "        break;", "      }", "    }", "  }",
  "  set k = 2_u64;"]

/-- A binding arm that returns. -/
private def returns := program choiceDecl ["  let m = choose(count: 6_u64);", "  let k = 0_u64;", "  match m {",
  "    Missing() => {", "      set k = 1_u64;", "    }", "    Taken(amount: a, spare: b) => {", "      set k = b;",
  "      return std::process::exit_status(code: 0_u8);", "    }", "  }"]

/-- Two arms that bind different payloads to one name, and a join after. -/
private def sides (first : String) := program sideDecl [s!"  let s = side(count: {first});", "  let k = 0_u64;",
  "  match s {", "    Near(gap: g, dist: v) => {", "      set k = v;", "    }", "    Far(span: v) => {", "      set k = v;",
  "    }", "  }", "  let e = k;"]

/-- An empty binding arm before an invariant. -/
private def beforeInvariant := program choiceDecl ["  let m = choose(count: 6_u64);", "  let k = 0_u64;", "  match m {",
  "    Missing() => {", "      set k = 1_u64;", "    }", "    Taken(amount: a, spare: b) => {", "    }", "  }",
  "  invariant bounded: k <= 1_u64;", "  set k = 2_u64;"]

/-- An empty binding arm at the end of a counted loop and of a loop. -/
private def lastInLoops := program choiceDecl ["  let m = choose(count: 6_u64);", "  let k = 0_u64;",
  "  for (j in 0_u64..2_u64) {", "    match m {", "      Missing() => {", "        set k = 9_u64;", "      }",
  "      Taken(amount: a, spare: b) => {", "      }", "    }", "  }", "  loop {", "    if k == 1_u64 {", "      break;",
  "    }", "    set k = 1_u64;", "    match m {", "      Missing() => {", "        set k = 9_u64;", "      }",
  "      Taken(amount: a, spare: b) => {", "      }", "    }", "  }"]

/-- An operation's result as the scrutinee: an owned temporary [OWN-13]. -/
private def checkedSum (body : List String) := program sumDecl (["  let k = 4_u64;", "  match k +checked 3_u64 {",
  "    Err(..) => {", "      set k = 0_u64;", "    }", "    Ok(value: v) => {"] ++ body ++ ["    }", "  }", "  let e = k;"])

/-- A payload that lacks copy, bound by a match that consumes its owner, and
its binder consumed by a match in the arm [OWN-13, OWN-17]. -/
private def payloadMoved := program (folderDecl ++ "nocopy enum Pouch {\n  Empty();\n  Full(pass: Ticket, rank: u64);\n}\n\n" ++
    "fn fill(first: u64) -> made: Pouch pure {\n  let some = make_ticket(first: first);\n" ++
    "  return Full(pass: move some, rank: 3_u64);\n}\n\n")
  ["  let u = fill(first: 6_u64);", "  let k = 0_u64;", "  match move u {", "    Empty() => {", "      set k = 1_u64;", "    }",
   "    Full(pass: c, rank: r) => {", "      match move c {", "        Blank() => {", "          set k = 2_u64;", "        }",
   "        Issued(serial: n, seat: w) => {", "          set k = n;", "        }", "      }", "      set k = r;", "    }", "  }"]

/-- A binder keeps the payload it was bound to where its scrutinee is set
whole after it, and where its payload is [STATE-3]. -/
private def binderKept := program choiceDecl ["  let m = choose(count: 6_u64);", "  let k = 0_u64;", "  match m {",
  "    Missing() => {", "      set k = 1_u64;", "    }", "    Taken(amount: a, spare: b) => {",
  "      set m.Taken.amount = 9_u64;", "      set k = a;", "      set m = choose(count: 0_u64);", "      set k = b;",
  "    }", "  }"]

-- What takes `Unit` here is computed only by the checks below. Every file that
-- imports this one would compute a plain value again as it loads.
private def allProblems (_ : Unit) : List String :=
  problems "payload moved on" payloadMoved ++
  problems "binder kept over sets of its scrutinee" binderKept ++
  problems "field and subscript" fieldElement ++
  problems "field and subscript in a loop" fieldElementLoop ++
  ["0_u64", "6_u64"].flatMap (fun n => ["c", "d.Nested.inner"].flatMap fun s =>
    problems s!"nested match of {s} from {n}" (nested n s)) ++
  problems "continue from a binding arm" exits ++
  problems "break from a binding arm" breaks ++
  problems "return from a binding arm" returns ++
  ["0_u64", "6_u64"].flatMap (fun n => problems s!"one name in two arms from {n}" (sides n)) ++
  problems "empty arm before an invariant" beforeInvariant ++
  problems "empty arm last in loops" lastInLoops ++
  problems "checked operation" (checkedSum ["      set k = v;"]) (some (.named ["Sum"])) ++
  problems "checked operation, empty arm" (checkedSum []) (some (.named ["Sum"]))

#eval show IO Unit from do
  let bad := allProblems ()
  unless bad.isEmpty do throw (IO.userError ("declared places: " ++ " | ".intercalate bad))

-- The check sees a wrong read: with the payloads of `Far` and `Near` read
-- at the other field of `Near`, the run through `Near` is not covered.
#guard (treeOf (sides "0_u64")).any fun tree =>
  let c := symOf tree
  let wrong := fun (a : Act (sourceStateSettingOf (typeDeclsOf tree))) => match a with
    | .read n r [.payload "Near" "dist"] => Act.read n r [.payload "Near" "gap"]
    | a => a
  let c' := { c with table := c.table.map fun (q, i) => (q, match i with
    | .step p acts => .step p (acts.map wrong)
    | i => i) }
  !(runProblems tree c').isEmpty

/-! ## The order in which bindings leave scope [STOR-3] -/

/-- The lists of source names that leave scope together in `main`'s run. -/
private def scopeEnds (text : String) : List (List String) :=
  match treeOf text with
  | none => []
  | some tree =>
    match (machines { source := readSource tree, params }).getLast? with
    | none => []
    | some m => m.trace.toList.filterMap fun e =>
        match e.kind with
        | .scopeEnd roots => some (roots.map fun r => match r with
            | .binding _ x => (x.takeWhile (· != '@')).toString
            | _ => "?")
        | _ => none

-- An inner empty arm at the end of an outer one leaves both scopes on one edge.
#guard (scopeEnds (nested "6_u64" "c")).contains ["b", "a", "z", "q", "c"]
-- With a statement in the inner arm, the same holds where it ends.
#guard (scopeEnds (nested "0_u64" "c")).contains ["z", "q", "c"]
#guard (scopeEnds breaks).contains ["w", "b", "a", "h"]
#guard (scopeEnds exits).contains ["b", "a", "h"]

/-- A value selection whose arm binds and delivers: a delivery leaves the arm,
and the value is that of the payload it gives [GIVE-1, OWN-13]. -/
private def delivers (x : String) := program choiceDecl ["  let m = choose(count: 6_u64);", "  let x = match m {",
  "    Missing() => {", "      give 1_u64;", "    }", "    Taken(amount: a, spare: b) => {", s!"      give {x};",
  "    }", "  }", "  let y = x;"]
#guard (scopeEnds (delivers "b")).contains ["b", "a"]

def endHolds (text x : String) (pos : SPos) (n : Int) (prm : RowParams := params) : Bool :=
  (treeOf text).any fun tree =>
    (machines { source := readSource tree, params := prm }).any fun m =>
      match m.store.get? (Place.binding ([], 0) (binderName x pos)) with
      | some (.owned (.int 64 false z)) => z == n
      | _ => false
#guard endHolds (delivers "a") "y" [2] 6
#guard endHolds (delivers "b") "y" [2] 2

/-! ## Acts read off the edges -/

def pathText (p : SPath) : List String := p.map fun
  | .field f => "." ++ f
  | .payload v f => s!".{v}.{f}"
  | .index i => s!"[{i}]"

/-- A changed place as text, `**` standing for an unknown tail. -/
def placeText (c : ChangedPlace) : List String :=
  (c.above.map fun R => pathText R ++ ["**"]).getD [] ++ pathText c.path ++ c.word.toList

/-- The places the edge into a point reads, by root and path. -/
private def readsInto (text : String) (pos : SPos) : List (String × List String) :=
  match treeOf text with
  | none => []
  | some tree =>
    match SymCode.into (symOf tree) { fn := "main", pos } with
    | .step _ acts => acts.filterMap fun
        | .read _ r p => some (r, pathText p)
        | _ => none
    | _ => []

-- A scrutinee below a subscript: the binder's read is at the scrutinee's own
-- offset value, which the edge evaluates once, followed by the arm's payload
-- step [OWN-13, STATE-3]. The setting's arrays hold integers alone, so this
-- reads the edge of a program that would not type.
private def elementMatch := program choiceDecl ["  let m = choose(count: 6_u64);", "  let j = 0_u64;", "  match m[j] {",
  "    Missing() => {", "      set j = 1_u64;", "    }", "    Taken(amount: a, ..) => {", "      set j = a;", "    }", "  }"]
#guard match readsInto elementMatch [2, 1, 0] with
  | [(j, []), (m, [i]), (m', [i', ".Taken.amount"])] =>
    j == binderName "j" [1] && m == binderName "m" [0] && m' == m && i == i' && i != "[*]"
  | _ => false

-- A selection through a reference binds references [OWN-13], also below a
-- field of the referent.
private def throughField := program (choiceDecl ++ pairDecl ++ deepDecl) ["  let d = deepen(count: 6_u64);",
  "  let r = &d;", "  match r^.Nested.inner {", "    Missing() => {", "    }", "    Taken(amount: a, ..) => {", "    }", "  }"]
private def edgesAt (text : String) (pos : SPos) (phase : Nat := 0) : Option Nat := do
  let tree ← treeOf text
  let src := readSource tree
  let d := typeDeclsOf tree
  let f ← src.fn? "main"
  return (symEdgesOf params (sourceParams src (fnInfos tree src d) d) src f { fn := "main", pos, phase }).length
#guard edgesAt throughField [2] == some 2

-- A move out of a field, a `let`'s value or a scrutinee, ends the owner
-- [WIN-3]: one edge to the statement's second row, which has the edges the
-- statement has where it moves the whole binding. In an in-place update the
-- owner stays [OP-12] and the statement has one row.
private def moved (place : String) := program purseDecl ["  let s = make_purse(first: 6_u64);", s!"  let t = move {place};"]
#guard edgesAt (moved "s.token") [1] == some 1
#guard edgesAt (moved "s.token") [1] afterPartMove == some 1
#guard edgesAt (moved "s") [1] == some 1
private def updated (type place : String) := program (purseDecl ++
    s!"fn renew(old: {type}) -> made: {type} pure \{\n  return move old;\n}\n\n")
  ["  let s = make_purse(first: 6_u64);", s!"  set {place} = renew(old: move {place});"]
#guard edgesAt (updated "Token" "s.token") [1] == some 1
#guard edgesAt (updated "Token" "s.token") [1] afterPartMove == some 0
#guard edgesAt (updated "Purse" "s") [1] == some 1
private def matchMoved (make place : String) := program folderDecl [s!"  let o = {make}(first: 6_u64);",
  "  let k = 0_u64;", s!"  match move {place} \{", "    Blank() => {", "      set k = 1_u64;", "    }",
  "    Issued(serial: n, seat: w) => {", "      set k = w;", "      set k = n;", "    }", "  }", "  let e = k;"]
#guard edgesAt (matchMoved "make_folder" "o.ticket") [2] == some 1
#guard edgesAt (matchMoved "make_folder" "o.ticket") [2] afterPartMove == some 2
#guard edgesAt (matchMoved "make_ticket" "o") [2] == some 2

/-- What a borrow of `place` forms: a reference to the root's place along its
path [REF-1]. The typing here gives every atom one type. -/
private def borrowOf (place : String) : Option (List String × String × List String) := do
  let tree ← treeOf (program (pairDecl ++ rowDecl) ["  let p = make_pair(first: 1_u64);",
    "  let r = make_row(first: 1_u64);", "  let j = 1_u64;", s!"  let q = &{place};"])
  let src := readSource tree
  let f ← src.fn? "main"
  let s ← stmtAt f.body [3]
  let atom ← ((s.stmt.kids.find? (·.prod == "ordinary_let_rhs")).bind fun r =>
    r.kids.find? (·.prod == "expr")).bind (·.kids.head?)
  let rd : ActReads sourceStateSetting := { names := scopeAt f [3], litTy, exprTy := fun _ => some .unit }
  let (acts, _) ← atomActs rd "q" 60 atom
  let reads := acts.filterMap fun
    | .read n _ _ => some s!"[{n}]"
    | _ => none
  acts.findSome? fun
    | .form _ root path _ _ => some (reads, root, pathText path)
    | _ => none
#guard borrowOf "p.right" == some ([], binderName "p" [0], [".right"])
#guard match borrowOf "r.cells[j]" with
  | some ([i], r, [c, i']) => r == binderName "r" [1] && c == ".cells" && i == i'
  | _ => false

/-! ## Loop headers -/

/-- What a header lists of `main` but its loop's counter, which
`Fixtures/LoopStretches.lean` checks. -/
def headerWrites (text : String) (q : SPos) : Option (List (String × List String)) :=
  (treeOf text).bind fun tree =>
    match SymCode.into (symOf tree) { fn := "main", pos := q, tag := "header" } with
    | .header _ _ h => some ((h.writes.filter fun w => h.counted.map (·.root) != some w.1).map fun (r, p) => (r, placeText p))
    | _ => none

-- An element below a field is written at any subscript [STATE-5].
#guard headerWrites fieldElementLoop [1] == some [(binderName "r" [0], [".cells", "[*]"])]
-- A payload set in an arm reaches the header; so does the arm that continues.
#guard (headerWrites exits [1]).any fun ws =>
  ws.length == 2 && ws.contains (binderName "m" [0], [".Taken.amount"]) && ws.contains (binderName "m" [0], [])
-- A binding arm that leaves the loop writes nothing at its header, and its
-- binders are no roots there.
#guard headerWrites breaks [2] == some [(binderName "k" [1], [])]

/-! ## Constructions, parts moved out and matches through a reference (#1730) -/

/-- What the machine's store ever holds at a binding of `main`'s activation. -/
private def heldKinds (text x : String) (pos : SPos) : List String :=
  match treeOf text with
  | none => ["no tree"]
  | some tree => ((machines { source := readSource tree, params }).filterMap fun m =>
      (m.store.get? (Place.binding ([], 0) (binderName x pos))).map fun
        | .owned _ => "an owned value"
        | .ref .. => "a reference"
        | .range .. => "a range").eraseDups

/-- Whether a binding of `main`'s activation ever holds the reference to the
place at `path` below another binding. -/
private def refersTo (text x : String) (pos : SPos) (root : String) (at_ : SPos) (path : List Nat) : Bool :=
  (treeOf text).any fun tree => (machines { source := readSource tree, params }).any fun m =>
    match m.store.get? (Place.binding ([], 0) (binderName x pos)) with
    | some (.ref p []) => p == { Place.binding ([], 0) (binderName root at_) with path }
    | _ => false

/-- The consumptions of the bindings `xs` in a run, in order, each with the
length of the path below the binding: 0 for the whole binding. -/
def consumed (text : String) (xs : List String) : List (String × Nat) :=
  match (treeOf text).bind fun tree => (machines { source := readSource tree, params }).getLast? with
  | none => []
  | some m => m.trace.toList.filterMap fun e =>
      match e.kind with
      | .access a =>
        match a.kind, a.place.root with
        | .consume, .binding _ r =>
          let x := (r.takeWhile (· != '@')).toString
          if xs.contains x then some (x, a.place.path.length) else none
        | _, _ => none
      | _ => none

private def constructed := program pairDecl ["  let p = Pair(left: 1_u64, right: 2_u64);", "  let x = p.right;"]

/-- A construction whose fields' values are constructions, one of them a
variant's, and one field moved in. -/
private def constructedNested := program (choiceDecl ++ purseDecl ++ "nocopy struct Sack {\n  purse: Purse;\n  choice: Choice;\n}\n\n")
  ["  let c = Taken(amount: 5_u64, spare: 6_u64);", "  let k = Token(number: 3_u64, mark: 4_u64);",
   "  let p = Purse(count: 9_u64, token: move k);", "  let s = Sack(purse: move p, choice: c);",
   "  let x = s.purse.token.number;", "  let y = s.choice.Taken.spare;"]

/-- The code with each act of its edges as `change` gives it, or dropped. -/
def changed (tree : Tree) (change : Act (sourceStateSettingOf (typeDeclsOf tree)) →
    Option (Act (sourceStateSettingOf (typeDeclsOf tree)))) : SrcCode (sourceStateSettingOf (typeDeclsOf tree)) :=
  let c := symOf tree
  { c with table := c.table.map fun (q, i) => (q, match i with
    | .step p acts => .step p (acts.filterMap change)
    | .continuation p before info after => .continuation p (before.filterMap change) info (after.filterMap change)
    | i => i) }

/-- Whether the state at a point of `main` derives that a binding has a value:
that it is at least and at most the value. -/
def derivesAt (tree : Tree) (c : SrcCode (sourceStateSettingOf (typeDeclsOf tree))) (pos : SPos) (x : String)
    (n : Int) : Bool :=
  ((Kernel.statesOf c srcDerives).lookup { fn := "main", pos }).any fun st =>
    [Cmp.ge, .le].all fun op => srcDerives st (.holds .localInvariant 0 (.rel (.cmp op (.name x) (.lit 64 false n))) none)

/-- The values among `ns` the state there derives a binding to have. -/
def derivedValues (text : String) (pos : SPos) (x : String) (ns : List Int) : List Int :=
  (treeOf text).toList.flatMap fun tree => ns.filter (derivesAt tree (symOf tree) pos x)

-- A field of a constructed value is the value written for it [GRAM-8, TYPE-5].
#guard derivedValues constructed [2] "x" [1, 2] == [2]
#guard derivedValues constructedNested [6] "x" [3, 4, 5, 6, 9] == [3]
#guard derivedValues constructedNested [6] "y" [3, 4, 5, 6, 9] == [6]

-- The check sees a construction whose fields' values are exchanged.
#guard (treeOf constructed).any fun tree =>
  !(runProblems tree (changed tree fun
    | .construct n k [(s, x), (s', y)] ty => some (.construct n k [(s, y), (s', x)] ty)
    | a => some a)).isEmpty

private def referentMatch := program choiceDecl ["  let m = choose(count: 6_u64);", "  let r = &m;", "  let k = 0_u64;",
  "  match r^ {", "    Missing() => {", "    }", "    Taken(amount: a, spare: b) => {", "      set k = a^;", "    }", "  }"]

/-- A match on a field of a referent, itself a payload. -/
private def referentFieldMatch := program (choiceDecl ++ pairDecl ++ deepDecl) ["  let d = deepen(count: 6_u64);",
  "  let r = &d;", "  let k = 0_u64;", "  match r^.Nested.inner {", "    Missing() => {", "    }",
  "    Taken(amount: a, spare: b) => {", "      set k = b^;", "    }", "  }", "  let e = k;"]

/-- A value selected through a reference, which its arm delivers. -/
private def referentDelivers := program choiceDecl ["  let m = choose(count: 6_u64);", "  let r = &m;",
  "  let x = match r^ {", "    Missing() => {", "      give 1_u64;", "    }", "    Taken(amount: a, spare: b) => {",
  "      give a^;", "    }", "  }", "  let y = x;"]
#guard heldKinds referentDelivers "a" [2, 1] == ["a reference"]
#guard refersTo referentDelivers "a" [2, 1] "m" [0] [0]
#guard refersTo referentMatch "a" [3, 1] "m" [0] [0]
#guard refersTo referentFieldMatch "b" [3, 1] "d" [0] [0, 1]
#guard endHolds referentDelivers "y" [3] 6

/-- A scrutinee that forms its reference: to a binding, and to a field of
one, itself a payload. -/
private def borrowMatch := program choiceDecl ["  let m = choose(count: 6_u64);", "  let k = 0_u64;", "  match &m {",
  "    Missing() => {", "    }", "    Taken(amount: a, spare: b) => {", "      set k = b^;", "    }", "  }",
  "  let e = m.Taken.amount;"]
private def borrowFieldMatch := program (choiceDecl ++ pairDecl ++ deepDecl) ["  let d = deepen(count: 6_u64);",
  "  let k = 0_u64;", "  match &d.Nested.inner {", "    Missing() => {", "    }",
  "    Taken(amount: a, spare: b) => {", "      set k = a^;", "    }", "  }", "  let e = k;"]

/-- A scrutinee that forms its reference through another. -/
private def borrowReferentMatch := program choiceDecl ["  let m = choose(count: 6_u64);", "  let r = &m;",
  "  let k = 0_u64;", "  match &r^ {", "    Missing() => {", "    }", "    Taken(amount: a, spare: b) => {",
  "      set k = a^;", "    }", "  }", "  let e = k;"]
#guard refersTo borrowMatch "b" [2, 1] "m" [0] [1]
#guard refersTo borrowFieldMatch "a" [2, 1] "d" [0] [0, 0]
#guard refersTo borrowReferentMatch "a" [3, 1] "m" [0] [0]
#guard endHolds borrowFieldMatch "e" [3] 6
#guard endHolds borrowReferentMatch "e" [4] 6

/-- The places the edges of a point of `main` form references to, by root and
path. -/
private def formsAt (text : String) (pos : SPos) : Option (List (String × List String)) := do
  let tree ← treeOf text
  let src := readSource tree
  let d := typeDeclsOf tree
  let f ← src.fn? "main"
  let edges := symEdgesOf params (sourceParams src (fnInfos tree src d) d) src f { fn := "main", pos }
  return edges.flatMap fun e => e.acts.filterMap fun
    | .form _ root path _ _ => some (root, pathText path)
    | _ => none

-- The edges form the binders' references alone: the scrutinee is read where
-- it stands.
#guard formsAt borrowMatch [2] ==
  some [(binderName "m" [0], [".Taken.amount"]), (binderName "m" [0], [".Taken.spare"])]
#guard formsAt borrowFieldMatch [2] ==
  some [(binderName "d" [0], [".Nested.inner", ".Taken.amount"]), (binderName "d" [0], [".Nested.inner", ".Taken.spare"])]
#guard formsAt borrowReferentMatch [3] ==
  some [(binderName "m" [0], [".Taken.amount"]), (binderName "m" [0], [".Taken.spare"])]

/-- A value selected by such a scrutinee. -/
private def borrowDelivers := program choiceDecl ["  let m = choose(count: 6_u64);", "  let x = match &m {",
  "    Missing() => {", "      give 1_u64;", "    }", "    Taken(amount: a, spare: b) => {", "      give a^;", "    }",
  "  }", "  let y = x;"]
#guard refersTo borrowDelivers "a" [1, 1] "m" [0] [0]
#guard endHolds borrowDelivers "y" [2] 6

/-! ### Moves of a part [WIN-3] -/

private def movedBinding := program purseDecl ["  let s = make_purse(first: 6_u64);", "  let t = move s.token;",
  "  let n = t.number;"]
#guard endHolds movedBinding "n" [2] 6

private def movedArgument := program (purseDecl ++
    "fn renew(old: Token) -> made: Token pure {\n  return move old;\n}\n\n")
  ["  let s = make_purse(first: 6_u64);", "  let t = renew(old: move s.token);", "  let n = t.number;"]

-- What is left of the owner is released before the callee, the arm or the
-- return uses the part [WIN-3].
#guard consumed movedArgument ["s", "old"] == [("s", 1), ("s", 0), ("old", 0)]
#guard consumed (matchMoved "make_folder" "o.ticket") ["o", "#held0"] == [("o", 1), ("o", 0), ("#held0", 0)]

def payDecl := purseDecl ++ "fn pay(count: u64, token: Token) -> made: u64 pure {\n" ++
  "  return count +wrap token.number;\n}\n\n"

/-- An operand before the moved part reads a field of the owner the move ends. -/
private def movedBesideField := program payDecl ["  let s = make_purse(first: 6_u64);",
  "  let x = pay(count: s.count, token: move s.token);", "  let y = x;"]
#guard endHolds movedBesideField "y" [2] 14

/-- An operand reads the owner through a reference before the move ends it. -/
private def movedBesideReferent := program payDecl ["  let s = make_purse(first: 6_u64);", "  let r = &s;",
  "  let x = pay(count: r^.count, token: move s.token);", "  let y = x;"]
#guard endHolds movedBesideReferent "y" [3] 14

private def tallyDecl := purseDecl ++ "fn tally(slot: &u64, token: Token) -> made: u64 writes(slot) {\n" ++
  "  set slot^ = token.number;\n  return token.mark;\n}\n\n"

/-- A reference argument beside the moved part: the callee writes its referent. -/
private def movedBesideReference := program tallyDecl ["  let c = 0_u64;", "  let r = &c;",
  "  let s = make_purse(first: 6_u64);", "  let x = tally(slot: r, token: move s.token);", "  let y = c;"]
#guard endHolds movedBesideReference "y" [4] 6

private def movedInLoop := program tallyDecl ["  let c = 0_u64;", "  let r = &c;", "  for (i in 0_u64..2_u64) {",
  "    let s = make_purse(first: i);", "    let x = tally(slot: r, token: move s.token);", "  }", "  let y = c;"]
#guard endHolds movedInLoop "y" [3] 1
#guard headerWrites movedInLoop [2] == some [(binderName "c" [0], [])]

/-- A borrow beside the moved part, its offset a field of the owner. -/
private def movedBesideBorrow := program (purseDecl ++ "fn peek(slot: &u64, token: Token) -> made: u64 reads(slot) {\n" ++
    "  return slot^ +wrap token.number;\n}\n\n")
  ["  let v = array_filled::<u64, 9>(value: 2_u64);", "  let s = make_purse(first: 6_u64);",
   "  let x = peek(slot: &v[s.count], token: move s.token);", "  let y = x;"]
#guard endHolds movedBesideBorrow "y" [3] 8

/-- A part moved to a call whose result a conditional tests. -/
private def movedCondition := program (purseDecl ++ "fn rich(token: Token) -> made: Bool pure {\n" ++
    "  return token.number == 6_u64;\n}\n\n")
  ["  let s = make_purse(first: 6_u64);", "  let k = 0_u64;", "  if rich(token: move s.token) {", "    set k = 1_u64;",
   "  }", "  let e = k;"]
#guard endHolds movedCondition "e" [3] 1

private def movedResult := program (purseDecl ++ "fn token_of(first: u64) -> made: Token pure {\n" ++
    "  let s = make_purse(first: first);\n  return move s.token;\n}\n\n")
  ["  let t = token_of(first: 6_u64);", "  let n = t.number;"]
#guard endHolds movedResult "n" [1] 6
#guard consumed movedResult ["s", "#held0"] == [("s", 1), ("s", 0), ("#held0", 0)]

/-- A payload field moved out of the value that holds it. -/
private def movedPayload := program (folderDecl ++ "nocopy enum Pouch {\n  Empty();\n  Full(pass: Ticket, rank: u64);\n}\n\n" ++
    "fn fill(first: u64) -> made: Pouch pure {\n  let some = make_ticket(first: first);\n" ++
    "  return Full(pass: move some, rank: 3_u64);\n}\n\n")
  ["  let u = fill(first: 6_u64);", "  let c = move u.Full.pass;", "  let n = c.Issued.serial;"]
#guard endHolds movedPayload "n" [2] 6

/-- A part taken apart by a destructuring, a field and a payload field. -/
private def takenApart := program purseDecl ["  let s = make_purse(first: 6_u64);",
  "  let Token(number: n, mark: m) = move s.token;", "  let x = n;"]
private def payloadTakenApart := program (purseDecl ++
    "nocopy enum Pouch {\n  Empty();\n  Full(pass: Token, rank: u64);\n}\n\n" ++
    "fn fill(first: u64) -> made: Pouch pure {\n  let some = Token(number: first, mark: 2_u64);\n" ++
    "  return Full(pass: move some, rank: 3_u64);\n}\n\n")
  ["  let u = fill(first: 6_u64);", "  let Token(number: n, ..) = move u.Full.pass;", "  let x = n;"]
#guard endHolds takenApart "x" [2] 6
#guard endHolds payloadTakenApart "x" [2] 6
#guard consumed takenApart ["s", "#held0"] == [("s", 1), ("s", 0), ("#held0", 0)]
#guard consumed payloadTakenApart ["u", "#held0"] == [("u", 1), ("u", 0), ("#held0", 0)]

/-- The owner is built again from the part it lost [SET-1]. -/
private def movedAndRebuilt := program purseDecl ["  let s = make_purse(first: 6_u64);",
  "  set s = Purse(count: 1_u64, token: move s.token);", "  let c = s.count;", "  let n = s.token.number;"]
#guard endHolds movedAndRebuilt "c" [2] 1
#guard endHolds movedAndRebuilt "n" [3] 6
#guard derivedValues movedAndRebuilt [3] "c" [1, 8] == [1]

def burnDecl := purseDecl ++ "fn burn(old: Token) -> result: unit pure {\n  return unit;\n}\n\n"

private def movedStatements := program burnDecl ["  let s = make_purse(first: 6_u64);", "  let q = make_purse(first: 7_u64);",
  "  burn(old: move s.token);", "  burn(old: move q.token);"]

-- Two calls that move a part run one after another: the judgment permits no
-- site with one, and a site given by hand does not start [PAR-1].
#guard (treeOf movedStatements).any fun tree =>
  let base : SourceCodeK := { source := readSource tree, params }
  let given : SiteCode := ⟨base, [{ fn := "main", first := [2], count := 2 }]⟩
  !given.sites.any (sitePermitted params base.source) &&
    match Code.rowAt given { fn := "main", pos := [2] } ([], 0) with
    | .outside why => why == "a member that moves a part of a binding"
    | _ => false

/-- The names a point's edges give what the call it makes is given, and the
names of the values the point's acts read. -/
private def callValues (text : String) (pos : SPos) (phase : Nat) : Option (List String × List String) := do
  let tree ← treeOf text
  let src := readSource tree
  let d := typeDeclsOf tree
  let f ← src.fn? "main"
  let edges := symEdgesOf params (sourceParams src (fnInfos tree src d) d) src f { fn := "main", pos, phase }
  return (edges.flatMap fun e => e.call.toList.flatMap (·.info.values.map (·.2)),
    edges.flatMap fun e => e.acts.filterMap fun
      | .read n _ _ => some n
      | _ => none)

-- A starting call launched with a part: its join names the value the launch's
-- second row read [WAIT-3].
def movedToStart := program (purseDecl ++ "fn renew(old: Token) -> made: Token pure waits {\n  return move old;\n}\n\n")
  ["  let s = make_purse(first: 6_u64);", "  let t = spawn renew(old: move s.token);", "  let n = t.number;"]
#guard edgesAt movedToStart [1] == some 1
#guard match callValues movedToStart [1] afterPartMove, callValues movedToStart [1] 5 with
  | some ([], [read]), some ([given], []) => read == given
  | _, _ => false

private def partMoves : List (String × String) :=
  [("field moved to a binding", movedBinding), ("field moved to an argument", movedArgument),
   ("field moved to a scrutinee", matchMoved "make_folder" "o.ticket"),
   ("field moved beside a field of its owner", movedBesideField),
   ("field moved beside a read through a reference", movedBesideReferent),
   ("field moved beside a reference", movedBesideReference), ("field moved in a loop", movedInLoop),
   ("field moved beside a borrow", movedBesideBorrow), ("field moved to a condition's call", movedCondition),
   ("field moved to a result", movedResult), ("payload moved to a binding", movedPayload),
   ("owner built again", movedAndRebuilt), ("fields moved to statements", movedStatements)]

-- The check sees an owner that keeps its value after a part moved out.
#guard (treeOf movedBinding).any fun tree =>
  !(runProblems tree (changed tree fun
    | .write r p v ver => if ver.endsWith " ended" then none else some (.write r p v ver)
    | a => some a)).isEmpty

/-! ### In-place updates [OP-12] -/

private def renewDecl := purseDecl ++ "fn renew(old: Token) -> made: Token pure {\n" ++
  "  let next = Token(number: 5_u64, mark: 6_u64);\n  return move next;\n}\n\n"

/-- `prov6-pos-commit-reinitialises-the-consumed-sub-place`: the updated
owner is taken apart after the update. A declared `nocopy` struct stands for
the case's boxed slots, and a read of the other field for its destructuring. -/
private def updateReinitialises := program (renewDecl ++ "nocopy struct Chunk {\n  page: Token;\n  spare: u64;\n}\n\n")
  ["  let page = Token(number: 1_u64, mark: 2_u64);", "  let chunk = Chunk(page: move page, spare: 5_u64);",
   "  set chunk.page = renew(old: move chunk.page);", "  let whole = move chunk;", "  let left = whole.spare;",
   "  let taken = whole.page.number;"]

/-- `liv2-pos-read-out-keeps-the-root-and-its-other-fields`: the other field is
read after the update. A declared `nocopy` struct stands for the case's
slots. -/
private def updateKeepsFields := program renewDecl ["  let s = make_purse(first: 6_u64);",
  "  set s.token = renew(old: move s.token);", "  let c = s.count;", "  let n = s.token.number;"]
#guard endHolds updateKeepsFields "n" [3] 5
#guard endHolds updateKeepsFields "c" [2] 8
-- The update takes the part alone: its owner is never released [OP-12].
#guard consumed updateKeepsFields ["s"] == [("s", 1)]

/-- `op12-pos-atomic-update-of-an-indexed-slot`: the slot is located once, by
the subscript the first argument evaluates. The setting's arrays hold
integers, which have copy, so the first argument is read bare. -/
private def updateElement := program "fn bumped(current: u64) -> result: u64 pure {\n  return current +wrap 1_u64;\n}\n\n"
  ["  let v = array_filled::<u64, 3>(value: 2_u64);", "  let i = 1_u64;", "  set v[i] = bumped(current: v[i]);",
   "  let x = v[1_u64];", "  let y = v[0_u64];"]
#guard endHolds updateElement "x" [3] 3
#guard endHolds updateElement "y" [4] 2

/-- An update last in a block that holds a binding: the binding leaves scope
after the result is in place. -/
private def updateLast := program renewDecl ["  let s = make_purse(first: 6_u64);", "  let k = 0_u64;",
  "  if k == 0_u64 {", "    let h = 1_u64;", "    set s.token = renew(old: move s.token);", "  }",
  "  let n = s.token.number;"]
#guard endHolds updateLast "n" [3] 5

/-- An update through a reference, in a loop. -/
private def updateThrough := program renewDecl ["  let s = make_purse(first: 6_u64);", "  let r = &s;",
  "  for (i in 0_u64..2_u64) {", "    set r^.token = renew(old: move r^.token);", "  }", "  let n = s.token.number;",
  "  let c = s.count;"]
#guard endHolds updateThrough "n" [3] 5
#guard headerWrites updateThrough [2] == some [(binderName "s" [0], [".token"])]

private def updates : List (String × String) :=
  [("field updated in place", updated "Token" "s.token"), ("whole binding updated in place", updated "Purse" "s"),
   ("update before the owner moves", updateReinitialises), ("update beside a field read after it", updateKeepsFields),
   ("element updated in place", updateElement), ("update last in a block", updateLast),
   ("update through a reference in a loop", updateThrough)]

/-- The paths the edge of an update at a point of `main` reads its target
along and writes its result along, and the offsets it reads. -/
private def updatePaths (text : String) (pos : SPos) : Option (List (List String) × List (List String)) := do
  let tree ← treeOf text
  let .continuation _ before _ after :=
    SymCode.into (symOf tree) { fn := "main", pos, tag := "call 0" } | none
  let reads := before.filterMap fun | .read _ _ p => some (pathText p) | _ => none
  let writes := after.filterMap fun | .write _ p _ _ => some (pathText p) | _ => none
  return (reads, writes)

-- The moved element's offset is evaluated once: the write goes along the
-- path the read took. The setting's arrays hold integers alone, so this reads
-- the edge of a program that would not type.
#guard match updatePaths (program renewDecl ["  let s = make_purse(first: 6_u64);", "  let j = 0_u64;",
    "  set s[j] = renew(old: move s[j]);"]) [2] with
  | some ([[], [i]], [[i']]) => i == i' && i != "[*]"
  | _ => false

-- The check sees an update whose result is written nowhere.
#guard (treeOf updateKeepsFields).any fun tree =>
  !(runProblems tree (changed tree fun
    | .write _ [.field "token"] (.value _) _ => none
    | a => some a)).isEmpty

/-! ### Writes through references in a loop [STATE-5]

Each program holds 1 at a place before its loop, which writes it through a
reference, and reads it into `e` after the loop. -/

private def nineDecl := "fn nine(slot: &u64) -> result: unit writes(slot) {\n  set slot^ = 9_u64;\n  return unit;\n}\n\n"

/-- Through a binder of a `match`, by the statement `write`. -/
private def binderLoop (write : String) := program (choiceDecl ++ nineDecl) ["  let m = Taken(amount: 1_u64, spare: 2_u64);",
  "  let r = &m;", "  for (i in 0_u64..2_u64) {", "    match r^ {", "      Missing() => {", "      }",
  "      Taken(amount: a, spare: b) => {", s!"        {write}", "      }", "    }", "  }", "  let e = m.Taken.amount;", "  let g = e;"]

/-- In the arm of a value `match`. -/
private def valueArmLoop := program choiceDecl ["  let m = Taken(amount: 1_u64, spare: 2_u64);", "  let r = &m;",
  "  for (i in 0_u64..2_u64) {", "    let x = match r^ {", "      Missing() => {", "        give 1_u64;", "      }",
  "      Taken(amount: a, spare: b) => {", "        set a^ = 9_u64;", "        give 2_u64;", "      }", "    }", "  }",
  "  let e = m.Taken.amount;", "  let g = e;"]

/-- Through a reference to a field, or a copy of one. -/
private def fieldLoopBy (write : String) := program (pairDecl ++ nineDecl) ["  let p = Pair(left: 1_u64, right: 2_u64);",
  "  let h = &p.left;", "  let q = h;", "  for (i in 0_u64..2_u64) {", s!"    {write}", "  }", "  let e = p.left;", "  let g = e;"]

/-- Through a reference bound twice before the loop, whose place the states give. -/
private def reboundLoop (write : String) := program nineDecl ["  let c = 0_u64;", "  let n = 1_u64;", "  let r = &c;", "  set r = &n;",
  "  for (i in 0_u64..2_u64) {", s!"    {write}", "  }", "  let e = n;", "  let g = e;"]

private def loopsWriting : List (String × String × SPos × List (String × List String)) :=
  ["set a^ = 9_u64;", "nine(slot: a);"].map (fun w =>
    (s!"binder, {w}", binderLoop w, [2], [(binderName "m" [0], [".Taken.amount"])])) ++
  ["set q^ = 9_u64;", "nine(slot: h);", "nine(slot: q);", "nine(slot: &p.left);"].map (fun w =>
    (s!"field, {w}", fieldLoopBy w, [3], [(binderName "p" [0], [".left"])])) ++
  ["set r^ = 9_u64;", "nine(slot: r);"].map (fun w =>
    (s!"rebound, {w}", reboundLoop w, [4], [(binderName "n" [1], [])])) ++
  [("arm of a value", valueArmLoop, [2], [(binderName "m" [0], [".Taken.amount"])])]

/-- The header lists exactly the places the loop may write, so that the state
after the loop does not keep the 1. The run ends with 9 there. -/
private def loopProblems : List String :=
  loopsWriting.flatMap fun (what, text, loop, places) =>
    let after := loop.map (· + 2)
    (if headerWrites text loop == some places then []
      else [s!"{what}: the header lists {headerWrites text loop}"]) ++
    (if (derivedValues text after "e" [1]).isEmpty then [] else [s!"{what}: the state after the loop derives the old value"]) ++
    (if endHolds text "e" (loop.map (· + 1)) 9 then [] else [s!"{what}: the run does not hold 9"])

#eval show IO Unit from do
  let bad := loopProblems
  unless bad.isEmpty do throw (IO.userError ("writes in a loop: " ++ " | ".intercalate bad))

/-! ### References to a run [REF-4]

Element 0 of the run `v[1..3]` is `v[1]`, so no edge may take the run for the
whole of `v`. These read the later statement's own edges; `PartEdges.lean`
compares programs that form, read and write a run with their symbolic code. -/

private def runDecl := "fn clear(part: &[u64]) -> result: unit writes(part) {\n  set part^[0_u64] = 9_u64;\n  return unit;\n}\n\n"

/-- The one edge of the third statement of `main`, after `part` borrows
`borrow` and `q` copies it: the roots it reads. -/
private def throughCopy (borrow stmt : String) : Option (List String) := do
  let tree ← treeOf (program runDecl ["  let v = array_filled::<u64, 3>(value: 1_u64);", s!"  let part = {borrow};",
    "  let q = part;", s!"  {stmt}", "  let y = 0_u64;"])
  let src := readSource tree
  let d := typeDeclsOf tree
  let f ← src.fn? "main"
  let [e] := symEdgesOf params (sourceParams src (fnInfos tree src d) d) src f { fn := "main", pos := [3] } | none
  return e.acts.filterMap fun | .read _ r _ => some r | _ => none

-- A read below a copy of a reference to a run reads no place of `v`.
#guard (throughCopy "&v[1_u64..3_u64]" "let x = q^[0_u64];").any fun reads =>
  reads.contains (binderName "q" [2]) && !reads.contains (binderName "v" [0])
-- The same read through a reference to the whole of `v` does.
#guard (throughCopy "&v" "let x = q^[0_u64];").any fun reads => reads.contains (binderName "v" [0])

-- The check sees a binder formed at another payload field.
#guard (treeOf referentMatch).any fun tree =>
  !(runProblems tree (changed tree fun
    | .form n r [.payload "Taken" "amount"] ty e => some (.form n r [.payload "Taken" "spare"] ty e)
    | a => some a)).isEmpty

private def partProblems : List String :=
  problems "construction with fields" constructed ++
  problems "construction of constructions" constructedNested ++
  partMoves.flatMap (fun (what, text) => problems what text) ++
  updates.flatMap (fun (what, text) => problems what text) ++
  problems "field taken apart" takenApart ++
  problems "payload field taken apart" payloadTakenApart ++
  problems "match through a reference" referentMatch ++
  problems "match on a referent's field" referentFieldMatch ++
  problems "match on a reference it forms" borrowMatch ++
  problems "match on a reference to a field it forms" borrowFieldMatch ++
  problems "match on a reference formed through another" borrowReferentMatch ++
  (let kinds := heldKinds referentMatch "a" [3, 1]
   if kinds == ["a reference"] then []
   else [s!"match through a reference: the binder holds {kinds}, not a reference [OWN-13]"])

#eval show IO Unit from do
  let bad := partProblems
  unless bad.isEmpty do throw (IO.userError ("parts of places: " ++ " | ".intercalate bad))

end DeclaredPlaces
