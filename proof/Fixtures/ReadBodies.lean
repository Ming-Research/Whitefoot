import Fixtures.FragmentRelations
import Fixtures.ReadBodyTypes
import Fixtures.RowsAgainstRealization
import Whitefoot.ReadBodies.Body
import Whitefoot.ReadProgram.RowInputs

/-!
# The bodies read from sources

The first case's bodies, read from its source, are the hand-written ones up to
the numbers of their nodes. The other programs are small sources whose types
come from their declaration's records; each is read whole, has the form chapter
7 asks of a program, and gets the verdict chapter 7 of the specification gives
it.
-/

namespace Kernel.ReadBodies.Fixtures

open Kernel
open Kernel.Modules.Fixtures (fixtureParams l3Fixture rootMod)
open Kernel.Modules.Fixtures.Forms (file itemsOf headText mainText)
open OwnFixture (expectEq expectNone)

local instance bodyTyDecEq : DecidableEq Ty := Ty.decEq

local instance : Repr Owned where
  reprPrec
    | .int bits _ v, _ => s!"{v}_{bits}"
    | .unit, _ => "unit"
    | _, _ => "value"

deriving instance DecidableEq, Repr for Leaf, Src, Arg, AtomicHead, Ev, ClauseRead, Node

/-! ## The first case -/

/-- A type for each name of the first case, whose starting calls and atomic
statements the records do not hold. -/
def firstTypes : BodyTypes String where
  binding _ x := names.lookup x
  place _ p n := (p.tokens.head?.bind fun x => names.lookup x.text).map fun t => if n == 0 then t else (t.1, .own)
  atom _ a := match a.kids with
    | [.leaf t] => some (if t.text == "0_u8" then "u8" else "u64", .own)
    | _ => some ("u64", .own)
  expr _ _ := some ("std::process::ExitStatus", .own)
  field _ _ := none
  variant _ _ := none
  measure _ _ := none
where
  names : List (String × (String × BindMode)) :=
    [("cell", ("Shared<u64>", .own)), ("index", ("u64", .own)), ("handle", ("Shared<u64>", .own)),
     ("pending", ("unit", .own)), ("value", ("u64", .ref))]

def firstInputs : Inputs String where
  prm := firstCaseParams
  src := firstCaseSource
  tc := firstCaseCells
  types _ := some firstTypes
  sigs := [("main", { results := ["std::process::ExitStatus"] }),
    ("wait_until_set", { params := [("cell", "Shared<u64>", .own)], results := ["unit"] })]

def showUnread (us : List UnreadPoint) : String :=
  "; ".intercalate (us.map fun u => s!"{u.fn} {u.pos} {u.phase}: {reprStr u.why}")

/-- The manually numbered header predates clause reads. The source has
no written invariant, only the two captured bounds and the counted binder.
The hand-written return holds the evaluated status of the literal 0_u8. -/
def firstExpected (fn j : Nat) (b : Node String) : Node String :=
  if fn == 0 && j == 2 then
    let names := [FirstCaseBody.upper, FirstCaseBody.lower, FirstCaseBody.index]
    { b with reads := b.reads ++ names.map fun x => { place := FirstCaseBody.whole x } }
  else if fn == 0 && j == 12 then
    let evs := b.evs.map fun e =>
        if e == .init FirstCaseBody.status (.leaf (.lit (exitStatusValue 0))) then
          .init FirstCaseBody.status (.op "std::process::ExitStatus" [.lit (.int 8 false 0)])
        else e
    { b with evs }
  else b

/-- Compare all fields, renumbering the edges through the point maps. -/
def firstDifferences : List String :=
  match readBodies firstInputs with
  | .error us => [showUnread us]
  | .ok r =>
    (if (r.prog.map (·.nodes.length)) == firstCaseBodies.map (·.nodes.length) then [] else ["the number of nodes"]) ++
    ((r.prog.zip firstCaseBodies).flatMap fun (a, b) =>
      (if a.params == b.params && a.locals == b.locals && a.results == b.results && a.row == b.row &&
          a.consts == b.consts && a.syms == b.syms && a.rowCalls == b.rowCalls then [] else
        [s!"the declarations: {reprStr a.locals} {reprStr a.syms}"])) ++
    firstCaseNodes.flatMap fun (pt, (fn, j)) =>
      match r.bodyNode pt with
      | none => [s!"no node at {pt.fn} {pt.pos} {pt.phase}"]
      | some (fn', j') =>
        let to := fun (k : Nat) => (firstCaseNodes.find? fun x => x.2 == (fn, k)).bind fun x => (r.bodyNode x.1).map (·.2)
        match (r.prog[fn']?).bind (·.nodes[j']?), (firstCaseBodies[fn]?).bind (·.nodes[j]?) with
        | some a, some b =>
          let b := firstExpected fn j b
          if fn' == fn && a.evs == b.evs && a.reads == b.reads && a.counted == b.counted &&
              a.succ.map some == b.succ.map to && a.back.toList.map some == b.back.toList.map to then []
          else [s!"{pt.fn} {pt.pos} {pt.phase}: {reprStr a}"]
        | _, _ => ["a node outside its body"]

#eval expectNone "the first case's bodies" firstDifferences

/-- A program's bodies fail none of the forms chapter 7 asks of them. -/
def unformed {T : Type} [DecidableEq T] (tc : TypeCells T) (prog : OwnProgram T) : List String :=
  let pr := fun _ _ _ => true
  (if programNodesFormed tc pr prog then [] else ["nodes"]) ++
  (if prog.all (·.edgesFormed) then [] else ["edges"]) ++
  (if scopesClosed tc pr prog then [] else ["scopes"]) ++
  (if resultsLandDead tc pr prog then [] else ["results"]) ++
  (if rowsOnRefParams prog then [] else ["rows"]) ++
  (if prog.all (·.atomicsFormed) then [] else ["atomics"]) ++
  (if hostsFormed prog then [] else ["hosts"]) ++
  (if writesFromRows prog then [] else ["written paths"])

#eval expectNone "the form of the first case" <| match readBodies firstInputs with
  | .error us => [showUnread us]
  | .ok r => unformed firstCaseCells r.prog

/-! ## Programs with their records -/

/-- The rows' parameters for the small programs: the fragment's, with the
prelude's object operations, whose states here hold no handle, an exit
status with no parts, as its declaration has it, and the empty windows of a
constant capacity, whose descriptor holds that capacity [TYPE-12]. -/
def params : RowParams :=
  { Fixture.measuring with
    callee := fun src path =>
      match path, Fixture.callee src path with
      | ["slots_new"], _ => .operation "slots_new"
      | ["ring_new"], _ => .operation "ring_new"
      | [n], .unresolved why => ((Prelude.objectOp n fun _ => []).map Callee.object).getD (.unresolved why)
      | _, c => c
    operation := fun row targs xs =>
      match row, targs, xs with
      | "std::process::exit_status", [], [.int 8 false _] => .ok (.agg false 0 .nil)
      | "slots_new", [_, n], [] | "ring_new", [_, n], [] =>
        match (arrayCount n).val with
        | some cap =>
          let word := fun (k : Nat) => some (Owned.int 64 false k)
          .ok (.agg false 0 (Parts.ofList
            [word 0, word cap, word 0, some (.agg false 0 (Parts.ofList (List.replicate cap none)))]))
        | none => .error "a window's capacity is no number"
      | _, _, _ => Fixture.operation row targs xs }

/-- The parameters with the answers that a callee's result types give. -/
def withResults (tc : TypeCells Ty) (sigs : List (String × Body Ty)) (prm : RowParams) : RowParams :=
  let results := fun (g : SourceFn) => ((sigs.find? (·.1 == g.name)).map (·.2.results)).getD []
  { prm.withResultTypes tc fun _ g => some (results g) with
    copyResult := fun g i => ((results g)[i]?).map tc.copy
    discarded := fun _ g => some ((results g).map (releaseWalk tc)) }

/-- The fixtures keep the original names and spans for their signatures and
calls. Take the spelling of each move from the actual instance at that span. -/
private def instanceSource (p : Modules.Program) (tree : Tree) (instances : List Modules.Inst) : Option Source := do
  let b : ReadProgram.Parts := {
    given := { modules := fixtureParams, types := l3Fixture, fuel := 64 }
    raw := p, typed := p.typed fixtureParams l3Fixture
    inv := Inventory.ofProgram fixtureParams l3Fixture p, trees := [(file, tree)], instances }
  let removed ← instances.mapM fun i => do
    let u ← ReadProgram.functionUnit b i
    guard u.out.unread.isEmpty
    let retained := (u.out.toks.filter (·.text == "move")).map (·.start)
    return (tree.tokens.filter fun t => t.text == "move" && u.site.start <= t.start &&
      t.stop <= u.site.stop && !retained.contains t.start).map (·.start)
  let tokens := tree.tokens.filter fun t => !removed.flatten.contains t.start
  return readSource (← (derive "program" tokens).toOption)

/-- The execution row asks the same typed step reader as a whole program. -/
private def capacityReads (tc : TypeCells Ty) (src : Source) (types : String → Option (BodyTypes Ty)) :
    List (Nat × MeasureRead) :=
  src.fns.flatMap fun f => (types f.name).toList.flatMap fun bt =>
    (fnPositions f).flatMap fun pos => (stmtAt f.body pos).toList.flatMap fun s =>
      (ownNodes true ((s.tokens.length + 1) * 128) s).flatMap fun p =>
        if p.prod != "place" then [] else
        (ReadProgram.placeReads tc bt pos p).filterMap fun (step, answer) => do
          guard (step.tokens.any (·.text == "cap"))
          return (← ReadProgram.startOf step, ← (← answer).measure)

/-- What the bodies of a whole source text are read from, `main` first. A text
that does not parse has no function. `stands` declares a function in place of
each function of the prelude the text calls that has no source body, under
its name with `_at` after it, at the types the text calls it with. `actuals`
gives the types a generic function of the text is called with; `written`
keeps the spelling of its body. -/
def inputsWith (whole stands : String) (actuals : List (String × List Modules.TyRef)) (written : Bool := false) :
    Option (Inputs Ty) := do
  let all := whole ++ "\n" ++ stands
  let p := Modules.Fixtures.bundleProgram file (Modules.Fixtures.Forms.recordOf all)
  let I := cellsOf p
  let inst := fun (n : String) => (⟨.decl rootMod n, (actuals.lookup n).getD [], []⟩ : Modules.Inst)
  let typesIn := fun (src : Source) (n : String) =>
    (src.fn? n).bind fun f => BodyTypes.ofRecords fixtureParams l3Fixture p I (inst n) f.body
  let tree := Tree.node "program" (itemsOf all)
  let src ← if written || actuals.isEmpty then some (readSource tree)
    else instanceSource p tree (actuals.map fun (n, _) => inst n)
  guard (!src.fns.isEmpty)
  let caps := if tree.tokens.any (·.text == "cap") then capacityReads I.cells src (typesIn src) else []
  let standing : RowParams := { params with
    measure := fun source step =>
      if step.tokens.any (·.text == "cap") then (ReadProgram.startOf step).bind fun k => caps.lookup k
      else params.measure source step
    callee := fun src path => match path with
      | [n] => if (src.fn? (n ++ "_at")).isSome then .function (n ++ "_at") else params.callee src path
      | _ => params.callee src path }
  let fns := src.fns.filter (·.name == "main") ++ src.fns.filter (·.name != "main")
  let sigs ← fns.mapM fun f => do
    let d ← src.fnDecl? f.name
    let b ← signatureOf fixtureParams l3Fixture p I (inst f.name) d
    return (f.name, b)
  return { prm := withResults I.cells sigs standing, src, tc := I.cells, sigs
           types := typesIn src }

/-- What the bodies of a whole program that calls no such function are read
from. -/
def inputsFrom (whole : String) : Option (Inputs Ty) :=
  (inputsWith whole "" []).filter fun inp => (inp.src.fn? "main").isSome

/-- What the bodies of a text beside the plain `main` are read from. -/
def inputsOf (text : String) : Option (Inputs Ty) := inputsFrom (headText ++ text ++ mainText)

/-- What reading a program gives where every question chapter 7 asks has the
`answer`: the rules of its rejections, or what keeps it from a verdict. -/
def judged (inp : Option (Inputs Ty)) (answer : Bool := true) : List String :=
  match inp with
  | none => ["no program"]
  | some inp =>
    match readBodies inp with
    | .error us => [showUnread us]
    | .ok r =>
      let rules := (checkOwnership inp.tc (fun _ _ _ => answer) r.prog).map (·.rule)
      if rules.isEmpty then (unformed inp.tc r.prog).map ("form: " ++ ·) else rules.eraseDups

def verdictOf (text : String) : List String := judged (inputsOf text)

/-- A program by what it shows, its text and the rules that reject it. -/
abbrev Program := String × String × List String

/-- One function of each statement and expression form. -/
def forms : List Program := [
  -- [OWN-17] also applies to erased reads and to offsets and endpoints.
  ("a length in an offset", "fn f(xs: Array<Box<u64>, 2>, a: Array<u64, 3>) -> result: u64 pure { let old = move xs; return a[xs.len]; }", ["OWN-17"]),
  ("a length in a loop bound", "fn f(xs: Array<Box<u64>, 2>) -> result: unit pure { let old = move xs; for (i in 0_u64 .. xs.len) { } return unit; }", ["OWN-17"]),
  ("a proof before the move", "fn f(xs: Array<Box<u64>, 2>) -> result: unit pure { invariant size: xs.len == 2_u64; let old = move xs; return unit; }", []),
  ("a proof after the move", "fn f(xs: Array<Box<u64>, 2>) -> result: unit pure { let old = move xs; invariant size: xs.len == 2_u64; return unit; }", ["OWN-17"]),
  ("a proof at block exit", "fn f(xs: Array<Box<u64>, 2>, n: u64) -> result: unit pure { if n == 0_u64 { let old = move xs; invariant size: xs.len == 2_u64; } else { let other = move xs; } return unit; }", ["OWN-17"]),
  ("a length beside a consumed field", "struct Pair { x: Box<u64>; a: Array<u8, 2>; } fn f(p: Pair) -> result: u64 pure { let old = move p.x; return p.a.len; }", ["OWN-17"]),
  ("a revived array", "fn f(xs: Array<Box<u64>, 2>) -> result: u64 pure { let old = move xs; set xs = move old; return xs.len; }", []),
  -- [REF-2] Reinitialization revives the binding alone.
  ("an old reference after revival", "struct S { a: u64; b: Box<u64>; } fn f(s: S) -> result: u64 pure { let r = &s.a; let old = move s; set s = move old; return r^; }", ["REF-2"]),
  ("a fresh reference after revival", "struct S { a: u64; b: Box<u64>; } fn f(s: S) -> result: u64 pure { let r = &s.a; let old = move s; set s = move old; set r = &s.a; return r^; }", []),
  ("arithmetic", "fn f(a: u64, b: u64) -> result: u64 pure { let c = a +wrap b; return c; }", []),
  ("a conditional", "fn f(a: u64) -> result: u64 pure { if a < 1_u64 { let b = a; } else { let c = 2_u64; } return a; }", []),
  ("a chained conditional", "fn f(a: u64) -> result: u64 pure { if a < 1_u64 { return 1_u64; } else if a < 2_u64 { return 2_u64; } return a; }", []),
  ("an empty branch", "fn f(a: u64) -> result: u64 pure { if a < 1_u64 { } return a; }", []),
  ("a value conditional", "fn f(a: u64) -> result: u64 pure { let c = if a < 1_u64 { give 1_u64; } else { let d = a; give d; } return c; }", []),
  ("assignments", "fn f(a: u64) -> result: u64 pure { let c = a; set c = 3_u64; set c = c +wrap a; return c; }", []),
  ("a construction and its fields", "struct Pair { left: u64; right: u64; } fn f(a: u64) -> result: u64 pure { let p = Pair(left: a, right: 2_u64); set p.left = p.right; return p.left; }", []),
  ("a destructuring", "struct Pair { left: u64; right: u64; } fn f(p: Pair) -> result: u64 pure { let Pair(left: l, ..) = p; return l; }", []),
  ("a match", "enum Shape { Dot(); Rect(w: u64, h: u64); } fn f(s: Shape) -> result: u64 pure { match s { Dot() => { return 1_u64; } Rect(w: k, h: m) => { let z = k; return m; } } }", []),
  ("a destructuring that covers an owner", "struct Two { left: Box<u64>; right: Box<u64>; } fn f(p: Two) -> result: Box<u64> pure { let Two(left: l, ..) = move p; return move l; }", []),
  ("a match that takes an owner", "enum Held { None(); One(v: Box<u64>, w: Box<u64>); } fn f(s: Held) -> result: u64 pure { match move s { None() => { return 1_u64; } One(v: k, ..) => { let z = move k; return 2_u64; } } }", []),
  ("an owner taken twice", "struct Two { left: Box<u64>; right: Box<u64>; } fn g(p: Two) -> result: unit pure { return unit; } fn f(p: Two) -> result: unit pure { g(p: move p); g(p: move p); return unit; }", ["OWN-17"]),
  ("an owner taken on one branch", "fn g(p: Box<u64>) -> result: unit pure { return unit; } fn f(p: Box<u64>, a: u64) -> result: unit pure { if a < 1_u64 { g(p: move p); } return unit; }", ["LIV-1"]),
  ("a loop that takes an owner", "fn g(p: Box<u64>) -> result: unit pure { return unit; } fn f(p: Box<u64>, a: u64) -> result: unit pure { for (i in 0_u64 .. a) { g(p: move p); } return unit; }", ["OWN-11"]),
  ("a part moved out of an owner", "struct Two { left: Box<u64>; right: Box<u64>; } fn f(p: Two) -> result: Box<u64> pure { let l = move p.left; return move l; }", []),
  ("a match that takes a part of an owner", "enum Held { None(); One(v: Box<u64>); } struct Two { left: Held; right: Box<u64>; } fn f(p: Two) -> result: u64 pure { match move p.left { None() => { return 1_u64; } One(v: k) => { return 2_u64; } } }", []),
  ("a propagation", "fn f(r: Result<u64, u64>) -> result: Result<u64, u64> pure { let v = propagate r; return Ok<u64, u64>(value: v); }", []),
  ("a propagation of a call", "fn g(a: u64) -> result: Result<u64, u64> pure { return Err<u64, u64>(error: a); } fn f(a: u64) -> result: Result<u64, u64> pure { let v = propagate g(a: a); return Ok<u64, u64>(value: v); }", []),
  ("a match through a reference", "enum Shape { Dot(); Rect(w: u64, h: u64); } fn f(s: &Shape) -> result: u64 reads(s) { match s^ { Dot() => { } Rect(w: k, h: m) => { let z = k^; } } return 1_u64; }", []),
  ("a match on an integer", "fn f(a: u64) -> result: u64 pure { match a { 0_u64 => { return 1_u64; } else => { } } return a; }", []),
  ("a counted loop", "fn f(n: u64) -> result: u64 pure { let s = 0_u64; for (i in 0_u64 .. n) { set s = s +wrap i; } return s; }", []),
  ("an empty counted loop", "fn f(n: u64) -> result: u64 pure { for (i in 0_u64 .. n) { } return n; }", []),
  ("a loop with a break and a continue", "fn f(n: u64) -> result: u64 pure { let s = 0_u64; loop { if s < n { let t = s; set s = s +wrap 1_u64; continue; } break; } return s; }", []),
  ("nested loops", "fn f(n: u64) -> result: u64 pure { loop @outer { for (i in 0_u64 .. n) { if i == 3_u64 { break @outer; } } } return n; }", []),
  ("a loop that does not end", "fn f(n: u64) -> result: u64 pure { loop { } }", []),
  ("calls", "fn g(a: u64) -> result: u64 pure { return a; } fn f(a: u64) -> result: u64 pure { let b = g(a: a); g(a: b); return g(a: b); }", []),
  ("a call in a test", "fn g(a: u64) -> result: Bool pure { return a < 1_u64; } fn f(a: u64) -> result: u64 pure { if g(a: a) { return 1_u64; } return a; }", []),
  ("a result list", "fn g(a: u64) -> (x: u64, y: u64) pure { return a, 2_u64; } fn f(a: u64) -> result: u64 pure { let (b, c) = g(a: a); return b +wrap c; }", []),
  ("a call through a reference", "fn g(p: &u64) -> result: unit reads(p), writes(p) { set p^ = 1_u64; return unit; } fn f(a: u64) -> result: u64 pure { let b = a; g(p: &b); let r = &b; g(p: r); return b; }", []),
  ("an exchange", "fn f(a: u64) -> result: u64 pure { let b = a; let c = 2_u64; swap(first: &b, second: &c); return b; }", []),
  ("array elements", "fn f(xs: &Array<u64, 4>, i: u64) -> result: u64 reads(xs), writes(xs) { set xs^[i] = xs^[0_u64]; return xs^[i]; }", []),
  ("a self-tail call", "fn f(a: u64) -> result: u64 pure { if a < 1_u64 { return a; } let b = a -wrap 1_u64; return musttail f(a: b); }", []),
  ("a rebound reference", "fn f(a: u64) -> result: u64 pure { let b = a; let c = a; let r = &b; if a < 1_u64 { set r = &c; } return r^; }", [])]

#eval expectNone "programs whose reading or verdict is not the specification's" <| forms.filterMap fun (what, text, rules) =>
  let v := verdictOf text
  if v == rules then none else some s!"{what}: {v}\n"

/-! ## The length of an array

The type gives this length, but naming the array uses its binding: a dead one
is refused [OWN-17], and the length is a copied value that no `move` takes
[OWN-16]. The rows read nothing for it, so the verdicts alone are checked. -/

def arrays : String :=
  "struct Row { cells: Array<Box<u64>, 4>; } " ++
  "fn drop_all(p: Array<Box<u64>, 4>) -> result: unit pure { return unit; } " ++
  "fn drop_row(p: Row) -> result: unit pure { return unit; } " ++
  "fn drop_with(p: Array<Box<u64>, 4>, n: u64) -> result: unit pure { return unit; } "

def lengths : List Program := [
  ("a live array", "fn f(xs: Array<Box<u64>, 4>, i: u64) -> result: u64 pure { if i < xs.len { let n = xs.len; return n; } return i; }", []),
  ("an array in a live struct", "fn f(r: Row) -> result: u64 pure { let n = r.cells.len; return n; }", []),
  ("a moved array", "fn f(xs: Array<Box<u64>, 4>) -> result: u64 pure { drop_all(p: move xs); let n = xs.len; return n; }", ["OWN-17"]),
  ("an array in a moved struct", "fn f(r: Row) -> result: u64 pure { drop_row(p: move r); let n = r.cells.len; return n; }", ["OWN-17"]),
  ("an array that an earlier argument moves", "fn f(xs: Array<Box<u64>, 4>) -> result: unit pure { drop_with(p: move xs, n: xs.len); return unit; }", ["OWN-17"]),
  ("a moved length", "fn f(xs: Array<Box<u64>, 4>) -> result: u64 pure { let n = move xs.len; return n; }", ["OWN-16"]),
  ("a moved length of bytes", "fn f(xs: Array<u8, 4>) -> result: u64 pure { let n = move xs.len; return n; }", ["OWN-16"])]

#eval expectNone "lengths of arrays whose verdict is not the specification's" <| lengths.filterMap fun (what, text, rules) =>
  let v := verdictOf (arrays ++ text)
  if v == rules then none else some s!"{what}: {v}\n"

/-- The rows never end the bindings that hold a moved part's value, so the
scopes of these branches differ where they meet, and the verdict alone is
checked. -/
def heldInBranch : String :=
  "struct Two { left: Box<u64>; right: Box<u64>; } fn g(p: Box<u64>) -> result: unit pure { return unit; } fn f(p: Two, a: u64) -> result: unit pure { if a < 1_u64 { let q = move p; let l = move q.left; g(p: move l); } else { let r = move p; } return unit; }"

#eval expectEq "the verdict of a part moved inside a branch"
  ((inputsOf heldInBranch).map fun inp => match readBodies inp with
    | .error us => [showUnread us]
    | .ok r => (checkOwnership inp.tc (fun _ _ _ => true) r.prog).map (·.rule))
  (some [])

/-! ## Instances of generic functions

A `move` of a parameter that may lack copy denotes a copy at an instance whose
argument has it, and the source of the instance writes the copy. [OWN-16]
judged the spelling in the written body [FN-2]. -/

def generics : List Program := [
  ("an update that moves", "fn f<T: drop>(x: T) -> result: T pure { set x = f::<T>(x: move x); return move x; }", []),
  ("a parameter moved", "fn f<T: drop>(value: T) -> result: T pure { let v = move value; return move v; }", []),
  ("a destructuring that moves", "struct Both<T: drop> { left: T; right: T; } fn f<T: drop>(p: Both<T>) -> result: T pure { let Both(left: l, right: r) = move p; return move l; }", []),
  ("a part moved", "struct Both<T: drop> { left: T; right: T; } fn f<T: drop>(p: Both<T>) -> result: T pure { let l = move p.left; return move l; }", []),
  ("a match that moves", "fn f<T: drop>(o: Option<T>) -> result: u64 pure { match move o { None() => { return 1_u64; } Some(value: v) => { return 2_u64; } } }", [])]

def genericInputs (text : String) (actual : Modules.TyRef) (written : Bool := false) : Option (Inputs Ty) :=
  inputsWith (headText ++ text ++ mainText) "" [("f", [actual])] written

#eval expectNone "instances whose verdict is not the specification's" <| generics.flatMap fun (what, text, rules) =>
  [("u64", Modules.Fixtures.prim "u64"), ("Box<u64>", Modules.Fixtures.boxOf (Modules.Fixtures.prim "u64"))].filterMap
    fun (at_, actual) =>
      let v := judged (genericInputs text actual)
      if v == rules then none else some s!"{what} at {at_}: {v}\n"

-- the same bodies taken for written ones
#eval expectNone "instances judged as written bodies" <| generics.filterMap fun (what, text, _) =>
  let v := judged (genericInputs text (Modules.Fixtures.prim "u64") (written := true))
  if v.contains "OWN-16" then none else some s!"{what}: {v}\n"


/-- A consuming position still checks its operand when its value is saved,
when a pattern binds nothing and when a call writes the value back. -/
def consumption : List Program := [
  ("dead capacity", "fn drop_run(p: Slots<u64, 4>) -> result: unit pure { return unit; } fn f(s: Slots<u64, 4>) -> result: u64 pure { drop_run(p: move s); return s.cap; }", ["OWN-17"]),
  ("implicit match", "nocopy enum Signal { Ready(); } fn inspect(signal: Signal) -> result: unit pure { match signal { Ready() => {} } return unit; }", ["OWN-16"]),
  ("explicit match", "nocopy enum Signal { Ready(); } fn inspect(signal: Signal) -> result: unit pure { match move signal { Ready() => {} } return unit; }", []),
  ("integer move", "fn f(n: u64) -> result: unit pure { match move n { 0_u64 => {} else => {} } return unit; }", ["OWN-16"]),
  ("implicit return", "fn f(x: Box<u64>) -> (a: Box<u64>, b: u64) pure { return x, 0_u64; }", ["OWN-16"]),
  ("explicit return", "fn f(x: Box<u64>) -> (a: Box<u64>, b: u64) pure { return move x, 0_u64; }", []),
  ("valid copy update", "fn same(x: u64) -> result: u64 pure { return x; } fn f(n: u64) -> result: u64 pure { set n = same(x: n); return n; }", []),
  ("valid owner update", "fn same(x: Box<u64>) -> result: Box<u64> pure { return move x; } fn f(n: Box<u64>) -> result: Box<u64> pure { set n = same(x: move n); return move n; }", []),
  ("copy update", "fn same(x: u64) -> result: u64 pure { return x; } fn f(n: u64) -> result: u64 pure { set n = same(x: move n); return n; }", ["OWN-16"]),
  ("owner update", "fn same(x: Box<u64>) -> result: Box<u64> pure { return move x; } fn f(n: Box<u64>) -> result: Box<u64> pure { set n = same(x: n); return move n; }", ["OWN-16"]),
  ("constructed owner", "enum E { One(n: Box<u64>); } fn f(p: Box<u64>) -> result: Box<u64> pure { match E::One(n: move p) { One(n: x) => { return move x; } } }", []),
  ("constructed match", "enum E { One(n: u64); } fn f() -> result: u64 pure { match E::One(n: 1_u64) { One(n: x) => { return x; } } }", []),
  ("constructed propagation", "fn f() -> result: Result<u64, u64> pure { let v = propagate Ok<u64, u64>(value: 1_u64); return Ok<u64, u64>(value: v); }", [])]

#eval OwnFixture.expectNone "consuming operands" <| consumption.filterMap fun (what, text, rules) =>
  let v := verdictOf text
  if v == rules then none else some s!"{what}: {v}\n"

/-- Resolve the same sites through the target table instead of source calls. -/
def asTarget (inp : Inputs Ty) : Inputs Ty :=
  let copy := (inp.sigs.lookup "same").any fun b => b.results.any inp.tc.copy
  { inp with prm := { inp.prm with
      callee := fun src path => if path == ["same"] then .external "same" else inp.prm.callee src path
      target := fun _ _ => some { name := "same", params := [("x", .owned)], copy, kind := .host "same" [] false } } }

#eval expectNone "target update spelling" <| consumption.filterMap fun (what, text, rules) =>
  if !what.endsWith "update" then none else
  let v := judged ((inputsOf text).map asTarget)
  if v == rules then none else some s!"{what}: {v}\n"

/-- A constant capacity has its own measure even when the length is stored. -/
def capacityRead (ty : String) (viaRef : Bool) : Bool := Id.run do
  let arg := if viaRef then "&" ++ ty else ty
  let effect := if viaRef then "reads(s)" else "pure"
  let place := if viaRef then "s^.cap" else "s.cap"
  let some inp := inputsOf ("fn f(s: " ++ arg ++ ") -> result: u64 " ++ effect ++ " { return " ++ place ++ "; }") | return false
  let .ok r := readBodies inp | return false
  if !programFormed inp.tc (fun _ _ _ => true) r.prog then return false
  return r.prog.any fun b => b.nodes.any fun n => n.evs.any fun ev =>
    match ev with
    | .ret [.leaf (.use p .bare)] _ | .init _ (.leaf (.use p .bare)) =>
      (p.steps.getLast?.map StepR.tag) == some (.measure Layout.cap)
    | _ => false

#eval OwnFixture.expectNone "capacity read as another measure" <|
  ["Slots<u64, 4>", "Ring<u64, 4>"].flatMap fun ty =>
    [false, true].filterMap fun ref => if capacityRead ty ref then none else some s!"{ty}, reference {ref}"

/-- The first read of `return a[limit]` is the named constant's place, in the
row and in the list its node gives [CONST-2, GRAM-13]. -/
def constantOffset : Option String := Id.run do
  let some inp := inputsOf ("const limit: u64 = 1_u64; " ++
    "fn f(a: Array<u64, 2>) -> result: u64 pure { return a[limit]; }") | return some "no program"
  let prm := { inp.prm with constants := fun _ => [("limit", .int 64 false 1)] }
  let .read p _ := sourceRowOf prm inp.src inp.info { fn := "f", pos := [0], phase := 0 } ([], 0) | return some "no read"
  if p != ⟨.constant "limit", []⟩ then return some "the row reads another place first"
  let .ok r := readBodies inp | return some "no bodies"
  let pr := fun _ _ _ => true
  if !programFormed inp.tc pr r.prog then return some "the program has not the form of chapter 7"
  let some fn := inp.index "f" | return some "no function"
  let some (_, j) := r.nodeAt "f" ([0], 0) | return some "no node"
  let some (c, a, node) := nodeAt? inp.tc r.prog pr fn j | return some "no state"
  let some first := (nodeAccesses oneRead c a node.evs).head? | return some "no access"
  return if first.locs.any (fun l => l.root == .constant "limit") then none else some "the node lists another read first"

#eval expectEq "a subscript by a named constant" constantOffset none

/-- A statement that moves a part holds the offset of a later borrow in a
binding of its own. The row that carries the statement out takes the operand and
reads the offset from there, and so does the list its node gives
[WIN-3, GRAM-13]. What differs, or nothing. -/
def heldOffset : Option String := Id.run do
  let some inp := inputsOf ("struct Pair { left: Box<u64>; right: u64; } " ++
    "fn take(x: Box<u64>, y: &u64) -> result: u64 reads(y) { return y^; } " ++
    "fn f(p: Pair, a: Array<u64, 2>) -> result: u64 pure { return take(x: move p.left, y: &a[p.right]); }")
    | return some "no program"
  let .ok r := readBodies inp | return some "no bodies"
  let pr := fun _ _ _ => true
  let some fn := inp.index "f" | return some "no function"
  let some (_, j) := r.nodeAt "f" ([0], afterPartMove) | return some "no node"
  let some (c, a, node) := nodeAt? inp.tc r.prog pr fn j | return some "no state"
  let at_ : SourcePt := { fn := "f", pos := [0], phase := afterPartMove }
  let taken : List (AccessKind × Root) := match sourceRowOf inp.prm inp.src inp.info at_ ([], 0) with
    | .consume p k _ => (.consume, p.root) :: match k (.owned (.int 64 false 0)) with
      | .consume q _ _ => [(.consume, q.root)]
      | .read q _ => [(.read, q.root)]
      | _ => []
    | .read p k => (.read, p.root) :: match k (.owned (.int 64 false 0)) with
      | .consume q _ _ => [(.consume, q.root)]
      | .read q _ => [(.read, q.root)]
      | _ => []
    | _ => []
  let listed := (nodeAccesses oneRead c a node.evs).map fun x => (x.kind, x.locs.map fun l => l.root)
  let same := taken.map (fun (kind, root) => (kind, match root with
    | .binding _ name => [SRoot.binding name]
    | _ => [])) == listed && taken.map (·.1) == [.consume, .read]
  return if same then none else some (reprStr (taken, listed))

#eval expectEq "a held offset" heldOffset none

end Kernel.ReadBodies.Fixtures
