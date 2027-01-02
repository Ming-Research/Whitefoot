import Fixtures.ProgramSource
import Whitefoot.ReadProgram.Unread
import Whitefoot.ReadProgram.Occurrences
import Whitefoot.StateJudgments
import Whitefoot.SiteStates

/-!
# Programs judged by the state chapter on the data read from them

Each program is read from its text alone, and the acceptance conditions of
`Safety.lean` over the states and the calls are asked of what is read. What a
program is refused for is given by the condition and the line of the text it is
written at. The expected refusals are worked out by hand from the draft's
rules. The programs hold no handle, so no edge owes a release.
-/

namespace Kernel.ReadProgram.Fixtures

open Kernel.Modules.Fixtures.Forms (demand)

/-- Only the precise failed REL-6 obligations count in the diagnostic probes.
The rule is identified by the judgment and the place of its failed clause. -/
def refusalDetail : Obligation → String
  | .holds .requirement i (.rel (.cmp .lt (.lit 64 false x) (.lit 64 false y))) none =>
    s!"REL-6 requirement {i}: {x} < {y}"
  | .holds .headerInvariant i (.rel (.cmp .le (.name x) (.lit 64 false y))) none =>
    s!"REL-6 STATE-5 header {i}: {x} <= {y}"
  | .holds .localInvariant i (.rel (.cmp .le (.name x) (.lit 64 false y))) none =>
    s!"REL-6 local {i}: {x} <= {y}"
  | _ => "other obligation"

/-- What the acceptance conditions refuse, each with the site it is written at.
`change` alters the setting's inputs, for a control. `handles` gives the rows'
parameters what typing says of the handles an atomic statement names, which the
reader leaves open. -/
def refusalsOf (src : SourceProgram) (change : ChapterInput → ChapterInput := id)
    (detail : Bool := false) (handles : Option (RowParams → RowParams) := none) :
    List (String × Option Modules.Site) :=
  let b := builtOf given src
  let o := outerOf b
  let sel := selectedOf b
  let points : Except (List ReadBodies.UnreadForm) RowParams := match handles with
    | none => (readPointsChecked b o []).map (·.code.base.params)
    | some more =>
      letI : DecidableEq Ty := Ty.decEq
      let prm := more (rowInputs b o sel)
      let inp := bodyInputs b o prm (chapterInput b o prm)
      match inp.map fun inp => (ReadBodies.readBodies inp).map fun bodies => bodies.params inp.tc prm with
      | some (.ok prm) => .ok prm
      | some (.error us) => .error (us.map fun u => { fn := u.fn, site := none, form := u.why })
      | none => .error [{ fn := "", site := none, form := .form "unread body signature" }]
  match points with
  | .error us => us.map fun u => (s!"unread body {reprStr u.form}", u.site)
  | .ok prm =>
    let I := change (chapterInput b o prm)
    let sp := stateParams b o prm I
    let c := srcCode prm sp b.source
    let derives : State I.chapterSetting → Obligation → Bool := ObligationProblem.derives
    let states := statesOf c derives
    let site (fn : String) (pos : SPos) : Option Modules.Site :=
      (b.source.fn? fn).bind fun f => (stmtAt f.body pos).bind b.siteOf
    let unread := unreadSource given src ++ b.unread o sel
    unread.map (fun u => (s!"unread {reprStr u.form}", some u.site)) ++
      (incompleteFlow prm b.source c states).map (fun p => ("flow", site p.fn p.pos)) ++
      (missingCalls prm sp b.source c).map (fun (p, _) => ("missing call", site p.fn p.pos)) ++
      (unformedCalls c states).map (fun (p, _) => ("unformed call", site p.fn p.pos)) ++
      (unformedSteps c derives states).map (fun p => ("unformed step", site p.fn p.pos)) ++
      c.owedCalls.filterMap (fun (p, before, info) =>
        (callRejection derives (stateAt c derives p) before info).map fun r =>
          (if detail then refusalDetail r.obligation else "requirement", site p.fn p.pos)) ++
      c.table.filterMap (fun (q, into) =>
        match into with
        | .header e before h => (stateAt c derives e).bind fun st =>
            (headerRejection derives h (st.applyAll before)
              ((SymCode.nextInputs c q).filterMap fun (p, acts) => (stateAt c derives p).map (·.applyAll acts))).map
                fun r =>
                  if !detail then ("header", site q.fn q.pos)
                  else (refusalDetail r.obligation, do
                    guard (r.site == s!"L{q.pos}")
                    let f ← b.source.fn? q.fn
                    let stmt ← stmtAt f.body q.pos
                    let .holds .headerInvariant index _ _ := r.obligation | none
                    let clause ← (stmt.stmt.kids.filter (·.prod == "header_invariant"))[index]?
                    b.siteOf clause)
        | _ => none) ++
      (stateRejections sp b.source c derives).map fun r =>
        let why := if !detail then "state" else match r.fault with
          | .obligation o => refusalDetail o
          | _ => "other state fault"
        (why,
        -- an edge passes an invariant statement, whose own position the entry names
        match c.table.lookup r.point with
        | some (.invariant _ _ _ name) =>
          ((b.source.fn? r.point.fn).bind fun f => (fnPositions f).find? fun pos => s!"invariant {pos}" == name).bind
            (site r.point.fn)
        | _ => site r.point.fn r.point.pos)

/-- The line of a record's text that a site starts at, from there on. -/
def lineAt (src : SourceProgram) (s : Modules.Site) : String :=
  match src.records.find? fun r => r.1 == s.file with
  | some (_, _, bytes) => (String.ofList ((bytes.drop s.start).map Char.ofNat)).takeWhile (· != '\n') |>.toString
  | none => "no record"

def refused (src : SourceProgram) (change : ChapterInput → ChapterInput := id) : List (String × String) :=
  ((refusalsOf src change).map fun (why, s) => (why, (s.map (lineAt src)).getD "nowhere")).eraseDups

def judged (name : String) (src : SourceProgram) (expected : List (String × String)) : IO Unit :=
  let got := refused src
  demand (if got == expected then [] else [s!"{name}: {got}, not {expected}"])

/-- The rules by which chapter 6 refuses a program's modules. -/
def typingRefusals (src : SourceProgram) : List String :=
  let p := ReadRecords.readProgram src
  match Modules.boundUnit p with
  | .ok u => u.modules.filterMap fun m => (Kernel.Modules.Fixtures.verdict6Of p m).map (·.rule)
  | _ => ["no bound unit"]

/-- Every unread place of a program, each with the line it is written at. -/
def unreadWith (g : Given) (src : SourceProgram) : List (ReadRecords.Form × String) :=
  (unreadData g src).map fun u => (u.form, lineAt src u.site)

def unreadIn (src : SourceProgram) : List (ReadRecords.Form × String) := unreadWith given src

/-- A program that chapter 6 accepts and that leaves nothing unread. -/
def whole (name : String) (src : SourceProgram) : IO Unit :=
  demand (if (typingRefusals src).isEmpty && (unreadIn src).isEmpty then [] else
    [s!"{name}: refused by {typingRefusals src}, unread {reprStr (unreadIn src)}"])

/-! ## Dotted operation families [OP-7, OP-17] -/

def shifted (op : String) : SourceProgram := bundle
  ("fn main() -> result: u8 pure {\n  let n = " ++ op ++ "(514_u64, 1_u32);\n  let x = cvt.wrap::<u64, u8>(n);\n  return x;\n}\n")

#eval whole "shift and narrow" (shifted "ishr.wrap")
#eval judged "shift and narrow" (shifted "ishr.wrap") []
#guard typingRefusals (shifted "ishr.nearest") == ["OP-7"]

/-! ## Constants of one spelling -/

#eval whole "a parameter and a binding of one name" constants
#eval whole "two modules' constants of one name" twice

#eval judged "a parameter and a binding of one name" constants []
#eval judged "two modules' constants of one name" twice []

/-- Two modules with a constant `size` of different values, each read by a
postcondition of a private function that nothing calls, one in a module that
the entry does not reach. -/
def sized : SourceProgram :=
  let one (n : String) : String :=
    "const size: u64 = " ++ n ++ ";\n\nfn own() -> result: u64 pure contract {\n  ensures result == size;\n} {\n  return size;\n}\n"
  modules "fn run() -> result: unit pure {\n  return unit;\n}\n" "" (one "1_u64") "" (one "2_u64")

#eval judged "two modules' constants in postconditions" sized []

/-- A constant's written spelling. -/
def spelling : ConstId → String
  | .named (.decl _ x) => x
  | .named (.prel x) => x
  | .parameter _ x => x

/-- The control: a table by the written spellings, in which the first constant
of a spelling answers for every one, and a binding of the spelling meets it. -/
def bySpelling (src : SourceProgram) (I : ChapterInput) : ChapterInput :=
  let cs := constantsOf (partsOf given src)
  { I with consts := fun x =>
      let written := ((cs.find? (constantName ·.id == x)).map (spelling ·.id)).getD x
      (cs.find? (spelling ·.id == written)).map fun c => (.owned c.type, c.int?) }

-- the binding `n` of `main` is taken for the parameter of `f`
#eval demand (if (refused constants (bySpelling constants)).isEmpty then ["a table by spelling accepts the binding"] else [])
-- the second module's `size` has the first one's value
#eval demand (if (refused sized (bySpelling sized)).any (·.1 == "state") then [] else
  [s!"a table by spelling accepts two values: {refused sized (bySpelling sized)}"])

/-! ## A route binds a field even when its clause never reads it [REL-3] -/

def routedNames : SourceProgram := bundle
  "fn f<const n: u64>() -> result: u64 pure contract {\n  ensures result == n;\n} {\n  return n;\n}\n\nfn main() -> result: Option<u64> pure contract {\n  ensures when Some(value: n): 0_u64 < 1_u64;\n  ensures when Some(value: n): n == 3_u64;\n} {\n  let x = f::<3>();\n  return Some<u64>(value: x);\n}\n"

-- Check the entire route, including binders absent from the body's reads.
-- Looking at the verdict alone misses a global constant hidden from routeFailure.
def routesApart (change : ChapterInput → ChapterInput) : Bool := Id.run do
  let b := builtOf given routedNames
  let I := change b.relationInput
  let some main := b.callable? "main" | return false
  let some c := main.contract b.parts I.relSetting some | return false
  let names := c.ensures.flatMap fun e => e.route.toList.flatMap fun r => r.binds.map (·.bound)
  let key := constantName (.parameter fThree "n")
  let some f := b.callable? (ReadRecords.instanceName fThree) | return false
  let some d := f.contract b.parts I.relSetting some | return false
  return names == ["n", "n"] && names.all (fun x => (I.consts x).isNone) &&
    (I.consts key).any (fun t => t.2 == some 3) && d.ensures.any fun e =>
      match e.body with
      | .rel (.cmp .eq (.name "result") (.name x)) => x == key
      | _ => false

#eval whole "route binders beside a const parameter" routedNames
#eval judged "route binders beside a const parameter" routedNames []
#guard routesApart id
#guard !routesApart (bySpelling routedNames)

/-! ## A step that decides nothing at an instance [PRF-1, FN-2] -/

/-- With symbolic n the proof splits the disjunction. With n = 0 the
unsigned lower bound alone decides the target. The ordinary parameter
control leaves n symbolic without requiring a generic body judgment. -/
def stepped (genericBody : Bool) : SourceProgram :=
  let head := if genericBody then "fn f<const n: u64>(x: u64)" else "fn f(n: u64, x: u64)"
  let call := if genericBody then "  let u = f::<0>(x: 1_u64);\n" else ""
  bundle (head ++ " -> result: unit pure contract {\n  requires bor(n < x, n == x);\n} {\n" ++
    "  invariant below: n <= x {\n    use (n <= x);\n  }\n  return unit;\n}\n\n" ++
    "fn main() -> result: unit pure {\n" ++ call ++ "  return unit;\n}\n")

/-- This comparison has no products, named facts or inactive steps. -/
def comparisonSetting (σ : StateSetting) :
    CertSetting σ.toRelSetting (stateDerivation σ ObligationProblem.derives) where
  basis := fun (st : State σ) => basisDecides st
  outcome := fun _ _ => (.unproved, "")
  products := fun _ => []
  same := fun (st : State σ) => sameValue st
  declared := fun _ => []
  held := fun _ _ _ => none

def stepVerdict (src : SourceProgram) (forceWritten : Bool) : Option (Bool × Bool × String) := do
  let b := builtOf given src
  let o := outerOf b
  let ps ← readPoints b o []
  let prm := ps.code.base.params
  let I := chapterInput b o prm
  let c := srcCode prm (stateParams b o prm I) b.source
  let sites := c.table.filter fun row => match row.2 with
    | .invariant .. => true
    | _ => false
  let [(q, .invariant p acts inv name)] := sites | none
  let some [_] := inv.certificate | none
  let st := (← stateAt c ObligationProblem.derives p).applyAll acts
  let target := Stated.rel inv.rel
  let marked := concreteOf given src q.fn
  let sc : Scope I.chapterSetting.toRelSetting :=
    { ctx := st.placeCtx target
      concrete := if marked && !forceWritten then some (fun _ => false) else none }
  let result := invariantRejection (comparisonSetting I.chapterSetting) sc st name inv
  let verdict := match result with
    | none => "accepted"
    | some (.inl e) => match e.node, e.condition with
      | .certificate, .redundant => e.rule ++ " redundant"
      | _, _ => "other certificate failure"
    | some (.inr _) => "target failure"
  return (marked, basisDecides st target, verdict)

#eval judged "a redundant step at an instance" (stepped true) []
#guard stepVerdict (stepped false) false == some (false, false, "accepted")
#guard stepVerdict (stepped true) false == some (true, true, "accepted")
#guard stepVerdict (stepped true) true == some (true, true, "PRF-1 redundant")

/-! ## Requirements and postconditions [REL-3, CALL-6] -/

def requiring (argument : String) : SourceProgram := bundle
  ("fn need(n: u64) -> result: u64 pure contract {\n  requires n < 5_u64;\n  ensures result == n;\n} {\n  return n;\n}\n\nfn unused() -> result: u64 pure {\n  let x = need(n: " ++ argument ++ ");\n  let y = need(n: x);\n  return y;\n}\n\nfn main() -> result: unit pure {\n  return unit;\n}\n")

#eval judged "a requirement met" (requiring "3_u64") []
#eval judged "a requirement not met" (requiring "9_u64")
  [("requirement", "let x = need(n: 9_u64);"), ("requirement", "let y = need(n: x);")]

/-- The same two calls in module `b`, none of whose functions the entry
calls. -/
def requiringApart (argument : String) : SourceProgram :=
  modules "fn run() -> result: unit pure {\n  return unit;\n}\n" "" "" ""
    ("fn need(n: u64) -> result: unit pure contract {\n  requires n < 5_u64;\n} {\n  return unit;\n}\n\nfn unused() -> result: unit pure {\n  let x = need(n: " ++ argument ++ ");\n  return unit;\n}\n")

#eval judged "a requirement met in a module the entry does not call" (requiringApart "3_u64") []
#eval judged "a requirement not met there" (requiringApart "9_u64") [("requirement", "let x = need(n: 9_u64);")]

/-! ## A call through a function parameter [FN-5] -/

/-- A caller that relies on what `small` alone states: `apply` calls it through
a parameter whose signature states nothing. -/
def relying (through : Bool) : SourceProgram :=
  let head := if through then "fn apply<fn op(n: u64) -> r: u64 pure>(n: u64)" else "fn apply(n: u64)"
  let (callee, call) := if through then ("op", "apply::<fn small>") else ("small", "apply")
  bundle
    ("fn small(n: u64) -> r: u64 pure contract {\n  ensures r < 5_u64;\n} {\n  return 1_u64;\n}\n\nfn need(n: u64) -> result: unit pure contract {\n  requires n < 5_u64;\n} {\n  return unit;\n}\n\n" ++
      head ++ " -> result: unit pure {\n  let x = " ++ callee ++ "(n: n);\n  let y = need(n: x);\n  return unit;\n}\n\nfn main() -> result: unit pure {\n  let x = " ++
      call ++ "(n: 9_u64);\n  return unit;\n}\n")

#eval judged "a postcondition only the actual states" (relying true) [("requirement", "let y = need(n: x);")]
#eval judged "the same caller with a direct call" (relying false) []

def memberCaller : SourceProgram := bundle
  ("interface Stage {\n  fn op(n: u64) -> r: u64 pure;\n}\n" ++
   "fn small(n: u64) -> r: u64 pure contract {\n  ensures r < 5_u64;\n} {\n  return 1_u64;\n}\n" ++
   "binding Acting : Stage {\n  op = small;\n}\n" ++
   "fn need(n: u64) -> result: unit pure contract {\n  requires n < 5_u64;\n} {\n  return unit;\n}\n" ++
   "fn apply<interface Stage>(n: u64) -> result: unit pure {\n  let x = Stage::op(n: n);\n" ++
   "  let y = need(n: x);\n  return unit;\n}\n" ++
   "fn main() -> result: unit pure {\n  let x = apply::<Acting>(n: 9_u64);\n  return unit;\n}\n")

def exactSite (src : SourceProgram) (snippet : String) : Option Modules.Site := do
  let [before, _] := (textOf src).splitOn snippet | none
  return ⟨Kernel.Modules.Fixtures.Forms.mainFile, before.length, before.length + snippet.length⟩

#guard typingRefusals memberCaller == []
#eval judged "a postcondition only the actual states, through a member" memberCaller
  [("requirement", "let y = need(n: x);")]
#eval whole "direct call beside the bound member" (relying false)
#eval whole "same variant through distinct aliases" variantAliases

/-! ## Two types of one spelling, one through an alias [MOD-4, TYPE-5] -/

def sameTypes (second : String) : SourceProgram := modules
  ("alias A = pkg::a::S;\n\nfn two(n: u64) -> result: unit pure contract {\n  requires n == 2_u64;\n} {\n  return unit;\n}\n\nfn run() -> result: unit pure {\n  let s = A(p: 1_u64, q: 2_u64);\n  let t = pkg::b::S(q: 2_u64, p: 4_u64);\n  let u = two(n: s.q);\n  let v = two(n: t." ++ second ++ ");\n  return unit;\n}\n")
  "public struct S {\n  public p: u64;\n  public q: u64;\n}\n" ""
  "public struct S {\n  public q: u64;\n  public p: u64;\n}\n" ""

#eval whole "two types of one spelling" (sameTypes "q")
#eval judged "each selection by its own type" (sameTypes "q") []
#eval judged "the other field of the second" (sameTypes "p") [("requirement", "let v = two(n: t.p);")]

/-! ## Invariants of a loop and of a point [REL-1, STATE-5] -/

def counting (header after : String) : SourceProgram := bundle
  ("fn main() -> result: u64 pure {\n  let i = 0_u64;\n  loop (\n    invariant small: i <= " ++ header ++ "\n  ) {\n    if i == 5_u64 {\n      break;\n    }\n    set i = i + 1_u64;\n  }\n  invariant done: i <= " ++ after ++ ";\n  return i;\n}\n")

#eval judged "invariants that hold" (counting "5_u64" "5_u64") []
#eval judged "a header invariant that fails" (counting "4_u64" "4_u64") [("header", "loop (")]
#eval judged "a local invariant that fails" (counting "5_u64" "3_u64") [("state", "invariant done: i <= 3_u64;")]

#guard (refusalsOf (requiringApart "9_u64") id true) ==
  [("REL-6 requirement 0: 9 < 5", some ⟨(["b"], "b.wf"), 129, 152⟩)]
#guard (refusalsOf (counting "4_u64" "4_u64") id true).eraseDups ==
  [("REL-6 STATE-5 header 0: i <= 4", exactSite (counting "4_u64" "4_u64") "invariant small: i <= 4_u64")]
#guard (refusalsOf (counting "5_u64" "3_u64") id true).eraseDups ==
  [("REL-6 local 0: i <= 3", exactSite (counting "5_u64" "3_u64") "invariant done: i <= 3_u64;")]

/-! ## What is listed as unread, where it is written -/

/-- A relation over `unit`, which is no value of a relation [REL-2], in each
place that writes one. -/
def unreadClauses : SourceProgram := bundle
  "fn need(n: u64) -> result: unit pure contract {\n  requires n == unit;\n} {\n  return unit;\n}\n\nfn main() -> result: unit pure {\n  loop (\n    invariant odd: 1_u64 == unit\n  ) {\n    break;\n  }\n  for (\n    i in 0_u64..4_u64,\n    apart(p, q) {\n      use (p < unit);\n    }\n  ) {\n    let k = i;\n  }\n  invariant last: 1_u64 == unit;\n  return unit;\n}\n"

#eval demand <|
  let got := unreadIn unreadClauses
  let expected : List (ReadRecords.Form × String) := [
    (.unreadContract, "fn need(n: u64) -> result: unit pure contract {"), (.unreadClause, "invariant odd: 1_u64 == unit"),
    (.unreadClause, "apart(p, q) {"), (.unreadClause, "invariant last: 1_u64 == unit;")]
  if got == expected then [] else [s!"unread clauses: {reprStr got}"]

#eval demand <|
  let absent := unreadIn (bundle "fn main() -> result: unit pure {\n  let x = absent();\n  return unit;\n}\n")
  let unended := unreadWith { given with fuel := 1 } constants
  (if absent.contains (.unresolvedCallee, "absent();") then [] else [s!"a callee of no name: {reprStr absent}"]) ++
    if unended.contains (.unfinishedWalk, "fn main() -> result: unit pure {") then [] else
      [s!"a walk not ended: {reprStr unended}"]

/-! ## An invariant of a type, over a constant [INV-1, INV-2] -/

def carrying (value : String) : SourceProgram := bundle
  ("const most: u64 = 9_u64;\n\nstruct Cell {\n  value: u64;\n  invariant small(c): c.value <= most;\n}\n\nfn get(c: &Cell) -> result: u64 reads(c) contract {\n  ensures result <= most;\n} {\n  let v = c^.value;\n  return v;\n}\n\nfn main() -> result: u64 pure {\n  let c = Cell(value: " ++ value ++ ");\n  let v = get(c: &c);\n  return v;\n}\n")

#eval judged "a type's invariant that holds" (carrying "4_u64") []
#eval judged "a type's invariant that fails" (carrying "10_u64")
  [("requirement", "let v = get(c: &c);"), ("state", "let c = Cell(value: 10_u64);")]

/-! ## The call graph [CALL-6] -/

def mutual_ : SourceProgram := bundle
  "fn even(n: u64) -> result: u64 pure {\n  let x = odd(n: n);\n  return x;\n}\n\nfn odd(n: u64) -> result: u64 pure {\n  let x = even(n: n);\n  return x;\n}\n\nfn main() -> result: u64 pure {\n  let x = even(n: 1_u64);\n  return x;\n}\n"

#eval demand <|
  let b := builtOf given mutual_
  let o := outerOf b
  let sizes := (components (rowInputs b o (selectedOf b)) b.source).map fun (f, gs) => (f == "main", gs.length)
  if sizes == [(true, 1), (false, 2), (false, 2)] then [] else [s!"components: {sizes}"]

end Kernel.ReadProgram.Fixtures
