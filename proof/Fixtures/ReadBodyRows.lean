import Fixtures.ReadBodies
import Whitefoot.ReadBodies.Releases
import Whitefoot.ReadBodies.Scopes
import Whitefoot.Attempts

/-!
# The rows of small programs against the bodies read from their sources

Each program is one source text. Its bodies are read from it, and the rows of
its code run with the releases those bodies give. Every step of the run is
compared with the node read for its point: the accesses, the values written,
the releases and the edge taken (`rowDifferences`). A program's calls reach
every point of its bodies but those `unrun` names, so no node goes uncompared.
-/

namespace Kernel.ReadBodies.Fixtures

open Kernel
open Kernel.Modules.Fixtures.Forms (headText)
open OwnFixture (expectEq expectNone rowDifferences RowNodes)

local instance rowTyDecEq : DecidableEq Ty := Ty.decEq

/-- The answers to the bodies' questions: the runs stay in bounds, and no two
places are asked to be apart. -/
def inRange {T : Type} (_ _ : Nat) : Query T → Bool
  | .apart .. => false
  | _ => true

/-- The values of the offsets that the row at a frame captures. -/
def captured {T : Type} (inp : Inputs T) (r : ReadBodies T) (prm : RowParams) (m : Machine SourcePt) (st : Strand SourcePt)
    (f : Frame SourcePt) : List ((ActId × Sym) × Nat) :=
  match (r.parts.lookup f.point.fn).bind id, inp.src.fn? f.point.fn with
  | some b, some fn => b.captures.filterMap fun (i, pos, phase, a) =>
    if pos != f.point.pos || phase != f.point.phase then none else
    let tmp := Place.binding f.act "#offset"
    let row : Row SourcePt := withAtom prm inp.src f.act (scopeAt fn pos) (fuelOf a) a fun h =>
      .write tmp h (.finish (.goto f.point))
    match execRow st.reach row m.store [] with
    | .ok s _ _ => match s.get? tmp with
      | some (.owned (.int _ _ n)) => some ((f.act, i), n.toNat)
      | _ => none
    | .stuck _ => none
  | _, _ => []

/-- Where the run of a program under `change`d parameters differs from its
bodies, with the points no step of the run was at. -/
def runDifferences {T : Type} [DecidableEq T] (plain : T) (inp : Inputs T) (r : ReadBodies T) (change : RowParams → RowParams := id) : List String :=
  let prm := change (r.params inp.tc inp.prm)
  let code : SourceCodeK := { source := inp.src, params := prm }
  let ms := FirstCaseProbe.picked code {} 600 (Machine.start code)
  let step := fun (acc : List ((ActId × Sym) × Nat) × List SourcePt × List String) (m : Machine SourcePt) =>
    if m.ended.isSome then acc else
    m.strands.foldl (init := acc) fun (held, seen, bad) st =>
      match st.mode, st.pending, st.frames with
      | .run, [], f :: _ =>
        let held := captured inp r prm m st f ++ held
        let n : RowNodes T := {
          cells := inp.tc, prog := r.prog, nodeOf := { node := r.bodyNode }, answers := inRange
          values := fun _ f s => (held.lookup (f.act, s)).getD 0, plain }
        (held, if seen.contains f.point then seen else f.point :: seen,
          bad ++ (rowDifferences n code m st).map fun (p, why) => s!"{p}: {why}")
      | _, _, _ => (held, seen, bad)
  let (_, seen, bad) := ms.foldl step ([], [], [])
  let unseen := r.parts.flatMap fun (name, b) => ((b.map (·.points)).getD []).filterMap fun ((pos, phase), _) =>
    if seen.contains { fn := name, pos, phase } then none else some s!"not run: {name} {pos} {phase}"
  bad.eraseDups ++ unseen ++ if (ms.getLast?.bind (·.ended)).isSome then [] else ["the run does not end"]

/-- The premises `staticPremises` joins, each by its name. -/
def staticParts {T : Type} [DecidableEq T] (tc : TypeCells T) (prog : OwnProgram T) : List (String × Bool) := [
  ("programNodesFormed", programNodesFormed tc inRange prog), ("scopesClosed", scopesClosed tc inRange prog),
  ("resultsLandDead", resultsLandDead tc inRange prog), ("programArgsApart", programArgsApart tc inRange prog),
  ("callsTyped", callsTyped tc prog), ("tailArgsFromParams", tailArgsFromParams tc inRange prog),
  ("rowsCover", rowsCover tc inRange prog), ("writesFromRows", writesFromRows prog),
  ("refArgsApart", refArgsApart tc inRange prog), ("namesFormed", namesFormed prog)]

/-- Reads the bodies of some inputs, judges them and runs them. -/
def comparedAt {T : Type} [DecidableEq T] (plain : T) (inp : Inputs T) (change : RowParams → RowParams := id) :
    List String :=
    match readBodies inp with
    | .error us => [showUnread us]
    | .ok r =>
      (if staticPremises inp.tc inRange r.prog then [] else
        ["the static premises: " ++ toString ((staticParts inp.tc r.prog).filterMap (fun (what, ok) =>
            if ok then none else some what) ++ unformed inp.tc r.prog ++
          (checkOwnership inp.tc inRange r.prog).map (·.rule))]) ++
      -- A destination-free ordinary call may return only primitives [STOR-3].
      (if resultsReceived inp.tc r.prog then [] else ["a dropped result has no place"]) ++
      runDifferences plain inp r change

/-- Reads a whole program and runs it. -/
def compared (whole : String) (change : RowParams → RowParams := id) : List String :=
  match inputsFrom (headText ++ whole) with
  | none => ["no program"]
  | some inp => comparedAt (.int 64 false) inp change

/-- A program from its other functions and `main`'s statements. -/
def withMain (fns body : String) : String :=
  s!"{fns} fn main() -> status: ExitStatus pure \{ {body} return exit_status(code: 0_u8); }"

/-- The second whole program (`secondCaseLines`). -/
def secondText : String := "\n".intercalate (secondCaseLines.filter fun l => !l.startsWith "alias")

private def nestedText := withMain
  ("fn f(xs: &Array<u64, 4>, i: u64) -> result: u64 reads(xs) " ++
   "{ let r = &i; let y = xs^[r^]; set r = &y; return xs^[xs^[r^]]; }")
  "let xs = array_filled::<u64, 4>(value: 1_u64); let x = f(xs: &xs, i: 2_u64);"

/-- The first statement's selector survives the ordered pass. At the
return the new read of r precedes the inner element it selects. -/
private def nestedCaptures : Option (List Sym × List (List Sym) × Bool) := do
  let inp ← inputsFrom (headText ++ nestedText)
  let r ← (readBodies inp).toOption
  let b ← (r.parts.lookup "f").bind id
  let deps := b.body.offsets.toList.filterMap fun slot =>
    slot.map fun (p, _) => p.steps.flatMap StepR.syms
  return (b.captures.map (·.1), deps, b.body.offsetsFormed)

#eval expectEq "nested operands keep their occurrence numbers across statements"
  nestedCaptures (some ([0, 1, 2], [[], [], [1]], true))

#eval expectEq "a part moved in one arm leaves the same scope at the join"
  (verdictOf heldInBranch) []

/-- Remove the sole saved operand from its exit, keeping every source
binding and the original control graph. The other arm has no such save. -/
private def missingOperandEnd : Option (Nat × Bool) := do
  let inp ← inputsOf heldInBranch
  let r ← (readBodies inp).toOption
  let held := fun (x : String) => x.startsWith "#held"
  let names := r.prog.flatMap fun b => b.nodes.flatMap fun n => n.evs.flatMap fun
    | .scopeExit ss => ss.flatten.filter held
    | _ => []
  let changed := r.prog.map fun b => { b with nodes := b.nodes.map fun n =>
    { n with evs := n.evs.map fun
      | .scopeExit ss => .scopeExit (ss.filter fun xs => !xs.any held)
      | ev => ev } }
  guard (!changed.all (eventScopes inp.tc))
  return (names.length, scopesClosed inp.tc (fun _ _ _ => true) changed)

#eval expectEq "omitting the saved operand exit breaks the branch join"
  missingOperandEnd (some (1, false))

/-- Start at the typed function with distinct boxes in all four fields.
The machine's final values expose both the widths and the order. -/
private def boxResults (helpers params results body : String) (whole : Bool := false) :
    Option (List (Nat × Int)) := do
  let inp ← inputsOf ("struct Two { left: Box<u64>; right: Box<u8>; } " ++ helpers ++
    "fn f(p: Two, q: " ++ params ++ ") -> (" ++ results ++ ") pure { return " ++ body ++ "; }")
  let r ← (readBodies inp).toOption
  guard (checkOwnership inp.tc inRange r.prog).isEmpty
  guard (scopesClosed inp.tc inRange r.prog)
  let fn ← inp.src.fn? "f"
  let box := fun (bits : Nat) (n : Int) => Owned.agg true 0 (.full (.int bits false n) .nil)
  let pair := fun a b => Owned.agg false 0 (.full (box 64 a) (.full (box 8 b) .nil))
  let start : EntryStart := { args := [("p", .owned (pair 11 22)),
    ("q", .owned (if whole then box 8 44 else pair 33 44))] }
  let code : SourceCodeK := { source := inp.src, params := r.params inp.tc inp.prm }
  let last ← (FirstCaseProbe.picked code {} 100 (Machine.startAt (entryOf fn) [] start)).getLast?
  let values ← last.ended
  values.mapM fun
    | .owned (.agg true 0 (.full (.int bits false n) .nil)) => some (bits, n)
    | _ => none

private def boxCalls :=
  "fn g(a: Box<u64>) -> result: Box<u64> pure { return move a; } " ++
  "fn h(a: Box<u8>) -> result: Box<u8> pure { return move a; } "

#eval expectEq "direct box results"
  (boxResults "" "Two" "x: Box<u64>, y: Box<u8>" "move p.left, move q.right")
  (some [(64, 11), (8, 44)])

#eval expectEq "the first box survives the second call"
  (boxResults boxCalls "Two" "x: Box<u64>, y: Box<u8>" "g(a: move p.left), h(a: move q.right)")
  (some [(64, 11), (8, 44)])

#eval expectEq "reversed box calls preserve source order"
  (boxResults boxCalls "Two" "x: Box<u8>, y: Box<u64>" "h(a: move q.right), g(a: move p.left)")
  (some [(8, 44), (64, 11)])

#eval expectEq "same callee and type retain distinct box origins"
  (boxResults boxCalls "Two" "x: Box<u64>, y: Box<u64>" "g(a: move q.left), g(a: move p.left)")
  (some [(64, 33), (64, 11)])

#eval expectEq "a direct box survives a later call"
  (boxResults boxCalls "Two" "x: Box<u8>, y: Box<u64>" "move q.right, g(a: move p.left)")
  (some [(8, 44), (64, 11)])

#eval expectEq "a whole box after a partial move"
  (boxResults boxCalls "Box<u8>" "x: Box<u64>, y: Box<u8>" "g(a: move p.left), h(a: move q)" true)
  (some [(64, 11), (8, 44)])

#eval expectEq "a direct item after a call"
  (boxResults boxCalls "Two" "x: Box<u64>, y: Box<u8>" "g(a: move p.left), move q.right")
  (some [(64, 11), (8, 44)])

private def moveParts (body : String) := withMain
  ("struct Two { left: Shared<u64>; right: Shared<u8>; } " ++ body)
  ("let a = shared_new::<u64>(value: 1_u64); let b = shared_new::<u8>(value: 2_u8); " ++
   "let c = shared_new::<u64>(value: 3_u64); let d = shared_new::<u8>(value: 4_u8); " ++
   "let p = Two(left: move a, right: move b); let q = Two(left: move c, right: move d); " ++
   "let (x, y) = f(p: move p, q: move q);")

def programs : List (String × String) := [
  ("two parts returned directly", moveParts
    "fn f(p: Two, q: Two) -> (x: Shared<u64>, y: Shared<u8>) pure { return move p.left, move q.right; }"),
  ("two parts passed to successive calls", moveParts
    ("fn g(a: Shared<u64>) -> result: Shared<u64> pure { return move a; } " ++
     "fn h(a: Shared<u8>) -> result: Shared<u8> pure { return move a; } " ++
     "fn f(p: Two, q: Two) -> (x: Shared<u64>, y: Shared<u8>) pure { return g(a: move p.left), h(a: move q.right); }")),
  ("nested selectors after rebinding", nestedText),
  ("reference base before offset", withMain
    "fn f(p: &Array<u64, 2>, r: &u64) -> result: u64 reads(p), reads(r) { return p^[r^]; }"
    ("let a = array_filled::<u64, 2>(value: 1_u64); let i = 0_u64; " ++
     "let x = f(p: &a, r: &i);")),
  ("the second case", secondText),
  ("a truth application", withMain "fn negate(x: Bool) -> result: Bool pure { return bnot(x); }"
    "let a = 1_u64 < 2_u64; let b = negate(x: a);"),
  ("an in-place update", withMain ("fn same(x: u64) -> result: u64 pure { return x; } " ++
      "fn update(x: u64) -> result: u64 pure { set x = same(x: x); return x; }")
    "let a = update(x: 5_u64);"),
  ("a call in a result list", withMain ("fn same(x: u64) -> result: u64 pure { return x; } " ++
      "fn pair(n: u64) -> (x: u64, y: u64) pure { return same(x: n), n; }")
    "let (a, b) = pair(n: 3_u64);"),
  ("owners and a call in a result list", withMain ("fn same(h: Shared<u64>) -> result: Shared<u64> pure { return move h; } " ++
      "fn f(h: Shared<u64>, k: Shared<u64>) -> (x: Shared<u64>, y: Shared<u64>) pure { return same(h: move h), move k; }")
    ("let a = shared_new::<u64>(value: 1_u64); let b = shared_new::<u64>(value: 2_u64); " ++
      "let (c, d) = f(h: move a, k: move b);")),
  ("a call assigned and delivered", withMain ("fn same(x: u64) -> result: u64 pure { return x; } " ++
      "fn f(a: u64) -> result: u64 pure { let b = 2_u64; set b = same(x: a); " ++
      "let c = if b < 1_u64 { give same(x: b); } else { give b; } return c; }")
    "let x = f(a: 0_u64); let y = f(a: 1_u64);"),
  ("a call dispatched as an integer", withMain ("fn same(x: u64) -> result: u64 pure { return x; } " ++
      "fn f(n: u64) -> result: u64 pure { match same(x: n) { 0_u64 => { return n; } else => { return 0_u64; } } }")
    "let x = f(n: 0_u64); let y = f(n: 1_u64);"),
  ("a discarded source result", withMain
    "fn make() -> made: Shared<u8> pure { let h = shared_new::<u8>(value: 7_u8); return move h; }" "make();"),
  ("several discarded results", withMain
    ("fn make(n: u64) -> (a: Shared<u8>, b: u64, c: Shared<u8>) pure { let h = shared_new::<u8>(value: 7_u8); " ++
      "let k = shared_new::<u8>(value: 8_u8); return move h, n, move k; }") "make(n: 3_u64);"),
  ("discarded numbers", withMain "fn pair(n: u64) -> (x: u64, y: u64) pure { return n, 2_u64; }" "pair(n: 3_u64);"),
  ("a discarded handle", withMain "" "shared_new::<u64>(value: 1_u64);"),
  ("an owner updated in place", withMain ("fn same(h: Shared<u64>) -> result: Shared<u64> pure { return move h; } " ++
      "fn f(h: Shared<u64>) -> result: Shared<u64> pure { set h = same(h: move h); return move h; }")
    "let a = shared_new::<u64>(value: 1_u64); let b = f(h: move a);"),
  ("arithmetic", withMain "fn f(a: u64, b: u64) -> result: u64 pure { let c = a +wrap b; return c; }"
    "let x = f(a: 1_u64, b: 2_u64);"),
  ("conditionals", withMain ("fn f(a: u64) -> result: u64 pure { if a < 1_u64 { return 1_u64; } " ++
      "else if a < 2_u64 { let b = a; } else { let c = 2_u64; } if a < 2_u64 { } return a; }")
    "let x = f(a: 0_u64); let y = f(a: 1_u64); let z = f(a: 2_u64);"),
  ("a value conditional", withMain ("fn f(a: u64) -> result: u64 pure " ++
      "{ let c = if a < 1_u64 { give 1_u64; } else { let d = a; give d; } return c; }")
    "let x = f(a: 0_u64); let y = f(a: 1_u64);"),
  ("assignments", withMain "fn f(a: u64) -> result: u64 pure { let c = a; set c = 3_u64; set c = c +wrap a; return c; }"
    "let x = f(a: 1_u64);"),
  ("fields", withMain ("struct Pair { left: u64; right: u64; } fn f(a: u64) -> result: u64 pure " ++
      "{ let p = Pair(left: a, right: 2_u64); set p.left = p.right; return p.left; }")
    "let x = f(a: 1_u64);"),
  ("a match that binds nothing", withMain ("enum Shape { Dot(); Dash(); } fn f(s: &Shape) -> result: u64 reads(s) " ++
      "{ match s^ { Dot() => { return 1_u64; } Dash() => { } } return 2_u64; }")
    "let d = Shape::Dot(); let e = Shape::Dash(); let x = f(s: &d); let y = f(s: &e);"),
  ("a match on an integer", withMain
      "fn f(a: u64) -> result: u64 pure { match a { 0_u64 => { return 1_u64; } else => { } } return a; }"
    "let x = f(a: 0_u64); let y = f(a: 1_u64);"),
  ("a fresh partial move at each loop iteration", withMain
    ("struct Two { left: Shared<u64>; right: Shared<u8>; } " ++
     "fn f(n: u64) -> result: unit pure { for (i in 0_u64 .. n) { " ++
     "let a = shared_new::<u64>(value: i); let b = shared_new::<u8>(value: 2_u8); " ++
     "let p = Two(left: move a, right: move b); let l = move p.left; } return unit; }")
    "f(n: 2_u64);"),
  ("a counted loop", withMain
      "fn f(n: u64) -> result: u64 pure { let s = 0_u64; for (i in 0_u64 .. n) { set s = s +wrap i; } return s; }"
    "let x = f(n: 2_u64);"),
  ("an empty counted loop", withMain "fn f(n: u64) -> result: u64 pure { for (i in 0_u64 .. n) { } return n; }"
    "let x = f(n: 2_u64);"),
  ("a loop with a break and a continue", withMain ("fn f(n: u64) -> result: u64 pure { let s = 0_u64; " ++
      "loop { if s < n { let t = s; set s = s +wrap 1_u64; continue; } break; } return s; }")
    "let x = f(n: 2_u64);"),
  ("a return in a counted loop", withMain ("fn f(n: u64) -> result: u64 pure " ++
      "{ for (i in 0_u64 .. n) { if i == 1_u64 { return i; } } return n; }")
    "let x = f(n: 3_u64); let y = f(n: 1_u64);"),
  ("a value match", withMain ("fn f(a: u64) -> result: u64 pure " ++
      "{ let c = match a { 0_u64 => { give 1_u64; } else => { let d = a; give d; } } return c; }")
    "let x = f(a: 0_u64); let y = f(a: 1_u64);"),
  ("a continue of an outer loop", withMain ("fn f(n: u64) -> result: u64 pure { let s = 0_u64; loop @outer { " ++
      "set s = s +wrap 1_u64; for (i in 0_u64 .. n) { if s < 2_u64 { continue @outer; } } break; } return s; }")
    "let x = f(n: 1_u64);"),
  ("owners that end with their block", withMain "fn f(a: u64, h: Shared<u64>) -> result: u64 pure { if a < 1_u64 { return a; } return 1_u64; }"
    ("let a = shared_new::<u64>(value: 1_u64); if 0_u64 < 1_u64 { let b = shared_share::<u64>(shared: &a); let c = 1_u64; " ++
      "let x = f(a: c, h: move b); } let d = shared_share::<u64>(shared: &a); let y = f(a: 0_u64, h: move d);")),
  ("a destructuring", withMain ("struct Two { left: Shared<u64>; right: Shared<u64>; } " ++
      "fn f(p: Two) -> result: Shared<u64> pure { let Two(left: l, right: r) = move p; return move l; }")
    ("let a = shared_new::<u64>(value: 1_u64); let b = shared_new::<u64>(value: 2_u64); " ++
      "let t = Two(left: move a, right: move b); let x = f(p: move t);")),
  ("nested loops", withMain ("fn f(n: u64) -> result: u64 pure { loop @outer { for (i in 0_u64 .. n) " ++
      "{ if i == 3_u64 { break @outer; } } break; } return n; }")
    "let x = f(n: 2_u64); let y = f(n: 5_u64);"),
  ("calls", withMain ("fn g(a: u64) -> result: u64 pure { return a; } " ++
      "fn f(a: u64) -> result: u64 pure { let b = g(a: a); g(a: b); return g(a: b); }")
    "let x = f(a: 1_u64);"),
  ("a call of two bindings", withMain ("fn g(a: u64, b: u64) -> result: u64 pure { return b; } " ++
      "fn f(a: u64) -> result: u64 pure { let b = 2_u64; let c = g(a: a, b: b); return c; }")
    "let x = f(a: 1_u64);"),
  ("a call in a test", withMain ("fn g(a: u64) -> result: Bool pure { return a < 1_u64; } " ++
      "fn f(a: u64) -> result: u64 pure { if g(a: a) { return 1_u64; } return a; }")
    "let x = f(a: 0_u64); let y = f(a: 1_u64);"),
  ("a result list", withMain ("fn g(a: u64) -> (x: u64, y: u64) pure { return a, 2_u64; } " ++
      "fn f(a: u64) -> result: u64 pure { let (b, c) = g(a: a); return b +wrap c; }")
    "let x = f(a: 1_u64);"),
  ("a call through a reference", withMain ("fn g(p: &u64) -> result: unit reads(p), writes(p) " ++
      "{ set p^ = 1_u64; return unit; } " ++
      "fn f(a: u64) -> result: u64 pure { let b = a; g(p: &b); let r = &b; g(p: r); return b; }")
    "let x = f(a: 1_u64);"),
  ("an exchange", withMain ("fn f(a: u64) -> result: u64 pure " ++
      "{ let b = a; let c = 2_u64; swap(first: &b, second: &c); return b; }")
    "let x = f(a: 1_u64);"),
  ("array elements", withMain ("fn f(xs: &Array<u64, 4>, i: u64) -> result: u64 reads(xs), writes(xs) " ++
      "{ set xs^[i] = xs^[0_u64]; return xs^[i]; }")
    "let xs = array_filled::<u64, 4>(value: 1_u64); let x = f(xs: &xs, i: 2_u64);"),
  -- A fixed array's length is read as a stored word [TYPE-12, OWN-17].
  ("the length of an owned array", withMain
      "fn f(xs: Array<u64, 3>) -> result: u64 pure { let n = xs.len; return n; }"
    "let xs = array_filled::<u64, 3>(value: 1_u64); let x = f(xs: xs);"),
  ("the length of an array behind a reference", withMain
      "fn f(p: &Array<u64, 3>) -> result: u64 reads(p) { let n = p^.len; return n; }"
    "let xs = array_filled::<u64, 3>(value: 1_u64); let x = f(p: &xs);"),
  ("the length of an array in an array", withMain
      "fn f(ys: Array<Array<u8, 2>, 1>) -> result: u64 pure { let n = ys[0_u64].len; return n; }"
    ("let xs = array_filled::<u8, 2>(value: 1_u8); let ys = array_filled::<Array<u8, 2>, 1>(value: xs); " ++
      "let x = f(ys: ys);")),
  -- The constant capacity of a window is its stored word [TYPE-12, OWN-17].
  ("the capacity of an owned window", withMain
      "fn f(s: Slots<u64, 3>) -> result: u64 pure { let n = s.cap; return n; }"
    "let s = slots_new::<u64, 3>(); let x = f(s: move s);"),
  ("the capacity of a window behind a reference", withMain
      "fn f(p: &Slots<u64, 3>) -> result: u64 reads(p) { let n = p^.cap; return n; }"
    "let s = slots_new::<u64, 3>(); let x = f(p: &s);"),
  ("the capacity of a ring", withMain
      "fn f(r: Ring<u64, 3>) -> result: u64 pure { let n = r.cap; return n; }"
    "let r = ring_new::<u64, 3>(); let x = f(r: move r);"),
  ("a self-tail call", withMain ("fn f(a: u64) -> result: u64 pure { if a < 1_u64 { return a; } " ++
      "let b = a -wrap 1_u64; return musttail f(a: b); }")
    "let x = f(a: 2_u64);"),
  ("a part moved by a self-tail call", withMain
    ("struct Two { left: Shared<u64>; right: Shared<u8>; } " ++
     "fn f(n: u64, h: Shared<u64>) -> result: Shared<u64> pure { if n < 1_u64 { return move h; } " ++
     "let b = shared_new::<u8>(value: 2_u8); let p = Two(left: move h, right: move b); " ++
     "let m = n -wrap 1_u64; return musttail f(n: m, h: move p.left); }")
    "let a = shared_new::<u64>(value: 1_u64); let x = f(n: 2_u64, h: move a);"),
  ("a part returned beside a handle operation", withMain
    ("struct Two { left: Shared<u64>; right: Shared<u8>; } " ++
     "fn f(c: &Shared<u64>, p: Two) -> (x: Shared<u64>, y: Shared<u64>) reads(c) " ++
     "{ return move p.left, shared_share::<u64>(shared: c); }")
    ("let a = shared_new::<u64>(value: 1_u64); let b = shared_new::<u8>(value: 2_u8); " ++
     "let c = shared_new::<u64>(value: 3_u64); let p = Two(left: move a, right: move b); " ++
     "let (x, y) = f(c: &c, p: move p);")),
  ("a rebound reference", withMain ("fn f(a: u64) -> result: u64 pure { let b = a; let c = a; let r = &b; " ++
      "if a < 1_u64 { set r = &c; } return r^; }")
    "let x = f(a: 0_u64); let y = f(a: 1_u64);"),
  ("a part moved out of an owner", withMain ("struct Two { left: Shared<u64>; right: Shared<u64>; } " ++
      "fn f(p: Two) -> result: Shared<u64> pure { let l = move p.left; return move l; }")
    ("let a = shared_new::<u64>(value: 1_u64); let b = shared_new::<u64>(value: 2_u64); " ++
      "let t = Two(left: move a, right: move b); let x = f(p: move t);")),
  ("a part returned beside another owner", withMain ("struct Two { left: Shared<u64>; right: Shared<u64>; } " ++
      "fn f(p: Two, h: Shared<u64>) -> result: Shared<u64> pure { return move p.left; }")
    ("let a = shared_new::<u64>(value: 1_u64); let b = shared_new::<u64>(value: 2_u64); " ++
      "let c = shared_new::<u64>(value: 3_u64); let t = Two(left: move a, right: move b); let x = f(p: move t, h: move c);")),
  ("a part assigned over an owner", withMain ("struct Two { left: Shared<u64>; right: Shared<u64>; } " ++
      "fn f(p: Two, h: Shared<u64>) -> result: Shared<u64> pure { set h = move p.left; return move h; }")
    ("let a = shared_new::<u64>(value: 1_u64); let b = shared_new::<u64>(value: 2_u64); " ++
      "let c = shared_new::<u64>(value: 3_u64); let t = Two(left: move a, right: move b); let x = f(p: move t, h: move c);")),
  ("a part moved at the end of a block", withMain ("struct Two { left: Shared<u64>; right: Shared<u64>; } " ++
      "fn f(p: Two, a: u64) -> result: unit pure { if a < 1_u64 { let l = move p.left; } else { return unit; } return unit; }")
    ("let a = shared_new::<u64>(value: 1_u64); let b = shared_share::<u64>(shared: &a); " ++
      "let c = shared_share::<u64>(shared: &a); let d = shared_share::<u64>(shared: &a); " ++
      "let t = Two(left: move a, right: move b); let u = Two(left: move c, right: move d); " ++
      "f(p: move t, a: 0_u64); f(p: move u, a: 1_u64);"))]

/-- The points that one execution leaves out: the second case takes one of its
two returns. -/
def unrun : List (String × String) :=
  [("the second case", "not run: main [4] 0"), ("the second case", "not run: main [4] 4")]

#eval expectNone "rows that differ from the nodes read from the source" <| programs.flatMap fun (what, text) =>
  ((compared text).filter fun d => !unrun.contains (what, d)).map fun d => s!"{what}: {d}\n"

/-- Use the numbered events alone to certify the exits, then transfer
the result to the ownership analysis. -/
private def certifiedScopes (inp : Inputs Ty) : Option Bool := do
  let r ← (readBodies inp).toOption
  if clean : (checkOwnership inp.tc inRange r.prog).isEmpty then
    if events : r.prog.all (eventScopes inp.tc) then
      have proof := scopes_of_events (r := r) (tc := inp.tc) (pr := inRange)
        (List.isEmpty_iff.mp clean) events
      return (⟨scopesClosed inp.tc inRange r.prog, proof⟩ : { ok : Bool // ok = true }).val
    else return false
  else return false

#eval expectEq "saved operand joins certified from events"
  ((inputsOf heldInBranch).bind certifiedScopes) (some true)

#eval expectEq "loop, tail and list exits certified from events"
  (["a fresh partial move at each loop iteration", "a self-tail call", "a part moved by a self-tail call",
    "a part returned beside a handle operation"].map fun label =>
    (programs.lookup label).bind fun text => (inputsFrom (headText ++ text)).bind certifiedScopes)
  [some true, some true, some true, some true]

/-- A part moved in the block of an atomic statement. The statement ends the
block's bindings, the saved operand among them, and then completes. -/
private def partInAtomic : Option (Inputs Ty) := do
  let inp ← inputsFrom (headText ++
    "struct Two { left: Shared<u64>; right: Shared<u8>; } " ++
    "fn f(c: Shared<u64>, p: Two) -> result: unit pure waits { " ++
    "atomic v = &c { let l = move p.left; set v^ = 1_u64; } return unit; } " ++
    "fn main() -> status: ExitStatus pure waits { " ++
    "let a = shared_new::<u64>(value: 1_u64); let b = shared_new::<u8>(value: 2_u8); " ++
    "let c = shared_new::<u64>(value: 3_u64); let p = Two(left: move a, right: move b); " ++
    "f(c: move c, p: move p); return exit_status(code: 0_u8); }")
  -- The one handle is a `Shared`, so the statement may write its state.
  return { inp with prm := { inp.prm with
    readOnlyTarget := fun _ _ i => if i == 0 then some false else none
    settles := fun _ _ i => if i == 0 then some false else none } }

#eval expectNone "a part moved in an atomic statement that completes"
  (partInAtomic.elim ["no program"] (comparedAt (.int 64 false) ·))

#eval expectEq "atomic exits certified from events" (partInAtomic.bind certifiedScopes) (some true)

/-- Each statement that can take a part, in one arm of a branch or in a loop. -/
private def partStatements : List (String × String) :=
  let inBranch := fun (body : String) => "fn f(p: Two, h: Shared<u64>, a: u64) -> result: unit pure { " ++
    "if a < 1_u64 { let q = move p; " ++ body ++ " } else { let r = move p; } return unit; }"
  let inLoop := fun (body : String) => "fn f(h: Shared<u64>, n: u64) -> result: unit pure { for (i in 0_u64 .. n) { " ++
    "let b = shared_new::<u64>(value: i); let c = shared_new::<u64>(value: i); let q = Two(left: move b, right: move c); " ++
    body ++ " } return unit; }"
  [("a binding", "let l = move q.left;"), ("a call", "g(p: move q.left);"), ("a discarded result", "same(p: move q.left);"),
    ("a call bound", "let x = same(p: move q.left);"), ("an assignment", "set h = move q.left;"),
    ("a call assigned", "set h = same(p: move q.left);")].flatMap (fun (what, body) =>
      [(what ++ " in a branch", inBranch body), (what ++ " in a loop", inLoop body)]) ++
  [("a delivery", "fn f(p: Two, h: Shared<u64>, a: u64) -> result: unit pure { " ++
      "let v = if a < 1_u64 { let r = move h; give move p.left; } else { let r = move p; give move h; } return unit; }"),
   ("a test in a branch", "nocopy struct Key { n: u64; } struct Locked { left: Key; right: Shared<u64>; } " ++
      "fn open(k: Key) -> result: Bool pure { return k.n < 1_u64; } " ++
      "fn f(p: Locked, a: u64) -> result: unit pure { if a < 1_u64 { let q = move p; " ++
      "if open(k: move q.left) { let y = 1_u64; } } else { let r = move p; } return unit; }"),
   ("a propagation in a branch", "struct Mix { left: Result<Shared<u64>, u64>; right: Shared<u64>; } " ++
      "fn f(p: Mix, a: u64) -> result: Result<u64, u64> pure { if a < 1_u64 { let q = move p; " ++
      "let w = propagate move q.left; } else { let r = move p; } return Ok<u64, u64>(value: a); }"),
   ("a match", "enum Opt { None(); Some(v: Shared<u64>); } struct Mix { left: Opt; right: Shared<u64>; } " ++
      "fn f(p: Mix) -> result: unit pure { match move p.left { None() => { } Some(v: w) => { let y = 1_u64; } } return unit; }"),
   ("a match in a branch", "enum Opt { None(); Some(v: Shared<u64>); } struct Mix { left: Opt; right: Shared<u64>; } " ++
      "fn f(p: Mix, a: u64) -> result: unit pure { if a < 1_u64 { let q = move p; " ++
      "match move q.left { None() => { } Some(v: w) => { let y = 1_u64; } } } else { let r = move p; } return unit; }")]

#eval expectNone "a statement that takes a part keeps its operand past its end" <| partStatements.filterMap fun (what, text) =>
  let inp := inputsOf ("struct Two { left: Shared<u64>; right: Shared<u64>; } " ++
    "fn g(p: Shared<u64>) -> result: unit pure { return unit; } " ++
    "fn same(p: Shared<u64>) -> result: Shared<u64> pure { return move p; } " ++ text)
  let v := judged inp
  if v.isEmpty then none else some s!"{what}: {v}\n"

/-- Inspect the ownership pass at entry to each row. A spent operand
stays in scope while the corresponding result becomes live. -/
private def stagedLives (b : ReadBody Ty) (life : LifePass) : Option (List (List String × List String)) :=
  [0, 21, 22, 23, 17].mapM fun phase => do
    let j ← b.points.lookup ([0], phase)
    let s ← (life.ins[j]?).bind id
    let hidden := fun (x : String) => x.startsWith "#held" || x.startsWith "#list"
    return (s.scope.filter hidden, s.live.filter hidden)

private def stagedLifetime : Option Bool := do
  let text ← programs.lookup "two parts passed to successive calls"
  let inp ← inputsFrom (headText ++ text)
  let r ← (readBodies inp).toOption
  let b ← (r.parts.lookup "f").bind id
  let x := "#held0@[0]@[0]"
  let y := "#held0@[1]@[0]"
  let f ← inp.src.fn? "f"
  let stmt ← stmtAt f.body [0]
  guard (stagedList? inp.prm inp.src f.name stmt.stmt).isSome
  let expected := [([], []), ([x], [x]), ([x, "#list0"], ["#list0"]),
    ([x, "#list0", y], ["#list0", y]), ([x, "#list0", y, "#list1"], ["#list0", "#list1"])]
  guard ((← stagedLives b b.life) == expected)
  let j ← b.points.lookup ([0], 21)
  let n ← b.body.nodes[j]?
  let changed := fun ev =>
    let nodes := b.body.nodes.set j { n with evs := n.evs ++ [ev] }
    stagedLives b (lifeOf { b.body with nodes })
  let early ← changed (.scopeExit [[x]])
  let lost ← changed (.scopeExit [["#list0"]])
  return early != expected && lost != expected

#eval expectEq "spent operands stay in scope and results stay live through packing"
  stagedLifetime (some true)

/-- Each walk sees the store left by its predecessors. In particular the
owner is empty by the time its own release follows its last sibling. -/
private def walkedHandles (st : Store) :
    List (Place × (Owned → List ObjId)) → Option (List (List ObjId))
  | [] => some []
  | (p, walk) :: rest => do
    let some (.owned v) := st.get? p | none
    let next ← st.put p none
    return walk v :: (← walkedHandles next rest)

/-- The two saving rows release distinct siblings, then their empty owners.
Changing the walk list must fail even if the same handles would be released. -/
private def siblingWalks : Option Bool := do
  let text ← programs.lookup "two parts passed to successive calls"
  let inp ← inputsFrom (headText ++ text)
  let r ← (readBodies inp).toOption
  let act : ActId := ([], 0)
  let p := Place.binding act "p"
  let q := Place.binding act "q"
  let pair := fun (a b : Nat) => Held.owned (.agg false 0
    (.full (.handle ([], a)) (.full (.handle ([], b)) .nil)))
  let initial : Store := { roots := [(p.root, pair 11 22), (q.root, pair 33 44)], acts := [act] }
  let st ← initial.put (p.below [0]) none
  let st ← st.put (q.below [1]) none
  let atPhase := fun phase => r.remaining inp.tc { fn := "f", pos := [0], phase } act
  let first ← atPhase 0
  let second ← atPhase 22
  for ph in [21, 23, 17] do
    guard (← atPhase ph).isEmpty
  let matchesSave := fun root field id (ws : List (Place × (Owned → List ObjId))) =>
    ws.map Prod.fst == [Place.below root [field], root] &&
      walkedHandles st ws == some [[([], id)], []]
  let left := matchesSave p 1 22
  let right := matchesSave q 0 33
  return left first && right second && !left (first.drop 1) &&
    !left (first ++ first) && !left second && !right first && !right second.reverse

#eval expectEq "only the two saves release siblings, once each"
  siblingWalks (some true)

/-- A loop that nothing leaves: the run is cut after its steps, and what comes
after the call is not run. -/
def endless : String := withMain "fn f(a: u64) -> result: u64 pure { loop { } }" "let x = f(a: 1_u64);"

#eval expectEq "the rows of a loop that does not end"
  ((compared endless).filter fun d => !d.startsWith "not run: main") ["the run does not end"]

/-! ## Instances

A `move` in the body of an instance denotes a copy where the type has copy
there, and the source of the instance writes that copy [FN-2]. -/

/-- A generic function that moves its parameter and a local, called at a type. -/
def instanceText (ty before argument : String) : String := withMain
  "fn f<T: drop>(value: T) -> result: T pure { let v = move value; return move v; }"
  s!"{before} let y = f::<{ty}>(value: {argument});"

def comparedInstance (text : String) (actual : Modules.TyRef) (written : Bool := false) : List String :=
  match inputsWith (headText ++ text) "" [("f", [actual])] written with
  | none => ["no program"]
  | some inp => comparedAt (.int 64 false) inp

private def atCopy := instanceText "u64" "let x = 3_u64;" "x"

#eval expectNone "an instance at a type with copy" (comparedInstance atCopy (Modules.Fixtures.prim "u64"))
#eval expectNone "an instance at an owning type"
  (comparedInstance (instanceText "Shared<u64>" "let x = shared_new::<u64>(value: 3_u64);" "move x")
    [.head "Shared" 1, .head "u64" 0])
-- the written spelling consumes what the instance copies
#guard (comparedInstance atCopy (Modules.Fixtures.prim "u64") (written := true)).any (·.contains "OWN-16")

/-- A part move holds both a copied field and a handle until the next row. -/
private def mixedHeld (signature body call : String) : String := withMain
  ("struct Pair { n: u64; h: Shared<u64>; } fn f" ++ signature ++ " pure { " ++ body ++ " }")
  ("let a = shared_new::<u64>(value: 1_u64); let b = shared_new::<u64>(value: 2_u64); " ++
   "let p = Pair(n: 3_u64, h: move a); let q = Pair(n: 4_u64, h: move b); " ++ call)

#eval expectNone "a held copy beside a moved field" (compared (mixedHeld
  "(p: Pair, q: Pair) -> result: Pair" "return Pair(n: q.n, h: move p.h);"
  "let r = f(p: move p, q: move q);"))

-- The first row still judges the source operand that fills the temporary.
#guard (compared (mixedHeld
  "(p: Pair, q: Pair) -> result: Pair" "return Pair(n: move q.n, h: move p.h);"
  "let r = f(p: move p, q: move q);")).any (·.contains "OWN-16")

#eval expectNone "a held copy and a moved field in an instance" (comparedInstance (mixedHeld
  "<T: drop>(p: Pair, q: Pair, v: T) -> (n: u64, h: Shared<u64>, x: T)"
  "return q.n, move p.h, move v;"
  "let (n, h, x) = f::<u64>(p: move p, q: move q, v: 5_u64);") (Modules.Fixtures.prim "u64"))

/-! ## Joins before a later statement

The records hold no starting call, so the types of this program are written by
hand. Both calls join before the statement that names them. -/

def startTypes : BodyTypes String where
  binding _ _ := some ("u8", .own)
  place _ _ _ := some ("u8", .own)
  atom _ _ := some ("u8", .own)
  expr pos _ := some (if pos == [3] then "std::process::ExitStatus" else "u8", .own)
  field _ _ := none
  variant _ _ := none
  measure _ _ := none

def startInputs : Option (Inputs String) := (FirstCaseProbe.sourceOf FirstCaseProbe.twoStarts).map fun src => {
  prm := firstCaseParams.withResultTypes firstCaseCells (fun _ g => some g.resultTypes), src, tc := firstCaseCells
  types := fun _ => some startTypes
  sigs := [("main", { results := ["std::process::ExitStatus"] }),
    ("give_back", { params := [("x", "u8", .own)], results := ["u8"] })] }

#eval expectNone "two starting calls joined before a later statement" <|
  startInputs.elim ["no program"] (comparedAt "u64" ·)

/-- A whole-statement start joins after `main` saves its return value [WAIT-3]. -/
def wholeStart : String :=
  "fn give_back(x: u8) -> result: u8 pure waits {\n  return x;\n}\n\n" ++
  "fn main() -> status: std::process::ExitStatus pure waits {\n" ++
  "  let a = 1_u8;\n  let b = 2_u8;\n  spawn give_back(x: a);\n  return std::process::exit_status(code: b);\n}\n"

#eval expectNone "a start that is a whole statement" <|
  (startInputs.bind fun inp => (FirstCaseProbe.sourceOf wholeStart).map fun src => { inp with src }).elim
    ["no program"] (comparedAt "u64" ·)

/-! ## Controls: other orders of the nodes

Chapter 7 reads a body's nodes in the order of their numbers, so each order
that has an edge back to a point other than a loop's head gives no body. -/

/-- Whether a body in another order of its points is refused for its edges. -/
def refused {T : Type} [DecidableEq T] (inp : Option (Inputs T)) (order : SourceFn → Drafts T → Drafts T) : Bool :=
  match inp.map fun inp => readBodies inp fun f ds => .ok (order f ds) with
  | some (.error us) => us.all (·.why == .form whyBackward) && !us.isEmpty
  | _ => false

def countedText : Option (Inputs Ty) := (programs.lookup "a counted loop").bind fun t => inputsFrom (headText ++ t)

-- each statement's points by their phases, before those of its blocks
#guard refused countedText fun f ds => (fnPositions f).flatMap fun p =>
  (List.range (leavePhase 4)).filterMap fun ph => (ds.lookup (p, ph)).map ((p, ph), ·)
-- the joins after the statement they are due at
#guard refused startInputs fun _ ds => ds.filter (·.1.2 != 5) ++ ds.filter (·.1.2 == 5)

/-! ## Controls: other events -/

/-- Keep the point and reason so that an unrelated failure cannot pass
a control. -/
def differences (what : String) (change : Ev Ty → List (Ev Ty)) : List String :=
  match (programs.lookup what).bind fun t => inputsFrom (headText ++ t) with
  | none => ["unread"]
  | some inp => match readBodies inp with
    | .error _ => ["unread"]
    | .ok r =>
      let prog := r.prog.map fun b => { b with nodes := b.nodes.map fun n => { n with evs := n.evs.flatMap change } }
      runDifferences (.int 64 false) inp { r with prog }

#guard (differences "arithmetic" fun e => [e]).isEmpty
-- the arguments of a call in the other order
#eval expectEq "swapped arguments" (differences "a call of two bindings" fun
  | .call f args ws dests t => [.call f args.reverse ws dests t]
  | e => [e]) ["f [1] 0: [accessesHeld, accessesMatch]"]
/-! The list `g(a: move p.left), h(a: move q.right)` saves, calls and
collects. Each control takes one thing from the wrong item or phase, and the
row at the phase named must differ from its node. -/

/-- Read the binding `y` wherever an event uses the binding `x`. -/
private def usingOther (x y : String) : Ev Ty → Ev Ty
  | .init z (.leaf (.use p s)) => .init z (.leaf (.use (other p) s))
  | .ret ss r => .ret (ss.map fun
      | .leaf (.use p s) => .leaf (.use (other p) s)
      | v => v) r
  | .call f args ws ds t => .call f (args.map fun
      | .own (.use p s) => .own (.use (other p) s)
      | a => a) ws ds t
  | e => e
where
  other (p : RPlace Ty) : RPlace Ty := if p.root == .binding x then { p with root := .binding y } else p

private def listDiffersAt (phase : Nat) (change : Ev Ty → Ev Ty) : Bool :=
  (differences "two parts passed to successive calls" fun e => [change e]).any
    (·.startsWith s!"f [0] {phase}: ")

#guard (differences "two parts passed to successive calls" fun e => [e]).isEmpty
-- the operand that the other call saved
#guard listDiffersAt 21 (usingOther "#held0@[0]@[0]" "#held0@[1]@[0]")
#guard listDiffersAt 23 (usingOther "#held0@[1]@[0]" "#held0@[0]@[0]")
-- the result of the neighboring item, when it is delivered and when it is collected
#guard listDiffersAt 21 fun
  | .call f args ws ["#list0"] t => .call f args ws ["#list1"] t
  | e => e
#guard listDiffersAt 17 (usingOther "#list0" "#list1")
-- a result claimed by the row that only saves
#guard listDiffersAt 0 fun
  | .init "#held0@[0]@[0]" v => .init "#list0" v
  | e => e
-- another field, of another type, saved as the operand
#guard listDiffersAt 0 fun
  | .init "#held0@[0]@[0]" (.leaf (.use p s)) =>
    .init "#held0@[0]@[0]" (.leaf (.use { p with steps := [.field 1] } s))
  | e => e

-- a length taken from the type, which reads nothing of the array
#eval expectEq "a length read on one side" (differences "the length of an owned array" fun
  | .init x (.leaf (.use p s)) =>
    [.init x (.leaf (if p.steps.any (fun | .measure _ => true | _ => false) then .lit (.int 64 false 3) else .use p s))]
  | e => [e]) ["f [0] 0: [access count, accessesMatch]"]
-- a capacity taken from the type
#eval expectEq "a capacity read on one side" (differences "the capacity of an owned window" fun
  | .init x (.leaf (.use p s)) =>
    [.init x (.leaf (if p.steps.any (fun | .measure _ => true | _ => false) then .lit (.int 64 false 3) else .use p s))]
  | e => [e]) ["f [0] 0: [access count, accessesMatch]"]
-- Remove only the destinations of the source call. A nested constructor
-- of a handle must not account for a failure of resultsReceived [STOR-3].
private def withoutDestinations (label callee : String) : Option Bool := do
  let t ← programs.lookup label
  let inp ← inputsFrom (headText ++ t)
  let r ← (readBodies inp).toOption
  let i ← inp.index callee
  guard (resultsReceived inp.tc r.prog)
  guard (r.prog.any fun b => b.nodes.any fun n => n.evs.any fun
    | .call f _ _ ds false => f == i && !ds.isEmpty
    | _ => false)
  return resultsReceived inp.tc (r.prog.map fun b =>
    { b with nodes := b.nodes.map fun n => { n with evs := n.evs.map fun
      | .call f args ws ds t => .call f args ws (if f == i then [] else ds) t
      | e => e } })

#guard withoutDestinations "a discarded source result" "make" == some false
-- Primitive results own nothing. The row comparison still checks their releases.
#guard withoutDestinations "discarded numbers" "pair" == some true
#guard withoutDestinations "several discarded results" "make" == some false
-- The reader supplies destinations even for the two numbers. Leave the
-- execution intact and omit one receipt or one release from ownership.
#guard (differences "discarded numbers" fun
  | .call f args ws [x, _] false => [.call f args ws [x] false]
  | e => [e]).contains "main [0] 0: [controlMatches]"
#guard (differences "discarded numbers" fun
  | .scopeExit [x, _] => [.scopeExit [x]]
  | e => [e]).contains "main [0] 3: [controlMatches]"
-- a scope exit left out
#guard (differences "conditionals" fun e => if e.isScopeExit then [] else [e]).contains
  "f [0, 0, 0] 0: [controlMatches]"

/-- Check the first access independently of the comparison with the body. -/
private def capRow (kind : String) : String :=
  let ty : Ty := .named (.prelude kind) [int 64] [.lit 3] []
  let how := measureOf (cellsOf (Modules.Fixtures.Forms.programOf "")) ty "cap"
  let prm := { params with measure := fun _ _ => how }
  let a := Tree.node "atom" [.node "place" [.node "pbase" [wordLeaf "s"], .node "pstep" [wordLeaf ".", wordLeaf "cap"]]]
  let row : Row Unit := withAtom prm default ([], 0) [("s", "s")] 20 a fun h => .write (.binding ([], 0) "n") h (.finish (.goto ()))
  match row with
  | .read p _ => if p == (Place.binding ([], 0) "s").below [Layout.cap] then "read cap" else "another read"
  | .write _ (.owned (.int 64 false 3)) _ => "constant 3 without a read"
  | _ => "another row"

#eval OwnFixture.expectEq "fixed Slots and Ring capacity rows" (["Slots", "Ring"].map capRow) ["read cap", "read cap"]

end Kernel.ReadBodies.Fixtures
