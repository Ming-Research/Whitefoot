import Fixtures.DeclaredPlaces
import Fixtures.FirstCaseCorners
import Whitefoot.StateAcceptance

/-!
# Steps the rows or the symbolic code lack (#1843)

A length read as a value, a reference to an element of a run taken through a
local reference, an element and a length of a range step outside a borrow, and
a reference parameter bound again. Each run is compared with its symbolic code at every step, and each
point's transfer is formed and goes on.

What each program gives is read off the draft: the length of a run is the
difference of the endpoints its formation captured [REF-4], an array's its
`N` [TYPE-12]; a reference through a reference names the place that one's
path extends to [REF-1]; `v[lo..hi][i]` is the element `v[lo + i]` [OP-4,
REF-4]; and a referent root stands for the place the caller passed [STATE-3,
STATE-6].
-/

namespace DeclaredPlaces.MissingStepsTesting

open Kernel Fixture

private structure Trial where
  what : String
  text : String
  holds : List (String × SPos × Int) := []

private def problem (ok : Bool) (text : String) : List String := if ok then [] else [text]

private def ranTo (text : String) : List String :=
  (treeOf text).toList.flatMap fun tree =>
    let o := Kernel.run ({ source := readSource tree, params } : SourceCode) {} 900
    if FirstCaseCorners.endsWith (some o) 0 then [] else [FirstCaseCorners.shown (some o)]

private def Trial.failures (t : Trial) : List String :=
  (ranTo t.text).map (s!"{t.what}: " ++ ·) ++ problems t.what t.text ++ unfinished t.what t.text ++
    t.holds.filterMap fun (x, pos, n) =>
      if endHolds t.text x pos n then none else some s!"{t.what}: {x} never holds {n}"

private def report (what : String) (ts : List Trial) : IO Unit := do
  let bad := ts.flatMap Trial.failures
  unless bad.isEmpty do throw (IO.userError (what ++ ":\n" ++ "\n".intercalate bad))

private def fnText (header : String) (body : List String) : String :=
  s!"fn {header} \{\n" ++ String.join (body.map ("  " ++ · ++ "\n")) ++ "}\n\n"

private def plain (what decls : String) (body : List String) (holds : List (String × SPos × Int)) : Trial :=
  { what, text := program decls (body.map ("  " ++ ·)), holds }

private def ones := "let v = array_filled::<u64, 3>(value: 1_u64);"
private def part := "let part = &v[1_u64..3_u64];"

/-! ## Lengths -/

private def totalDecl := fnText "total(part: &[u64]) -> made: u64 reads(part)"
  ["let sum = 0_u64;", "for (i in 0_u64..part^.len) {", "  let x = part^[i];", "  set sum = sum +wrap x;", "}", "return sum;"]

#eval report "lengths" [
  plain "the length of an array" "" [ones, "let n = v.len;", "let m = n;"] [("n", [1], 3)],
  plain "the length of an array through a reference" "" [ones, "let h = &v;", "let n = h^.len;", "let m = n;"] [("n", [2], 3)],
  plain "the length of a run" "" [ones, part, "let n = part^.len;", "let m = n;"] [("n", [2], 2)],
  plain "a loop over a run by its length" totalDecl [ones, "let x = total(part: &v[1_u64..3_u64]);", "let y = x;"] [("x", [1], 2)],
  plain "the length of a range step" "" [ones, "let n = v[1_u64..3_u64].len;", "let m = n;"] [("n", [1], 2)]]

/-- Whether the state at a statement of `fn` derives a binding's value to be
the one given, and no other of the first six. -/
private def derives (text fn : String) (pos : SPos) (x : String) (n : Int) : Bool :=
  (treeOf text).any fun tree =>
    ((Kernel.statesOf (symOf tree) srcDerives).lookup { fn, pos }).any fun st =>
      (([0, 1, 2, 3, 4, 5] : List Int).filter fun k => [Cmp.ge, .le].all fun op =>
        srcDerives st (.holds .localInvariant 0 (.rel (.cmp op (.name x) (.lit 64 false k))) none)) == [n]

private def ofArray := program (fnText "count(h: &Array<u64, 3>) -> made: u64 reads(h.len)" ["let n = h^.len;", "let m = n;", "return m;"])
  ["  let v = array_filled::<u64, 3>(value: 1_u64);", "  let n = v.len;", "  let x = count(h: &v);", "  let y = x;"]
private def ofRun := program "" ["  let v = array_filled::<u64, 3>(value: 1_u64);", "  let part = &v[1_u64..3_u64];", "  let n = part^.len;", "  let m = n;"]
/-- The contract reads the length of the run beside the body. -/
private def required := program
  "fn count(part: &[u64]) -> made: u64 reads(part) contract {\n  requires part^.len == 2_u64;\n} {\n  let n = part^.len;\n  let m = n;\n  return m;\n}\n\n"
  ["  let v = array_filled::<u64, 3>(value: 1_u64);", "  let x = count(part: &v[1_u64..3_u64]);", "  let y = x;"]

#eval report "lengths states derive" [{ what := "an array's in a callee", text := ofArray, holds := [("n", [1], 3), ("x", [2], 3)] },
  { what := "a run's in a contract", text := required, holds := [("x", [1], 2)] }]
#guard derives ofArray "main" [2] "n" 3
#guard derives ofArray "count" [1] "n" 3
#guard derives ofRun "main" [3] "n" 2
#guard derives required "count" [1] "n" 2

-- Without the fact its formation gives, the state derives nothing of the length.
#guard (treeOf ofRun).any fun tree =>
  ((Kernel.statesOf (symOf tree) srcDerives).lookup { fn := "main", pos := [3] }).any fun st =>
    let two := fun (st : State (sourceStateSettingOf (typeDeclsOf tree))) => [Cmp.ge, .le].any fun op =>
      srcDerives st (.holds .localInvariant 0 (.rel (.cmp op (.name "n") (.lit 64 false 2))) none)
    two st && !two { st with facts := st.facts.filter fun f => f.source != .formation }

/-- What fails of the run of `ofRun` where each run's formation captures the
upper endpoint `upper` gives. -/
private def formedWith (upper : String → String) : List String :=
  match treeOf ofRun with
  | none => []
  | some tree =>
    let c := symOf tree
    let act := fun (a : Act (sourceStateSettingOf (typeDeclsOf tree))) => match a with
      | .formRange name len root path ty (.interval mode lo hi parent) e =>
        .formRange name len root path ty (.interval mode lo (upper hi) parent) e
      | a => a
    let c := { c with
      table := c.table.map fun (q, i) => (q, match i with
        | .step p acts => .step p (acts.map act)
        | i => i)
      arrivals := c.arrivals.map fun (e, as) => (e, as.map fun a =>
        { a with formed := a.formed.map fun r => { r with input := (r.input.1, r.input.2.map act) } }) }
    runProblems tree c

#guard (formedWith id).isEmpty
-- A run formed with the lower endpoint as its upper one is not the machine's.
#guard !(formedWith fun hi => (hi.dropEnd " upper".length).toString ++ " lower").isEmpty

/-! ## A length read through a reference to a part

The row names the length alone, so a read of the whole array is no version's
read [EFF-1, STATE-6]. The length is known all the same, by its own path, and
an array's is its `N` [STATE-2]. -/

private def rowText := "struct Row {\n  used: u64;\n  cells: Array<u64, 3>;\n}\n\n"
private def twoText := "struct Two {\n  a: Array<u64, 3>;\n  b: Array<u64, 3>;\n}\n\n"
private def twoArrays := ["  let v = array_filled::<u64, 3>(value: 1_u64);", "  let w = array_filled::<u64, 3>(value: 2_u64);"]

private def ofField := program (rowText ++ fnText "count(h: &Row) -> made: u64 reads(h.cells.len)"
    ["let p = &h^.cells;", "let n = p^.len;", "let m = n;", "return m;"])
  ["  let v = array_filled::<u64, 3>(value: 1_u64);", "  let r = Row(used: 5_u64, cells: v);", "  let x = count(h: &r);", "  let y = x;"]
private def ofRebound := program (fnText "count(h: &Array<u64, 3>, g: &Array<u64, 3>) -> made: u64 reads(h.len), reads(g.len)"
    ["set h = g;", "let n = h^.len;", "let m = n;", "return m;"])
  (twoArrays ++ ["  let x = count(h: &v, g: &w);", "  let y = x;"])
private def ofEither := program (twoText ++ fnText "count(h: &Two, k: u64) -> made: u64 reads(h.a.len), reads(h.b.len)"
    ["let p = &h^.a;", "if k == 0_u64 {", "  set p = &h^.b;", "}", "let n = p^.len;", "let m = n;", "return m;"])
  (twoArrays ++ ["  let t = Two(a: v, b: w);", "  let x = count(h: &t, k: 0_u64);", "  let y = count(h: &t, k: 1_u64);", "  let z = y;"])

#eval report "lengths through a reference" [
  { what := "a field's", text := ofField, holds := [("x", [2], 3)] },
  { what := "a parameter's bound again", text := ofRebound, holds := [("x", [2], 3)] },
  { what := "one of two fields'", text := ofEither, holds := [("x", [3], 3), ("y", [4], 3)] }]
#guard derives ofField "count" [2] "n" 3
#guard derives ofRebound "count" [2] "n" 3
#guard derives ofEither "count" [3] "n" 3

-- A read of an element of the array, and the length of a field the row does
-- not name, are no reads the row gives.
#guard !(unfinished "" (program (rowText ++ fnText "first(h: &Row) -> made: u64 reads(h.cells.len)"
  ["let p = &h^.cells;", "let a = p^[0_u64];", "return a;"]) [])).isEmpty
#guard !(unfinished "" (program (twoText ++ fnText "count(h: &Two) -> made: u64 reads(h.a.len)"
  ["let p = &h^.b;", "let n = p^.len;", "return n;"]) [])).isEmpty

/-! ## Measures a window stores

A struct whose first three words stand for a window's length, capacity and
start, which the rows' parameters name [WIN-1, OP-15]. -/

private def windowed := program "struct Window {\n  a: u64;\n  b: u64;\n  c: u64;\n  cells: Array<u64, 3>;\n}\n\n"
  ["  let v = array_filled::<u64, 3>(value: 1_u64);", "  let w = Window(a: 2_u64, b: 3_u64, c: 1_u64, cells: v);", "  let n = w.len;",
   "  let m = w.cap;", "  let k = w.head;", "  let j = w.len;"]

private def wordOf (step : Tree) : Option Nat :=
  ["len", "cap", "head"].findIdx? fun m => step.tokens.any (·.text == m)

/-- The machines of the run, each measure read as the word `wordOf` gives. -/
private def windowRun : List (Machine SourcePt) :=
  (treeOf windowed).toList.flatMap fun tree =>
    machines { source := readSource tree, params := { params with measure := fun _ s => (wordOf s).map fun i => .word [i] } }

private def accessesOf (m : Machine SourcePt) : List (AccessKind × Place) :=
  m.trace.toList.filterMap fun e => match e.kind with
    | .access a => some (a.kind, a.place)
    | _ => none

/-- What the statement at `[i]` leaves in its binding, with the reads made at
or below `w` from its first machine to the next statement's. -/
private def measured (i : Nat) (x : String) : Option Held × List Place :=
  let at_ := fun (j : Nat) (m : Machine SourcePt) => (m.strand? []).any fun st =>
    (st.frames.head?.map (·.point.pos)) == some [j]
  let window := Place.binding ([], 0) (binderName "w" [1])
  match windowRun.find? (at_ i), windowRun.find? (at_ (i + 1)) with
  | some before, some after =>
    (after.store.get? (Place.binding ([], 0) (binderName x [i])),
      ((accessesOf after).drop (accessesOf before).length).filterMap fun (_, p) =>
        if p.root == window.root then some ⟨p.root, p.path⟩ else none)
  | _, _ => (none, [])

private def word (i : Nat) : Place := { Place.binding ([], 0) (binderName "w" [1]) with path := [i] }
private def holdsWord (n : Int) (h : Option Held) : Bool :=
  match h with
  | some (.owned (.int 64 false z)) => z == n
  | _ => false
#guard holdsWord 2 (measured 2 "n").1 && (measured 2 "n").2 == [word 0]
#guard holdsWord 3 (measured 3 "m").1 && (measured 3 "m").2 == [word 1]
#guard holdsWord 1 (measured 4 "k").1 && (measured 4 "k").2 == [word 2]

/-! ## An element of a run through a local reference -/

private def bumpDecl := fnText "bump(slot: &u64) -> made: u64 writes(slot)" ["set slot^ = 9_u64;", "return slot^;"]

#eval report "elements of a local run" [
  plain "control: an element of an array through a reference" "" [ones, "let h = &v;", "let slot = &h^[1_u64];", "set slot^ = 9_u64;", "let a = v[1_u64];", "let b = a;"]
    [("a", [4], 9)],
  plain "an element of a run through a reference" "" [ones, part, "let slot = &part^[0_u64];", "set slot^ = 9_u64;", "let a = v[1_u64];", "let b = a;"]
    [("a", [4], 9)],
  plain "an element of a run read through a reference" "" [ones, part, "let slot = &part^[0_u64];", "let a = slot^;", "let b = a;"] [("a", [3], 1)],
  plain "an element of a run passed to a call" bumpDecl [ones, part, "let x = bump(slot: &part^[0_u64]);", "let a = v[1_u64];", "let b = a;"]
    [("x", [2], 9), ("a", [3], 9)],
  plain "an element of a run of a run" "" [ones, "let all = &v[0_u64..3_u64];", "let part = &all^[1_u64..3_u64];", "let slot = &part^[1_u64];",
    "set slot^ = 9_u64;", "let a = v[2_u64];", "let b = v[1_u64];", "let c = b;"] [("a", [5], 9), ("b", [6], 1)],
  plain "an element of a run below a field" "struct Row {\n  used: u64;\n  cells: Array<u64, 3>;\n}\n\n"
    [ones, "let r = Row(used: 5_u64, cells: v);", "let part = &r.cells[1_u64..3_u64];", "let slot = &part^[0_u64];", "set slot^ = 9_u64;",
     "let a = r.cells[1_u64];", "let b = r.used;", "let c = b;"] [("a", [5], 9), ("b", [6], 5)],
  plain "the array written after the reference is formed" "" [ones, part, "let slot = &part^[0_u64];", "set v[1_u64] = 9_u64;", "let a = slot^;",
    "let b = a;"] [("a", [4], 9)],
  plain "one of two elements, written and passed after a join" bumpDecl [ones, part, "let slot = &part^[0_u64];", "if 1_u64 == 1_u64 {",
    "  set slot = &part^[1_u64];", "}", "set slot^ = 7_u64;", "let a = v[2_u64];", "let x = bump(slot: slot);", "let b = v[2_u64];", "let c = v[1_u64];",
    "let d = c;"] [("a", [5], 7), ("x", [6], 9), ("b", [7], 9), ("c", [8], 1)],
  plain "a reference to an element kept across a loop" "" [ones, part, "let slot = &part^[0_u64];", "for (i in 0_u64..2_u64) {", "  set slot^ = i;",
    "  let a = slot^;", "}", "let b = v[1_u64];", "let c = b;"] [("b", [4], 1)],
  plain "a reference bound to an element again in a loop" "" [ones, part, "let slot = &part^[0_u64];", "for (i in 0_u64..2_u64) {",
    "  set slot = &part^[1_u64];", "  set slot^ = i;", "  let a = slot^;", "}", "let b = v[2_u64];", "let c = v[1_u64];", "let d = c;"]
    [("b", [4], 1), ("c", [5], 1)]]

-- The state after the write through the element does not hold the old value,
-- which another read of the version before it would give.
#guard (derivedValues (program "" (["let v = array_filled::<u64, 3>(value: 1_u64);", part, "let slot = &part^[0_u64];", "set slot^ = 9_u64;",
  "let a = v[1_u64];", "let b = a;"].map ("  " ++ ·))) [5] "a" [1]).isEmpty

-- A reference that names the array's element at that offset, without the run it
-- was selected through, is not the machine's.
#guard (treeOf (program "" (["let v = array_filled::<u64, 3>(value: 1_u64);", part, "let slot = &part^[0_u64];", "set slot^ = 9_u64;"].map ("  " ++ ·)))).any
  fun tree =>
    let c := symOf tree
    let found := fun (drop : Bool) => runProblems tree { c with table := c.table.map fun (q, i) => (q, match i with
      | .step p acts => .step p (acts.map fun a => match a with
        | .refPart n _ path ty => if drop then .form n (binderName "v" [0]) path ty none else a
        | a => a)
      | i => i) }
    (found false).isEmpty && !(found true).isEmpty

/-! ## An element of a run a loop carries to its next header

The reference comes to the header from before the loop and from its body, each
time as an element of a run formed there. The header's summary, which
`headerOf` leaves out for a reference the loop binds again, is given here from
the paths before the loop [REF-1]; at each arrival the run and the offset it
names are the ones the reference was bound with [STATE-5]. -/

private def carried := program "" (["let v = array_filled::<u64, 3>(value: 1_u64);", part, "let slot = &part^[0_u64];", "for (i in 0_u64..2_u64) {",
  "  set slot^ = 9_u64;", "  let other = &v[0_u64..2_u64];", "  set slot = &other^[0_u64];", "}", "let a = v[1_u64];", "let b = v[0_u64];",
  "let c = v[2_u64];", "let d = c;"].map ("  " ++ ·))

private def carriedSlot := binderName "slot" [2]

/-- `carried`'s code with the summary, and the inputs its header reads: the
offsets, the runs, and the reference itself. -/
private def summarized (tree : Tree) :
    SrcCode (sourceStateSettingOf (typeDeclsOf tree)) × List (List String × List String × List String) :=
  let c := symOf tree
  let states := Kernel.statesOf c srcDerives
  let found := c.table.map fun (q, i) => match i with
    | .header e acts h =>
      match states.lookup e with
      | some (before : State (sourceStateSettingOf (typeDeclsOf tree))) =>
        let st := before.applyAll acts
        let ts := ((st.rootVer carriedSlot).map (st.targetsOf st.nodes.length)).getD []
        let h := { h with summaries := [(carriedSlot, ts)] }
        let names := h.selectorNames st carriedSlot ts
        ((q, Into.header e acts h), [(names.1, names.2, h.summaryName carriedSlot :: h.choiceNames st carriedSlot ts)])
      | none => ((q, i), [])
    | i => ((q, i), [])
  ({ c with table := found.map (·.1) }, found.flatMap (·.2))

/-- What fails along the run, each arrival at the header given the run
`runs` names in the store before it. -/
private def carriedProblems (runs : Bool → String) : List String :=
  match treeOf carried with
  | none => ["not parsed"]
  | some tree =>
    let (c, inputs) := summarized tree
    let src := readSource tree
    let code : SourceCode := { source := src, params }
    let F : FactsSpec (sourceStateSettingOf (typeDeclsOf tree)) :=
      { src, sym := c, derives := srcDerives, hist := fun _ => (), referent := referentBinding }
    let supplied := fun (k : FactsCarry) (m : Machine SourcePt) =>
      k.wits.map fun (act, w) =>
        let at_ := (stepArrivals k.prev m).any fun a => a.frame.act == act && a.frame.point.pos == [3] && a.frame.point.phase == 2
        if !at_ then (act, w) else
        let get := fun x => m.store.get? (Place.binding ([], 0) x)
        let was := fun x => k.prev.store.get? (Place.binding ([], 0) x)
        let own := inputs.flatMap fun ((offsets, parents, slots) : List String × List String × List String) =>
          offsets.map (·, some (.owned (.int 64 false 0))) ++ parents.map (·, was (runs (w.last.phase == 3))) ++ slots.map (·, get carriedSlot)
        (act, { w with own := (own.filterMap fun (x, h) => h.map (x, ·)) ++ w.own.filter fun p => own.all (·.1 != p.1) })
    let ended := match machines code with
      | [] => ["no start"]
      | m :: rest => (rest.foldl (init := factsStart F m) fun k next =>
          factsFrom F k.records (supplied k next) k.problems (stepArrivals k.prev next) next).problems.map
            fun (p : FactsProblem) => s!"{p.point.fn} at {p.point.pos}, phase {p.point.phase}: {p.text}"
    problem (inputs.length == 1) "no header" ++ ended.take 3 ++ codeProblems params src c srcDerives

private def runBefore (next : Bool) : String := if next then binderName "other" [3, 0, 1] else binderName "part" [1]

#eval (do
  let bad := ranTo carried ++ carriedProblems runBefore
  unless bad.isEmpty do throw (IO.userError ("a carried element:\n" ++ "\n".intercalate bad)) : IO Unit)
#guard endHolds carried "a" [4] 9 && endHolds carried "b" [5] 9 && endHolds carried "c" [6] 1
-- With the run of the first arrival kept at the next, the state is not the run's.
#guard !(carriedProblems fun _ => runBefore false).isEmpty

/-! ## An element of a range step -/

#eval report "elements of a range step" [
  plain "read" "" [ones, "set v[1_u64] = 9_u64;", "let a = v[1_u64..3_u64][0_u64];", "let b = a;"] [("a", [2], 9)],
  plain "written" "" [ones, "set v[1_u64..3_u64][0_u64] = 9_u64;", "let a = v[1_u64];", "let b = a;"] [("a", [2], 9)],
  plain "borrowed" "" [ones, "let slot = &v[1_u64..3_u64][0_u64];", "set slot^ = 9_u64;", "let a = v[1_u64];", "let b = a;"] [("a", [3], 9)],
  plain "written in a loop" "" [ones, "for (i in 0_u64..2_u64) {", "  set v[1_u64..3_u64][i] = i;", "}", "let a = v[1_u64];", "let b = v[2_u64];",
    "let c = v[0_u64];", "let d = c;"] [("a", [2], 0), ("b", [3], 1), ("c", [4], 1)]]

-- The loop's header counts the elements the range step reaches as changed.
#guard (derivedValues (program "" ["  let v = array_filled::<u64, 3>(value: 1_u64);", "  for (i in 0_u64..2_u64) {",
  "    set v[1_u64..3_u64][i] = i;", "  }", "  let a = v[1_u64];", "  let b = a;"]) [3] "a" [0, 1, 2]).isEmpty

/-! ## A reference parameter bound again -/

private def rebound := program (fnText "through(a: &u64, b: &u64) -> made: u64 reads(a), writes(b)"
  ["let old = a^;", "set a = b;", "set a^ = 9_u64;", "return old;"])
  ["  let x = 3_u64;", "  let y = 5_u64;", "  let r = through(a: &x, b: &y);", "  let p = x;", "  let q = y;", "  let s = q;"]

private def reboundRun := program (fnText "through(a: &[u64], b: &[u64]) -> made: u64 reads(a), writes(b)"
  ["let old = a^[0_u64];", "set a = b;", "set a^[0_u64] = 9_u64;", "return old;"])
  (["let v = array_filled::<u64, 3>(value: 3_u64);", "let w = array_filled::<u64, 3>(value: 5_u64);",
    "let r = through(a: &v[1_u64..3_u64], b: &w[0_u64..2_u64]);", "let p = v[1_u64];", "let q = w[0_u64];", "let s = q;"].map ("  " ++ ·))

#eval report "a reference parameter bound again" [
  { what := "written after", text := rebound, holds := [("r", [2], 3), ("p", [3], 3), ("q", [4], 9)] },
  { what := "a run, written after", text := reboundRun, holds := [("r", [2], 3), ("p", [3], 3), ("q", [4], 9)] }]

/-- What fails of the states of `through` along the run of `rebound`, each
referent root placed by the store at the point where `current` says so, and
as the comparison places it elsewhere. -/
private def placedProblems (current : Bool) : List String :=
  match treeOf rebound with
  | none => ["not parsed"]
  | some tree =>
    let src := readSource tree
    let code : SourceCode := { source := src, params }
    let F : FactsSpec (sourceStateSettingOf (typeDeclsOf tree)) :=
      { src, sym := symOf tree, derives := srcDerives, hist := fun _ => (), referent := referentBinding }
    let found := fun (k : FactsCarry) (m : Machine SourcePt) =>
      (readyOf m).flatMap fun (sf : StrandId × Frame SourcePt) =>
        if sf.2.point.fn != "through" then [] else
        match Kernel.stateAt F.sym F.derives (SPt.of sf.2.point) with
        | none => ["no state"]
        | some st =>
          let read := arrivalRead _ F.hist F.referent (some k.records) sf.1 sf.2 m
          let placed := if current then { read with place := placesAt m.store m.store sf.2.act F.referent } else read
          let w := (k.wits.lookup sf.2.act).getD { last := sf.2.point }
          (checkCovers _ st placed (witnessValuation src read sf.2.act sf.2.point w) fun _ => "").problems
    match machines code with
    | [] => ["no start"]
    | m :: rest =>
      (rest.foldl (init := (factsStart F m, ([] : List String))) fun (acc : FactsCarry × List String) next =>
        let k := factsStep F acc.1 next
        (k, acc.2 ++ found k next)).2

#guard (placedProblems false).isEmpty
-- Placed by the store at the point, `a^` is what `b` refers to, which does not
-- hold what `a^` held at entry.
#guard !(placedProblems true).isEmpty

/-! ## Corners of the same forms

Each value is worked out from the text by the draft: endpoints and offsets are
captured once, where the reference is formed [REF-1, REF-4], an assignment
evaluates its right side before its target [SET-1], and a referent root keeps
the place the caller passed [STATE-6]. -/

private def spanDecl := "struct Span {\n  len: u64;\n  cells: Array<u64, 3>;\n}\n\n"
private def twoFields := "struct Duo {\n  left: u64;\n  right: u64;\n}\n\n"
/-- An array of three different elements: 4, 5 and 6. -/
private def steps := ["let v = array_filled::<u64, 3>(value: 4_u64);", "set v[1_u64] = 5_u64;", "set v[2_u64] = 6_u64;"]

private def joinedRun (k : Nat) := steps ++ [part, s!"if {k}_u64 == 1_u64 \{", "  set part = &v[0_u64..1_u64];", "}",
  "let n = part^.len;", "let a = part^[0_u64];", "set part^[0_u64] = 9_u64;", "let b = v[0_u64];", "let c = v[1_u64];", "let d = c;"]

#eval report "corners of lengths" [
  plain "a run a branch binds again" "" (joinedRun 1) [("n", [5], 1), ("a", [6], 4), ("b", [8], 9), ("c", [9], 5)],
  plain "a run a branch leaves" "" (joinedRun 0) [("n", [5], 2), ("a", [6], 5), ("b", [8], 4), ("c", [9], 9)],
  plain "a run bound again" "" [ones, part, "let k = part^.len;", "set part = &v[0_u64..1_u64];", "let n = part^.len;", "let m = n;"]
    [("k", [2], 2), ("n", [4], 1)],
  plain "a run whose endpoint changes after it" "" [ones, "let hi = 3_u64;", "let part = &v[1_u64..hi];", "set hi = 2_u64;",
    "set v[0_u64] = 9_u64;", "let n = part^.len;", "let m = n;"] [("n", [5], 2)],
  plain "a part of a run" "" [ones, part, "let n = part^[0_u64..1_u64].len;", "let h = &v;", "let m = h^[1_u64..3_u64].len;", "let k = m;"]
    [("n", [2], 1), ("m", [4], 2)],
  plain "a field named len beside a measure" spanDecl [ones, "let s = Span(len: 7_u64, cells: v);", "let n = s.len;", "let m = s.cells.len;",
    "let h = &s;", "let i = h^.len;", "let j = h^.cells.len;", "let k = s.cells[1_u64..3_u64].len;", "let e = k;"]
    [("n", [2], 7), ("m", [3], 3), ("i", [5], 7), ("j", [6], 3), ("k", [7], 2)],
  plain "a length as an endpoint and an offset" "" (steps ++ ["let part = &v[1_u64..v.len];", "let n = part^.len;", "let a = v[part^.len];",
    "set v[part^.len] = part^.len;", "let b = v[2_u64];", "let c = b;"]) [("n", [4], 2), ("a", [5], 6), ("b", [7], 2)],
  plain "lengths as operands, fields and arguments" (twoFields ++ fnText "same(x: u64) -> made: u64 pure" ["return x;"])
    [ones, part, "let n = v.len + part^.len;", "let d = Duo(left: v.len, right: part^.len);", "let a = d.right;", "let b = same(x: part^.len);",
     "let c = if part^.len == 2_u64 {", "  give v.len;", "} else {", "  give 0_u64;", "}", "let e = c;"]
    [("n", [2], 5), ("a", [4], 2), ("b", [5], 2), ("c", [6], 3)],
  plain "a length in a loop that writes the run" "" [ones, part, "for (i in 0_u64..part^.len) {", "  let n = part^.len;", "  set part^[i] = n;", "}",
    "let k = part^.len;", "let a = v[2_u64];", "let b = a;"] [("k", [3], 2), ("a", [4], 2)],
  plain "a run bound again in a loop" "" [ones, part, "for (i in 0_u64..2_u64) {", "  set part = &v[0_u64..1_u64];", "  let n = part^.len;",
    "  set part^[0_u64] = n;", "}", "let a = v[0_u64];", "let b = v[1_u64];", "let c = b;"] [("a", [3], 1)]]

private def putDecl := fnText "put(part: &[u64], i: u64) -> made: u64 writes(part)"
  ["let slot = &part^[i];", "set slot^ = 9_u64;", "let rest = &part^[1_u64..part^.len];", "let last = &rest^[0_u64];", "set last^ = 8_u64;", "return slot^;"]
private def sumDecl2 := fnText "shift(to: &u64, from: &u64) -> made: u64 reads(from), writes(to)" ["set to^ = from^;", "return to^;"]
private def mixed (k : Nat) := steps ++ [part, "let slot = &v[0_u64];", s!"if {k}_u64 == 1_u64 \{", "  set slot = &part^[1_u64];", "}",
  "let a = slot^;", "set slot^ = 9_u64;", "let x = bump(slot: slot);", "let b = v[0_u64];", "let c = v[2_u64];", "let d = c;"]

-- PROBE
#eval show IO Unit from do
  let text := program putDecl ((steps ++ ["let x = put(part: &v[1_u64..3_u64], i: 0_u64);", "let d = x;"]).map ("  " ++ ·))
  for tree in (treeOf text).toList do
    let c := symOf tree
    let states := Kernel.statesOf c srcDerives
    for (q, i) in c.table do
      if q.fn == "put" && q.tag.startsWith "exit" then
        match i with
        | .step p acts =>
          IO.println s!"{p.pos} {p.phase} {p.tag}: {acts.length} acts, state {(states.lookup p).isSome}"
          for st in (states.lookup p).toList do
            let mut st := st
            for act in acts do
              match act with
              | .read name root path => IO.println s!"read {name} {root} {repr path} {act.formedIn st}"
              | .readThrough name ref path =>
                IO.println s!"through {name} {ref} {repr path} {act.formedIn st} fresh {st.fresh name} canon {st.canon ref} type {(st.tyOf (st.canon ref)).isSome} reads {(st.refReads ref path).isSome}"
                for (origin, t) in ((st.readTargets ref).map (·.2)).getD [] do
                  IO.println s!"{origin}: {t.root} {repr t.path} {repr t.capture} version {repr (st.rootVer t.root)} read {st.versionRead t.root t.path} values {t.capture.below.subscripts.map st.isVal}"
                  IO.println s!"{((st.formal? t.root).map fun d => repr d.rows).getD "none"}"
              | _ => IO.println s!"other {act.formedIn st}"
              st := st.perform act
        | _ => IO.println "no step"

#eval report "corners of elements of a run" [
  plain "an element kept after its run is bound again" "" (steps ++ [part, "let slot = &part^[0_u64];", "set part = &v[0_u64..1_u64];",
    "let a = slot^;", "set slot^ = 9_u64;", "let b = v[1_u64];", "let c = part^[0_u64];", "let d = c;"]) [("a", [6], 5), ("b", [8], 9), ("c", [9], 4)],
  plain "an offset that changes after the reference is formed" "" (steps ++ [part, "let i = 0_u64;", "let slot = &part^[i];", "set i = 1_u64;",
    "set slot^ = 9_u64;", "let a = v[1_u64];", "let b = v[2_u64];", "let c = b;"]) [("a", [8], 9), ("b", [9], 6)],
  plain "a second name of an element" "" (steps ++ [part, "let slot = &part^[1_u64];", "let other = slot;", "set other^ = 9_u64;",
    "let a = slot^;", "let b = v[2_u64];", "let c = b;"]) [("a", [7], 9), ("b", [8], 9)],
  plain "two elements" "" (steps ++ [part, "let p = &part^[0_u64];", "let q = &part^[1_u64];", "set p^ = 9_u64;", "let a = q^;", "set q^ = 8_u64;",
    "let b = p^;", "let c = v[2_u64];", "let d = c;"]) [("a", [7], 6), ("b", [9], 9), ("c", [10], 8)],
  plain "two elements passed together" sumDecl2 (steps ++ [part, "let x = shift(to: &part^[0_u64], from: &part^[1_u64]);", "let a = v[1_u64];",
    "let b = v[2_u64];", "let c = b;"]) [("x", [4], 6), ("a", [5], 6), ("b", [6], 6)],
  plain "a joined element or place, the element taken" bumpDecl (mixed 1) [("a", [6], 6), ("x", [8], 9), ("b", [9], 4), ("c", [10], 9)],
  plain "a joined element or place, the place taken" bumpDecl (mixed 0) [("a", [6], 4), ("x", [8], 9), ("b", [9], 9), ("c", [10], 6)],
  plain "an element of a joined run" "" (steps ++ [part, "if 1_u64 == 1_u64 {", "  set part = &v[0_u64..2_u64];", "}", "let slot = &part^[1_u64];",
    "let a = slot^;", "set slot^ = 9_u64;", "let b = v[1_u64];", "let c = v[2_u64];", "let d = c;"]) [("a", [6], 5), ("b", [8], 9), ("c", [9], 6)],
  plain "elements of a run a parameter holds" putDecl (steps ++ ["let x = put(part: &v[1_u64..3_u64], i: 0_u64);", "let a = v[0_u64];",
    "let b = v[1_u64];", "let c = v[2_u64];", "let d = c;"]) [("x", [3], 9), ("a", [4], 4), ("b", [5], 9), ("c", [6], 8)],
  plain "each element of a run in a loop" "" (steps ++ [part, "for (i in 0_u64..part^.len) {", "  let slot = &part^[i];", "  set slot^ = i;",
    "  let a = slot^;", "}", "let a = v[0_u64];", "let b = v[1_u64];", "let c = v[2_u64];", "let d = c;"]) [("a", [5], 4), ("b", [6], 0), ("c", [7], 1)]]

private def inRun := fnText "edit(part: &[u64], h: &Array<u64, 3>) -> made: u64 writes(part), writes(h)"
  ["let a = part^[1_u64..2_u64][0_u64];", "set part^[0_u64..2_u64][1_u64] = 9_u64;", "set h^[1_u64..3_u64][0_u64] = a;", "return h^[0_u64..2_u64][1_u64];"]

#eval report "corners of range steps" [
  plain "two in one operation" "" (steps ++ ["let a = v[0_u64..2_u64][0_u64] +wrap v[1_u64..3_u64][1_u64];", "let b = a;"]) [("a", [3], 10)],
  plain "one as the offset of another" "" (steps ++ ["set v[0_u64] = 1_u64;", "let a = v[1_u64..3_u64][v[0_u64..2_u64][0_u64]];", "let b = a;"])
    [("a", [4], 6)],
  plain "on both sides of an assignment" "" (steps ++ ["set v[1_u64..3_u64][1_u64] = v[0_u64..2_u64][1_u64];", "let a = v[2_u64];", "let b = v[1_u64];",
    "let c = b;"]) [("a", [4], 5), ("b", [5], 5)],
  plain "a target after a call" (fnText "next(slot: &u64) -> made: u64 writes(slot)" ["set slot^ = 1_u64;", "return 9_u64;"])
    (steps ++ ["let lo = 0_u64;", "set v[lo..3_u64][0_u64] = next(slot: &lo);", "let a = v[0_u64];", "let b = v[1_u64];", "let c = b;"])
    [("a", [5], 4), ("b", [6], 9)],
  plain "through parameters" inRun (steps ++ ["let w = array_filled::<u64, 3>(value: 2_u64);", "let x = edit(part: &v[0_u64..3_u64], h: &w);",
    "let a = v[1_u64];", "let b = w[1_u64];", "let c = b;"]) [("x", [4], 5), ("a", [5], 9), ("b", [6], 5)],
  plain "passed to a call" bumpDecl (steps ++ ["let x = bump(slot: &v[1_u64..3_u64][1_u64]);", "let a = v[2_u64];", "let b = v[1_u64];", "let c = b;"])
    [("x", [3], 9), ("a", [4], 9), ("b", [5], 5)],
  plain "read in a loop" "" (steps ++ ["let sum = 0_u64;", "for (i in 0_u64..2_u64) {", "  let a = v[1_u64..3_u64][i];", "  set sum = sum +wrap a;", "}",
    "let b = sum;", "let c = b;"]) [("b", [5], 11)]]

private def pairOfPlaces := ["  let x = 3_u64;", "  let y = 5_u64;"]
private def chosen (k : Nat) := program (fnText "through(a: &u64, b: &u64, k: u64) -> made: u64 writes(a), writes(b)"
    ["if k == 0_u64 {", "  set a = b;", "}", "let n = a^;", "set a^ = 9_u64;", "let m = b^;", "return n;"])
  (pairOfPlaces ++ [s!"  let r = through(a: &x, b: &y, k: {k}_u64);", "  let p = x;", "  let q = y;", "  let s = q;"])
private def passedOn := program (bumpDecl ++ fnText "through(a: &u64, b: &u64) -> made: u64 reads(a), writes(b)"
    ["set a = b;", "let n = bump(slot: a);", "let m = b^;", "return m;"])
  (pairOfPlaces ++ ["  let r = through(a: &x, b: &y);", "  let p = x;", "  let q = y;", "  let s = q;"])
private def toLocal := program (fnText "through(a: &u64) -> made: u64 reads(a)"
    ["let old = a^;", "let z = 7_u64;", "set a = &z;", "set a^ = 9_u64;", "return z;"])
  ["  let x = 3_u64;", "  let r = through(a: &x);", "  let p = x;", "  let s = p;"]
private def toElement := program (fnText "through(a: &u64, part: &[u64]) -> made: u64 reads(a), writes(part)"
    ["set a = &part^[1_u64];", "set a^ = 9_u64;", "return part^[1_u64];"])
  (["let v = array_filled::<u64, 3>(value: 4_u64);", "let x = 3_u64;", "let r = through(a: &x, part: &v[1_u64..3_u64]);", "let p = x;",
    "let q = v[2_u64];", "let s = q;"].map ("  " ++ ·))
private def swapped := program (fnText "inner(a: &u64, b: &u64) -> made: u64 reads(a), writes(b)" ["set a = b;", "set a^ = 9_u64;", "return b^;"] ++
    fnText "outer(a: &u64, b: &u64) -> made: u64 writes(a), reads(b)" ["let old = b^;", "let n = inner(a: b, b: a);", "set b = a;", "return b^;"])
  (pairOfPlaces ++ ["  let r = outer(a: &x, b: &y);", "  let p = x;", "  let q = y;", "  let s = q;"])
private def lengthAfter := program (fnText "through(a: &[u64], b: &[u64]) -> made: u64 reads(a), reads(b)"
    ["let m = a^.len;", "set a = b;", "let n = a^.len;", "let k = n;", "return n;"])
  (["let v = array_filled::<u64, 3>(value: 3_u64);", "let r = through(a: &v[0_u64..2_u64], b: &v[2_u64..3_u64]);", "let s = r;"].map ("  " ++ ·))
private def ensured := program
  "fn through(a: &u64, b: &u64) -> made: u64 reads(a), writes(b) contract {\n  ensures made == a^;\n} {\n  let old = a^;\n  set a = b;\n  set a^ = 9_u64;\n  return old;\n}\n\n"
  (pairOfPlaces ++ ["  let r = through(a: &x, b: &y);", "  let p = x;", "  let q = y;", "  let s = q;"])
private def inLoop := program (fnText "through(a: &u64, b: &u64) -> made: u64 reads(a), writes(b)"
    ["let old = a^;", "for (i in 0_u64..2_u64) {", "  set a = b;", "  set a^ = i;", "}", "return b^;"])
  (pairOfPlaces ++ ["  let r = through(a: &x, b: &y);", "  let p = x;", "  let q = y;", "  let s = q;"])

#eval report "corners of parameters bound again" [
  { what := "in the branch taken", text := chosen 0, holds := [("r", [2], 5), ("p", [3], 3), ("q", [4], 9)] },
  { what := "in the branch not taken", text := chosen 1, holds := [("r", [2], 3), ("p", [3], 9), ("q", [4], 5)] },
  { what := "passed on", text := passedOn, holds := [("r", [2], 9), ("p", [3], 3), ("q", [4], 9)] },
  { what := "to a binding of the function", text := toLocal, holds := [("r", [1], 9), ("p", [2], 3)] },
  { what := "to an element of a run", text := toElement, holds := [("r", [2], 9), ("p", [3], 3), ("q", [4], 9)] },
  { what := "in a call within a call", text := swapped, holds := [("r", [2], 9), ("p", [3], 9), ("q", [4], 5)] },
  { what := "to a run of another length", text := lengthAfter, holds := [("r", [1], 1)] },
  { what := "with a relation of its referent", text := ensured, holds := [("r", [2], 3), ("p", [3], 3), ("q", [4], 9)] },
  { what := "in a loop", text := inLoop, holds := [("r", [2], 1), ("p", [3], 3), ("q", [4], 1)] }]
#guard derives (program "" ((steps ++ [part, "let k = part^.len;", "set part = &v[0_u64..1_u64];", "set v[0_u64] = 1_u64;", "let n = part^.len;", "let m = n;"]).map
  ("  " ++ ·))) "main" [8] "n" 1

-- After the join the state gives no length but that of the run's own path.
#guard [(1, 1), (0, 2)].all fun (k, n) =>
  (derivedValues (program "" ((joinedRun k).map ("  " ++ ·))) [6] "n" [0, 1, 2, 3]).all (· == n)

end DeclaredPlaces.MissingStepsTesting
