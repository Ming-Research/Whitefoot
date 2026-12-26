import Fixtures.FormedElements
import Fixtures.OwnershipCounterexamples
import Fixtures.OwnershipTesting
import Whitefoot.ViewsProof.Formed
import Whitefoot.ViewsProof.Guarded
import Whitefoot.ViewsProof.Realized

/-!
# What a row's path covers of a step's accesses (#2065)

An access of a step lies under each prefix of the location its node reads it
at, read in the store the access is made in, a reference parameter's root
naming the target the step started with [EXEC-5, REF-1]. Neither of the two
other readings below holds of accepted programs: a location read in a store
of no access of the step, and a prefix read in the store before the step,
where an earlier event of the node has moved the window's end.

An access through a position of a path first reads the words of the descriptor
that say which place the position selects [OP-4]. No row names them: they are
under what the path reaches (`OverlapAt.reached`), and under no place it names.
-/

namespace ReadCover

open Kernel OwnFixture OwnCounter

/-- `main` with a ring `w` of `3`, `4` and `5` in slots 1 to 3 of 4, passed to a function
whose first node is `evs`. -/
def onRing (row : RowEntry) (locals : List (String × T × BindMode)) (evs : List (Ev T))
    (facts : List (Nat × Query T) := []) : Lowered :=
  { prog := [{
      locals := [("w", "Ring<u64>", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (storage 3 4 1 [none, some (u 3), some (u 4), some (u 5)])))] [1],
        nd [.call 1 [.ref (B "w")] (if row.cat == .writes then [B "w"] else []) none false] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [retStatus 0] []] },
      { params := [("r", "Ring<u64>", .ref)], locals, row := [row],
        nodes := [nd evs [1], nd [.scopeExit [locals.map (·.1)]] [2], nd [retUnit] []] }],
    facts }

def element (i : Nat) : RPlace T := via "r" [.index "Ring<u64>" i]

/-- `p = Pair { r^[0], r^[1] }`: one node reads two elements. -/
def twoReads : Lowered :=
  onRing (rowReads "r") [("p", "Pair", .own)]
    [.init "p" (.agg false 0 [bare (element 0), bare (element 1)]), .scopeExit []]
    [(1, .ltLen 0 (via "r")), (1, .ltLen 1 (via "r"))]

/-- Two end takes in one node. -/
def twoTakes : Lowered :=
  onRing (rowWrites "r") [("y", "u64", .own), ("z", "u64", .own)]
    [.pop (via "r") "y", .pop (via "r") "z", .scopeExit []]

/-- Whether each prefix of a location selects, in store `s`, a place over `q`. -/
def prefixesCover (val : Valuation) (s : Store) (act : ActId) (l : Loc T) (q : Place) : Bool :=
  (List.range (l.known.steps.length + 1)).all fun k =>
    (selPlaces cells val s act (l.known.take k)).any (·.covers q)

/-- The store with the ring's `head` at slot 2. -/
def moved (s : Store) : Store :=
  s.setRoot (.binding ([], 0) "w") (some (.owned (storage 3 4 2 [none, some (u 3), some (u 4), some (u 5)])))

/-- Of the accesses the callee's first step makes in `w`: whether every
location of the node of an access's kind that selects its place in `moved`
covers it in the store before the step; and whether each access's own location covers it in the store before
the access, and in the store before the step. -/
def readings (L : Lowered) : Option (Nat × Bool × Bool × Bool) := do
  let (m, f, result) ← stepAt L (1, 0)
  let .ok _ evs _ := result | none
  let (c, st0, node) ← nodeAt? cells L.prog L.pr 1 0
  let val := ownAt L (1, 0)
  let statics := nodeAccesses (keyWidths val) c st0 node.evs
  let accs := RowEvent.accesses evs
  let outside := (List.range accs.length).filterMap fun n =>
    (accs[n]?).bind fun a => if a.place.root == .binding ([], 0) "w" then some (n, a) else none
  let selects := fun (now : Store) (l : Loc T) (q : Place) =>
    concretizesB cells val (formationStore m.store now f.act l.known.root) f.act l q
  let anyStore := outside.all fun (_, a) => statics.all fun s => s.kind != a.kind || s.locs.all fun l =>
    !selects (moved m.store) l a.place || prefixesCover val m.store f.act l a.place
  let own := fun (atAccess : Bool) => outside.all fun (n, a) =>
    ((statics[n]?).bind fun s => (stepStoreBefore L m n).map fun now => s.locs.any fun l =>
      selects now l a.place &&
        prefixesCover val (if atAccess then formationStore m.store now f.act l.known.root else m.store) f.act l
          a.place).getD false
  return (outside.length, anyStore, own true, own false)

def shown (L : Lowered) : List String × List Finding × Option (Nat × Bool × Bool × Bool) :=
  (rejectionsOf L, (checkRun L).findings.take 3, readings L)

/- Both programs are accepted and their runs realize them. The two element
reads of the first and the descriptor reads before each: a store with
another `head` makes `r^[0]` name the slot of `r^[1]`. -/
#eval expectEq "two element reads: any store, at each access, before the step"
  (shown twoReads) ([], [], some (6, false, true, true))

/- The second take consumes the slot before the one `last` names before the step. -/
#eval expectEq "two end takes: at each access, before the step"
  ((shown twoTakes).1, (shown twoTakes).2.1, (readings twoTakes).map (·.2.2)) ([], [], some (true, false))

/-! ## The words a position reads -/

open ViewsFixture Probe.Calls in
/-- `f(r: &Ring<u64>, i: u64) reads(r[i])`, whose body reads `r[i]`. -/
def ringElement : Both where
  low := { prog := [{
      locals := [("w", "Ring<u64>", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (storage 3 4 1 [none, some (u 3), some (u 4), some (u 5)])))] [1],
        nd [.call 1 [.ref (B "w"), .own (lit (u 0))] [] none false] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [retStatus 0] []] },
      { params := [("r", "Ring<u64>", .ref), ("i", "u64", .own)], locals := [("x", "u64", .own)],
        row := [rowReads "r"], syms := [(.at 100, "i")],
        nodes := [
          nd [.init "x" (.leaf (bare (via "r" [.index "Ring<u64>" (.at 100)])))] [1],
          nd [.scopeExit [["x", "i"]]] [2],
          nd [retUnit] []] }],
           facts := [(1, .ltLen (.at 100) (via "r"))] }
  prog := [
    fn 0 (bnd [] []) [step 1, (callTo 1 [.ref [own "w"], litArg], [2], []), step 3, done],
    fn 1 (bnd [refP "r" "Ring<u64>", valP "i" "u64"] [ent .reads "r" [.index "i"]])
      [step 1 [rd (par "r" [.index "i"])], step 2, done]]
  nodes := [[0, 1, 2, 3], [0, 1, 2]]

/-- Of the reads, or the writes, the function `f1` makes at places it was passed
(`PassedIn`) in the step at its node `j`: how many there are, how many lie under
a place a path the body exhibits names (`OverlapAt.places`), a write's a written
one, and how many under one such a path reaches in the store the access is made
in (`Realization.reachedAt`). A loop's summary names the target its reference
variable holds, which no node of these programs changes between the loop's head
and the step. -/
def accessesUnder (x : ViewsFixture.Both) (j : Nat := 0) (write : Bool := false) : Option (Nat × Nat × Nat) := do
  let m := (checkFrom x.tc x.low (· == (1, j)) 400 (Machine.start x.low) [] [] [] [] []).machine
  let (st, f) ← rootFrame m
  guard (f.point == (1, j))
  let .ok _ evs _ := execRow st.reach (x.low.rowAt f.point f.act) m.store [] | none
  let g ← x.prog.fn? (ViewsFixture.fnName 1)
  let b ← g.body
  let val := valOf (stepVals x.low m [] x.tc) f.act
  let o := x.states (ViewsFixture.fnName 1) (x.map.node 1 j)
  let targets : Nat × String → Option Sel := fun t => (m.store.root? (.binding f.act t.2)).bind Held.sel?
  let paths : List CodePath := ((exhibited x.prog g.boundary b).filter fun e => !write || e.write).map (·.path)
  let reached : Store → CodePath → List Place := fun now p => (o.reached write p).flatMap fun l =>
    ((l.select o.tc val (formationStore m.store now f.act l.root) f.act targets).map Sel.places).getD []
  let accs := RowEvent.accesses evs
  let passed : Store → Place → Bool := fun now q => match q.root with
    | .binding act _ => act != f.act
    | .state s => !o.opened.any fun x => (now.root? (.binding f.act x)).bind Held.targets == some [⟨.state s, []⟩]
    | _ => false
  let reads : List (Nat × Place) := (List.range accs.length).filterMap fun n =>
    (accs[n]?).bind fun a => (rowStoreBefore x.low m st f n).bind fun now =>
      if a.writes == write && passed now a.place then some (n, a.place) else none
  let named := reads.filter fun (_, q) => paths.any fun p => (o.places val m.store f.act targets p).any (·.covers q)
  let under := reads.filter fun (n, q) =>
    match rowStoreBefore x.low m st f n with
    | some now => paths.any fun p => (reached now p).any (·.covers q)
    | none => false
  return (reads.length, named.length, under.length)

/- Both views agree on the program and accept it, and its run realizes it. Two
of its three reads, of the words that say which slot `r[i]` is, are at no
place the row's path names, and each of the three is at one it reaches. -/
#eval expectEq "one element read through a position of the row"
  (ringElement.failures, (checkRun ringElement.low).findings.take 3, accessesUnder ringElement) ([], [], some (3, 1, 3))

/-! ## A formation -/

open ViewsFixture Probe.Calls FormedElements in
/-- `let e = &r^[i];`, then a node that reads the element through `e`. -/
def formedThenRead (contributes : List PathAccess) : Both :=
  ringFn [rowReads "r"] readsElement (.formRef "e" FormedElements.element) .other contributes
    [nd [.read (via "e")] [2], nd [.scopeExit [["e", "i"]]] [3], nd [retUnit] []]
    [step 2 elementRead, step 3, done]

/-- The rule of chapter 9 that refuses a function. -/
def ruleOf : L6Fail T → String
  | .eff1 _ => "EFF-1"
  | .eff2 _ => "EFF-2"
  | .eff5 .. => "EFF-5"
  | _ => "another rule"

/-- What refuses a program: clauses of the views' agreement, the rules of
chapter 9 that refuse each function, whether chapter 7 accepts it, what its
run finds, and the reads at node `j`. -/
def verdicts (x : ViewsFixture.Both) (j : Nat := 0) :
    List String × List String × Bool × List Finding × Option (Nat × Nat × Nat) :=
  (x.refusedBy, x.prog.filterMap fun f => (fnCheck x.prog (x.states f.name) f).map ruleOf,
    accepted x.tc x.pr x.low.prog, (checkRun x.low (cells := x.tc)).findings.take 3, accessesUnder x j)

section Formations

open ViewsFixture Probe.Calls FormedElements

/- The formation reads the element's position, and each of its reads lies
under what the row's path reaches, whether the reference is used or not. -/
#eval expectEq "a formed reference to a ring's element, not used"
  (verdicts (formed [rowReads "r"] readsElement elementRead)) ([], [], true, [], some (2, 0, 2))
#eval expectEq "a formed reference to a ring's element, read later"
  (verdicts (formedThenRead elementRead)) ([], [], true, [], some (2, 0, 2))
#eval expectNone "a formed reference to a ring's element, read later" (formedThenRead elementRead).failures
#eval expectEq "a formation's read left out of the view, the reference used later"
  (formedThenRead []).refusedBy ["accesses", "formations"]
/- Under an empty row chapter 9 refuses the formation [EFF-2]. -/
#eval expectEq "a formed reference to a ring's element, not used, and an empty row"
  (verdicts (formed [] [] elementRead)).2.1 ["EFF-2"]

/-- `f(s: &Segments<u64>) reads(s.len)`, whose body forms `&s^.all`. The
lowering has no segment step, so the formation's row is given here. -/
def allOfRun (formed : List PathAccess) : Both where
  tc := OwnTesting.SegmentCall.table false
  low := { prog := [{
      locals := [("run", "Box<Segments<u64>>", .own)],
      nodes := [
        nd [.init "run" (.leaf (lit (boxed (segmentRunOf 2 [0, 1, 2] [u 0, u 0]))))] [1],
        nd [.call 1 [.ref (at_ "run" [.field 0])] [] none false] [2],
        nd [.scopeExit [["run"]]] [3],
        nd [retStatus 0] []] },
      { params := [("s", "Segments<u64>", .ref)], locals := [("a", "Range<u64>", .ref)],
        row := [rowReads "s" [.measure Layout.len]],
        nodes := [
          nd [.formRef "a" (via "s" [.segAll "Segments<u64>"])] [1],
          nd [.scopeExit [["a"]]] [2],
          nd [retUnit] []] }],
           patch := [((1, 0), fun
             | .read s _ => .read s fun
               | .ref q ks => .read (q.below [Layout.cap]) fun _ =>
                 match s.root with
                 | .binding act _ => .write (Place.binding act "a")
                   (.range q [q.below [Layout.slots, 0], q.below [Layout.slots, 1]] ks) (.finish (.goto (1, 1)))
                 | _ => .outside "a parameter in no binding"
               | _ => .outside "`s` holds no place"
             | _ => .outside "the formation did not read `s`")] }
  prog := [
    fn 0 (bnd [] []) [step 1, (callTo 1 [.ref [own "run" [.field "0"]]], [2], []), step 3, done],
    fn 1 (bnd [refP "s" "Segments<u64>"] [ent .reads "s" [.measure "len"]]) [step 1 formed, step 2, done]]
  nodes := [[0, 1, 2, 3], [0, 1, 2]]

/- The element total the formation reads is what `s.len` reaches. -/
#eval expectEq "all of a run formed through a parameter"
  (verdicts (allOfRun [rd (par "s" [.measure "len"])])) ([], [], true, [], some (1, 0, 1))
#eval expectNone "all of a run formed through a parameter" (allOfRun [rd (par "s" [.measure "len"])]).failures
#eval expectEq "the read of forming all of a run left out" (allOfRun []).refusedBy ["accesses"]

/-- `f(r: &Ring<u64>, i: u64)`, whose body reads `r^.cap`. Its row and what
chapter 9's view says the body reads name the measure `named`. -/
def capacity (named : String × Nat) : Both where
  low := { prog := [ringCaller,
      { params := [("r", "Ring<u64>", .ref), ("i", "u64", .own)], locals := [("x", "u64", .own)],
        row := [rowReads "r" [.measure named.2]],
        nodes := [
          nd [.init "x" (.leaf (bare (via "r" [.measure Layout.cap])))] [1],
          nd [.scopeExit [["x", "i"]]] [2],
          nd [retUnit] []] }] }
  prog := [
    fn 0 (bnd [] []) [step 1, (callTo 1 [.ref [own "w"], litArg], [2], []), step 3, done],
    fn 1 (bnd [refP "r" "Ring<u64>", valP "i" "u64"] [ent .reads "r" [.measure named.1]])
      [step 1 [rd (par "r" [.measure named.1])], step 2, done]]
  nodes := [[0, 1, 2, 3], [0, 1, 2]]

/-- `f(r: &Ring<u64>, i: u64) reads(r.len)`, which passes `r` to a function that
`reads(q.cap)`. -/
def capacityPassed : Both :=
  ringFn [rowReads "r" [.measure Layout.len]] [ent .reads "r" [.measure "len"]] (.call 2 [.ref (via "r")] [] none false)
    (callTo 2 [.ref [par "r"]]) [] [nd [.scopeExit [["i"]]] [2], nd [retUnit] []] [step 2, done]
    [({ params := [("q", "Ring<u64>", .ref)], locals := [("x", "u64", .own)], row := [rowReads "q" [.measure Layout.cap]],
        nodes := [
          nd [.init "x" (.leaf (bare (via "q" [.measure Layout.cap])))] [1],
          nd [.scopeExit [["x"]]] [2],
          nd [retUnit] []] },
      fn 2 (bnd [refP "q" "Ring<u64>"] [ent .reads "q" [.measure "cap"]])
        [step 1 [rd (par "q" [.measure "cap"])], step 2, done])]

/-- The clauses of the views' agreement that refuse a program, whether chapter
7's row covers its bodies, and the rules of chapter 9 that refuse it. -/
def rowVerdicts (x : ViewsFixture.Both) : List String × Bool × List String :=
  (x.refusedBy, rowsCover x.tc x.pr x.low.prog, (verdicts x).2.1)

/- The word `cap` of a ring is its capacity, which `r.len` does not name. Only
in segmented storage, where the word holds the element total, is its read counted
as one of `len` [REF-4]. A view that says `r.len` is
read is not one of the program, and a row that says so does not cover it. -/
#eval expectNone "a ring's capacity read under a row that names it" (capacity ("cap", Layout.cap)).failures
#eval expectEq "a ring's capacity read, its length named"
  (rowVerdicts (capacity ("len", Layout.len))) (["accesses"], false, [])
#eval expectEq "a ring's capacity read by a call, its length named" (rowVerdicts capacityPassed) ([], false, ["EFF-2"])

/-- `f(t: &RingPair, i: u64) reads(t)`: `cur` starts at `t^.0`, and the loop reads
`cur^` at `read` and then moves `cur` to `t^.1`. Chapter 9's view says the loop
reads `cur^` at `seen`. -/
def cursorAt (read : StepR T) (seen : RStep) : Both where
  low := { prog := [{
      locals := [("w", "RingPair", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (strct [storage 2 2 0 [some (u 1), some (u 2)],
          storage 2 2 1 [some (u 3), some (u 4)]])))] [1],
        nd [.call 1 [.ref (B "w"), .own (lit (u 0))] [] none false] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [retStatus 0] []] },
      { params := [("t", "RingPair", .ref), ("i", "u64", .own)], row := [rowReads "t"], syms := [(.at 100, "i")],
        locals := [("more", "bool", .own), ("cur", "Ring<u64>", .ref)],
        nodes := [
          nd [.init "more" (.leaf (lit (bool true)))] [1],
          nd [.formRef "cur" (via "t" [.field 0])] [2],
          nd [.branch (B "more")] [3, 6],
          nd [.read (via "cur" [read])] [4],
          nd [.formRef "cur" (via "t" [.field 1])] [5],
          nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 2),
          nd [.scopeExit [["more", "cur", "i"]]] [7],
          nd [retUnit] []] }],
           facts := [(1, .ltLen (.at 100) (via "cur"))] }
  prog := [
    fn 0 (bnd [] []) [step 1, (callTo 1 [.ref [own "w"], litArg], [2], []), step 3, done],
    fn 1 (bnd [refP "t" "RingPair", valP "i" "u64"] [ent .reads "t" []]) [
      step 1, step 2, (.other, [3, 6], []), step 4 [rd (par "t" [.below 2 "cur", seen])], step 5, step 2,
      step 7, done]]
  nodes := [[0, 1, 2, 3], [0, 1, 2, 3, 4, 5, 6, 7]]

def cursor : Both := cursorAt (.index "Ring<u64>" (.at 100)) (.index "i")

#eval expectEq "an element read through a reference a loop moves" (verdicts cursor 3)
  ([], [], true, [], some (3, 3, 3))
#eval expectNone "an element read through a reference a loop moves" cursor.failures

/- `cur^.cap` is the capacity of either ring, which `cur^.len` does not name. The
row `reads(t)` covers both words. -/
def cursorCapacity (seen : String) : Both := cursorAt (.measure Layout.cap) (.measure seen)

#eval expectNone "a ring's capacity read through a reference a loop moves" (cursorCapacity "cap").failures
#eval expectEq "a ring's capacity read through a reference a loop moves: the run"
  (verdicts (cursorCapacity "cap") 3) ([], [], true, [], some (1, 1, 1))
#eval expectEq "a ring's capacity read through a reference a loop moves, its length named"
  (rowVerdicts (cursorCapacity "len")) (["accesses"], true, [])

/-- `f(t: &Runs) reads(t)`: `cur` starts at the run in `t^.0`, and the loop forms
`&cur^.all` and then moves `cur` to the run in `t^.1`. The lowering has no
segment step, so the program is judged and not run. -/
def cursorAll (formed : List PathAccess) : Both where
  tc := OwnTesting.SegmentCall.table false
  low := { prog := [{
      locals := [("w", "Runs", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (strct [boxed (segmentRunOf 2 [0, 1, 2] [u 0, u 0]),
          boxed (segmentRunOf 2 [0, 1, 2] [u 0, u 0])])))] [1],
        nd [.call 1 [.ref (B "w")] [] none false] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [retStatus 0] []] },
      { params := [("t", "Runs", .ref)], row := [rowReads "t"],
        locals := [("more", "bool", .own), ("cur", "Segments<u64>", .ref), ("a", "Range<u64>", .ref)],
        nodes := [
          nd [.init "more" (.leaf (lit (bool true)))] [1],
          nd [.formRef "cur" (via "t" [.field 0, .field 0])] [2],
          nd [.branch (B "more")] [3, 6],
          nd [.formRef "a" (via "cur" [.segAll "Segments<u64>"])] [4],
          nd [.scopeExit [["a"]], .formRef "cur" (via "t" [.field 1, .field 0])] [5],
          nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 2),
          nd [.scopeExit [["more", "cur"]]] [7],
          nd [retUnit] []] }] }
  prog := [
    fn 0 (bnd [] []) [step 1, (callTo 1 [.ref [own "w"]], [2], []), step 3, done],
    fn 1 (bnd [refP "t" "Runs"] [ent .reads "t" []]) [
      step 1, step 2, (.other, [3, 6], []), step 4 formed, step 5, step 2, step 7, done]]
  nodes := [[0, 1, 2, 3], [0, 1, 2, 3, 4, 5, 6, 7]]

/- The run's element total is what `cur^.len` reaches. -/
#eval expectEq "all of a run formed through a reference a loop moves"
  (cursorAll [rd (par "t" [.below 2 "cur", .measure "len"])]).refusedBy []
#eval expectEq "all of a run formed through a reference a loop moves, its read left out"
  (cursorAll []).refusedBy ["accesses"]

end Formations

/-! ## The state of an object -/

section States

open ViewsFixture Probe.Calls

/-- `main` opens the state `v` of `c` and calls `f1(x: &v)`, whose row is
`writes(x)` and whose body sets `x^`. `seen` is what chapter 9's view says the
body does. -/
def stateWritten (seen : List PathAccess) : Both where
  low := { prog := [{
      locals := [("c", "Shared", .own), ("v", "u64", .ref)],
      nodes := [
        nd [.share "c" (.leaf (lit (u 0))) "u64"] [1],
        nd [.atomicBegin "v" (B "c") []] [2],
        nd [.call 1 [.ref (via "v")] [via "v"] none false] [3],
        nd [.atomicEnd "v"] [4],
        nd [.scopeExit [["v"]]] [5],
        nd [.scopeExit [["c"]]] [6],
        nd [retStatus 0] []] },
      { params := [("x", "u64", .ref)], row := [rowWrites "x"],
        nodes := [nd [.assign (via "x") (.leaf (lit (u 2))), .scopeExit []] [1], nd [retUnit] []] }] }
  prog := [
    fn 0 (bnd [] []) [step 1, step 2, (callTo 1 [.ref [⟨.state "v", []⟩]], [3], []), step 4, step 5, step 6, done],
    fn 1 (bnd [refP "x" "u64"] [ent .writes "x" []]) [step 1 seen, done]]
  nodes := [[0, 1, 2, 3, 4, 5, 6], [0, 1]]

/- The callee's write is in a state its caller opened, and lies under its row. -/
#eval expectNone "a state's word written by a call" (stateWritten [wr (par "x")]).failures
#eval expectEq "a state's word written by a call: the run, and the writes at places the callee was passed"
  ((checkRun (stateWritten [wr (par "x")]).low).findings.take 3, accessesUnder (stateWritten [wr (par "x")]) 0 true)
  ([], some (1, 1, 1))
/- With the write left out of the view, the write lies under no path the body
exhibits, and the views do not agree. -/
#eval expectEq "a write of a state left out of the view"
  ((stateWritten []).refusedBy, accessesUnder (stateWritten []) 0 true) (["accesses"], some (1, 0, 0))

/-- `f1(cell: move c)`, whose row is empty and whose body opens the state `v` of
`cell` and sets it. -/
def ownState : Both where
  low := { prog := [{
      locals := [("c", "Shared", .own)],
      nodes := [
        nd [.share "c" (.leaf (lit (u 0))) "u64"] [1],
        nd [.call 1 [.own (mv (B "c"))] [] none false] [2],
        nd [.scopeExit [["c"]]] [3],
        nd [retStatus 0] []] },
      { params := [("cell", "Shared", .own)], locals := [("v", "u64", .ref)],
        nodes := [
          nd [.atomicBegin "v" (B "cell") []] [1],
          nd [.assign (via "v") (.leaf (lit (u 2))), .scopeExit []] [2],
          nd [.atomicEnd "v"] [3],
          nd [.scopeExit [["v"]]] [4],
          nd [.scopeExit [["cell"]]] [5],
          nd [retUnit] []] }] }
  prog := [
    fn 0 (bnd [] []) [step 1, (callTo 1 [moveArg (own "c")], [2], []), step 3, done],
    fn 1 (bnd [valP "cell" "Shared"] []) [step 1, step 2, step 3, step 4, step 5, done]]
  nodes := [[0, 1, 2, 3], [0, 1, 2, 3, 4, 5]]

/- A write in the state the function's own statement opens is at no place it was
passed, and an empty row is right. -/
#eval expectNone "a write of the state the function opens" ownState.failures
#eval expectEq "a write of the state the function opens: the run, and the writes at places it was passed"
  ((checkRun ownState.low).findings.take 3, accessesUnder ownState 1 true) ([], some (0, 0, 0))

end States

/-! ## A guard -/

section Guards

open ViewsFixture Probe.Calls

/-- `f(cell: move c, r: &w, i: 0) reads(r[i])`, whose body begins an atomic
statement with a guard that reads `r^[i]`. -/
def guardedElement (seen : List PathAccess) : Both where
  low := { prog := [{
      locals := [("c", "Shared", .own), ("w", "Ring<u64>", .own)],
      nodes := [
        nd [.share "c" (.leaf (lit (u 0))) "u64"] [1],
        nd [.init "w" (.leaf (lit (storage 3 4 1 [none, some (u 3), some (u 4), some (u 5)])))] [2],
        nd [.call 1 [.own (mv (B "c")), .ref (B "w"), .own (lit (u 0))] [] none false] [3],
        nd [.scopeExit [["c", "w"]]] [4],
        nd [retStatus 0] []] },
      { params := [("cell", "Shared", .own), ("r", "Ring<u64>", .ref), ("i", "u64", .own)],
        locals := [("v", "u64", .ref)], row := [rowReads "r"], syms := [(.at 100, "i")],
        nodes := [
          nd [.atomicBegin "v" (B "cell") [via "v", via "r" [.index "Ring<u64>" (.at 100)]]] [1],
          nd [.assign (via "v") (.leaf (lit (u 2))), .scopeExit []] [2],
          nd [.atomicEnd "v"] [3],
          nd [.scopeExit [["v"]]] [4],
          nd [.scopeExit [["cell", "i"]]] [5],
          nd [retUnit] []] }],
           facts := [(1, .ltLen (.at 100) (via "r"))] }
  prog := [
    fn 0 (bnd [] []) [step 1, step 2, (callTo 1 [moveArg (own "c"), .ref [own "w"], litArg], [3], []), step 4, done],
    fn 1 (bnd [valP "cell" "Shared", refP "r" "Ring<u64>", valP "i" "u64"] [ent .reads "r" [.index "i"]])
      [step 1 seen, step 2, step 3, step 4, step 5, done]]
  nodes := [[0, 1, 2, 3, 4], [0, 1, 2, 3, 4, 5]]

/-- Of the locations at a reference parameter the guard at node 0 of `f1` reads:
how many there are, how many are one `r[i]` resolves to, and how many are one
it reaches. -/
def guardUnder (x : ViewsFixture.Both) : Option (Nat × Nat × Nat) := do
  let (c, st, node) ← nodeAt? x.tc x.low.prog x.low.pr 1 0
  let o := x.states (fnName 1) (x.map.node 1 0)
  let p := par "r" [.index "i"]
  let locs := (node.evs.flatMap fun e => (e.guardAccesses oneRead c st).flatMap (·.locs)).filter fun l =>
    match l.root with
    | .refParam _ => true
    | _ => false
  return (locs.length, (locs.filter fun l => o.resolve p == some l).length,
    (locs.filter (o.reached false p).contains).length)

#eval expectNone "a guard's read of an element" (guardedElement [rd (par "r" [.index "i"])]).failures
#eval expectEq "a guard's reads of an element" (guardUnder (guardedElement [])) (some (3, 1, 3))
#eval expectEq "a guard's read of an element left out" (guardedElement []).refusedBy ["accesses"]
end Guards

/-! ## A reference variable of another type

Each program has one event that forms or selects a reference, and declares its
variable with a type or a mode the source's typing does not give it. No
reading of the source types the event (`FormationsRead`), and what is left of
the premise (`otherTyped`) does not refuse it. -/

section Mistyped

open Kernel.ViewsProof

private def one (locals : List (String × T × BindMode)) (e : Ev T) : Body T := { locals, nodes := [nd [e] []] }

private theorem read_event {b : Body T} {node : Node T} {e : Ev T} {nodes : List (Node T)} {evs : List (Ev T)}
    (hn : b.nodes = node :: nodes) (he : node.evs = e :: evs) (h : FormationsRead cells [b]) :
    ∃ ty, RunCells cells ty ∧ e.readFormation ty cells b := by
  obtain ⟨ty, runs, read⟩ := h
  exact ⟨ty, runs, read b List.mem_cons_self node (hn ▸ List.mem_cons_self) e (he ▸ List.mem_cons_self)⟩

/-- `r = &b` with `r: &Outer` and `b: Pair`. -/
private def borrowed : Body T := one [("b", "Pair", .own), ("r", "Outer", .ref)] (.formRef "r" (B "b"))

theorem borrowed_refused : ¬ FormationsRead cells [borrowed] := fun h => by
  obtain ⟨ty, runs, read⟩ := read_event rfl rfl h
  have typed := formation_typed (bodies := [borrowed]) (fn := 0) runs read (by decide +kernel)
  exact absurd typed (by decide +kernel)

/-- `r = &a[0..1]` with `r: &[u8]` and `a: Array<u64>`. -/
private def ranged : Body T :=
  one [("a", "Array<u64>", .own), ("r", "Range<u8>", .ref)] (.formRange "r" (B "a") 0 1)

theorem ranged_refused : ¬ FormationsRead cells [ranged] := fun h => by
  obtain ⟨ty, runs, read⟩ := read_event rfl rfl h
  have typed := range_typed (bodies := [ranged]) (fn := 0) runs read (by decide +kernel)
  exact absurd typed (by decide +kernel)

/-- A match through a reference that binds the first field of `E`'s first variant
as a value. -/
private def selected : Body T := one [("e", "E", .own), ("x", "u64", .own)] (.selectRef (B "e") 0 [("x", 0)])

theorem selected_refused : ¬ FormationsRead cells [selected] := fun h => by
  obtain ⟨_, _, read⟩ := read_event rfl rfl h
  have typed := selection_typed (bodies := [selected]) (fn := 0) read (by decide +kernel)
  exact absurd typed (by decide +kernel)

/- The same events with the variable's own type are ones chapter 7 types. -/
#guard [one [("b", "Pair", .own), ("r", "Pair", .ref)] (.formRef "r" (B "b")),
    one [("a", "Array<u64>", .own), ("r", "Range<u64>", .ref)] (.formRange "r" (B "a") 0 1),
    one [("e", "E", .own), ("x", "u64", .ref)] (.selectRef (B "e") 0 [("x", 0)])].all fun b =>
  b.nodes.all fun n => n.evs.all (evTyped cells [b] 0 b)

end Mistyped

#print axioms viewsCoverWrites
#print axioms viewsCoverReads
#print axioms guardReadsCovered
#print axioms ViewsProof.rowDeclared_of_views
#print axioms ViewsProof.resolveAccesses_position
#print axioms ViewsProof.formation_typed
#print axioms ViewsProof.range_typed
#print axioms ViewsProof.selection_typed
#print axioms ViewsProof.matchTy_binds

end ReadCover
