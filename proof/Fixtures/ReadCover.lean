import Fixtures.OwnershipCounterexamples
import Fixtures.ViewsAgree

/-!
# In which store a row's path covers an access (#2065)

An access of a step lies under each prefix of the location its node reads it
at, read in the store the access is made in, a reference parameter's root
naming the target the step started with [EXEC-5, REF-1]. Neither of the two
other readings below holds of accepted programs: a location read in a store
of no access of the step (`FormedBefore`), and a prefix read in the store
before the step, where an earlier event of the node has moved the window's
end.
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
covers it in the store before the step, what `FormedBefore` says of that one
store; and whether each access's own location covers it in the store before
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

/-- Of the reads the callee's first step makes in `w`: how many there are, how many
lie under a path the body exhibits, and how many are at the `head` or `cap`
of a storage in which such a path selects by a position. -/
def readsUnder (x : ViewsFixture.Both) : Option (Nat × Nat × Nat) := do
  let (m, f, result) ← stepAt x.low (1, 0)
  let .ok _ evs _ := result | none
  let g ← x.prog.fn? (ViewsFixture.fnName 1)
  let b ← g.body
  let val := valOf (stepVals x.low m []) f.act
  let places : CodePath → List Place :=
    (x.states (ViewsFixture.fnName 1) (x.map.node 1 0)).places val m.store f.act fun _ => none
  let paths : List CodePath := (exhibited x.prog g.boundary b).map (·.path)
  let reads := (RowEvent.accesses evs).filter fun a => a.place.root == .binding ([], 0) "w" && !a.writes
  let words := reads.filter fun a => paths.any fun p => (List.range p.steps.length).any fun k =>
    (match p.steps[k]? with
      | some (RStep.index _) => true
      | _ => false) &&
      (places { p with steps := p.steps.take k }).any fun q =>
        a.place == q.below [Layout.head] || a.place == q.below [Layout.cap]
  return (reads.length, (reads.filter fun a => paths.any fun p => (places p).any (·.covers a.place)).length,
    words.length)

/- Both views agree on the program and accept it, its run realizes it, and two
of the three reads are under no exhibited path: `RowReadsCovered` is false of
it. Those two are at the words that say which slot `r[i]` is. -/
#eval expectEq "one element read through a position of the row"
  (ringElement.failures, (checkRun ringElement.low).findings.take 3, readsUnder ringElement) ([], [], some (3, 1, 2))

/-! ## A formation alone -/

open ViewsFixture Probe.Calls in
/-- `f(r: &Ring<u64>, i: u64)`, whose first node forms `e = &r^[i]` and whose
others are `rest`, in chapter 9's view with what GRAM-13 gives a formation,
no read of the place it names. -/
def formsElement (row : List RowEntry) (row9 : EffRow) (rest : List (Node T))
    (rest9 : List ViewsFixture.View) : Both where
  low := { prog := [(ringElement.low.prog[0]?).getD {},
      { params := [("r", "Ring<u64>", .ref), ("i", "u64", .own)], locals := [("e", "u64", .ref)],
        row, syms := [(.at 100, "i")],
        nodes := nd [.formRef "e" (via "r" [.index "Ring<u64>" (.at 100)])] [1] :: rest }],
           facts := [(1, .ltLen (.at 100) (via "r"))] }
  prog := [
    fn 0 (bnd [] []) [step 1, (callTo 1 [.ref [own "w"], litArg], [2], []), step 3, done],
    fn 1 (bnd [refP "r" "Ring<u64>", valP "i" "u64"] row9) (step 1 :: rest9)]
  nodes := [[0, 1, 2, 3], List.range (rest.length + 1)]

open ViewsFixture Probe.Calls in
/-- The reference is formed and not used: the row is empty [EFF-2]. -/
def formedOnly : Both :=
  formsElement [] [] [nd [.scopeExit [["e", "i"]]] [2], nd [retUnit] []] [step 2, done]

open ViewsFixture Probe.Calls in
/-- The element is read through it in a later node: the row is `reads(r[i])`. -/
def formedThenRead : Both :=
  formsElement [rowReads "r"] [ent .reads "r" [.index "i"]]
    [nd [.read (via "e")] [2], nd [.scopeExit [["e", "i"]]] [3], nd [retUnit] []]
    [step 2 [rd (par "r" [.index "i"])], step 3, done]

/-- What refuses a program: clauses of the views' agreement, whether both
chapters accept it, what its run finds, and the reads at its first step. -/
def verdicts (x : ViewsFixture.Both) : List String × Bool × List Finding × Option (Nat × Nat × Nat) :=
  (x.refusedBy, x.acceptedByBoth, (checkRun x.low).findings.take 3, readsUnder x)

/- Forming the reference reads the ring's `head` and `cap`, and its node contributes no path. -/
#eval expectEq "a formed reference to a ring's element, not used" (verdicts formedOnly)
  (["accesses"], true, [], some (2, 0, 0))
#eval expectEq "a formed reference to a ring's element, read later" (verdicts formedThenRead)
  (["accesses"], true, [], some (2, 0, 2))

end ReadCover
