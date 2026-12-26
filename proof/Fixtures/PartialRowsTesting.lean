import Fixtures.OwnershipStopsTesting

/-!
# Rows executed partway, with one access changed (#1893)

`RealizesProgram` judges the rows that complete, so a row that departs from its
node and then stops is judged by `RowsAttemptTheirNode` alone. The first part
changes one place or one written value of a row of an accepted program and
stops the row at each later access, for a reason that is not chapter 7's.
Wherever the premise accepts what the row did, the store must hold what
`RowPart.Boundary` says at each event boundary reached, and the row must not be
stuck for a reason of chapter 7's: a change that breaks either is a
counterexample to `PartBoundariesHold`, `LaterAccessesDefined` or
`TransferAccessesDefined`. The boundary is computed here from the definitions
that statement names, not from the premise.

The second part has further suspects, as `OwnershipStopsTesting.lean` has: a
code that meets every premise and is stuck makes `RowStopsExcluded` false. The
references are the specification's SHARE-2 and WAIT-1 on a statement begun
within another, FN-10 on a self-tail call's arguments, OP-10 on an end take,
OWN-13 on a selection, CONST-2 on a constant, and SHARE-2 and OP-4 on a guard.
-/

namespace PartialRowsTesting

open Kernel OwnFixture OwnStuck OwnStopsTesting

/-! ## A row and its cuts -/

/-- A row about to run: its code, machine, strand and frame, the values of the
frame's captured symbols, and its node with the state on entry to it. -/
structure Site where
  low : Lowered
  machine : Machine Pt
  strand : Strand Pt
  frame : Frame Pt
  val : Valuation
  ctx : Ctx T
  input : AState T
  node : Node T

/-- The rows a run takes, in order. -/
def sites (L : Lowered) : Nat → Machine Pt → Vals → List Site
  | 0, _, _ => []
  | n + 1, m, vals =>
    if m.ended.isSome then [] else
    let now := stepVals L m vals
    let here := m.strands.filterMap fun st =>
      match st.pending, st.mode, st.frames with
      | [], .run, f :: _ =>
        (nodeAt? cells L.prog L.pr f.point.1 f.point.2).map fun (c, a, node) =>
          ({ low := L, machine := m, strand := st, frame := f, val := valOf now f.act, ctx := c, input := a, node } : Site)
      | _, _, _ => none
    here ++ ((pick L ({} : Env) m).map fun m' => sites L n m' now).getD []

def sitesOf (L : Lowered) : List Site := sites L 60 (Machine.start L) []

/-- What a row still does, the store and the records, after some accesses. -/
abbrev Cut := Row Pt × Store × List RowEvent

/-- The cuts of an execution, the one after `n` accesses at index `n`, up to
the access it is stuck at or its end. It goes on as `execRow` does. -/
def cuts (r : StrandReach) : Row Pt → Store → List RowEvent → List Cut
  | .read p k, s, acc =>
    (.read p k, s, acc) ::
      let a : Access := { kind := .read, place := p.redirectBy r.redirect }
      match a.defined s r.holding, s.get? a.place with
      | true, some h => cuts r (k h) s (acc ++ [.access a none])
      | _, _ => []
  | .consume p k mark, s, acc =>
    (.consume p k mark, s, acc) ::
      let a : Access := { kind := .consume, place := p.redirectBy r.redirect, updateTarget := mark }
      match a.defined s r.writeHolding, s.get? a.place, s.put a.place none with
      | true, some h, some s' => cuts r (k h) s' (acc ++ [.access a (if mark then some h else none)])
      | _, _, _ => []
  | .write p v next, s, acc =>
    (.write p v next, s, acc) ::
      let a : Access := { kind := .write, place := p.redirectBy r.redirect }
      match a.defined s r.writeHolding, s.put a.place (some v) with
      | true, some s' => cuts r next s' (acc ++ RowEvent.ofWrite a a.place v)
      | _, _ => []
  | .claim p up k, s, acc => [(.claim p up k, s, acc)]
  | .outside why, s, acc => [(.outside why, s, acc)]
  | .finish c, s, acc => [(.finish c, s, acc)]

namespace Site

def row (x : Site) : Row Pt := x.low.rowAt x.frame.point x.frame.act

def cutsOf (x : Site) (row : Row Pt) : List Cut := cuts x.strand.reach row x.machine.store []

/-- `attemptRealizes` at a cut of `row`, in the code that has `row` here. -/
def attempts (x : Site) (row : Row Pt) (cut : Cut) : Bool :=
  let before := fun (n : Nat) =>
    if n == 0 then some x.machine.store else
    match execRow x.strand.reach (Row.beforeAccess x.frame.point n row) x.machine.store [] with
    | .ok s _ _ => some s
    | .stuck _ => none
  attemptRealizes x.ctx x.low.prog (fun p => some p) x.strand.reach x.strand.frames x.val x.machine.store
    x.frame.act before x.input x.node cut.1 cut.2.1 cut.2.2

/-- Whether the premise accepts the row stopped after `n` accesses by an
operation outside its domain. -/
def accepts (x : Site) (row : Row Pt) (cs : List Cut) (n : Nat) : Bool :=
  (cs.take n).all (x.attempts row) &&
    match cs[n]? with
    | some (_, s, acc) => x.attempts row (.outside "an operation outside its domain", s, acc)
    | none => false

/-- `RowPart.Boundary` in store `s` with the records `acc`, after the first `n`
events. -/
def boundary (x : Site) (n : Nat) (s : Store) (acc : List RowEvent) : Bool :=
  let b := x.ctx.body
  let act := x.frame.act
  let j := x.frame.point.2
  let entry := x.machine.store
  let a := (x.node.evs.take n).foldl (fun st e => (evStep x.ctx st e).1) x.input
  let rt := stackRootTy x.low.prog (fun p => some p) x.strand.frames s
  let trace := (x.machine.afterRow x.strand.id s acc).trace
  let opened := match b.openBinder j, b.openState j entry act with
    | some y, some q =>
      match b.decl? y with
      | some (t, .ref) => holdsFitExcept cells s t q []
      | _ => true
    | _, _ => true
  let held := a.holders.all fun h => h.invalid.isSome ||
    match s.root? (.binding act h.name) with
    | some v =>
      match v.targets with
      | some ts => h.targets.any fun l =>
        let w : RowSelection T := { held := v, targets := ts, loc := l }
        selectedIn cells x.val s trace rt b act (rowEntryTargets entry b act j) h w &&
          v.qualified cells s rt b h && l.knownTyped cells x.val s rt act && selectorRootsLive s v &&
          ts.all fun q => slotFilled cells s rt q ||
            outsideAct act q && !(rowEntryTargets entry b act j).any (fun t => t.covers q && t != q)
      | none => false
    | none => false
  liveFit cells s b act [] a && entryTargetsFit cells s b act [] && opened && held

/-- What `row` shows wrong here: an event boundary it reaches whose store does
not hold what `Boundary` says, or a stop of chapter 7's. With `premise`, only
what the premise accepts up to there counts. -/
def broken (x : Site) (premise : Bool) (row : Row Pt) : List String :=
  let cs := x.cutsOf row
  let here := s!"function {x.frame.point.1} node {x.frame.point.2}"
  let bounds := if x.node.transfers then [] else
    (List.range x.node.evs.length).filterMap fun n =>
      let k := (nodeAccesses (keyWidths x.val) x.ctx x.input (x.node.evs.take n)).length
      match cs[k]? with
      | some (_, s, acc) =>
        if (!premise || x.accepts row cs k) && !x.boundary n s acc then some s!"{here}: boundary {n}" else none
      | none => none
  let stops := match execRow x.strand.reach row x.machine.store [] with
    | .stuck why =>
      if stuckOwner why == some .ownership && (!premise || cs.all (x.attempts row)) then [s!"{here}: {why}"] else []
    | .ok .. => []
  bounds ++ stops

end Site

/-! ## Changes of one access -/

/-- The row with the place and the value of its access at an index changed. -/
def changes (place : Place → Place) (value : Held → Held) : Nat → Row Pt → Row Pt
  | 0, .read p k => .read (place p) k
  | 0, .consume p k mark => .consume (place p) k mark
  | 0, .write p v next => .write (place p) (value v) next
  | i + 1, .read p k => .read p fun h => changes place value i (k h)
  | i + 1, .consume p k mark => .consume p (fun h => changes place value i (k h)) mark
  | i + 1, .write p v next => .write p v (changes place value i next)
  | _, row => row

/-- Other places: no part, the place's owner, a part of it, and a binding
nothing declares. -/
def otherPlaces (act : ActId) (p : Place) : List Place :=
  [⟨p.root, [7]⟩, ⟨p.root, p.path.dropLast⟩, ⟨p.root, p.path ++ [0]⟩, Place.binding act "missing"].filter (· != p)

/-- Other values: of another type, variant or shape; and, for a reference,
other targets, another base, fewer elements, another order and a key set the
node names nowhere. -/
def otherValues (act : ActId) (v : Held) : List Held :=
  let gone := Place.binding act "missing"
  let refs := match v with
    | .owned _ => [Held.ref gone]
    | .ref p ks => [.ref gone ks, .ref ⟨p.root, []⟩ ks, .ref (p.below [0]) ks, .ref p (p :: ks), .range p.run [p] ks]
    | .range b es ks =>
      [.range b [] ks, .range b (es.drop 1) ks, .range b es.reverse ks, .range gone.run es ks, .range b es (b :: ks), .ref b ks]
  (refs ++ [.owned .unit, .owned (u 9), .owned (boxed (u 9)), .owned (empty 2), .owned (.agg false 1 .nil)]).filter
    (· != v)

/-- The changed rows at a site, each with the index of the access changed and
whether its place was. -/
def changed (x : Site) : List (Nat × Bool × Row Pt) :=
  let act := x.frame.act
  let cs := x.cutsOf x.row
  (List.range cs.length).flatMap fun i =>
    let atPlace := fun (p : Place) => (otherPlaces act p).map fun q => (i, true, changes (fun _ => q) id i x.row)
    match cs[i]? with
    | some (.read p _, _, _) => atPlace p
    | some (.consume p _ _, _, _) => atPlace p
    | some (.write p v _, _, _) =>
      atPlace p ++ (otherValues act v).map fun w => (i, false, changes id (fun _ => w) i x.row)
    | _ => []

/-! ## Programs whose nodes have several events -/

/-- One function that runs `setup`, a node for each event, then `evs` in one
node, and ends the bindings' scope. -/
def oneNode (locals : List (String × T × BindMode)) (setup evs : List (Ev T)) (facts : List (Nat × Query T) := [])
    (patch : Row Pt → Row Pt := id) : Lowered :=
  let n := setup.length
  { prog := [
      { result := some "Status", locals,
        nodes := ((List.range n).zip setup).map (fun (i, e) => nd [e] [i + 1]) ++
          [nd (evs ++ [.scopeExit []]) [n + 1], nd [.scopeExit [locals.map (·.1)]] [n + 2], nd [retStatus 0] []] }],
    facts, patch := [((0, n), patch)] }

def window (es : List Owned) : Ev T := .init "a" (.leaf (lit (full es)))
def pair (x : String) : Ev T := .init x (.agg false 0 [lit (u 1), lit (u 2)])

/-- An end take of each binding of `xs` in turn, the window holding `a`, and a
read of the last. -/
def takes (a : Owned) (xs : List String) : Lowered :=
  oneNode ([("a", "Slots<u64>", .own)] ++ xs.map fun x => (x, "u64", .own)) [.init "a" (.leaf (lit a))]
    (xs.map (fun x => .pop (B "a") x) ++ [.read (B (xs.getLastD ""))])

/-- Two consuming selections in one node; the second's value is `v`. -/
def selectsTwice (v : Owned) : Lowered :=
  oneNode [("e", "Either", .own), ("f", "Either", .own), ("w", "Slots<u8>", .own), ("z", "Slots<u8>", .own)]
    [.init "e" (.leaf (lit (.agg false 0 (Parts.ofList [some (empty 0)])))), .init "f" (.leaf (lit v))]
    [.select (mv (B "e")) 0 [("w", 0)] [], .select (mv (B "f")) 0 [("z", 0)] [], .read (at_ "z" [.measure Layout.len])]

/-- An operation chapter 7 does not model, whose value the row gives. -/
def computes : Lowered :=
  oneNode [("x", "u64", .own), ("y", "u64", .own)] []
    [.init "x" (.op "u64" [lit (u 1)]), .init "y" (.leaf (bare (B "x")))]
    (patch := patchRow (fun p v => if p == Place.binding ([], 0) "x" then .owned (u 5) else v) id)

/-- A callee that writes a field of its parameter's target and reads it. -/
def calleeEdits : Lowered :=
  { prog := [
      { result := some "Status", locals := [("p", "Pair", .own)],
        nodes := [
          nd [pair "p"] [1],
          nd [.call 1 [.ref (B "p")] [B "p"] none false] [2],
          nd [.scopeExit [["p"]]] [3],
          nd [retStatus 0] []] },
      { params := [("q", "Pair", .ref)], locals := [("x", "u64", .own)], row := [rowWrites "q"], result := some "unit",
        nodes := [
          nd [.assign (via "q" [.field 0]) (.leaf (lit (u 7))), .init "x" (.leaf (bare (via "q" [.field 0]))),
            .scopeExit [["x"]]] [1],
          nd [.scopeExit [["q"]]] [2],
          nd [retUnit] []] }] }

/-- The row of a node that selects both payloads of `e` by reference into `r`
and `s` and copies the second to `x`; the fixtures' lowering has no row for a
selection by reference. -/
def selectsByRef : Row Pt :=
  let b := Place.binding ([], 0)
  .write (b "r") (.ref ((b "e").below [0])) (.write (b "s") (.ref ((b "e").below [1]))
    (.read (b "s") fun
      | .ref q _ => .read q fun v => .write (b "x") v (.finish (.scopeExit [] [] (0, 2)))
      | _ => .outside "a reference binding that holds no reference"))

/-- A reference to an element of a window, and a second event that reads
through it. -/
def readsSlot : Lowered :=
  oneNode [("a", "Slots<u64>", .own), ("r", "u64", .ref), ("x", "u64", .own)] [window [u 1, u 2, u 3]]
    [.formRef "r" (at_ "a" [.index "Slots<u64>" 1]), .init "x" (.leaf (bare (via "r")))]

def severalEvents : List (String × Lowered) :=
  [("a range and its element",
      oneNode [("a", "Slots<u64>", .own), ("r", "Range<u64>", .ref), ("x", "u64", .own)] [window [u 1, u 2, u 3]]
        [.formRange "r" (B "a") 0 2, .init "x" (.leaf (bare (via "r" [.index "Range<u64>" 1])))]
        [(0, .le 0 2), (0, .leLen 2 (B "a"))]),
   ("a reference bound twice",
      oneNode [("p", "Pair", .own), ("r", "u64", .ref), ("x", "u64", .own)] [pair "p"]
        [.formRef "r" (at_ "p" [.field 0]), .formRef "r" (at_ "p" [.field 1]), .init "x" (.leaf (bare (via "r")))]),
   ("a reference to a window's slot", readsSlot),
   ("a write through a new reference",
      oneNode [("p", "Pair", .own), ("r", "u64", .ref), ("x", "u64", .own)] [pair "p"]
        [.formRef "r" (at_ "p" [.field 1]), .assign (via "r") (.leaf (lit (u 9))), .init "x" (.leaf (bare (via "r")))]),
   ("a payload selected by reference",
      oneNode [("e", "E", .own), ("r", "u64", .ref), ("s", "u64", .ref), ("x", "u64", .own)]
        [.init "e" (.agg false 0 [lit (u 1), lit (u 2)])]
        [.selectRef (B "e") 0 [("r", 0), ("s", 1)], .init "x" (.leaf (bare (via "s")))]
        (patch := fun _ => selectsByRef)),
   ("a displaced box",
      oneNode [("b", "Box<u64>", .own)] [.init "b" (.leaf (lit (boxed (u 1))))]
        [.assign (B "b") (.leaf (lit (boxed (u 2)))), .read (at_ "b" [.field 0])]),
   ("an exchange and a read",
      oneNode [("p", "Pair", .own), ("x", "u64", .own)] [pair "p"]
        [.swap (at_ "p" [.field 0]) (at_ "p" [.field 1]), .init "x" (.leaf (bare (at_ "p" [.field 0])))]),
   ("a computed value", computes),
   ("two end takes", takes (full [u 1, u 2]) ["x", "y"]),
   ("two selections", selectsTwice (.agg false 0 (Parts.ofList [some (empty 0)]))),
   ("a state written and read",
      inStatement false [.assign (via "v") (.leaf (lit (u 2))), .init "x" (.leaf (bare (via "v"))), .scopeExit [["x"]]]),
   ("a callee's edit and read", calleeEdits)]

-- Each meets every premise and stops nowhere, so its changed rows are the
-- first departures of their runs.
#eval expectEq "the programs with several events"
  (severalEvents.filterMap fun (n, L) =>
    let got := ((OwnStops.stop L).map (·.1), missed L)
    if got == (none, []) then none else some (n, got)) []

/-- The programs whose rows are changed. -/
def programs : List (String × Lowered) :=
  severalEvents ++ sound ++ acceptedRuns.map fun (n, c, _) => (n, c.low)

/-- What the sites of the programs show wrong, by the rows `rows` gives. -/
def shown (ps : List (String × Lowered)) (premise : Bool) (rows : Site → List (Row Pt)) : List String :=
  ps.flatMap fun (n, L) => (sitesOf L).flatMap fun x =>
    ((rows x).flatMap (x.broken premise)).eraseDups.map fun s => s!"{n}: {s}"

-- Every boundary of an unchanged row holds what the statement says.
#eval expectNone "unchanged rows" (shown programs false fun x => [x.row])

-- No change the premise accepts breaks a boundary or leaves a row stuck.
#eval expectNone "changed rows the premise accepts" (shown programs true fun x => (changed x).map (·.2.2))

-- Without the premise the same changes break boundaries and leave rows stuck
-- in each program with several events, so the check above can fail.
#eval expectEq "programs no change breaks" (severalEvents.filterMap fun (n, L) =>
    if (shown [(n, L)] false fun x => (changed x).map (·.2.2)).isEmpty then some n else none) []

/-- What `boundary` says after the first `n` events of each row taken at
`point`, in the store the row has there and in that store changed by
`change`, given the row's activation; `state` gives the row its site. -/
def changedStore (L : Lowered) (point : Pt) (n : Nat) (change : ActId → Store → Option Store)
    (state : Site → Site := id) : List (Bool × Option Bool) :=
  (((sitesOf L).filter (·.frame.point == point)).map state).filterMap fun x =>
    (x.cutsOf x.row)[(nodeAccesses (keyWidths x.val) x.ctx x.input (x.node.evs.take n)).length]?.map fun (_, s, acc) =>
      (x.boundary n s acc, (change x.frame.act s).map fun t => x.boundary n t acc)

/-- The store with the window `a` cut to its first element: the slots after it
are left without a value, as end takes leave them. -/
def shortened (act : ActId) (s : Store) : Option Store := do
  let a := Place.binding act "a"
  let s ← s.put (a.below (Layout.slotPath 1)) none
  let s ← s.put (a.below (Layout.slotPath 2)) none
  guard (s.placeExists (a.below (Layout.slotPath 1)))
  s.put (a.below [Layout.len]) (some (.owned (u 1)))

-- The slot a valid reference selects still exists once it holds nothing
-- [WIN-1]. A location that names its index asks for the index below the
-- window's length already [OP-4].
#eval expectEq "a window's slot emptied under a reference" (changedStore readsSlot (0, 1) 1 shortened)
  [(true, some false)]

/-- The site with each reference's location summarized to the window `a` and
an unknown part of it, as a loop's header has it [REF-1]. -/
def summarized (x : Site) : Site :=
  { x with input := { x.input with
      holders := x.input.holders.map fun h => { h with targets := [.cover (B "a") (2, h.name) [] false] } } }

-- A summarized location names no index, so only the count of the slot among
-- the filled ones tells the two stores apart.
#eval expectEq "a window's slot emptied under a summarized reference"
  (changedStore
    (oneNode [("a", "Slots<u64>", .own), ("r", "u64", .ref), ("x", "u64", .own)]
      [window [u 1, u 2, u 3], .formRef "r" (at_ "a" [.index "Slots<u64>" 1])] [.init "x" (.leaf (bare (via "r")))])
    (0, 2) 0 shortened summarized)
  [(true, some false)]

-- After an exchange each of its places holds a value [OP-11].
#eval expectEq "a place of an exchange emptied"
  (((severalEvents.lookup "an exchange and a read").map fun L =>
    changedStore L (0, 1) 1 fun act s => s.put ((Place.binding act "p").below [1]) none).getD [])
  [(true, some false)]

-- Within an atomic statement its state holds a value [SHARE-2].
#eval expectEq "an open statement's state emptied"
  (((severalEvents.lookup "a state written and read").map fun L =>
    changedStore L (0, 2) 1 fun _ s =>
      (s.roots.find? fun (r, _) => match r with | .state _ => true | _ => false).map fun (r, _) => s.setRoot r none).getD [])
  [(true, some false)]

-- After a self-tail call's arguments and before its scope exit, no boundary
-- reads what a temporary holds; the target the parameter was passed is read
-- [FN-10].
#eval expectEq "a self-tail call's temporary and its parameter's target"
  ([tempName "arg" 1, entryName "bytes"].map fun x =>
    changedStore selfTransferRange.low (1, 1) 1 fun act s =>
      some (s.setRoot (.binding act x) (some (.ref (Place.binding act "missing")))))
  [[(true, some true)], [(true, some false)]]

/-- The changes the premise accepts once the row has made the access changed,
by program and node, and whether a place was changed. -/
def acceptedChanges (ps : List (String × Lowered)) : List (String × Pt × Bool) :=
  (ps.flatMap fun (n, L) => (sitesOf L).flatMap fun x =>
    (changed x).filterMap fun (i, place, row) =>
      if x.accepts row (x.cutsOf row) (i + 1) then some (n, x.frame.point, place) else none).eraseDups

-- It accepts another value of the operation's type, which the code chooses,
-- and another reference in an atomic statement's binding, which the row's
-- completion judges and no later access of the row reads. It accepts no other
-- place.
#eval expectEq "changes the premise accepts" (acceptedChanges severalEvents)
  [("a computed value", (0, 0), false), ("a state written and read", (0, 1), false)]

/-! ## Further suspects -/

/-- A callee that takes a reference to the open state of the statement on `h`
and begins a statement of its own on a second handle to the same object, then
writes through the reference. -/
def beginsWithin (inner : Bool) : Lowered :=
  { prog := [
      { result := some "Status",
        locals := [("h", "Shared", .own), ("k", "Shared", .own), ("v", "u64", .ref)],
        nodes := [
          nd [.share "h" (.leaf (lit (u 1))) "u64"] [1],
          nd [.handle "k" (B "h")] [2],
          nd [.atomicBegin "v" (B "h") {}] [3],
          nd [.call 1 [.ref (via "v"), .own (mv (B "k"))] [via "v"] none false] [4],
          nd [.atomicEnd "v"] [5],
          nd [.scopeExit [["v"]]] [6],
          nd [.scopeExit [["h", "k"]]] [7],
          nd [retStatus 0] []] },
      { params := [("p", "u64", .ref), ("k", "Shared", .own)], locals := [("y", "u64", .ref)], row := [rowWrites "p"],
        result := some "unit",
        nodes := (if inner then
            [nd [.atomicBegin "y" (B "k") {}] [1], nd [.atomicEnd "y"] [2], nd [.scopeExit [["y"]]] [3]]
          else [nd [.scopeExit []] [1], nd [.scopeExit []] [2], nd [.scopeExit []] [3]]) ++
          [nd [.assign (via "p") (.leaf (lit (u 2))), .scopeExit []] [4],
           nd [.scopeExit [["p", "k"]]] [5],
           nd [retUnit] []] }] }

/-- The self-tail call of `selfTransferRange`, whose row writes another
reference into its argument temporary. -/
def tailPasses (change : Held → Held) : Lowered :=
  { selfTransferRange.low with patch := [((1, 1), patchRow (fun _ v => if v.targets.isSome then change v else v) id)] }

/-- A state passed on through two callees, the second writing it. -/
def passesTwice (readOnly : Bool) (handle : T) : Lowered :=
  inStatement readOnly [.call 1 [.ref (via "v")] [via "v"] none false]
    [{ params := [("p", "u64", .ref)], result := some "unit", row := [rowWrites "p"],
       nodes := [nd [.call 2 [.ref (via "p")] [via "p"] none false] [1], nd [retUnit] []] },
     { params := [("q", "u64", .ref)], result := some "unit", row := [rowWrites "q"],
       nodes := [nd [.assign (via "q") (.leaf (lit (u 2))), .scopeExit []] [1], nd [retUnit] []] }] handle

/-- A callee writes through a reference to a named constant. -/
def writesConstant : Lowered :=
  { prog := [
      { result := some "Status", consts := [("K", "u64")],
        nodes := [
          nd [.call 1 [.ref ⟨.constant "K", []⟩] [⟨.constant "K", []⟩] none false] [1],
          nd [retStatus 0] []] },
      { params := [("p", "u64", .ref)], result := some "unit", row := [rowWrites "p"],
        nodes := [nd [.assign (via "p") (.leaf (lit (u 2))), .scopeExit []] [1], nd [retUnit] []] }],
    consts := [("K", u 1)] }

/-- An atomic statement on a window of two elements whose guard reads the slot
the binding `i` names, which holds `n`. -/
def guardSlot (n : Nat) : Lowered :=
  let L := guardSubscript true
  { L with prog := L.prog.map fun b =>
      { b with result := some "Status", nodes := nd [.init "i" (.leaf (lit (u n)))] [1] :: b.nodes.drop 1 } }

/-- An atomic statement whose guard reads the local binding `w`, initialized
or not. -/
def guardLocal (live : Bool) : Lowered :=
  { prog := [{
      result := some "Status",
      locals := [("h", "Shared", .own), ("v", "u64", .ref), ("w", "u64", .own), ("x", "u64", .own)],
      nodes := [
        nd [.init (if live then "w" else "x") (.leaf (lit (u 1)))] [1],
        nd [.share "h" (.leaf (lit (u 1))) "u64"] [2],
        nd [.atomicBegin "v" (B "h") { guard := [B "w"] }] [3],
        nd [.atomicEnd "v"] [4],
        nd [.scopeExit [["v"]]] [5],
        nd [.scopeExit [["h", "w", "x"]]] [6],
        nd [retStatus 0] []] }],
    patch := [((0, 2), fun _ =>
      .read (Place.binding ([], 0) "h") fun
        | .owned (.handle o) =>
          .write (Place.binding ([], 0) "v") (.ref ⟨.state o, []⟩)
            (.finish (.atomicBegin o
              { test := fun _ => .read (Place.binding ([], 0) "w") fun v => .result (natOf v == 1) } (0, 3)))
        | _ => .outside "a handle's place that holds no handle")] }

/-- An atomic statement whose guard reads the payload of the variant its state
does not hold. -/
def guardPayload : Lowered :=
  { prog := [{
      result := some "Status",
      locals := [("h", "Shared<Link>", .own), ("v", "Link", .ref)],
      nodes := [
        nd [.share "h" (.leaf (lit (.agg false 0 .nil))) "Link"] [1],
        nd [.atomicBegin "v" (B "h") { guard := [via "v" [.payload 1 0]] }] [2],
        nd [.atomicEnd "v"] [3],
        nd [.scopeExit [["v"]]] [4],
        nd [.scopeExit [["h"]]] [5],
        nd [retStatus 0] []] }] }

def noGuardRead : String := "a guard reads a place that does not exist, holds no value or does not admit it"

/-- An update of a window `w` or `v` whose second argument reads an entry of a
map. The key's bytes are in `w`, so an update of `w` takes them before the
argument reads them. The analysis judges the later arguments as after the
target is taken, where the key's reference is no longer valid. -/
def updatesKeySource (target : String) : Lowered :=
  let bytes : Owned := full [.int 8 false 97, .int 8 false 98]
  { prog := [
      { result := some "Status",
        locals := [("m", "Map<u8>", .own), ("w", "Slots<u8>", .own), ("v", "Slots<u8>", .own),
          ("k", "Range<u8>", .ref)],
        syms := [(5, "k")],
        nodes := [
          nd [.init "m" (.leaf (lit (.emptyMap 0)))] [1],
          nd [.init "w" (.leaf (lit bytes)), .init "v" (.leaf (lit bytes))] [2],
          nd [.formRange "k" (B "w") 0 2] [3],
          nd [.update (B target) 1 [.own (bare (at_ "m" [.key 5]))] []] [4],
          nd [.scopeExit [["m", "w", "v", "k"]]] [5],
          nd [retStatus 0] []] },
      { params := [("old", "Slots<u8>", .own), ("n", "Option<u8>", .own)], result := some "Slots<u8>",
        nodes := [nd [.scopeExit [["n"]]] [1], nd [.ret (some (.leaf (mv (B "old")))) none] []] }],
    facts := [(0, .le 0 2), (0, .leLen 2 (B "w"))] }

/-- An update of one field whose second argument reads a word of the field
beside it, `set x.0 = f(move x.0, x.1.len);`. After the target is taken the
binding `x` has a part with no value. -/
def updatesBeside : Lowered :=
  let window : Owned := full [boxed (u 1)]
  { prog := [
      { result := some "Status",
        locals := [("x", "Shelves", .own)],
        nodes := [
          nd [.init "x" (.leaf (lit (.agg false 0 (Parts.ofList [some window, some window]))))] [1],
          nd [.update (at_ "x" [.field 0]) 1 [.own (bare (at_ "x" [.field 1, .measure Layout.len]))] []] [2],
          nd [.scopeExit [["x"]]] [3],
          nd [retStatus 0] []] },
      { params := [("old", "Slots<Box<u64>>", .own), ("n", "u64", .own)], result := some "Slots<Box<u64>>",
        nodes := [nd [.ret (some (.leaf (mv (B "old")))) none] []] }] }

/-- An entry of a map read under a key whose bytes are in one of the two windows
of `x`, by `use` after a loop that forms the key's reference again. The
reference names either window there, so its location is the loop head's cover of
`x`, which holds the place of each byte also once `x` was taken. `made` are the
bindings `use` initializes. -/
def keyAfterLoop (use : Leaf T → Ev T) (made : List String := []) : Lowered :=
  let bytes : Owned := full [.int 8 false 97, .int 8 false 98]
  let shelves : Src T := .leaf (lit (strct [bytes, bytes]))
  { prog := [
      { result := some "Status",
        locals := [("m", "Map<u8>", .own), ("x", "ByteShelves", .own), ("v", "ByteShelves", .own),
          ("more", "bool", .own), ("k", "Range<u8>", .ref), ("y", "ByteShelves", .own)],
        syms := [(5, "k")],
        nodes := [
          nd [.init "m" (.leaf (lit (.emptyMap 0)))] [1],
          nd [.init "x" shelves, .init "v" shelves] [2],
          nd [.init "more" (.leaf (lit (bool true)))] [3],
          nd [.formRange "k" (at_ "x" [.field 0]) 0 2] [4],
          nd [.branch (B "more")] [5, 7],
          nd [.formRange "k" (at_ "x" [.field 1]) 0 2] [6],
          nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 4),
          nd [use (bare (at_ "m" [.key 5]))] [8],
          nd [.scopeExit [["m", "x", "v", "more", "k"] ++ made]] [9],
          nd [retStatus 0] []] },
      { params := [("old", "ByteShelves", .own), ("n", "Option<u8>", .own)], result := some "ByteShelves",
        nodes := [nd [.scopeExit [["n"]]] [1], nd [.ret (some (.leaf (mv (B "old")))) none] []] }],
    facts := [(0, .le 0 2), (0, .leLen 2 (at_ "x" [.field 0])), (0, .leLen 2 (at_ "x" [.field 1]))] }

/-- An update of `target` whose second argument reads the entry. An update of
`x` takes the key's bytes before the argument reads them, and the analysis alone
refuses it: the read is at the place its node names, and holds no value. -/
def updatesLoopKeySource (target : String) : Lowered :=
  keyAfterLoop fun entry => .update (B target) 1 [.own entry] []

/-- A call that moves `moved` and then reads the entry. -/
def movesLoopKeySource (moved : String) : Lowered :=
  keyAfterLoop (fun entry => .call 1 [.own (mv (B moved)), .own entry] [] (some "y") false) ["y"]

-- The key's reference is at the loop head's cover of the whole of `x`.
#eval expectEq "the location of a key's reference after a loop"
  ([updatesLoopKeySource "x", movesLoopKeySource "x"].map fun L =>
    ((sitesOf L).filter (·.frame.point == (0, 7))).map fun s =>
      (s.input.holders.filter (·.name == "k")).map fun h => h.targets.map fun
        | .cover anchor (_, name) suffix _ => anchor == B "x" && name == "k" && suffix.isEmpty
        | .path _ => false)
  [[[[true]]], [[[true]]]]

/-- Each suspect with the reason it is stuck for and the premises that refuse
it. -/
def moreSuspects : List (String × Lowered × String × List String) :=
  [("a second selection of a variant the value does not hold",
      selectsTwice (.agg false 1 (Parts.ofList [some (u 7)])), noRead, ["RowsAttemptTheirNode"]),
   ("an end take of an empty window", takes (empty 2) ["x"], noConsumption, ["RowsAttemptTheirNode"]),
   ("a second end take of one element", takes (full [u 1]) ["x", "y"], noConsumption, ["RowsAttemptTheirNode"]),
   ("a read-only state written two calls down", passesTwice true "SharedRead", whyWriteUndefined, ["readOnlyStatesKept"]),
   ("a callee that writes a constant", writesConstant, whyWriteUndefined, ["rowsCover"]),
   ("a guard that reads past the window", guardSlot 2, noGuardRead, ["HeadersMatchTheirStatements"]),
   ("a guard that reads another variant's payload", guardPayload, noGuardRead, ["HeadersMatchTheirStatements"]),
   ("a guard that reads an uninitialized binding", guardLocal false, noGuardRead, ["accepted"]),
   ("an update that takes the bytes of an argument's key", updatesKeySource "w", noRead,
      ["accepted", "RowsAttemptTheirNode"]),
   ("an update that takes the bytes of a key formed in a loop", updatesLoopKeySource "x", noRead, ["accepted"]),
   ("a call that first moves the bytes of a key formed in a loop", movesLoopKeySource "x", noRead, ["accepted"])]

/-- The same programs without the fault. -/
def moreSound : List (String × Lowered) :=
  [("end take", takes (full [u 1, u 2]) ["x"]), ("no statement within", beginsWithin false),
   ("two calls down", passesTwice false "Shared"), ("guard's slot", guardSlot 1), ("guard's local", guardLocal true),
   ("an update beside the key's bytes", updatesKeySource "v"), ("an update beside its argument", updatesBeside),
   ("an update beside the bytes of a key formed in a loop", updatesLoopKeySource "v"),
   ("a call that moves another binding than the key's bytes", movesLoopKeySource "v")]

#eval expectEq "the further faultless programs"
  (moreSound.filterMap fun (n, L) =>
    let got := ((OwnStops.stop L).map (·.1), missed L)
    if got == (none, []) then none else some (n, got)) []

#eval expectEq "the further suspects" (moreSuspects.map fun (n, L, _) => (n, (OwnStops.stop L).map (·.1), missed L))
  (moreSuspects.map fun (n, _, why, by_) => (n, some why, by_))

#eval expectNone "further codes that meet every premise and are stuck"
  (stuckWithPremises (moreSuspects.map fun (n, L, _) => (n, L)))

/-- The reason the first stuck strand of a run gives, whichever rule owns it. -/
def anyStop (L : Lowered) : Nat → Machine Pt → Option String
  | 0, _ => none
  | n + 1, m =>
    (m.strands.findSome? fun st => match stepStrand L ({} : Env) m st.id with
      | .stop (.stuck why) => some why
      | _ => none) <|> (pick L ({} : Env) m).bind (anyStop L n)

-- SHARE-2 admits no atomic statement within another. The machine stops there,
-- before the callee writes the state, for a reason that is not chapter 7's,
-- and `atomicSources`, asked of the completed row, refuses the program.
#eval expectEq "a statement begun within another on the same object"
  ([true, false].map fun inner =>
    let L := beginsWithin inner
    (anyStop L 60 (Machine.start L), (OwnStops.stop L).map (·.1), missed L))
  [(some "an atomic statement inside another", none, ["realizes"]), (none, none, [])]

-- A self-tail call that passes another reference is not stuck itself: its row
-- completes, `RowsAttemptTheirNode` accepts it, and `RealizesProgram` refuses
-- it there. The next activation's read is the one that is stuck.
#eval expectEq "a self-tail call's other reference"
  ([fun _ => Held.ref (Place.binding ([], 0) "missing"), id].map fun change =>
    let L := tailPasses change
    ((OwnStops.stop L).map (·.1), (missed L).contains "realizes",
      (OwnStops.unattempted L 60 (Machine.start L) []).contains (1, 1)))
  [(some noRead, true, false), (none, false, false)]

/-! ## The premises of an event's later accesses -/

/-- The premises of `missed` that `LaterAccessesDefined` does not take. A
premise added to that statement is removed here. -/
def notTakenLater : List String :=
  ["resultsReceived", "programReleasesOwners", "releaseInputsFormed", "RowsKeepHandles",
    "ExitsWalkTheirType", "StartsWalkTheirType", "ReturnedCopiesOwnNothing"]

/-- Where a run is stuck for a reason of chapter 7's at an access of an event
past its first, every boundary before an event of the row holding what
`Boundary` says: the node, the event and the access, each counted from 0. -/
def stuckLater (L : Lowered) : List (Pt × Nat × Nat) :=
  (sitesOf L).flatMap fun x =>
    match execRow x.strand.reach x.row x.machine.store [] with
    | .ok .. => []
    | .stuck why =>
      if stuckOwner why != some .ownership || x.node.transfers || !(x.broken false x.row).all (·.endsWith why) then [] else
      let made := (x.cutsOf x.row).length - 1
      (List.range x.node.evs.length).filterMap fun n =>
        let k := (nodeAccesses (keyWidths x.val) x.ctx x.input (x.node.evs.take n)).length
        if k < made && made < (nodeAccesses (keyWidths x.val) x.ctx x.input (x.node.evs.take (n + 1))).length then
          some (x.frame.point, n, made - k) else none

def allSuspects : List (String × Lowered) := suspects ++ moreSuspects.map fun (n, L, _) => (n, L)

-- The check below reads a stop at a later access: the write of the state is
-- the fourth access of its event.
#eval expectEq "a later access under a read-only header" (stuckLater (assignsState true)) [((0, 2), 0, 3)]

-- A code that meets what `LaterAccessesDefined` takes and is stuck at a later
-- access of an event makes that statement false.
#eval expectNone "codes that meet the premises of LaterAccessesDefined and are stuck at a later access"
  (allSuspects.filterMap fun (n, L) =>
    if !(stuckLater L).isEmpty && (missed L).all notTakenLater.contains then some s!"{n}: {missed L}" else none)

end PartialRowsTesting
