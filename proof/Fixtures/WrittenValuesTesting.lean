import Fixtures.OwnershipCounterexamples

/-! # What a node writes, against the specification's own sentences (#1637)

`Fixtures/OwnershipHeldFit.lean` has one wrong value at each kind of write.
The programs here ask what those leave out: a wrong value that a later write
of the same event replaces, two values of one type that change places, the
position of each write where the operands before it make reads of their own,
and the places a read may name. The expected results are the specification's
(`spec/kernel-spec.md`): an exchange writes each place's old value into
the other, and may name one place twice [OP-11]; an assignment evaluates its
right side, then its target place [SET-1], and its displaced value is released
[WIN-4]; an end take moves the value at the end of its window [OP-10]; a
binder takes the field it names [OWN-13]; and a self transfer passes each
argument to the parameter in its position [FN-10].

Each program runs unpatched, where no step may be refused, and with code that
writes other values of the same types, where the step at the node must be. -/

namespace WrittenValues

open Kernel OwnFixture OwnCounter

/-- A row with the value of its write number `n`, from 0, changed by `f`. -/
def atWrite (f : Held → Held) : Nat → Row Pt → Row Pt
  | n, .read p k => .read p fun h => atWrite f n (k h)
  | n, .consume p k mark => .consume p (fun h => atWrite f n (k h)) mark
  | 0, .write p v next => .write p (f v) next
  | n + 1, .write p v next => .write p v (atWrite f n next)
  | n, .claim p u k => .claim p u fun h => atWrite f n (k h)
  | _, .outside why => .outside why
  | _, .finish c => .finish c

/-- Write number `n` writes `v`. -/
def writes (n : Nat) (v : Owned) : Row Pt → Row Pt := atWrite (fun _ => .owned v) n

/-- Every write of `v` writes `w`, and every write of `w` writes `v`. -/
def crossed (v w : Owned) : Row Pt → Row Pt :=
  patchRow (fun _ h =>
    match h with
    | .owned x => if x == v then .owned w else if x == w then .owned v else h
    | _ => h) id

/-- A program, the node whose code is changed, and the changes. -/
structure Probe where
  name : String
  low : Lowered
  pt : Pt := (0, 1)
  wrong : List (Row Pt → Row Pt) := []

/-- Whether a program meets every premise, its first unrealized step, its
exit and every finding of its run. -/
def outcome (L : Lowered) : Bool × Option String × Option Nat × List Finding :=
  let r := checkRun L
  (premisesHold L, firstUnrealized L, r.exit, r.findings)

/-- The programs, in the order of `probes`, that a check misjudges. -/
def faithfulRefused (ps : List Probe) : List String :=
  ps.filterMap fun p =>
    let o := outcome p.low
    if o == (true, none, some 0, []) then none else some s!"{p.name}: {o}"

/-- The changed programs whose first unrealized step is not the changed one,
refused for what it writes. -/
def wrongAdmitted (ps : List Probe) : List String :=
  ps.flatMap fun p => (List.range p.wrong.length).filterMap fun i =>
    let L := { p.low with patch := [(p.pt, p.wrong.getD i id)] }
    let got := (premisesHold L, firstUnrealized L)
    if got == (true, some s!"function {p.pt.1} node {p.pt.2}: what it writes") then none
    else some s!"{p.name}, change {i}: {got}, exit {(checkRun L).exit}"

private def outer (a b : Nat) : Owned := strct [strct [u a], u b]

/-! ## Exchanges [OP-11] -/

/-- Slot 1 of a window of boxes exchanged with itself, the two subscripts
read from two parameters. The second write puts the box back. -/
def oneSlotTwice : Probe where
  name := "an exchange of one slot with itself"
  pt := (1, 0)
  low := {
    prog := [{
      locals := [("r", "Slots<Box<u64>>", .own)],
      nodes := [
        nd [.init "r" (.leaf (lit (full [boxed (u 1), boxed (u 2)])))] [1],
        nd [.call 1 [.ref (B "r"), .own (lit (u 1)), .own (lit (u 1))] [B "r"] [] false] [2],
        nd [.scopeExit [["r"]]] [3],
        nd [retStatus 0] []] },
      swapSamePlace.low.prog.getD 1 {}],
    facts := swapSamePlace.low.facts }
  wrong := [writes 0 (boxed (u 9)), writes 1 (boxed (u 9))]

/-- `x` and `y` exchanged twice in one node, which leaves both as they were.
Code that makes neither exchange leaves the same store. -/
def exchangedTwice : Probe where
  name := "two exchanges of one pair"
  low := { prog := [{
    locals := [("x", "Box<u64>", .own), ("y", "Box<u64>", .own)],
    nodes := [
      nd [.init "x" (.leaf (lit (boxed (u 1)))), .init "y" (.leaf (lit (boxed (u 2))))] [1],
      nd [.swap (B "x") (B "y"), .swap (B "x") (B "y"), .scopeExit []] [2],
      nd [.scopeExit [["x", "y"]]] [3],
      nd [retStatus 0] []] }] }
  wrong := [patchRow (fun p h =>
    match p.root with
    | .binding _ "x" => .owned (boxed (u 1))
    | .binding _ "y" => .owned (boxed (u 2))
    | _ => h) id]

/-- Two fields of one owner exchanged through a reference to it. -/
def exchangedFields : Probe where
  name := "an exchange of two fields through a reference"
  low := { prog := [{
    locals := [("o", "OuterPair", .own), ("r", "OuterPair", .ref)],
    nodes := [
      nd [.init "o" (.leaf (lit (strct [outer 1 2, outer 3 4]))), .formRef "r" (B "o")] [1],
      nd [.swap (via "r" [.field 0]) (via "r" [.field 1]), .scopeExit []] [2],
      nd [.scopeExit [["o", "r"]]] [3],
      nd [retStatus 0] []] }] }
  wrong := [writes 0 (outer 1 2), writes 1 (outer 3 4), crossed (outer 1 2) (outer 3 4)]

/-- A field of an object's state exchanged with a local, which the same node
then assigns, so nothing the step leaves shows what the local was given. -/
def exchangedState : Probe where
  name := "an exchange of a state's field with a local"
  pt := (0, 2)
  low := { prog := [{
    locals := [("h", "Shared<Outer>", .own), ("x", "Inner", .own), ("v", "Outer", .ref)],
    nodes := [
      nd [.init "x" (.leaf (lit (strct [u 5]))), .share "h" (.leaf (lit (outer 1 2))) "Outer"] [1],
      nd [.atomicBegin "v" (B "h") []] [2],
      nd [.swap (via "v" [.field 0]) (B "x"), .assign (B "x") (.leaf (lit (strct [u 6]))), .scopeExit []] [3],
      nd [.atomicEnd "v"] [4],
      nd [.scopeExit [["v"]]] [5],
      nd [.scopeExit [["h", "x"]]] [6],
      nd [retStatus 0] []] }] }
  wrong := [writes 0 (strct [u 9]), writes 1 (strct [u 9]), writes 1 (strct [])]

/-! ## Takes, assignments and destructurings -/

/-- Two takes in one node from a ring whose elements wrap: offset 0 is slot 1
and offset 1 is slot 0. -/
def twoTakes : Probe where
  name := "two takes from a wrapped ring"
  low := { prog := [{
    locals := [("v", "Ring<u64>", .own), ("y", "u64", .own), ("z", "u64", .own)],
    nodes := [
      nd [.init "v" (.leaf (lit (storage 2 2 1 [some (u 7), some (u 8)])))] [1],
      nd [.pop (B "v") "y", .pop (B "v") "z", .scopeExit []] [2],
      nd [.scopeExit [["v", "y", "z"]]] [3],
      nd [retStatus 0] []] }] }
  wrong := [crossed (u 7) (u 8), writes 1 (u 8), writes 3 (u 7)]

/-- A take from `v`, which the same node then assigns, so no shape the step
leaves shows a wrong length. -/
def takenThenAssigned : Probe where
  name := "a take from a window the node then assigns"
  low := { prog := [{
    locals := [("v", "Slots<u64>", .own), ("y", "u64", .own)],
    nodes := [
      nd [.init "v" (.leaf (lit (full [u 7, u 8])))] [1],
      nd [.pop (B "v") "y", .assign (B "v") (.leaf (lit (full [u 9]))), .scopeExit []] [2],
      nd [.scopeExit [["v", "y"]]] [3],
      nd [retStatus 0] []] }] }
  wrong := [writes 0 (u 2)]

/-- Two boxes displaced from one binding in one node, each kept in a
temporary of its own. -/
def displacedTwice : Probe where
  name := "two assignments over one binding"
  low := { prog := [{
    locals := [("x", "Box<u64>", .own)],
    nodes := [
      nd [.init "x" (.leaf (lit (boxed (u 1))))] [1],
      nd [.assign (B "x") (.leaf (lit (boxed (u 2)))), .assign (B "x") (.leaf (lit (boxed (u 3)))), .scopeExit []] [2],
      nd [.scopeExit [["x"]]] [3],
      nd [retStatus 0] []] }] }
  wrong := [writes 0 (boxed (u 2)), writes 2 (boxed (u 1))]

/-- `v[1] = v[0]` on a wrapped ring: operand and target each read the ring's
head and capacity, and the displaced element is read after them. -/
def displacedInRing : Probe where
  name := "an assignment between a ring's elements"
  low := {
    prog := [{
    locals := [("v", "Ring<u64>", .own)],
    nodes := [
      nd [.init "v" (.leaf (lit (storage 2 2 1 [some (u 7), some (u 8)])))] [1],
      nd [.assign (at_ "v" [.index "Ring<u64>" 1]) (.leaf (bare (at_ "v" [.index "Ring<u64>" 0]))), .scopeExit []] [2],
      nd [.scopeExit [["v"]]] [3],
      nd [retStatus 0] []] }],
    facts := [(0, .ltLen 0 (B "v")), (0, .ltLen 1 (B "v"))] }
  wrong := [writes 0 (u 8)]

/-- `o` destructured with field 0 bound and field 1, of the same type,
covered. -/
def boundAndCovered : Probe where
  name := "a bound and a covered field of one type"
  low := { prog := [{
    locals := [("o", "OuterPair", .own), ("a", "Outer", .own)],
    nodes := [
      nd [.init "o" (.leaf (lit (strct [outer 1 2, outer 3 4])))] [1],
      nd [.destructure (mv (B "o")) [("a", 0)] [1], .scopeExit []] [2],
      nd [.scopeExit [["o", "a"]]] [3],
      nd [retStatus 0] []] }] }
  wrong := [writes 0 (outer 3 4), writes 1 (outer 1 2), crossed (outer 1 2) (outer 3 4)]

/-- The enum in field 0 of `p` selected at its first variant, whose box `b`
takes. -/
def selectedField : Probe where
  name := "a selection of an enum in a field"
  low := { prog := [{
    locals := [("p", "PairEB", .own), ("b", "Box<u64>", .own)],
    nodes := [
      nd [.init "p" (.agg false 0 [lit (strct [boxed (u 1)]), lit (strct [boxed (u 2)])])] [1],
      nd [.select (mv (at_ "p" [.field 0])) 0 [("b", 0)] [], .scopeExit []] [2],
      nd [.scopeExit [["p", "b"]]] [3],
      nd [retStatus 0] []] }] }
  wrong := [writes 0 (boxed (u 2))]

/-! ## The old value of a copy type [WIN-4, STOR-3]

A `u64`'s old value is released like any other type's that has drop, though
the release does no work, and the release is of the temporary the machine
keeps the old value in, never of the target. -/

/-- `x = 2` over a live `u64`. -/
def displacedCopy : Probe where
  name := "an assignment over a live binding of a copy type"
  low := { prog := [{
    locals := [("x", "u64", .own)],
    nodes := [
      nd [.init "x" (.leaf (lit (u 1)))] [1],
      nd [.assign (B "x") (.leaf (lit (u 2))), .scopeExit []] [2],
      nd [.scopeExit [["x"]]] [3],
      nd [retStatus 0] []] }] }
  wrong := [writes 0 (u 9), writes 1 (u 9)]

/-- `x` assigned whole after its value moved to `y`. -/
def reinitialized : Probe where
  name := "an assignment of a dead binding"
  pt := (0, 2)
  low := { prog := [{
    locals := [("x", "Box<u64>", .own), ("y", "Box<u64>", .own)],
    nodes := [
      nd [.init "x" (.leaf (lit (boxed (u 1))))] [1],
      nd [.init "y" (.leaf (mv (B "x"))), .scopeExit []] [2],
      nd [.assign (B "x") (.leaf (lit (boxed (u 2)))), .scopeExit []] [3],
      nd [.scopeExit [["x", "y"]]] [4],
      nd [retStatus 0] []] }] }
  wrong := [writes 0 (boxed (u 9))]

/-- The accesses and the releases a probe's node owes. -/
def owed (p : Probe) : Option (List (AccessKind × List (Loc T)) × List (Loc T × T)) := do
  let b ← p.low.prog[p.pt.1]?
  let st ← ((p.low.insOf p.pt.1 b)[p.pt.2]?).bind id
  let node ← b.nodes[p.pt.2]?
  let c := ctxAt cells (p.low.pr p.pt.1) b p.pt.2
  some ((nodeAccesses (keyWidths Sym.own) c st node.evs).map fun a => (a.kind, a.locs),
    (nodeReleases c st node.evs).1)

/-- The probes whose node owes other accesses or releases than the specification's:
one release, of the temporary, over a live `u64`, whose write comes last, and
none over a dead binding. -/
def disposedOtherwise : List String :=
  let x : List (Loc T) := [bindingLoc "x"]
  let old : Loc T := bindingLoc (tempName "old" 0)
  [(displacedCopy, [(AccessKind.read, x), (.write, [old]), (.write, x)], [(old, "u64")]),
    (reinitialized, [(.write, x)], [])].filterMap fun (p, accesses, releases) =>
      if owed p == some (accesses, releases) then none else some p.name

#eval expectNone "assignments that dispose of the old value otherwise" disposedOtherwise
#guard releaseWalk cells "u64" (u 1) == []

/-! ## Self-tail calls [FN-10] -/

/-- A callee whose parameters are a flag, a box, a reference and a box, and
which calls itself once with the two boxes changed over. The first case
changes the code of the call, the second that of its transfer. -/
def boxesChangedOver (transfer : Bool) : Probe where
  name := if transfer then "a transfer of two boxes around a reference" else "a self-tail call of two boxes around a reference"
  pt := (1, if transfer then 2 else 1)
  low := { prog := [{
      locals := [("x", "u64", .own), ("a0", "Box<u64>", .own), ("b0", "Box<u64>", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 5))), .init "a0" (.leaf (lit (boxed (u 1)))),
          .init "b0" (.leaf (lit (boxed (u 2))))] [1],
        nd [.call 1 [.own (lit (bool true)), .own (mv (B "a0")), .ref (B "x"), .own (mv (B "b0"))] [] [] false] [2],
        nd [.scopeExit [["x", "a0", "b0"]]] [3],
        nd [retStatus 0] []] },
    { params := [("more", "bool", .own), ("a", "Box<u64>", .own), ("p", "u64", .ref), ("b", "Box<u64>", .own)],
      row := [rowReads "p"],
      nodes := [
        nd [.branch (B "more")] [1, 3],
        nd [.call 1 [.own (lit (bool false)), .own (mv (B "b")), .ref (via "p"), .own (mv (B "a"))] [] [] true,
          .scopeExit [["more", "a", "p", "b"]]] [2],
        nd [.transfer 1 4] [],
        nd [.scopeExit [["more", "a", "p", "b"]]] [4],
        nd [retUnit] []] }] }
  -- The call writes the flag, `b`, the reference and `a`; the transfer the
  -- same, and the binding of the reference's entry target before the last.
  wrong := [crossed (boxed (u 1)) (boxed (u 2)), writes 0 (bool true), writes 1 (boxed (u 9)),
    writes (if transfer then 4 else 3) (boxed (u 9))]

/-! ## Places a read may name

Each program copies a value out of a kind of place no other read of an own
binding reaches. What the read finds is of the place's type, so no step is
refused. -/

/-- A named constant read whole and at a field, and at a field through a
reference to it. -/
def readsConstant : Probe where
  name := "reads of a named constant"
  low := {
    prog := [{
      consts := [("C", "Pair")],
      locals := [("x", "Pair", .own), ("y", "u64", .own), ("z", "u64", .own), ("r", "Pair", .ref)],
      nodes := [
        nd [.formRef "r" ⟨.constant "C", []⟩] [1],
        nd [.init "x" (.leaf (bare ⟨.constant "C", []⟩)), .init "y" (.leaf (bare ⟨.constant "C", [.field 1]⟩)),
          .init "z" (.leaf (bare (via "r" [.field 0]))), .scopeExit []] [2],
        nd [.scopeExit [["x", "y", "z", "r"]]] [3],
        nd [retStatus 0] []] }],
    consts := [("C", strct [u 1, u 2])] }

/-- An enum's payload read through a reference to the enum. -/
def readsPayload : Probe where
  name := "a read of a payload through a reference"
  low := {
    prog := [{
      locals := [("e", "Either", .own), ("r", "Either", .ref), ("x", "u64", .own)],
      nodes := [
        nd [.init "e" (.leaf (lit eitherWord)), .formRef "r" (B "e")] [1],
        nd [.init "x" (.leaf (bare (via "r" [.payload 1 0]))), .scopeExit []] [2],
        nd [.scopeExit [["e", "r", "x"]]] [3],
        nd [retStatus 0] []] }],
    facts := [(0, .variant (B "e") 1), (0, .variant (via "r") 1)] }

/-- An element read through a page, and an element of a range read through a
reference to the range. -/
def readsSelected : Probe where
  name := "reads through a page and a range"
  low := {
    prog := [{
      locals := [("w", "Paged<u64>", .own), ("s", "Slots<u64>", .own), ("r", "Range<u64>", .ref),
        ("x", "u64", .own), ("y", "u64", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (full [u 7]))), .init "s" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.formRange "r" (B "s") 1 2] [2],
        nd [.init "x" (.leaf (bare (at_ "w" [.page "Paged<u64>" 0, .index "Range<u64>" 0]))),
          .init "y" (.leaf (bare (via "r" [.index "Range<u64>" 0]))), .scopeExit []] [3],
        nd [.scopeExit [["w", "s", "r", "x", "y"]]] [4],
        nd [retStatus 0] []] }],
    facts := [(0, .le 1 2), (0, .leLen 2 (B "s")), (0, .ltLen 0 (via "r")), (0, .ltPageCount "Paged<u64>" 0 (B "w"))] }

/-- A field of an object's state read through its statement's binding, and the
length of a window in a field. -/
def readsState : Probe where
  name := "reads of a state's field and of a length"
  pt := (0, 2)
  low := { prog := [{
    locals := [("h", "Shared<Outer>", .own), ("s", "Shelf", .own), ("v", "Outer", .ref), ("x", "u64", .own),
      ("n", "u64", .own)],
    nodes := [
      nd [.init "s" (.agg false 0 [lit (full [u 1, u 2])]), .share "h" (.leaf (lit (outer 1 2))) "Outer"] [1],
      nd [.atomicBegin "v" (B "h") []] [2],
      nd [.init "x" (.leaf (bare (via "v" [.field 0, .field 0]))),
        .init "n" (.leaf (bare (at_ "s" [.field 0, .measure Layout.len]))), .scopeExit []] [3],
      nd [.atomicEnd "v"] [4],
      nd [.scopeExit [["v"]]] [5],
      nd [.scopeExit [["h", "s", "x", "n"]]] [6],
      nd [retStatus 0] []] }] }

def writers : List Probe :=
  [oneSlotTwice, exchangedTwice, exchangedFields, exchangedState, twoTakes, takenThenAssigned, displacedTwice,
    displacedInRing, displacedCopy, reinitialized, boundAndCovered, selectedField, boxesChangedOver false, boxesChangedOver true]

def readers : List Probe := [readsConstant, readsPayload, readsSelected, readsState]

#eval expectNone "code that writes what its node says and is refused" (faithfulRefused writers)
#eval expectNone "code that writes another value and is not refused for it" (wrongAdmitted writers)
#eval expectNone "reads of a typed place that are refused" (faithfulRefused readers)

end WrittenValues
