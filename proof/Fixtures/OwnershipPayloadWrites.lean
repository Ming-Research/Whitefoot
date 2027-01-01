import Fixtures.OwnershipTargets

/-!
# A callee's writes and the references its caller holds

The payloads of two variants share a machine place. In `otherArm` the caller
holds `r = &e.0[0]` while `e` is `Either`'s first variant and calls `f(&e)`,
whose row writes the second variant's word. The write is primitive, so REF-2
keeps `r`, and `f` writes only after a test of the variant. The place the row
selects, which reads no tag, is a strict ancestor of the element `r` names.
So the clause for waiting frames protects a reference from the structural
writes of the frame above alone (`waitsHeld`), and `RowCallApart` compares
those alone. A structural write must lie under a structural entry of the row
(`structuralWritesCovered`), which carries the protection down the stack.
A write to the state of an object is allowed to a waiting frame that has the
object open, and otherwise only under that frame's own row (`coverHeld`).
-/

namespace OwnershipPayloadWrites

open Kernel OwnFixture OwnCounter

/-- `f`'s row is `row`; it writes the second variant's word where `writes`. -/
def heldOtherArm (row : List RowEntry) (ws : List (RPlace T)) (writes : Bool) : Lowered :=
  { prog := [{
      locals := [("e", "Either", .own), ("r", "u8", .ref)],
      nodes := [
        nd [.init "e" (.leaf (lit eitherWindow))] [1],
        nd [.formRef "r" (at_ "e" [.payload 0 0, .index "Slots<u8>" 0])] [2],
        nd [.call 1 [.ref (B "e")] ws [] false] [3],
        nd [.read (via "r")] [4],
        nd [.scopeExit [["e", "r"]]] [5],
        nd [retStatus 0] []] },
    { params := [("p", "Either", .ref)], row,
      nodes := [
        nd [.test (via "p") 1] [1, 2],
        nd (if writes then [.assign (via "p" [.payload 1 0]) (.leaf (lit (u 9))), .scopeExit []] else []) [2],
        nd [retUnit] []] }],
    nodeFacts := [((0, 1), .variant (B "e") 0), ((1, 1), .variant (via "p") 1),
      ((1, 1), .variant ⟨.refParam "p", []⟩ 1)] }

def otherArm : Lowered :=
  heldOtherArm [rowReads "p", rowWrites "p" [.payload 1 0]] [at_ "e" [.payload 1 0]] true

/-- Whether a program meets the premises, runs to status 0 with each step
realizing its node, and no frame or statement check finds anything. -/
def clean (L : Lowered) : Bool :=
  let r := checkRun L
  premisesHold L && r.exit == some 0 && r.findings.isEmpty

#guard clean otherArm

/-- At `main`'s call: whether `r` stays valid, whether the written type is
primitive, how many places the row's write selects, and whether none of them
is a proper prefix of the place `r` holds. -/
def callProjection (L : Lowered) : Option (Bool × Bool × Nat × Bool) := do
  let (_, f, .ok store _ (.call _ bindings _ _)) ← stepAt L (0, 2) | none
  let b ← L.prog[0]?
  let cb ← L.prog[1]?
  let some out ← (analyzeBody cells (L.pr 0) b).pass.outs[2]? | none
  let h ← out.holders.find? (·.name == "r")
  let held ← store.root? (.binding f.act "r")
  let (_, v) ← bindings.find? (·.1 == "p")
  let r ← cb.row.find? (·.cat == .writes)
  let qs := heldRowPlaces r.path (some v)
  return (h.invalid.isNone, !b.structural cells (r.path.subst (B "e")), qs.length,
    qs.all fun q => (held.targets.getD []).all fun y => !machineRel.properPrefix q y)

-- `RowCallApart`'s conclusion is false of a primitive write.
#eval expectEq "the word's place above the element" (callProjection otherArm) (some (true, true, 1, false))

/- A row with a step its parameter's type does not have, which would count as
structural, is no typed call's. -/
#eval expectEq "a row step without a type"
  (premisesMissed (heldOtherArm [rowReads "p", rowWrites "p" [.measure 0]] [at_ "e" [.measure 0]] false))
  ["callsTyped"]

/-! ## A nested call -/

/-- `f` passes the word to `g`, which writes its whole parameter. `main`
holds `r`, at `held`, while `e` is `value`. -/
def nested (value : Owned) (variant : Nat) (ty : T) (held : List (StepR T)) : Lowered :=
  { prog := [{
      locals := [("e", "Either", .own), ("r", ty, .ref)],
      nodes := [
        nd [.init "e" (.leaf (lit value))] [1],
        nd [.formRef "r" (at_ "e" held)] [2],
        nd [.call 1 [.ref (B "e")] [at_ "e" [.payload 1 0]] [] false] [3],
        nd [.read (via "r")] [4],
        nd [.scopeExit [["e", "r"]]] [5],
        nd [retStatus 0] []] },
    { params := [("p", "Either", .ref)], row := [rowReads "p", rowWrites "p" [.payload 1 0]],
      nodes := [
        nd [.test (via "p") 1] [1, 2],
        nd [.call 2 [.ref (via "p" [.payload 1 0])] [via "p" [.payload 1 0]] [] false] [2],
        nd [retUnit] []] },
    { params := [("q", "u64", .ref)], row := [rowWrites "q"],
      nodes := [
        nd [.assign (via "q") (.leaf (lit (u 9))), .scopeExit []] [1],
        nd [retUnit] []] }],
    nodeFacts := [((0, 1), .variant (B "e") variant), ((1, 1), .variant (via "p") 1),
      ((1, 1), .variant ⟨.refParam "p", []⟩ 1)] }

/- With the word current all three functions run, and `g`'s write lands on
the place `r` names. With the window current `f` does not call `g`. -/
#guard clean (nested eitherWord 1 "u64" [.payload 1 0])
#guard (stepAt (nested eitherWord 1 "u64" [.payload 1 0]) (2, 0)).isSome
#guard clean (nested eitherWindow 0 "u8" [.payload 0 0, .index "Slots<u8>" 0])

/-! ## What the clause refuses -/

/-- The clause between the running frame, at the first step at `pt`, and the
frame that waits on it, in the machine's store after `edit`. -/
def topWaits (tc : TypeCells T) (L : Lowered) (pt : Pt) (edit : ActId → Store → Store) : Option Bool := do
  let (m, _, _) ← stepAt L pt
  let st ← m.strands.head?
  let above :: g :: _ := st.frames | none
  return waitsHeld tc L.prog L.pr (edit g.act m.store) g.point.1 g.point.2 g.act above.point.1 above.act
    above.dests

/-- `f(&x)`, whose row writes the whole `Pair`, while `r` names a part of `y`. -/
def besideHeld : Lowered :=
  { prog := [{
      locals := [("x", "Pair", .own), ("y", "Pair", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "x" (.agg false 0 [lit (u 1), lit (u 2)]), .init "y" (.agg false 0 [lit (u 3), lit (u 4)])] [1],
        nd [.formRef "r" (at_ "y" [.field 0])] [2],
        nd [.call 1 [.ref (B "x")] [B "x"] [] false] [3],
        nd [.read (via "r")] [4],
        nd [.scopeExit [["x", "y", "r"]]] [5],
        nd [retStatus 0] []] },
    { params := [("p", "Pair", .ref)], row := [rowWrites "p"],
      nodes := [
        nd [.assign (via "p" [.field 0]) (.leaf (lit (u 5))), .scopeExit []] [1],
        nd [retUnit] []] }] }

/-- `r` rewritten to select `path` below `x`. -/
def heldBelow (path : Path) (act : ActId) (s : Store) : Store :=
  s.setRoot (.binding act "r") (some (.ref ⟨.binding act "x", path⟩))

#guard clean besideHeld

/- A structural write that is a proper prefix of what `r` selects breaks the
clause, and one that hits the selected place does not. In `heldAtWrite` the
write to `x.0` is primitive, and the clause asks nothing of a selection below
it. -/
#eval expectEq "a structural write above a held selection"
  ([[], [0]].map fun path => topWaits cells besideHeld (1, 0) (heldBelow path)) [some true, some false]
#eval expectEq "a primitive write above a held selection"
  ([[0], [0, 0]].map fun path => topWaits cells heldAtWrite.low (1, 0) (heldBelow path)) [some true, some true]

/-- Cells in which the primitive `u64` lists fields of two struct types, the
second with copy, and of a window. -/
def partedCells : TypeCells T :=
  { selectionCells 0 false with fields := fun t => if t == "u64" then ["Inner", "Pair", "Slots<u8>"] else cells.fields t }

example : LawfulCells partedCells := by
  refine ⟨?_, ?_, fun _ _ => rfl, fun _ _ => rfl, ?_, fun _ _ => ⟨rfl, rfl⟩, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  · intro t _ h c n _ i k _ _ he
    exact he
  · intro t _ h c
    exact ⟨fun _ hi => hi, fun _ _ _ _ he => he⟩
  · intro t h
    cases h

/-- `g(&x)`, whose row writes its word, calls `h`, whose row writes a field
of it. -/
def primitiveField : Lowered :=
  { prog := [
      { locals := [("x", "u64", .own)],
        nodes := [
          nd [.init "x" (.leaf (lit (u 1)))] [1],
          nd [.call 1 [.ref (B "x")] [B "x"] [] false] [2],
          nd [.scopeExit [["x"]]] [3],
          nd [retStatus 0] []] },
      { params := [("p", "u64", .ref)], row := [rowWrites "p"],
        nodes := [
          nd [.call 2 [.ref (via "p")] [via "p" [.field 0]] [] false] [1],
          nd [retUnit] []] },
      { params := [("q", "u64", .ref)], row := [rowWrites "q" [.field 0]],
        nodes := [nd [retUnit] []] }] }

/- `h`'s structural write lies under `g`'s primitive entry alone. Without the
check on structural writes the program meets every premise; with it, it
misses `rowsCover` alone. While `h` runs, the clause fails at `g` though the
rows cover every write. -/
#guard judgedPremisesHold primitiveField partedCells
#eval expectEq "a field below a primitive entry"
  (((dischargedPremises primitiveField partedCells).filter (!·.2)).map (·.1),
   structuralWritesCovered partedCells primitiveField.pr primitiveField.prog,
   topWaits partedCells primitiveField (2, 0) (fun _ s => s))
  (["rowsCover"], false, some false)
#guard (match stepAt primitiveField (2, 0), primitiveField.prog[1]?, primitiveField.prog[2]? with
  | some (m, _, _), some bg, some bh =>
    match m.strands.head?.map (·.frames) with
    | some (h :: g :: _) =>
      (writeEntryPlaces m.store bh h.act).all (coverHeld g.act false (writeEntryPlaces m.store bg g.act))
    | _ => false
  | _, _, _ => false)

/-- `main` calls a function that writes a word and a field of it, and the call
records both. Where the call goes through a formal, `formal` is its index. -/
def recordedWord (formal : Option Nat) : Lowered :=
  { prog := [
      { locals := [("x", "u64", .own)],
        nodes := [
          nd [.init "x" (.leaf (lit (u 1)))] [1],
          { nd [.call 1 [.ref (B "x")] [B "x", at_ "x" [.field 0]] [] false] [2] with formalRow := formal },
          nd [.scopeExit [["x"]]] [3],
          nd [retStatus 0] []] },
      { params := [("q", "u64", .ref)], row := [rowWrites "q", rowWrites "q" [.field 0]],
        nodes := [nd [retUnit] []] }] }

/- A primitive path recorded above a structural write matters only through a
formal, whose row can stop above what the function entered writes. A direct
call records that function's own writes. Both calls record both writes. -/
#eval expectEq "a primitive path recorded above a field"
  ([none, some 1].map fun formal =>
    let L := recordedWord formal
    (structuralWritesCovered partedCells L.pr L.prog, writesFromRows L.prog))
  [(true, true), (false, true)]

/-- A function whose row writes the word `p` names and whose first node makes
event `e`. The other function, of no row, is what an update calls. -/
def wordRow (e : Ev T) : Lowered :=
  { prog := [
      { params := [("p", "u64", .ref)], row := [rowWrites "p"],
        nodes := [nd [e, .scopeExit []] [1], nd [retUnit] []] },
      { nodes := [nd [retUnit] []] }] }

/-- `partedCells` with `u64` not primitive, so the entry at it is structural. -/
def looseCells : TypeCells T :=
  { partedCells with primitive := fun t => t != "u64" && partedCells.primitive t }

/-- Whether an event of `wordRow` writes or consumes a structural place in an
access of its own. -/
def structuralAccess (e : Ev T) : Bool :=
  !programEvsAll partedCells (wordRow e).pr (wordRow e).prog fun _ b c st e =>
    (evAccesses oneRead c st 0 e).all fun acc => acc.kind == .read || !acc.place.any (b.structural partedCells)

/- The check also reads a node's own write, an update's target and the window
of an end take. The update's target has a type with copy, so the event only
reads it (`targetConsumed`), and the take consumes a byte and writes the
length, both primitive, so for these two the check of the node's own writes
finds nothing. Each field lies under the primitive entry alone and is refused; once the entry is
structural all of `rowsCover` holds, so nothing else of it refuses the
program. -/
#eval expectEq "a node's own write, an update's target and a take's window below a primitive entry"
  ([.assign (via "p" [.field 0]) (.leaf (lit (u 9))), .update (via "p" [.field 1]) 1 [] [],
    .pop (via "p" [.field 2]) "y"].map fun e =>
    (structuralAccess e, structuralWritesCovered partedCells (wordRow e).pr (wordRow e).prog,
     rowsCover looseCells (wordRow e).pr (wordRow e).prog))
  [(true, false, true), (false, false, true), (false, false, true)]

/-! ## The state of an opened object -/

/-- `main` opens an object and passes a part of its state to `f`, which
passes the word in it to `g`. `g` writes the word while both wait. -/
def openedBelow : Lowered :=
  { prog := [{
      locals := [("h", "Shared<Outer>", .own), ("v", "Outer", .ref)],
      nodes := [
        nd [.share "h" (.leaf (lit (strct [strct [u 1], u 2]))) "Outer"] [1],
        nd [.atomicBegin "v" (B "h") {}] [2],
        nd [.call 1 [.ref (via "v" [.field 0])] [via "v" [.field 0]] [] false] [3],
        nd [.atomicEnd "v"] [4],
        nd [.scopeExit [["v"]]] [5],
        nd [.scopeExit [["h"]]] [6],
        nd [retStatus 0] []] },
    { params := [("p", "Inner", .ref)], row := [rowWrites "p"],
      nodes := [
        nd [.call 2 [.ref (via "p" [.field 0])] [via "p" [.field 0]] [] false] [1],
        nd [retUnit] []] },
    { params := [("q", "u64", .ref)], row := [rowWrites "q"],
      nodes := [
        nd [.assign (via "q") (.leaf (lit (u 9))), .scopeExit []] [1],
        nd [retUnit] []] }] }

/-- While `g` runs, in the store after `edit` for its activation: the root its
row's write is in, and the clause between each frame and the one that waits
on it, from the top of the stack. -/
def openedWaits (edit : ActId → Store → Store) : Option (Bool × List Bool) := do
  let (m, f, _) ← stepAt openedBelow (2, 0)
  let st ← m.strands.head?
  let b ← openedBelow.prog[2]?
  let s := edit f.act m.store
  let inState := (writeEntryPlaces s b f.act).map fun q => match q.root with
    | .state _ => true
    | _ => false
  return (inState == [true], (st.frames.zip (st.frames.drop 1)).map fun (above, g) =>
    waitsHeld cells openedBelow.prog openedBelow.pr s g.point.1 g.point.2 g.act above.point.1 above.act
      above.dests)

/-- `g`'s entry target moved to the word beside the part `f`'s row writes. -/
def besidePart (act : ActId) (s : Store) : Store :=
  match s.root? (.binding act (entryName "q")) with
  | some (.ref q) => s.setRoot (.binding act (entryName "q")) (some (.ref ⟨q.root, [1]⟩))
  | _ => s

#guard clean openedBelow

/- `f` has no statement open, so what `g` writes in the state must lie under
`f`'s own row, and the word beside it does not. `main` has the object open,
so `f`'s write needs no row of `main`'s. -/
#eval expectEq "a write to an opened object's state two calls down"
  [openedWaits fun _ s => s, openedWaits besidePart]
  [some (true, [true, true]), some (true, [false, true])]

/-- `main` opens an object and updates a part of its state in place. The
update takes that part and passes its callee the word beside it, which the
callee writes while `main` waits with the statement open. -/
def openedUpdate : Lowered :=
  { prog := [{
      locals := [("h", "Shared<Outer>", .own), ("v", "Outer", .ref)],
      nodes := [
        nd [.share "h" (.leaf (lit (strct [strct [u 1], u 2]))) "Outer"] [1],
        nd [.atomicBegin "v" (B "h") {}] [2],
        nd [.update (via "v" [.field 0]) 1 [.ref (via "v" [.field 1])] [via "v" [.field 1]]] [3],
        nd [.atomicEnd "v"] [4],
        nd [.scopeExit [["v"]]] [5],
        nd [.scopeExit [["h"]]] [6],
        nd [retStatus 0] []] },
    { params := [("old", "Inner", .own), ("q", "u64", .ref)], row := [rowWrites "q"], results := ["Inner"],
      nodes := [
        nd [.assign (via "q") (.leaf (lit (u 9))), .scopeExit []] [1],
        nd [.ret [.leaf (mv (B "old"))] none] []] }] }

/-- While the update's callee runs, with its entry target moved to `part` of
the state where one is given: whether its row's write and the place its
result goes to are both in the state, and the clause between it and
`main`. -/
def updateWaits (part : Option Path) : Option (Bool × Bool) := do
  let (m, f, _) ← stepAt openedUpdate (1, 0)
  let st ← m.strands.head?
  let above :: g :: _ := st.frames | none
  let b ← openedUpdate.prog[1]?
  let s := match part, m.store.root? (.binding f.act (entryName "q")) with
    | some path, some (.ref q) => m.store.setRoot (.binding f.act (entryName "q")) (some (.ref ⟨q.root, path⟩))
    | _, _ => m.store
  let inState := (writeEntryPlaces s b f.act ++ above.dests).map fun q => match q.root with
    | .state _ => true
    | _ => false
  return (inState == [true, true],
    waitsHeld cells openedUpdate.prog openedUpdate.pr s g.point.1 g.point.2 g.act above.point.1 above.act
      above.dests)

#guard clean openedUpdate

/- `main` has the object open, so the write needs no row of its own. It must
still miss the place the update took: a callee that writes there, or in it,
would write where the result goes. -/
#eval expectEq "a write beside the part of an opened state an update took"
  [updateWaits none, updateWaits (some [1]), updateWaits (some [0]), updateWaits (some [0, 0])]
  [some (true, true), some (true, true), some (true, false), some (true, false)]

end OwnershipPayloadWrites
