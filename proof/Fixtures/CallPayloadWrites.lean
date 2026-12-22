import Fixtures.OwnershipTargets

/-!
# A callee's write below a payload of another variant

The caller holds `r = &e.0[0]` while `e` is `Either`'s first variant and calls
`f(&e)`, whose row writes the second variant's word. The write is primitive,
so REF-2 keeps `r` [REF-2], and `f` writes only after a test of the variant.
The word and the window share a machine place, which a projection of the row
that reads no tag selects as a strict ancestor of the element `r` names.
-/

namespace CallPayloadWrites

open Kernel OwnFixture OwnCounter

/-- `f`'s row is `row`; it writes the second variant's word where `writes`. -/
def heldOtherArm (row : List RowEntry) (ws : List (RPlace T)) (writes : Bool) : Lowered :=
  { prog := [{
      locals := [("e", "Either", .own), ("r", "u8", .ref)],
      nodes := [
        nd [.init "e" (.leaf (lit eitherWindow))] [1],
        nd [.formRef "r" (at_ "e" [.payload 0 0, .index "Slots<u8>" 0])] [2],
        nd [.call 1 [.ref (B "e")] ws none false] [3],
        nd [.read (via "r")] [4],
        nd [.scopeExit [["e", "r"]]] [5],
        nd [retStatus 0] []] },
    { params := [("p", "Either", .ref)], row,
      nodes := [
        nd [.test (via "p") 1] [1, 2],
        nd (if writes then [.assign (via "p" [.payload 1 0]) (.leaf (lit (u 9)))] else []) [2],
        nd [retUnit] []] }],
    nodeFacts := [((0, 1), .variant (B "e") 0), ((1, 1), .variant (via "p") 1)] }

def otherArm : Lowered :=
  heldOtherArm [rowReads "p", rowWrites "p" [.payload 1 0]] [at_ "e" [.payload 1 0]] true

/-- A row with a step its parameter's type does not have. -/
def untypedStep : Lowered :=
  heldOtherArm [rowReads "p", rowWrites "p" [.measure 0]] [at_ "e" [.measure 0]] false

/-- At the call: whether `r` stays valid, whether the written type is
primitive, what the row's writes select in the call's store, what `r` holds,
and whether every write keeps `r`'s targets, as `RowCallApart` concludes. -/
def callProjection (L : Lowered) : Option (Bool × Bool × Nat × Bool) := do
  let (_, f, .ok store _ (.call _ bindings _ _)) ← stepAt L (0, 2) | none
  let b ← L.prog[0]?
  let cb ← L.prog[1]?
  let some out ← (analyzeBody cells (L.pr 0) b).pass.outs[2]? | none
  let h ← out.holders.find? (·.name == "r")
  let held ← store.root? (.binding f.act "r")
  let (_, v) ← bindings.find? (·.1 == "p")
  let r ← cb.row.find? (·.cat == .writes)
  let prim := ((b.placeTy cells (r.path.subst (B "e"))).map cells.primitive).getD false
  let qs := heldRowPlaces r.path (some v)
  return (h.invalid.isNone, prim, qs.length,
    qs.all fun q => (held.targets.getD []).all fun y => !machineRel.properPrefix q y)

def summary (L : Lowered) : String :=
  let r := checkRun L
  s!"judged {judgedPremisesHold L}; missed {premisesMissed L}; untyped {untypedEvents L}; " ++
    s!"findings {r.findings}; exit {r.exit}; rejected {rejectionsOf L}; projection {callProjection L}"

/-- A body with only the `writes` entries whose path's declared type is not
primitive: the writes for which REF-2 asks the ancestor question. -/
def structuralRow (b : Body T) : Body T :=
  { b with row := b.row.filter fun e =>
      e.cat == .writes && !((b.placeTy cells e.path.place).map cells.primitive).getD false }

/-- At each pair of a waiting frame and the frame above it: every write is
covered; each structural write is covered by a structural write of the waiting
frame and protects its references. Gives the breaches and the number of
structural and of all writes compared. -/
def splitChecks (L : Lowered) (m : Machine Pt) : List String :=
  m.strands.flatMap fun st => (st.frames.zip (st.frames.drop 1)).flatMap fun (above, g) =>
    match L.prog[g.point.1]?, L.prog[above.point.1]? with
    | some bg, some ba =>
      match ((analyzeBody cells (L.pr g.point.1) bg).pass.ins[g.point.2]?).bind id with
      | some a =>
        let all := writeEntryPlaces m.store ba above.act
        let wide := writeEntryPlaces m.store (structuralRow ba) above.act
        let refs := waitingRefs m.store a g.act
        (if all.all (coverHeld g.act (writeEntryPlaces m.store bg g.act)) then [] else ["cover"]) ++
        (if wide.all (coverHeld g.act (writeEntryPlaces m.store (structuralRow bg) g.act)) then [] else ["structural cover"]) ++
        (if wide.all (protectHeld refs) then [] else ["protect"]) ++
        (if all.all (protectHeld refs) then [] else ["old protect"]) ++
        (if wide.isEmpty then [] else ["structural seen"]) ++ (if all.isEmpty then [] else ["write seen"])
      | none => ["no state"]
    | _, _ => ["no body"]

/-- `f` delegates its write to `g`, which writes its whole parameter, a word. -/
def nested : Lowered :=
  let base := otherArm
  { base with
    prog := (base.prog.take 1) ++ [
      { params := [("p", "Either", .ref)], row := [rowReads "p", rowWrites "p" [.payload 1 0]],
        nodes := [
          nd [.test (via "p") 1] [1, 2],
          nd [.call 2 [.ref (via "p" [.payload 1 0])] [via "p" [.payload 1 0]] none false] [2],
          nd [retUnit] []] },
      { params := [("q", "u64", .ref)], row := [rowWrites "q"],
        nodes := [nd [.assign (via "q") (.leaf (lit (u 9)))] [1], nd [retUnit] []] }] }

/-- The nested calls with the word's variant current, so all three run. -/
def nestedWord : Lowered :=
  { prog := { locals := [("e", "Either", .own), ("r", "u64", .ref)],
              nodes := [
                nd [.init "e" (.leaf (lit eitherWord))] [1],
                nd [.formRef "r" (at_ "e" [.payload 1 0])] [2],
                nd [.call 1 [.ref (B "e")] [at_ "e" [.payload 1 0]] none false] [3],
                nd [.read (via "r")] [4],
                nd [.scopeExit [["e", "r"]]] [5],
                nd [retStatus 0] []] } :: nested.prog.drop 1,
    nodeFacts := [((0, 1), .variant (B "e") 1), ((1, 1), .variant (via "p") 1)] }

def tally (L : Lowered) : List (String × Nat) :=
  let fs := findingsRun splitChecks L 400 (Machine.start L) []
  ["cover", "structural cover", "protect", "old protect", "no state", "no body", "structural seen", "write seen"].map
    fun k => (k, fs.count k)

def total (ls : List Lowered) : List (String × Nat) :=
  (ls.map tally).foldl (fun acc t => if acc.isEmpty then t else (acc.zip t).map fun (x, y) => (x.1, x.2 + y.2)) []

/-- Whether a structural written path lies, wherever it may resolve, under a
structural `writes` entry: the callee's substituted writes and the accesses a
node makes itself. -/
def structuralUnder (tc : TypeCells T) (L : Lowered) : Bool :=
  programEvsAll tc L.pr L.prog fun _ b c st e =>
    let structural := fun (p : RPlace T) => !((b.placeTy tc p).map tc.primitive).getD false
    let row := b.row.filter fun e => e.cat == .writes && structural e.path.place
    let under := fun (ls : List (Loc T)) => ls.all (underRow tc c.proves row true)
    (evAccesses c st 0 e).all (fun a =>
      a.kind == .read || (a.place.map fun p => !structural p || under a.locs).getD true) &&
    (match e.calledRow L.prog with
     | some (sub, _) => sub.all fun (_, k, p) => k != .writes || !structural p || under (resolve st p)
     | none => true)

/-- Cells in which a primitive lists a field of a struct type. -/
def partedCells : TypeCells T :=
  { cells with fields := fun t => if t == "u64" then ["Inner"] else cells.fields t }

/-- `g(&x)`, whose row writes its word, calls `h`, whose row writes a field of it. -/
def primitiveField : Lowered :=
  { prog := [
      { locals := [("x", "u64", .own)],
        nodes := [
          nd [.init "x" (.leaf (lit (u 1)))] [1],
          nd [.call 1 [.ref (B "x")] [B "x"] none false] [2],
          nd [.scopeExit [["x"]]] [3],
          nd [retStatus 0] []] },
      { params := [("p", "u64", .ref)], row := [rowWrites "p"],
        nodes := [
          nd [.call 2 [.ref (via "p")] [via "p" [.field 0]] none false] [1],
          nd [retUnit] []] },
      { params := [("q", "u64", .ref)], row := [rowWrites "q" [.field 0]],
        nodes := [nd [retUnit] []] }] }

def premisesUnder (tc : TypeCells T) (L : Lowered) : List (String × Bool) :=
  ("judged", judgedPremisesHold L tc) :: dischargedPremises L tc

#eval expectEq "parted primitive" (premisesUnder partedCells primitiveField,
  (checkRun primitiveField 400 partedCells).findings, structuralUnder partedCells primitiveField) ([], [], true)
#eval expectEq "structural under" (structuralUnder cells otherArm,
  (labeled.filter fun x => x.2.kind == "accept" && !structuralUnder cells x.2.low).map (·.1),
  (labeled.filter fun x => x.2.kind == "accept").length,
  [delegatePair.low, unreachedBelow, heldAtWrite.low, armThenRead eitherWindow, updateWhole, emptyWindows].map (structuralUnder cells)) (false, [], 0, [])
#eval expectEq "nested reasons" (([nested, nestedWord].map fun L =>
  (checkOwnership cells L.pr L.prog).map fun r => (r.rule, r.payload))) []

end CallPayloadWrites
