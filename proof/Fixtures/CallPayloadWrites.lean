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

#eval expectEq "a payload write of another variant keeps the held element" (summary otherArm) "kept"
#eval expectEq "an untyped row step keeps the held element" (summary untypedStep) "kept"

end CallPayloadWrites
