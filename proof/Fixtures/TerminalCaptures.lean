import Fixtures.OwnershipCounterexamples
import Whitefoot.OwnProofs.CaptureTerminal
import Whitefoot.CallProof.ExecutionEnd

/-! A final row may change a binding without changing the point of its frame. -/

namespace TerminalCaptures

open Kernel OwnFixture OwnCounter

def rebind : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own), ("y", "u64", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1))), .init "y" (.leaf (lit (u 2)))] [1],
        nd [.formRef "r" (B "x")] [2],
        nd [.formRef "r" (B "y"), .ret [] none] []] }] }

private def lastRow : Option Bool := do
  let m ← stepBy rebind {} (Machine.start rebind) []
  let m ← stepBy rebind {} m []
  let (_, f) ← rootFrame m
  let (c, a, node) ← nodeAt? cells rebind.prog rebind.pr 0 2
  let [r] := a.holders | none
  let n ← stepBy rebind {} m []
  let (_, g) ← rootFrame n
  let v := valOf [] f.act
  return nodeFormed c a node.evs && (reboundAt c.body 2).isEmpty &&
    f.point == (0, 2) && g.point == f.point && g.act == f.act && n.ended.isSome &&
    r.name == "r" && r.invalid.isNone && holderSelected cells v m.store f.act r &&
    n.store.root? (.binding g.act "r") == some (.ref (Place.binding g.act "y")) &&
    !holderSelected cells v n.store g.act r

#guard lastRow == some true

-- The capture obligation outside a head still holds in the changed store.
example (b : Body T) (a : AState T) (v : Valuation) (s : Store) (rt : Root → Option T) (act : ActId) :
    CapturesCarried cells [] a v v s act ∧ HeaderLayouts cells b [] a v s rt act :=
  CaptureArrival.fixed_captures cells b a v s rt act

example (m : Machine Pt) (ended : m.ended ≠ none) (src : StepSource) :
    Kernel.stepAt rebind {} m src = none :=
  ExecutionEnd.final (Option.isSome_iff_ne_none.mpr ended) src

end TerminalCaptures
