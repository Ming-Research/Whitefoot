import Whitefoot.OwnProofs.RowFound

/-!
# A row keeps the types of the handles it moves

A row of a machine whose handles name objects of a list at their types leaves
a store of which the same holds, and hands its control only handles of the
list, at their types.
-/

namespace Kernel
namespace HandleTypes

open HandleMoves

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {store : Store} {evs : List RowEvent} {ctl : Control P} {H : List (ObjId × Ty)}

/-- The store a row leaves and the values its control carries hold only
handles of the list, at their types. -/
theorem row_typed (rows : RowsKeepHandleTypes R) (plain : literalsWithoutHandles R.prog = true) (reach : R.Reached m)
    (run : R.AgreedRun m) (registry : Registry m) (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t')
    (typed : Typed R H m) (running : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok store evs ctl) :
    (∀ r t, TypedRoot R H m.strands r t → Good R.tc H store r t) ∧
      ∀ fn j b node e, R.nodeOf f.point = some (fn, j) → R.prog[fn]? = some b → b.nodes[j]? = some node →
        node.evs.getLast? = some e → ∀ p ∈ carried R.tc R.prog b e ctl, p ∈ H := by
  sorry

end HandleTypes
end Kernel
