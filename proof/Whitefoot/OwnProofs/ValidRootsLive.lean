import Whitefoot.OwnProofs.LiveTargets

/-! # Live roots of valid references within a node [REF-1, REF-2, OWN-17] -/

namespace Kernel

/-- A call can use a reference formed earlier in the same node. At every
split of the node's events, each own-mode root of a valid reference is
live in the state left by the prefix, including the empty and full prefixes. -/
def ValidRootsLiveAfterPrefix : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (fn j : Nat) (b : Body Ty)
    (node : Node Ty) (a : AState Ty) (pre post : List (Ev Ty)),
    accepted R.tc R.pr R.prog = true → programFormed R.tc R.pr R.prog = true → R.prog[fn]? = some b →
    b.nodes[j]? = some node → R.stateAt fn j = some a → node.evs = pre ++ post →
    let st := pre.foldl (fun s e => (evStep (ctxAt R.tc (R.pr fn) b j) s e).1) a
    ∀ h ∈ st.holders, h.invalid = none → ∀ l ∈ h.targets, ∀ x, l.root = .binding x →
      b.isOwn x = true → x ∈ st.live

end Kernel
