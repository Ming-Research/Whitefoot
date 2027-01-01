module

public import Whitefoot.StuckOwners

/-!
# What a reader's own reasons and instances are

`ReaderTexts` is a premise of many proofs about rows. It is stated apart from
`RowReasons.lean`, which proves what each row gives.
-/

@[expose] public section

namespace Kernel

/-- A call node of the function `caller` has the callee of a call marked `spawn`
that a statement of the function holds of its own. -/
def StartWritten (src : Source) (caller : String) (n : Tree) : Prop :=
  ∃ f ∈ src.fns, f.name = caller ∧ ∃ pos s, stmtAt f.body pos = some s ∧ ∃ w ∈ s.stmt.own,
    (w.prod == "call" && hasLeaf w.kids "spawn") = true ∧
      w.kids.find? (·.prod == "callee") = n.kids.find? (·.prod == "callee")

/-- What the reasons a reader's own parameters give are: each has an owner,
and none is chapter 12's, whose texts only the machine and the construct
table's rows give. And what its instances of the functions with no source body
are: the entry of a supplied definition is the first point of no function of
the source, and no member's; and no start runs a host function [WAIT-3]. One
that waits takes a reference, as each one PRE-2 declares does, which leaves a
start through a formal that waits, bound to a host function that does not wait
and takes no reference [FN-4]: a context has no row for that function. The
whole-run statements leave such a program out (`Reader.CallsDirect`), and the
proof of its runs restates `host` (S5-PREMISES/2267.md). -/
structure ReaderTexts (prm : RowParams) (src : Source) : Prop where
  operation : ∀ row targs vs why, prm.operation row targs vs = .error why →
    stuckOwner why ≠ none ∧ stuckOwner why ≠ some .contexts
  callee : ∀ path why, prm.callee src path = .unresolved why →
    stuckOwner why ≠ none ∧ stuckOwner why ≠ some .contexts
  outcome : ∀ v why, prm.outcome src v = .error why →
    stuckOwner why ≠ none ∧ stuckOwner why ≠ some .contexts
  supplied : ∀ caller at_ t entry, prm.target caller at_ = some t → t.kind = .supplied entry →
    entry.caller = none ∧ entry.phase = 0 ∧ src.fn? entry.fn = none
  host : ∀ caller n t fn writes ends, StartWritten src caller n → instanceAt prm caller n = some t →
    t.kind = .host fn writes ends → judgedWaits prm caller n t.waits = true →
    judgedReferences prm caller n t.referenceParams ≠ []

end Kernel
