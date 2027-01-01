module

public import Whitefoot.StuckOwners

/-!
# What a reader's own reasons and instances are

`ReaderTexts` is a premise of many proofs about rows. It is stated apart from
`RowReasons.lean`, which proves what each row gives.
-/

@[expose] public section

namespace Kernel

/-- What the reasons a reader's own parameters give are: each has an owner,
and none is chapter 12's, whose texts only the machine and the construct
table's rows give. And what its instances of the functions with no source body
are: the entry of a supplied definition is the first point of no function of
the source, and no member's; and a host function that waits takes a reference,
as each one PRE-2 declares does, so no start calls one [WAIT-3]. -/
structure ReaderTexts (prm : RowParams) (src : Source) : Prop where
  operation : ∀ row targs vs why, prm.operation row targs vs = .error why →
    stuckOwner why ≠ none ∧ stuckOwner why ≠ some .contexts
  callee : ∀ path why, prm.callee src path = .unresolved why →
    stuckOwner why ≠ none ∧ stuckOwner why ≠ some .contexts
  outcome : ∀ v why, prm.outcome src v = .error why →
    stuckOwner why ≠ none ∧ stuckOwner why ≠ some .contexts
  supplied : ∀ caller at_ t entry, prm.target caller at_ = some t → t.kind = .supplied entry →
    entry.caller = none ∧ entry.phase = 0 ∧ src.fn? entry.fn = none
  host : ∀ caller at_ t fn writes ends, prm.target caller at_ = some t → t.kind = .host fn writes ends →
    t.waits = true → t.referenceParams ≠ []

end Kernel
