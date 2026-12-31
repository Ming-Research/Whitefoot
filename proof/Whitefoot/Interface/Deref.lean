module

public import Whitefoot.Store

/-!
# One step through what a reference holds (parts L4 and L7)

A root holds a plain reference, which names one place, or a range reference,
which holds the places of the elements it selects in logical order [REF-1].
`derefStep` is the one function that reads through either. The relation
language (`stepDeref` in `RelMeaning.lean`) reads every referent selection
through it, so it needs only the machine's values, not this part's
analysis.
-/

@[expose] public section


namespace Kernel

/-- What a read through a reference selects next: the whole referent, an
element of a range by its offset, or the one measure `len` of a range. -/
inductive DerefSel where
  | whole
  | index (i : Nat)
  | len
  deriving DecidableEq, Repr

/-- One step through what a reference variable holds [REF-1]: a plain
reference's referent is its one place; a range reference's referent is
reached only as the base of a subscript, which selects the element at that
offset in logical order, or of its `len`, the number of its elements
[REF-4]. -/
def derefStep : Held → DerefSel → Option (Place ⊕ Nat)
  | .ref p _, .whole => some (.inl p)
  | .range _ es _, .index i => (es[i]?).map Sum.inl
  | .range _ es _, .len => some (.inr es.length)
  | _, _ => none

end Kernel
