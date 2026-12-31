module

public import Whitefoot.Places
public import Whitefoot.StateSetting
public import Whitefoot.Derive

/-! # Contiguous ranges selected by a storage descriptor [REF-4] -/

@[expose] public section


namespace Kernel

/-- The base type determines which spelling is a selector. A page size
describes the initialized extent only. It says nothing about aliasing. -/
inductive RunSelector where
  | segment
  | all
  | page (size : Nat)
  deriving DecidableEq, Repr

/-- Projection of the type cells needed at a selector site. -/
structure SelectorCells where
  segmented : Bool
  pageSize : Nat
  sub : Subscript

def TypeCells.selectorCells {T : Type} (tc : TypeCells T) (t : T) : SelectorCells :=
  ⟨tc.segmented t, tc.pageSize t, tc.subscript t⟩

structure DescriptorBorrow where
  base : Tree
  index : Option Tree
  selector : RunSelector
  sub : Subscript

/-- Look up the storage type *before* the selector. This is important
for a field called pages followed by a regular subscript. -/
def descriptorBorrow? (typeOfBase : Tree → Option SelectorCells)
    (p : Tree) : Option DescriptorBorrow := do
  let s ← p.kids.getLast?
  let above := p.kids.dropLast
  let b := Tree.node p.prod above
  match s.kids with
  | [.leaf dot, .leaf f] =>
    guard (dot.text == "." && f.text == "all")
    let t ← typeOfBase b
    guard (t.segmented)
    return ⟨b, none, .all, t.sub⟩
  | [.leaf l, .node "atom" a, .leaf r] =>
    guard (l.text == "[" && r.text == "]")
    let i := some (Tree.node "atom" a)
    if let some t := (typeOfBase b).filter (·.segmented) then
      return ⟨b, i, .segment, t.sub⟩
    let pages ← above.getLast?
    let [.leaf dot, .leaf f] := pages.kids | none
    guard (dot.text == "." && f.text == "pages")
    let owner := Tree.node p.prod above.dropLast
    let t ← typeOfBase owner
    guard (0 < t.pageSize)
    return ⟨owner, i, .page (t.pageSize), t.sub⟩
  | _ => none

def RunSelector.word : RunSelector → Nat
  | .segment => Layout.bounds
  | .all => Layout.cap
  | .page _ => Layout.len

def RunSelector.capture (i : String) : RunSelector → Capture
  | .segment => .segment i
  | .all => .all
  | .page _ => .page i

/-- A descriptor word or a written offset must be a u64. -/
def selectorWord : Held → Option Nat
  | .owned (.int 64 false z) => if 0 ≤ z ∧ z < 2^64 then some z.toNat else none
  | _ => none

/-- The boundary table has one more entry than there are segments.
Read just the two boundaries, including equal successive boundaries. -/
def RunSelector.extent (i : Nat) (v : Held) : RunSelector → Option (Nat × Nat)
  | .segment => do
    let .owned (.agg _ _ ps) := v | none
    let lo ← selectorWord (.owned (← (ps.get? i).join))
    let hi ← selectorWord (.owned (← (ps.get? (i + 1)).join))
    guard (lo ≤ hi)
    return (lo, hi)
  | .all => do return (0, ← selectorWord v)
  | .page size => do
    let n ← selectorWord v
    guard (0 < size ∧ i * size < n)
    return (i * size, min ((i + 1) * size) n)

end Kernel
