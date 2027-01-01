module

public import Whitefoot.Ops
public import Whitefoot.Store

/-! # The window information a call passes back to its caller [OP-10] -/

@[expose] public section


namespace Kernel

/-! ## Window-selection invalidations (OP-10, REF-2) -/

/-- Whether place `t` lies in the slots of the window whose content is at
place `q`, as every element, range and page reference into the window does
[WIN-1]: under the content's slot part (`Layout.slots`). The window itself, or
a place above it, names the window and is not into it. -/
def intoWindowAt (q t : Place) : Bool :=
  t.root == q.root && (q.path ++ [Layout.slots]).isPrefixOf t.path

-- spec OP-10 4e95274eb5f1b262
-- spec OP-10 727a37d388482cd7
-- spec OP-10 a7dbd24cf201b6ba
-- spec OP-10 8f9f266313f1bfd6
/-- Whether applying a row ends every reference into the window it leaves at
position `k` of its windows (`WinResult.windows`), whatever bound the
reference was formed under: a row at the front, which shifts every logical
index; clearing, after which no placement makes such a reference valid again;
an end take and a removal at an index; and `append`'s source, which gives up
its whole run. An end placement, `append`'s and `split_off`'s destinations and
an insertion keep every reference whose bound held, since none lowers the
length: an element reference whose index is below the length stays below it,
and a range whose end is at most the length stays within it. A split's source
keeps the references whose bound the state after it proves, its result fact
`len = i` included, which is judged where the row is applied (`callKeeps`). Growth ends references by its whole-cell write [REF-2], and
`free_empty` consumes its window, which REF-2's consumption reads. This is the
row applied itself: what the call of a function whose row may remove elements
ends is `callStep`'s. -/
def WinOp.endsRefs : WinOp → Nat → Bool
  | .takeBack, 0 | .removeAt, 0 | .clear, 0 | .placeFront, 0 | .takeFront, 0 => true
  | .append, 1 => true
  | _, _ => false

/-- The window-selection invalidation of applying row `o` to the windows at
places `qs`, in the order of its windows: the places of the references it
ends, which REF-2 reads as an event of its own (`InvEv.other`), with a write,
a consumption and roots leaving scope [REF-2]. The construct that applies the
row records its application [GRAM-13, part L2], and L4's `refValidWith` reads
this predicate from that event through its parameter `opInv`. -/
def WinOp.invalidation (o : WinOp) (qs : List Place) (t : Place) : Bool :=
  (List.range qs.length).any fun k => o.endsRefs k && ((qs[k]?).any fun q => intoWindowAt q t)

/-- The descriptor left by a partial operation. A whole replacement ends
descendants through its own structural write, even if later restored. -/
structure WindowExtent where
  base : Place
  len : Nat
  head : Nat
  cap : Nat
  deriving DecidableEq, Repr

/-- A physical slot may be in the wrapped part of a ring. An ordinary
reference to the descriptor or the window itself has no slot index. -/
def WindowExtent.lost (w : WindowExtent) (p : Place) : Bool :=
  intoWindowAt w.base p && p.path[w.base.path.length + 1]?.any fun slot =>
    decide (w.cap ≤ slot) || decide (w.len ≤ (slot + w.cap - w.head) % w.cap)

/-- A positional run can have no slots at all. A run nested in a slot
also depends on that containing slot. -/
def WindowExtent.lostRun (w : WindowExtent) (b : RunBase) (count : Nat) : Bool :=
  w.lost b.toPlace ||
    (w.base == b.toPlace && b.start.any fun lo => decide (w.len < lo + count))

/-- Only the last extent of each physical window is visible on return.
The operand order of an application is kept separately. -/
def mergeExtents (prior changes : List WindowExtent) : List WindowExtent :=
  changes.foldl (fun seen w => w :: seen.filter fun old => old.base != w.base) prior

/-- The caller sees a direct operation or the final effects of an ordinary
call. Holders are named explicitly because a member's reading can exchange
one binding of an activation without exchanging its other bindings. -/
structure WindowBoundary where
  caller : ActId
  holders : List Root
  operation : Option WinOp
  direct : Bool
  operands : List Place
  changes : List WindowExtent
  /-- A member is inside an ordinary call. Its starter waits for the same
  return as the member, including through a temporary slot consumption. -/
  waitingStarter : Option ActId := none
  /-- Ordinary receiving activations above the member launch. -/
  receivers : List ActId := []
  delivered : Bool := false
  deriving DecidableEq, Repr

def WindowBoundary.endsAt (b : WindowBoundary) (p : Place) : Bool :=
  (b.direct && b.operation.any fun op => op.invalidation b.operands p) ||
    b.changes.any fun w => w.lost p

def WindowBoundary.endsRun (b : WindowBoundary) (base : RunBase) (count : Nat) : Bool :=
  b.endsAt base.toPlace ||
    (b.direct && b.operation.any fun op =>
      (List.range b.operands.length).any fun k =>
        op.endsRefs k && b.operands[k]? == some base.toPlace) ||
    b.changes.any fun w => w.lostRun base count

def WindowBoundary.ends (b : WindowBoundary) (r : Root) (ts : List Place) (support : RefSupport) : Bool :=
  b.holders.contains r &&
    (ts.any b.endsAt || support.selectors.any b.endsAt ||
      support.base.any fun base => b.endsRun base ts.length)

end Kernel
