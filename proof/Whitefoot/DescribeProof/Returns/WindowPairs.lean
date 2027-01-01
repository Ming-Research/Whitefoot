module

public import Whitefoot.DescribeProof.Returns.WindowOutputs

/-! # Comparing the two evaluations at a retained operand -/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open ChapterInput StateProof.WindowChanges WinFacts

structure WindowPair (I : ChapterInput) (t : Ty) (s : WinShape) (a b : Owned) : Prop where
  shape : shapeOf t = some s
  element : (I.element (.owned t)).isSome = true
  version : I.typed a (.owned t) = true
  actual : I.typed b (.owned t) = true
  reads : DescriptorReads a b s.isRing

/-- Required only for the operand whose filled slots are selected. -/
def FilledReads (t : Ty) (a b : Owned) : Prop :=
  ∀ L v, viewOf Layouts.machine t a = some (L, v) → ∀ k, k < v.len →
    a.at? [Layout.slots, (v.head + k) % v.cap] = b.at? [Layout.slots, (v.head + k) % v.cap]

namespace WindowPair

variable {I : ChapterInput} {t : Ty} {s : WinShape} {a b : Owned}
  {L R : WindowLayout} {v u : View} {x y : Owned} {xs ys : List Owned}

theorem elements (pair : WindowPair I t s a b) (filled : FilledReads t a b)
    (left : viewOf Layouts.machine t a = some (L, v))
    (right : viewOf Layouts.machine t b = some (R, u)) : v.elems = u.elems := by
  have atSlot := filled L v left
  obtain ⟨la, va⟩ := viewOf_some left
  obtain ⟨lb, vb⟩ := viewOf_some right
  rw [layout_of la pair.shape] at va
  rw [layout_of lb pair.shape] at vb
  obtain ⟨size, head, cap⟩ := pair.reads.views va vb
  apply List.ext_getElem?
  intro i
  by_cases hi : i < v.len
  · have hj := hi
    rw [size] at hj
    rw [← view_at va i hi, ← view_at vb i hj, atSlot i hi, head, cap]
  · unfold View.len at hi size
    rw [List.getElem?_eq_none (by omega : v.elems.length ≤ i),
      List.getElem?_eq_none (by omega : u.elems.length ≤ i)]

theorem write (pair : WindowPair I t s a b)
    (left : viewOf Layouts.machine t a = some (L, v))
    (right : viewOf Layouts.machine t b = some (R, u))
    (put : L.store a { v with elems := xs } = some x)
    (stored : R.store b { u with elems := ys } = some y)
    (compare : v.elems.length = u.elems.length →
      xs.length = ys.length ∧ ElementOrigins v.elems xs ys ∧ ElementOrigins u.elems ys xs) :
    PartialOutputs a y x := by
  obtain ⟨la, va⟩ := viewOf_some left
  obtain ⟨lb, vb⟩ := viewOf_some right
  rw [layout_of la pair.shape] at va put
  rw [layout_of lb pair.shape] at vb stored
  obtain ⟨size, origins, reverse⟩ := compare (pair.reads.views va vb).1
  exact partial_outputs (window_cells pair.shape pair.element) pair.version pair.actual
    pair.reads va vb put stored size origins reverse

theorem append_tail (pair : WindowPair I t s a b)
    (left : viewOf Layouts.machine t a = some (L, v))
    (right : viewOf Layouts.machine t b = some (R, u))
    (put : L.store a { v with elems := v.elems ++ xs } = some x)
    (stored : R.store b { u with elems := u.elems ++ xs } = some y) :
    PartialOutputs a y x := by
  apply pair.write left right put stored
  intro size
  exact ⟨by rw [List.length_append, List.length_append, size], append_origins xs size,
    append_origins xs size.symm⟩

theorem same_elements (pair : WindowPair I t s a b)
    (left : viewOf Layouts.machine t a = some (L, v))
    (right : viewOf Layouts.machine t b = some (R, u))
    (put : L.store a { v with elems := xs } = some x)
    (stored : R.store b { u with elems := xs } = some y) : x = y := by
  obtain ⟨la, va⟩ := viewOf_some left
  obtain ⟨lb, vb⟩ := viewOf_some right
  rw [layout_of la pair.shape] at va put
  rw [layout_of lb pair.shape] at vb stored
  obtain ⟨_, head, cap⟩ := pair.reads.views va vb
  have cells := window_cells pair.shape pair.element
  rw [partial_store cells pair.version va put, partial_store cells pair.actual vb stored]
  change windowNode _ _ _ (Parts.ofList (View.mk xs v.cap v.head).slots) =
    windowNode _ _ _ (Parts.ofList (View.mk xs u.cap u.head).slots)
  rw [head, cap]

end WindowPair
end Kernel.DescribeProof.Returns
