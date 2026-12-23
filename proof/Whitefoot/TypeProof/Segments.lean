import Whitefoot.TypeProof.Storage
import Whitefoot.OpProof.WindowFacts
import Whitefoot.OwnProofs.Overlap

/-! # Construction and readback of a run of segments (#1068)

A run of segments built from a list of lengths [OP-13] stores its segment
count as its `len` word, its element total as its `cap` word, `head` 0, its
elements in its slots and its boundaries, one more than the lengths, as the
part after them. Reading the boundaries back gives the lengths it was built
from, before and after the slots are hidden (`segmentMetadata`), and the
store reads the count as the run's `len`, the total as the `len` of `all` and
each length as the `len` of its segment (`segmentReadback`). The proof uses
no other piece's statement.
-/

namespace Kernel
namespace L3

/-- The boundaries of segments of the given lengths: one more than the
lengths, each the sum of the lengths before it [OP-13]. -/
def boundariesOf : List Nat → List Nat
  | [] => [0]
  | n :: ns => 0 :: (boundariesOf ns).map (n + ·)

/-- The distances between successive boundaries. -/
def gapsOf : List Nat → List Nat
  | a :: b :: rest => (b - a) :: gapsOf (b :: rest)
  | _ => []

/-- The numbers parts of integer words hold. -/
def wordsOf : Parts → Option (List Nat)
  | .nil => some []
  | .full (.int _ _ z) rest => (wordsOf rest).map (z.toNat :: ·)
  | _ => none

/-- A run of segments of lengths `ns`, each element `fill` [OP-13]. -/
def segmentsMake (ns : List Nat) (fill : Owned) : Owned :=
  .agg false 0 (.full (.int 64 false ns.length) (.full (.int 64 false ns.sum) (.full (.int 64 false 0)
    (.full (.agg false 0 (Parts.ofList (List.replicate ns.sum (some fill))))
      (.full (.agg false 0 (Parts.ofList ((boundariesOf ns).map fun (b : Nat) => some (Owned.int 64 false b)))) .nil)))))

/-- The lengths a run of segments' boundaries give, read from the part after
its slots. -/
def segmentsLengths (v : Owned) : Option (List Nat) :=
  match v.at? [Layout.slots + 1] with
  | some (.agg _ _ ps) => (wordsOf ps).map gapsOf
  | _ => none

/-- The construction of OP-13 and the reader of the boundaries it fixes. -/
def segmentOps : SegmentOps := { make := segmentsMake, lengths := segmentsLengths }

/-! ## The boundaries read back as the lengths -/

theorem gaps_shift (k : Nat) : ∀ l : List Nat, gapsOf (l.map (k + ·)) = gapsOf l
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    have ih := gaps_shift k (b :: rest)
    simp only [List.map_cons] at ih ⊢
    simp only [gapsOf, ih]
    all_goals (congr 1; omega)

theorem boundaries_cons : ∀ ns : List Nat, ∃ tl, boundariesOf ns = 0 :: tl
  | [] => ⟨[], rfl⟩
  | _ :: _ => ⟨_, rfl⟩

theorem gaps_boundaries : ∀ ns : List Nat, gapsOf (boundariesOf ns) = ns
  | [] => rfl
  | n :: ns => by
    obtain ⟨tl, htl⟩ := boundaries_cons ns
    have ih := gaps_boundaries ns
    rw [htl] at ih
    have shift := gaps_shift n (0 :: tl)
    simp only [List.map_cons, Nat.add_zero] at shift
    simp only [boundariesOf, htl, List.map_cons, Nat.add_zero, gapsOf, Nat.sub_zero, shift, ih]

theorem words_ofList : ∀ l : List Nat, wordsOf (Parts.ofList (l.map fun (b : Nat) => some (Owned.int 64 false b))) = some l
  | [] => rfl
  | b :: l => by simp [Parts.ofList, wordsOf, words_ofList l]

theorem boundsOnly_ofList : ∀ l : List Nat, (Parts.ofList (l.map fun (b : Nat) => some (Owned.int 64 false b))).wordsOnly = true
  | [] => rfl
  | b :: l => by simp [Parts.ofList, Parts.wordsOnly, boundsOnly_ofList l]

theorem make_bounds (ns : List Nat) (fill : Owned) :
    (segmentsMake ns fill).at? [Layout.slots + 1] =
      some (.agg false 0 (Parts.ofList ((boundariesOf ns).map fun (b : Nat) => some (Owned.int 64 false b)))) := by
  first
  | rfl
  | simp [segmentsMake, Owned.at?, Parts.get?, Layout.slots]

theorem metadata_bounds (ns : List Nat) (fill : Owned) :
    (segmentMetadata (segmentsMake ns fill)).at? [Layout.slots + 1] =
      some (.agg false 0 (Parts.ofList ((boundariesOf ns).map fun (b : Nat) => some (Owned.int 64 false b)))) := by
  first
  | rfl
  | simp [segmentMetadata, segmentsMake, Owned.setAt, Parts.set?, Owned.at?, Parts.get?, Layout.slots]

theorem lengths_make (ns : List Nat) (fill : Owned) : segmentsLengths (segmentsMake ns fill) = some ns := by
  simp [segmentsLengths, make_bounds, words_ofList, gaps_boundaries]

theorem lengths_metadata (ns : List Nat) (fill : Owned) :
    segmentsLengths (segmentMetadata (segmentsMake ns fill)) = some ns := by
  simp [segmentsLengths, metadata_bounds, words_ofList, gaps_boundaries]

theorem total_make (ns : List Nat) (fill : Owned) : storedTotal (segmentsMake ns fill) = some ns.sum := by
  first
  | rfl
  | simp [storedTotal, segmentsMake]

/-! ## Extents -/

theorem extent_get : ∀ (ns : List Nat) (i n : Nat), ns[i]? = some n →
    extent ns i = some ((ns.take i).sum, (ns.take i).sum + n)
  | [], _, _, h => by simp at h
  | m :: ns, 0, n, h => by
    simp at h
    subst h
    simp [extent]
  | m :: ns, i + 1, n, h => by
    have h' : ns[i]? = some n := by simpa using h
    have ih := extent_get ns i n h'
    simp [extent, ih, List.take_succ_cons] <;> omega

theorem extent_none : ∀ (ns : List Nat) (i : Nat), ns.length ≤ i → extent ns i = none
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: ns, i + 1, h => by
    have ih := extent_none ns i (by simp at h; omega)
    simp [extent, ih]

theorem checked_make (ns : List Nat) (fill : Owned) (i : Nat) :
    checkedExtent segmentsLengths (segmentsMake ns fill) i = extent ns i := by
  simp [checkedExtent, lengths_metadata, total_make]

/-! ## The window the run holds -/

theorem replicate_append (a : Owned) :
    ∀ m n : Nat, List.replicate m a ++ List.replicate n a = List.replicate (m + n) a
  | 0, n => by simp
  | m + 1, n => by
    show a :: (List.replicate m a ++ List.replicate n a) = List.replicate (m + 1 + n) a
    rw [replicate_append a m n, show m + 1 + n = (m + n) + 1 by omega]
    rfl

theorem flatten_segments (ns : List Nat) (fill : Owned) :
    (segmentsOf ns fill).flatten = List.replicate ns.sum fill := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [segmentsOf, List.map_cons, List.flatten_cons, List.sum_cons] at ih ⊢
    rw [ih, replicate_append]

theorem slots_replicate (s : Nat) (a : Owned) :
    View.slots ⟨List.replicate s a, s, 0⟩ = List.replicate s (some a) := by
  apply List.ext_getElem
  · simp [View.slots]
  · intro j h1 _
    have hj : j < s := by simpa [View.slots] using h1
    have hm : (j + s) % max s 1 = j := by
      rw [show max s 1 = s by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    simp [View.slots, hm, hj]

theorem view_make (ns : List Nat) (fill : Owned) :
    segmentRun.view (segmentsMake ns fill) = some ⟨(segmentsOf ns fill).flatten, ns.sum, 0⟩ := by
  rw [flatten_segments, WinFacts.view_split]
  have hv := WinFacts.viewCore_slots (v := ⟨List.replicate ns.sum fill, ns.sum, 0⟩)
    (by simp [View.len]) (by show ns.sum = 0 ∨ 0 < ns.sum; omega)
  rw [slots_replicate] at hv
  simp only [View.len, List.length_replicate] at hv
  refine WinFacts.bind_of (a := ns.sum) ?_ (WinFacts.bind_of (a := ns.sum) ?_
    (WinFacts.bind_of (a := 0) ?_ (WinFacts.bind_of (a := List.replicate ns.sum (some fill)) ?_ hv)))
  · simp [natAt?, segmentRun, WindowLayout.machine, segmentsMake, Owned.at?, Parts.get?, Layout.cap]
  · simp [WindowLayout.capOf, natAt?, segmentRun, WindowLayout.machine, segmentsMake, Owned.at?,
      Parts.get?, Layout.cap]
  · simp [WinFacts.headAt, segmentRun, WindowLayout.machine]
  · simp [WinFacts.slotsAt, segmentRun, WindowLayout.machine, segmentsMake, Owned.at?, Parts.get?,
      Layout.slots, WinFacts.toList_ofList]

/-! ## The cells of `Segments` -/

theorem row_segments (inv : Inventory) (elem : Ty) :
    rowOf inv (Ty.prelude "Segments" [elem]) = Rows.segments := by
  first
  | rfl
  | simp [rowOf, namedRow, Ty.prelude]

theorem cells_segmented (inv : Inventory) (lengths : Owned → Option (List Nat)) (elem : Ty) :
    (actualCells inv lengths).segmented (Ty.prelude "Segments" [elem]) = true := by
  simp only [actualCells, row_segments]
  rfl

theorem cells_slot (inv : Inventory) (lengths : Owned → Option (List Nat)) (elem : Ty) (h c j : Nat) :
    ((actualCells inv lengths).subscript (Ty.prelude "Segments" [elem])).slot h c j = j := by
  simp only [actualCells, slotCell, row_segments]
  rfl

theorem cells_extent (inv : Inventory) (lengths : Owned → Option (List Nat)) (t : Ty) :
    (actualCells inv lengths).segmentExtent t = checkedExtent lengths := rfl

theorem length_ofList : ∀ l : List (Option Owned), (Parts.ofList l).length = l.length
  | [] => rfl
  | none :: l => by simp [Parts.ofList, Parts.length, length_ofList l]
  | some _ :: l => by simp [Parts.ofList, Parts.length, length_ofList l]

theorem get?_replicate (a : Owned) :
    ∀ (n j : Nat), j < n → (Parts.ofList (List.replicate n (some a))).get? j = some (some a)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | n + 1, j + 1, h => get?_replicate a n j (by omega)

theorem shaped_make (inv : Inventory) (lengths : Owned → Option (List Nat)) (elem : Ty)
    (ns : List Nat) (fill : Owned) :
    windowShaped (actualCells inv lengths) (Ty.prelude "Segments" [elem]) (segmentsMake ns fill) = true := by
  have hseg := cells_segmented inv lengths elem
  have hslot := cells_slot inv lengths elem
  unfold windowShaped windowShapedExcept
  simp only [segmentsMake]
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp [length_ofList]
  · simp [filledEnd, hseg]
  · simp [afterSlots, hseg, boundsOnly_ofList]
  · rw [List.all_eq_true]
    intro j hj
    have hj' : j < ns.sum := by simpa using hj
    simp [get?_replicate fill ns.sum j hj', filledEnd, hseg, hslot, mem_offsets, hj']

/-! ## What the store reads -/

theorem descriptor_make {st : Store} {q : Place} {ns : List Nat} {fill : Owned}
    (hg : st.get? q = some (.owned (segmentsMake ns fill))) :
    descriptor st q = some (ns.length, 0, ns.sum) := by
  simp [descriptor, wordAt, ov_get_below hg, segmentsMake, Owned.at?, Parts.get?, Layout.len,
    Layout.head, Layout.cap]

theorem concretize_extend {tc : TypeCells Ty} {val : Valuation} {st : Store} {act : ActId}
    (b : RPlace Ty) (s : StepR Ty) :
    concretize tc val st act (b.extend [s]) = (concretize tc val st act b).bind fun sel => selStep tc val st sel s := by
  simp [concretize, RPlace.extend, List.foldl_append]

theorem segmentReadback_ops : ReadsBack segmentOps := by
  intro ns fill _ _
  dsimp only [segmentOps]
  refine ⟨lengths_make ns fill, lengths_metadata ns fill, total_make ns fill, view_make ns fill,
    fun i n h => by rw [checked_make]; exact extent_get ns i n h,
    fun i h => by rw [checked_make]; exact extent_none ns i h, fun inv elem => ?_⟩
  refine ⟨cells_segmented inv _ elem, shaped_make inv _ elem ns fill, fun st q hg => ?_⟩
  have hd := descriptor_make hg
  refine ⟨hd, fun val => ⟨?_, fun i n h => ?_, fun act b hc => ⟨?_, ?_, fun i n h => ?_⟩⟩⟩
  · simp [selStep, hd]
  · have he := extent_get ns (val i) n h
    simp [selStep, hg, hd, cells_extent, checked_make, he]
  · simpa [lenOf, hc] using (ov_desc_words hd).1
  · simp [lenOf, concretize_extend, hc, selStep, hd, slotPlaces, offsets]
  · have he := extent_get ns (val i) n h
    simp [lenOf, concretize_extend, hc, selStep, hg, hd, cells_extent, checked_make, he,
      slotPlaces, offsets]

end L3

/-- A run of segments built from a list of lengths reads them back, and the
store reads its segment count, its element total and each segment's length
apart [OP-13, REF-4]. -/
theorem segmentReadback : SegmentReadback := ⟨L3.segmentOps, L3.segmentReadback_ops⟩

end Kernel
