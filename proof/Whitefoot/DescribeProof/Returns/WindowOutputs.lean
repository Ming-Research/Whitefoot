import Whitefoot.DescribeProof.Returns.WindowOrigins
import Whitefoot.DescribeProof.Returns.WindowResultReads

/-! # Descriptor and slot origins after a partial write -/

namespace Kernel.DescribeProof.Returns

open ChapterInput StateProof.WindowChanges WinFacts

def windowNode (len cap head : Nat) (slots : Parts) : Owned :=
  .agg false 0 (.full (u64V len) (.full (u64V cap)
    (.full (u64V head) (.full (.agg false 0 slots) .nil))))

variable {I : ChapterInput} {t : Ty} {s : WinShape} {a b : Owned}

/-- Compute the complete shell of the stored value without assuming
output typing or relying on view equality for unused words. -/
theorem partial_store {v : View} {es : List Owned} (cells : WindowCells I t s)
    (typed : I.typed a (.owned t) = true) (view : (WindowLayout.machine s.isRing).view a = some v)
    (store : (WindowLayout.machine s.isRing).store a { v with elems := es } = some b) :
    b = windowNode es.length v.cap v.head (Parts.ofList ({ v with elems := es } : View).slots) := by
  have words := window_words cells typed
  have origin : s.isRing = true → a.at? [Layout.head] = some (u64V v.head) := by
    intro ring
    rw [ring] at view
    exact view_head view words
  obtain ⟨mid, heap, tag, ps, atSlots, _, putLen, putSlots⟩ :=
    boundary_steps view store words.stored origin rfl
  obtain ⟨xs, _, _, rfl, _⟩ := typed_window_storage cells typed view
  have eq : Owned.agg false 0 xs = .agg heap tag ps := Option.some.inj atSlots
  have flags : heap = false ∧ tag = 0 := by cases eq; exact ⟨rfl, rfl⟩
  rw [flags.1, flags.2] at putSlots
  have first : windowNode es.length v.cap v.head xs = mid := Option.some.inj putLen
  rw [← first] at putSlots
  exact (Option.some.inj putSlots).symm

/-- All three arrays have the same capacity. The complete descriptor
comes from the actual output. Each physical slot can independently
come from that output or the old version. -/
def PartialOutputs (old actual out : Owned) : Prop :=
  ∃ len next cap head xs ys zs,
    old = windowNode len cap head xs ∧
    actual = windowNode next cap head ys ∧ out = windowNode next cap head zs ∧
    xs.length = cap ∧ ys.length = cap ∧ zs.length = cap ∧
    ∀ i, i < cap → out.at? [Layout.slots, i] = actual.at? [Layout.slots, i] ∨
      out.at? [Layout.slots, i] = old.at? [Layout.slots, i]

private theorem stored_size (v : View) : (Parts.ofList v.slots).length = v.cap := by
  rw [← length_toList, toList_ofList, slots_length]

theorem partial_outputs {v u : View} {out actual : Owned} {xs ys : List Owned}
    (cells : WindowCells I t s) (typedA : I.typed a (.owned t) = true)
    (typedB : I.typed b (.owned t) = true) (reads : DescriptorReads a b s.isRing)
    (left : (WindowLayout.machine s.isRing).view a = some v)
    (right : (WindowLayout.machine s.isRing).view b = some u)
    (version : (WindowLayout.machine s.isRing).store a { v with elems := xs } = some out)
    (machine : (WindowLayout.machine s.isRing).store b { u with elems := ys } = some actual)
    (size : xs.length = ys.length) (origins : ElementOrigins v.elems xs ys) :
    PartialOutputs a actual out := by
  obtain ⟨_, head, cap⟩ := reads.views left right
  obtain ⟨ps, _, _, old, length, _⟩ := typed_window_storage cells typedA left
  have stored := partial_store cells typedB right machine
  have written := partial_store cells typedA left version
  have same : { u with elems := ys } = { v with elems := ys } := by
    change View.mk ys u.cap u.head = View.mk ys v.cap v.head
    rw [cap, head]
  rw [same, ← head, ← cap, ← size] at stored
  rw [same] at machine
  exact ⟨v.len, xs.length, v.cap, v.head, ps, _, _, old, stored, written, length,
    stored_size { v with elems := ys }, stored_size { v with elems := xs },
    physical_origins left version machine origins⟩

end Kernel.DescribeProof.Returns
