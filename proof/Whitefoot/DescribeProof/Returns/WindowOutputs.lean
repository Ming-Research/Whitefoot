module

public import Whitefoot.DescribeProof.Returns.WindowOrigins
public import Whitefoot.DescribeProof.Returns.WindowResultReads

/-! # Descriptor and slot origins after a partial write -/

@[expose] public section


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

private theorem slot_hit {xs : Parts} {i : Nat} {w : Owned}
    (atSlot : (Owned.agg false 0 xs).at? [i] = some w) :
    xs.get? i = some (some w) := by
  rw [Owned.at?] at atSlot
  cases hit : xs.get? i with
  | none => rw [hit] at atSlot; cases atSlot
  | some x =>
    rw [hit] at atSlot
    cases x with
    | none => cases atSlot
    | some y =>
      have eq : y = w := Option.some.inj atSlot
      rw [eq]

/-- If a path enters an aggregate slot, every immediate integer
in the output array must agree with the machine's, including width
and sign. There is no such requirement at a final slot index. -/
def SlotIntegers (old actual out : Owned) (cap : Nat) : Prop :=
  ∀ i hp tag ps, old.at? [Layout.slots, i] = some (.agg hp tag ps) →
    ∀ j, j < cap → ∀ bits signed value,
      out.at? [Layout.slots, j] = some (.int bits signed value) ↔
        actual.at? [Layout.slots, j] = some (.int bits signed value)

private theorem slot_integers {v u : View} {out actual : Owned}
    (cells : WindowCells I t s) (typedA : I.typed a (.owned t) = true)
    (typedB : I.typed b (.owned t) = true)
    (left : (WindowLayout.machine s.isRing).view a = some v)
    (right : (WindowLayout.machine s.isRing).view b = some u)
    (origins : ∀ j, j < v.cap → out.at? [Layout.slots, j] = actual.at? [Layout.slots, j] ∨
      out.at? [Layout.slots, j] = a.at? [Layout.slots, j])
    (reverse : ∀ j, j < v.cap → actual.at? [Layout.slots, j] = out.at? [Layout.slots, j] ∨
      actual.at? [Layout.slots, j] = b.at? [Layout.slots, j]) :
    SlotIntegers a actual out v.cap := by
  intro i hp tag ps inside j hj bits signed value
  rcases origins j hj with same | kept
  · rw [same]
  rcases reverse j hj with same | stored
  · rw [same]
  rw [kept, stored]
  obtain ⟨xs, e, n, rfl, _, elem, xfit⟩ := typed_window_storage cells typedA left
  obtain ⟨ys, f, m, rfl, _, other, yfit⟩ := typed_window_storage cells typedB right
  cases Option.some.inj (elem.symm.trans other)
  have atSlot := slot_hit (xs := xs) (i := i) (w := .agg hp tag ps) inside
  constructor
  · intro hx
    exact (no_integer_slots (I := I) xfit atSlot xfit j bits signed value
      (slot_hit (xs := xs) hx)).elim
  · intro hy
    exact (no_integer_slots (I := I) xfit atSlot yfit j bits signed value
      (slot_hit (xs := ys) hy)).elim

/-- All three arrays have the same capacity. The complete descriptor
comes from the actual output. Each physical slot can independently
come from that output or the old version. -/
def PartialOutputs (old actual out : Owned) : Prop :=
  ∃ len next cap head xs ys zs,
    old = windowNode len cap head xs ∧
    actual = windowNode next cap head ys ∧ out = windowNode next cap head zs ∧
    xs.length = cap ∧ ys.length = cap ∧ zs.length = cap ∧
    (∀ i, i < cap → out.at? [Layout.slots, i] = actual.at? [Layout.slots, i] ∨
      out.at? [Layout.slots, i] = old.at? [Layout.slots, i]) ∧
    SlotIntegers old actual out cap

private theorem stored_size (v : View) : (Parts.ofList v.slots).length = v.cap := by
  rw [← length_toList, toList_ofList, slots_length]

theorem partial_outputs {v u : View} {out actual : Owned} {xs ys : List Owned}
    (cells : WindowCells I t s) (typedA : I.typed a (.owned t) = true)
    (typedB : I.typed b (.owned t) = true) (reads : DescriptorReads a b s.isRing)
    (left : (WindowLayout.machine s.isRing).view a = some v)
    (right : (WindowLayout.machine s.isRing).view b = some u)
    (version : (WindowLayout.machine s.isRing).store a { v with elems := xs } = some out)
    (machine : (WindowLayout.machine s.isRing).store b { u with elems := ys } = some actual)
    (size : xs.length = ys.length) (origins : ElementOrigins v.elems xs ys)
    (reverse : ElementOrigins u.elems ys xs) :
    PartialOutputs a actual out := by
  obtain ⟨_, head, cap⟩ := reads.views left right
  obtain ⟨ps, _, _, old, length, _⟩ := typed_window_storage cells typedA left
  have stored := partial_store cells typedB right machine
  have written := partial_store cells typedA left version
  have same : { u with elems := ys } = { v with elems := ys } := by
    change View.mk ys u.cap u.head = View.mk ys v.cap v.head
    rw [cap, head]
  rw [same, ← head, ← cap, ← size] at stored
  have versionU : (WindowLayout.machine s.isRing).store a { u with elems := xs } = some out := by
    change (WindowLayout.machine s.isRing).store a (View.mk xs u.cap u.head) = some out
    rw [← cap, ← head]
    exact version
  have backwards := physical_origins right machine versionU reverse
  rw [← cap] at backwards
  rw [same] at machine
  exact ⟨v.len, xs.length, v.cap, v.head, ps, _, _, old, stored, written, length,
    stored_size { v with elems := ys }, stored_size { v with elems := xs },
    physical_origins left version machine origins,
    slot_integers cells typedA typedB left right (physical_origins left version machine origins) backwards⟩

end Kernel.DescribeProof.Returns
