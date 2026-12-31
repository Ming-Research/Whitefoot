module

public import Whitefoot.StateProof.Header.Windows
public import Whitefoot.WindowRecords

/-! # Partial window writes in either order -/

@[expose] public section


namespace Kernel.ChapterInput
open WinFacts StateProof.WindowChanges

/-- With unchanged capacity and origin, the machine writes just the length
and the slot sequence. A ring stores its origin again at the same width. -/
theorem boundary_steps {a b : Owned} {ring : Bool} {v v' : View}
    (view : (WindowLayout.machine ring).view a = some v)
    (store : (WindowLayout.machine ring).store a v' = some b)
    (words : StoredWords a) (head : ring = true → a.at? [Layout.head] = some (u64V v'.head))
    (cap : v'.cap = v.cap) :
    ∃ mid heap tag ps, a.at? [Layout.slots] = some (.agg heap tag ps) ∧ ps.length = v'.slots.length ∧
      a.setAt [Layout.len] (some (u64V v'.len)) = some mid ∧
      mid.setAt [Layout.slots] (some (.agg heap tag (Parts.ofList v'.slots))) = some b := by
  obtain ⟨_, hc, heap₀, tag₀, ps₀, old, len, _⟩ := machine_view view
  obtain ⟨m, n, p, heap, tag, ps, h₁, h₂, h₃, plain, slots, h₄⟩ := machine_steps store
  have eq : n = m := by
    have atCap : m.at? [Layout.cap] = some (u64V v'.cap) := by
      rw [at_other h₁ (by decide), cap]
      exact word_at hc words.2.1
    exact Option.some.inj (h₂.symm.trans (Owned.setAt_of_at? [] m _ _ atCap))
  subst n
  have same : p = m := by
    cases ring with
    | false => exact plain rfl
    | true =>
      have atHead := (at_other h₁ (j := Layout.head) (by decide)).trans (head rfl)
      exact Option.some.inj ((h₃ rfl).symm.trans (Owned.setAt_of_at? [] m _ _ atHead))
  subst p
  rw [at_other h₁ (by decide), old] at slots
  cases slots
  exact ⟨m, _, _, _, old, by rw [slots_length, cap, len], h₁, h₄⟩

def lengthChange : ChangedPlace := { path := [], word := some "len" }
def slotsChange : ChangedPlace := { path := [.index "*"] }

/-- PRE-1 lists length first for place_back, slots first for the other
partial writes, and slots again after length for insert_at. -/
theorem boundary_overlay {σ : StateSetting} {t : σ.Ty} (layout : MachineWindow σ t)
    {a b mid : Owned} {heap : Bool} {tag n : Nat} {ps : Parts} {xs : List (Option Owned)}
    (words : StoredWords a) (old : a.at? [Layout.slots] = some (.agg heap tag ps))
    (len : ps.length = xs.length)
    (h₁ : a.setAt [Layout.len] (some (u64V n)) = some mid)
    (h₂ : mid.setAt [Layout.slots] (some (.agg heap tag (Parts.ofList xs))) = some b)
    {cs : List ChangedPlace} (order : cs = [lengthChange, slotsChange] ∨
      cs = [slotsChange, lengthChange] ∨ cs = [slotsChange, lengthChange, slotsChange]) :
    headerOverlay σ false a b t cs = b := by
  have l := (at_other h₂ (j := Layout.len) (by decide)).trans (at_set h₁)
  have s := at_set h₂
  have size : ps.length = (Parts.ofList xs).length := by rw [StateProof.ofList_length, len]
  obtain ⟨u, hu, hb⟩ := setAt_comm (by decide) h₁ h₂
  have ls : overlayPlace σ false a b t lengthChange = mid := by
    unfold lengthChange
    rw [word_overlay layout.slots layout.element layout.len, roomFrom_same old s size, takeFrom_of words.2.2 l h₁]
  have sl : overlayPlace σ false u b t lengthChange = b := by
    unfold lengthChange
    rw [word_overlay layout.slots layout.element layout.len, roomFrom_same (at_set hu) s rfl,
      takeFrom_of (still_unkeyed hu words.2.2) l hb]
  have first : overlayPlace σ false a b t slotsChange = u := by
    unfold slotsChange
    rw [slots_overlay layout.slots layout.element, takeFrom_of words.2.2 s hu]
  rcases order with rfl | rfl | rfl
  · simp only [headerOverlay, List.foldl_cons, List.foldl_nil, ls]
    unfold slotsChange
    rw [slots_overlay layout.slots layout.element, takeFrom_of (still_unkeyed h₁ words.2.2) s h₂]
  · simp only [headerOverlay, List.foldl_cons, List.foldl_nil, first, sl]
  · simp only [headerOverlay, List.foldl_cons, List.foldl_nil, first, sl]
    unfold slotsChange
    rw [slots_overlay layout.slots layout.element,
      takeFrom_of (still_unkeyed hb (still_unkeyed hu words.2.2)) s (Owned.setAt_of_at? [] b _ _ s)]

end Kernel.ChapterInput
