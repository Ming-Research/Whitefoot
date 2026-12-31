module

public import Whitefoot.DescribeProof.Returns.WindowStorage

/-! # Physical origins of elements in a partial window write -/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open WinFacts ChapterInput StateProof.WindowChanges

/-- Every logical position either agrees with the other output or
retains a filled element of the version input. Vacancies agree. -/
def ElementOrigins (before version actual : List Owned) : Prop :=
  ∀ i, version[i]? = actual[i]? ∨ (i < before.length ∧ version[i]? = before[i]?)

theorem prefix_origins {before left right : List Owned} (tail : List Owned)
    (size : left.length = right.length)
    (kept : ∀ i, i < left.length → left[i]? = before[i]?) :
    ElementOrigins before (left ++ tail) (right ++ tail) := by
  intro i
  by_cases inside : i < left.length
  · have same := kept i inside
    have filled := (List.getElem?_eq_getElem inside).symm.trans same
    exact .inr ⟨(List.getElem?_eq_some_iff.mp filled.symm).1,
      (List.getElem?_append_left inside).trans same⟩
  · left
    rw [List.getElem?_append_right (by omega : left.length ≤ i),
      List.getElem?_append_right (by omega : right.length ≤ i), size]

/-- Both destinations keep their old prefixes and receive the same
suffix, including a single element for place_back. -/
theorem append_origins {left right : List Owned} (tail : List Owned)
    (size : left.length = right.length) :
    ElementOrigins left (left ++ tail) (right ++ tail) :=
  prefix_origins tail size (fun _ _ => rfl)

/-- The source of split_off may retain an unobserved prefix. -/
theorem take_origins {left right : List Owned} (k : Nat) (size : left.length = right.length) :
    ElementOrigins left (left.take k) (right.take k) := by
  intro i
  by_cases low : i < k
  · rw [List.getElem?_take_of_lt low, List.getElem?_take_of_lt low]
    by_cases inside : i < left.length
    · exact .inr ⟨inside, rfl⟩
    · left
      rw [List.getElem?_eq_none (by omega : left.length ≤ i),
        List.getElem?_eq_none (by omega : right.length ≤ i)]
  · left
    rw [List.getElem?_eq_none (by simp only [List.length_take]; omega : (left.take k).length ≤ i),
      List.getElem?_eq_none (by simp only [List.length_take]; omega : (right.take k).length ≤ i)]

theorem dropLast_origins {left right : List Owned} (size : left.length = right.length) :
    ElementOrigins left left.dropLast right.dropLast := by
  rw [List.dropLast_eq_take, List.dropLast_eq_take, size]
  exact take_origins _ size

private theorem physical_index {h j c : Nat} (hh : h < c) (hj : j < c) :
    (h + (j + c - h) % c) % c = j := by
  rw [mod_back hh hj]
  split
  · rw [show h + (j - h) = j by omega, Nat.mod_eq_of_lt hj]
  · rw [show h + (j + c - h) = j + c by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

private theorem stored_slot {ring : Bool} {a b : Owned} {v : View} {es : List Owned}
    (store : (WindowLayout.machine ring).store a { v with elems := es } = some b)
    (j : Nat) (hh : v.head < v.cap) (hj : j < v.cap) :
    b.at? [Layout.slots, j] = es[(j + v.cap - v.head) % v.cap]? := by
  obtain ⟨_, _, _, hp, tag, _, _, _, _, _, _, set⟩ := machine_steps store
  have atSlots := at_set set
  rw [show [Layout.slots, j] = [Layout.slots] ++ [j] from rfl, rel_at?_append, atSlots]
  let next := { v with elems := es }
  have slot : (Parts.ofList next.slots).get? j = some (es[(j + v.cap - v.head) % v.cap]?) := by
    rw [← get?_toList, toList_ofList]
    exact slots_get (v := next) hh hj
  simp only [Option.bind_some, Owned.at?]
  rw [slot]
  cases es[(j + v.cap - v.head) % v.cap]? <;> rfl

/-- The two machines may start with different hidden elements. A
partial write keeps each input's own origin and capacity. -/
theorem physical_origins {ring : Bool} {a b out actual : Owned} {v : View}
    {xs ys : List Owned} (read : (WindowLayout.machine ring).view a = some v)
    (version : (WindowLayout.machine ring).store a { v with elems := xs } = some out)
    (machine : (WindowLayout.machine ring).store b { v with elems := ys } = some actual)
    (origins : ElementOrigins v.elems xs ys) (j : Nat) (hj : j < v.cap) :
    out.at? [Layout.slots, j] = actual.at? [Layout.slots, j] ∨
      out.at? [Layout.slots, j] = a.at? [Layout.slots, j] := by
  have bound := (view_wf read).2.1
  have hh : v.head < v.cap := by omega
  rw [stored_slot (v := v) version j hh hj, stored_slot (v := v) machine j hh hj]
  rcases origins ((j + v.cap - v.head) % v.cap) with same | ⟨inside, kept⟩
  · exact .inl same
  have old := view_at read _ inside
  rw [physical_index hh hj] at old
  exact .inr (kept.trans old.symm)

end Kernel.DescribeProof.Returns
