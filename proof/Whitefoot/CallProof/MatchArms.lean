module

public import Whitefoot.CallStatements
public import Whitefoot.TypeProof.ConstNames

/-! # The arm a match selects (ERR-2)

A match whose labels are distinct has at most one arm that names a value,
since the value of a label's kind has one label. Where no else arm covers the
rest, the coverage judgment found every variant among the labels, or counted
as many distinct integers in the type's range as the range holds.
-/

@[expose] public section


namespace Kernel
namespace MatchArms

theorem distinct : ∀ {ls : List Label}, firstRepeat ls = none → ls.Nodup
  | [], _ => List.nodup_nil
  | l :: rest, h => by
    unfold firstRepeat at h
    split at h
    · cases h
    · rename_i no
      refine List.nodup_cons.mpr ⟨fun mem => no ?_, distinct h⟩
      simpa using mem

/-- Of arms whose labels are distinct, one has a label that names a value of
one label, where the label is an arm's, and none otherwise. -/
theorem selectedOnce {sel : Label → Bool} {l : Label} : ∀ (arms : List (List Label)),
    (∀ x ∈ arms.flatten, sel x = true ↔ x = l) → arms.flatten.Nodup →
    (arms.filter fun a => a.any sel).length = if l ∈ arms.flatten then 1 else 0
  | [], _, _ => by simp
  | a :: as, only, nd => by
    rw [List.flatten_cons] at only nd
    obtain ⟨_, nd', apart⟩ := List.nodup_append.mp nd
    have ih := selectedOnce as (fun x hx => only x (List.mem_append_right _ hx)) nd'
    have here : a.any sel = true ↔ l ∈ a := by
      rw [List.any_eq_true]
      constructor
      · rintro ⟨x, hx, sx⟩
        have eq : x = l := (only x (List.mem_append_left _ hx)).mp sx
        exact eq ▸ hx
      · exact fun hl => ⟨l, hl, (only l (List.mem_append_left _ hl)).mpr rfl⟩
    rw [List.filter_cons, List.flatten_cons]
    by_cases mem : l ∈ a
    · have out : l ∉ as.flatten := fun h => apart l mem l h rfl
      rw [ite_eq_right out] at ih
      rw [ite_eq_left (here.mpr mem), List.length_cons, ih, ite_eq_left (List.mem_append_left _ mem)]
    · rw [ite_eq_right (fun h => mem (here.mp h)), ih]
      simp [mem]

/-- A list of distinct integers of a range that is as long as the range holds
each integer of it. -/
theorem full {ints : List Int} {lo hi i : Int} (nd : ints.Nodup) (inside : ∀ k ∈ ints, lo ≤ k ∧ k ≤ hi)
    (count : (ints.length : Int) = hi - lo + 1) (low : lo ≤ i) (high : i ≤ hi) : i ∈ ints := by
  refine Classical.byContradiction fun out => ?_
  have longer : (i :: ints).length ≤ ((List.range ints.length).map fun n : Nat => lo + (n : Int)).length := by
    refine L3.ConstNames.nodup_length (List.nodup_cons.mpr ⟨out, nd⟩) fun k hk => ?_
    have bounds : lo ≤ k ∧ k ≤ hi := by
      rcases List.mem_cons.mp hk with rfl | hk
      · exact ⟨low, high⟩
      · exact inside k hk
    refine List.mem_map.mpr ⟨(k - lo).toNat, List.mem_range.mpr ?_, ?_⟩ <;> omega
  rw [List.length_cons, List.length_map, List.length_range] at longer
  omega

theorem filterMap_nodup {α β : Type} {f : α → Option β} (inj : ∀ a b c, f a = some c → f b = some c → a = b) :
    ∀ {l : List α}, l.Nodup → (l.filterMap f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, nd => by
    obtain ⟨out, nd'⟩ := List.nodup_cons.mp nd
    have ih := filterMap_nodup inj nd'
    cases h : f a with
    | none => rw [List.filterMap_cons_none h]; exact ih
    | some c =>
      rw [List.filterMap_cons_some h]
      refine List.nodup_cons.mpr ⟨fun mem => ?_, ih⟩
      obtain ⟨b, hb, eq⟩ := List.mem_filterMap.mp mem
      exact out (inj a b c h eq ▸ hb)

/-- The count of arms that select a value of one label: one where a label
names it, and one where an else arm covers what no label names. -/
theorem counted {variant : Option String} {int : Option Int} {arms : List (List Label)} {hasElse : Bool} {l : Label}
    (only : ∀ x ∈ arms.flatten, x.selects variant int = true ↔ x = l) (nd : arms.flatten.Nodup)
    (covered : hasElse = false → l ∈ arms.flatten) : armsSelecting variant int arms hasElse = 1 := by
  have once := selectedOnce (sel := fun x => x.selects variant int) arms only nd
  unfold armsSelecting
  dsimp only
  rw [once]
  by_cases mem : l ∈ arms.flatten
  · rw [ite_eq_left mem]
    simp
  · rw [ite_eq_right mem]
    cases hasElse with
    | true => simp
    | false => exact absurd (covered rfl) mem

end MatchArms

open MatchArms in
theorem matchSelectsExactlyOne : MatchSelectsExactlyOne := by
  intro T P _ _ tc r t arms hasElse v exact_ kinds covered typed
  obtain ⟨ints_, variants_, _⟩ := exact_ t v typed
  unfold err2Check at covered
  dsimp only at covered
  split at covered
  · cases covered
  rename_i once
  have nd := distinct once
  split at covered
  · rename_i vs hvs
    obtain ⟨n, hn, mem⟩ := variants_ vs hvs
    refine counted (l := .variant n) (fun x hx => ?_) nd fun no => ?_
    · have kind := kinds x hx
      cases x with
      | variant n' =>
        rw [hn]
        simp [Label.selects]
      | int k =>
        have kind : TypeSys.variants t = none ∧ _ := kind
        rw [hvs] at kind
        cases kind.1
    · subst no
      simp only [Bool.false_eq_true, ↓reduceIte] at covered
      split at covered
      · rename_i none_
        refine Classical.byContradiction fun out => ?_
        have : n ∈ vs.filter fun v => !arms.flatten.contains (.variant v) :=
          List.mem_filter.mpr ⟨mem, by
            show (!arms.flatten.contains (.variant n)) = true
            cases eq : arms.flatten.contains (Label.variant n) with
            | false => rfl
            | true => exact absurd (List.contains_iff_mem.mp eq) out⟩
        rw [List.isEmpty_iff.mp none_] at this
        cases this
      · cases covered
  · rename_i lo hi hvs hrange
    obtain ⟨i, hi_, low, high⟩ := ints_ lo hi hrange
    refine counted (l := .int i) (fun x hx => ?_) nd fun no => ?_
    · have kind := kinds x hx
      cases x with
      | variant n' =>
        have kind : (TypeSys.variants t).isSome = true := kind
        rw [hvs] at kind
        cases kind
      | int k =>
        rw [hi_]
        simp [Label.selects]
    · subst no
      simp only [Bool.false_eq_true, ↓reduceIte] at covered
      split at covered
      · rename_i named
        have mem := full (i := i) (filterMap_nodup ?_ nd) (fun k hk => ?_) (beq_iff_eq.mp named) low high
        · obtain ⟨x, hx, eq⟩ := List.mem_filterMap.mp mem
          split at eq
          · split at eq
            · cases eq
              exact hx
            · cases eq
          · cases eq
        · intro a b c ha hb
          split at ha
          · split at ha
            · split at hb
              · split at hb
                · cases ha
                  cases hb
                  rfl
                · cases hb
              · cases hb
            · cases ha
          · cases ha
        · obtain ⟨x, _, eq⟩ := List.mem_filterMap.mp hk
          split at eq
          · split at eq
            · rename_i inside
              cases eq
              simpa using inside
            · cases eq
          · cases eq
      · cases covered
  · rename_i hvs hrange
    cases hasElse with
    | false => cases covered
    | true =>
      refine counted (l := .int 0) (fun x hx => ?_) nd fun no => by cases no
      have kind := kinds x hx
      cases x with
      | variant n' =>
        have kind : (TypeSys.variants t).isSome = true := kind
        rw [hvs] at kind
        cases kind
      | int k =>
        have kind : _ ∧ (TypeSys.intRange t).isSome = true := kind
        rw [hrange] at kind
        cases kind.2

end Kernel
