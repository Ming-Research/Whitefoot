module

public import Whitefoot.ReadProgram.Reader
public import Whitefoot.ReadRecords.InstanceNamesProof

@[expose] public section


namespace Kernel.ReadProgram
open ReadRecords (frame_injective component_injective natChars_injective)

private theorem stringFrame {xs ys : List String} {a b : List Char}
    (h : Modules.frame Modules.component xs a = Modules.frame Modules.component ys b) :
    xs = ys ∧ a = b :=
  frame_injective (fun _ _ _ _ => component_injective) xs ys a b h

theorem reportKey_injective {x y : Report} (h : reportKey x = reportKey y) : x = y := by
  rcases x with ⟨s,rule,⟨⟨path,file⟩,start,stop⟩,payload,repair⟩
  rcases y with ⟨t,rule',⟨⟨path',file'⟩,start',stop'⟩,payload',repair'⟩
  have chars := congrArg String.toList h
  simp only [reportKey, offsetChars, String.toList_ofList] at chars
  obtain ⟨stage, chars⟩ := natChars_injective chars
  have stage := Nat.add_left_cancel stage
  obtain ⟨rfl, h0⟩ := stringFrame chars
  obtain ⟨rfl, h1⟩ := component_injective h0
  obtain ⟨_, h1⟩ := natChars_injective h1
  obtain ⟨rfl, h2⟩ := natChars_injective h1
  obtain ⟨_, h2⟩ := natChars_injective h2
  obtain ⟨rfl, h3⟩ := natChars_injective h2
  obtain ⟨rfl, h4⟩ := component_injective h3
  obtain ⟨rfl, h5⟩ := stringFrame h4
  obtain ⟨repairEq, _⟩ := stringFrame h5
  have st : s = t := by cases s <;> cases t <;> first | rfl | contradiction
  have same : repair = repair' := by cases repair <;> cases repair' <;> simp_all
  rw [st,same]

private theorem selected {xs : List Report} {r : Report}
    (eq : (xs.mergeSort earlier).head? = some r) :
    r ∈ xs ∧ ∀ q ∈ xs, reportKey r ≤ reportKey q := by
  have perm := List.mergeSort_perm xs earlier
  have order := List.pairwise_mergeSort (le := earlier)
    (by
      intro a b c h k
      exact decide_eq_true (Std.le_trans (of_decide_eq_true h) (of_decide_eq_true k)))
    (by
      intro a b
      simp only [earlier, Bool.or_eq_true, decide_eq_true_eq]; exact Std.le_total) xs
  cases sorted : xs.mergeSort earlier with
  | nil => rw [sorted] at eq; cases eq
  | cons x rest =>
    rw [sorted] at eq perm order
    cases eq
    refine ⟨perm.subset List.mem_cons_self, ?_⟩
    intro q h
    rcases List.mem_cons.mp (perm.symm.subset h) with rfl | tail
    · exact Std.le_refl _
    · exact of_decide_eq_true ((List.pairwise_cons.mp order).1 _ tail)

private theorem absent {xs : List Report} :
    (xs.mergeSort earlier).head? = none ↔ xs = [] := by
  rw [List.head?_eq_none_iff]
  constructor
  · intro e
    have perm := (List.mergeSort_perm xs earlier).symm
    rw [e] at perm
    exact perm.eq_nil
  · rintro rfl; exact (List.mergeSort_perm [] earlier).eq_nil

theorem selects : Modules.SelectsByContent selectReport := by
  unfold selectReport
  refine ⟨?_, ?_, ?_⟩
  · intro xs ys perm
    dsimp only
    cases a : (xs.mergeSort earlier).head? with
    | none =>
      have empty := absent.mp a
      subst xs
      cases perm.symm.eq_nil
      rw [a]
    | some x =>
      obtain ⟨inX, minX⟩ := selected a
      cases b : (ys.mergeSort earlier).head? with
      | none =>
        have h := perm.subset inX
        rw [absent.mp b] at h
        contradiction
      | some y =>
        obtain ⟨inY, minY⟩ := selected b
        rw [reportKey_injective (Std.le_antisymm (minX y (perm.symm.subset inY)) (minY x (perm.subset inX)))]
  · intro xs r h
    obtain ⟨⟨s,t⟩, eq, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨s,(selected eq).1⟩
  · intro xs
    simp only [Option.map_eq_none_iff, absent]

end Kernel.ReadProgram
