module

public import Whitefoot.PartReadsListed

/-!
# From a row or a current contract read to a path's selection steps

An observation can extend beyond the step. A shorter observation must
name a whole part. Compare only the offsets already evaluated at the step.
-/

@[expose] public section


namespace Kernel

theorem NamedPart.names_at {n : NamedPart} {same : String → Term → Bool}
    {path : SPath} {k : Nat} {s : SStep} (step : path[k]? = some s)
    (covers : k < n.steps.length ∨ n.whole = true)
    (matchesAt : ∀ i ≤ k, ∀ a b, n.steps[i]? = some a → path[i]? = some b → a.meets same b = true) :
    n.names same (path.take k) s = true := by
  have lt := (List.getElem?_eq_some_iff.mp step).1
  have compared : ∀ m ≤ k,
      (n.steps.zip (path.take m)).all (fun (a, b) => a.meets same b) = true := by
    intro m bound
    apply List.all_eq_true.mpr
    rintro ⟨a, b⟩ mem
    obtain ⟨i, atPair⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨atName, atStep⟩ := List.getElem?_zip_eq_some.mp atPair
    have idx := (List.getElem?_eq_some_iff.mp atStep).1
    rw [List.length_take] at idx
    rw [List.getElem?_take_of_lt (by omega)] at atStep
    exact matchesAt i (by omega) a b atName atStep
  unfold NamedPart.names
  rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt lt)]
  split
  · rename_i short
    have at_ : n.steps[k]? = some n.steps[k] := List.getElem?_eq_getElem short
    refine Bool.and_eq_true_iff.mpr ⟨compared k (Nat.le_refl _), ?_⟩
    rw [at_]
    show (n.steps[k].meets same s || n.steps[k].readsTag s) = true
    rw [matchesAt k (Nat.le_refl _) _ _ at_ step, Bool.true_or]
  · rename_i short
    exact Bool.and_eq_true_iff.mpr ⟨covers.resolve_left short, compared k (Nat.le_refl _)⟩

variable {σ : StateSetting}

/-- The source of a name is either a row entry or a read of the current
referent. An entry-only contract read cannot witness the latter. -/
theorem FormalReads.named_of_source {d : FormalReads} {n : NamedPart}
    (source : (∃ r ∈ d.rows, r.namedPart = n) ∨
      ∃ req : Bool, ∃ u ∈ (if req then d.requirements else d.postconditions),
        u.selection = some false ∧ u.term.namedPart (u.keepPosition σ d req) = some n) :
    n ∈ d.namedParts σ := by
  unfold FormalReads.namedParts
  rcases source with ⟨r, mem, rfl⟩ | ⟨req, u, mem, current, read⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨r, mem, rfl⟩))
  · cases req with
    | true =>
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_filterMap.mpr ⟨u, mem, by simp [current, read]⟩))
    | false =>
      exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨u, mem, by simp [current, read]⟩)

theorem State.partListed_of_path {st : State σ} {derives : State σ → Obligation → Bool}
    {root : String} {path : SPath} {k : Nat} {s : SStep} {d : FormalReads} {n : NamedPart}
    (formal : st.formal? root = some d) (named : n ∈ d.namedParts σ) (step : path[k]? = some s)
    (covers : k < n.steps.length ∨ n.whole = true)
    (matchesAt : ∀ i ≤ k, ∀ a b, n.steps[i]? = some a → path[i]? = some b →
      a.meets (st.isPosition derives d) b = true) :
    st.partListed derives root (path.take k) s = true := by
  unfold State.partListed
  rw [formal]
  exact Bool.or_eq_true_iff.mpr (.inr
    (List.any_eq_true.mpr ⟨n, named, NamedPart.names_at step covers matchesAt⟩))

end Kernel
