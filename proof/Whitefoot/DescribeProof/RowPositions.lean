module

public import Whitefoot.CallPlaces
public import Whitefoot.StateCallLengths
public import Whitefoot.ViewsProof.Program

/-!
# The positions of a function's row are its by-value parameters [EFF-1, EFF-2]

An index enters a path of a row only through a value parameter of the same
function. EFF-2 gives it of each function with a body: every declared entry is
at or above an access the body exhibits, and such an access is cut before the
first position that is no value parameter. Nothing here reads an execution.

That such a parameter is an integer is no consequence of these judgments:
neither EFF-1's check of a row nor EFF-2's reads the type of a position.
-/

@[expose] public section


namespace Kernel.DescribeProof.RowPositions

theorem static_named (values : List String) :
    ∀ steps : List RStep, ∀ s ∈ staticPrefix values steps, ∀ n ∈ s.names, n ∈ values
  | [], _, h => by simp [staticPrefix] at h
  | s :: rest, t, h => by
    unfold staticPrefix at h
    split at h
    · rename_i keep
      rcases List.mem_cons.mp h with same | tail
      · intro n hn
        rw [same] at hn
        exact List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp keep).2 n hn)
      · exact static_named values rest t tail
    · cases h

/-- Each position of a region is one its written path names. -/
theorem region_named {r : RowRegion} {p : List RStep} (h : writtenAs r p = true) :
    ∀ n ∈ r.positions, ∃ s ∈ p, n ∈ s.names := by
  have code := CallPlaces.code_of_written h
  obtain ⟨a, sel, c⟩ := r
  have below : ∀ q : SPath, ∀ n ∈ q.subscripts, ∃ s ∈ q.map SStep.code, n ∈ s.names := by
    intro q n hn
    obtain ⟨s, hs, eq⟩ := List.mem_filterMap.mp hn
    cases s with
    | index i =>
      cases eq
      exact ⟨.index n, List.mem_map.mpr ⟨_, hs, rfl⟩, List.mem_singleton.mpr rfl⟩
    | field _ => cases eq
    | payload _ _ => cases eq
  unfold RowRegion.code at code
  dsimp only at code
  obtain ⟨mid, selected, whole⟩ := Option.map_eq_some_iff.mp code
  rw [← whole]
  intro n hn
  rcases List.mem_append.mp hn with front | last
  · rcases List.mem_append.mp front with first | here
    · obtain ⟨s, hs, named⟩ := below a n first
      exact ⟨s, List.mem_append_left _ (List.mem_append_left _ hs), named⟩
    · have inner : ∃ s ∈ mid, n ∈ s.names := by
        cases sel with
        | interval lo hi => cases selected; exact ⟨_, List.mem_singleton.mpr rfl, here⟩
        | page i => cases selected; exact ⟨_, List.mem_singleton.mpr rfl, here⟩
        | segment i => cases selected; exact ⟨_, List.mem_singleton.mpr rfl, here⟩
        | _ => exact absurd here List.not_mem_nil
      obtain ⟨s, hs, named⟩ := inner
      exact ⟨s, List.mem_append_left _ (List.mem_append_right _ hs), named⟩
  · obtain ⟨s, hs, named⟩ := below c n last
    exact ⟨s, List.mem_append_right _ hs, named⟩

section Accepted

variable {σ : StateSetting} {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K] {prog : Prog T K}
  {states : String → Nat → OverlapAt T} {f : Fn T K} {b : BodyView T}

/-- The names of a declared entry of a function with a body are its value
parameters. A call of the function itself can be the access that exhibits it. -/
theorem entry_named (accepts : Accepted prog states) (hf : f ∈ prog) (hb : f.body = some b)
    {e : Entry} (he : e ∈ f.boundary.row) : ∀ s ∈ e.steps, ∀ n ∈ s.names, n ∈ f.boundary.valueParams := by
  have judged := (ViewsProof.accepted_function accepts hf hb).2.2
  unfold eff2Check at judged
  dsimp only at judged
  split at judged
  · cases judged
  · split at judged
    · cases judged
    · rename_i all
      have shown : ¬ ((!(exhibited prog f.boundary b).any e.exhibitedBy) = true) := List.find?_eq_none.mp all e he
      have shown : (exhibited prog f.boundary b).any e.exhibitedBy = true := by
        cases h : (exhibited prog f.boundary b).any e.exhibitedBy with
        | true => rfl
        | false => exact absurd (by rw [h]; rfl) shown
      obtain ⟨a, listed, shows⟩ := List.any_eq_true.mp shown
      unfold Entry.exhibitedBy at shows
      have front := List.isPrefixOf_iff_prefix.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp shows).1).2
      unfold exhibited at listed
      obtain ⟨i, _, listed⟩ := List.mem_flatMap.mp listed
      obtain ⟨x, _, made⟩ := List.mem_filterMap.mp listed
      unfold project at made
      split at made
      · cases made
        intro s hs
        exact static_named f.boundary.valueParams (b.rowAccess i x).path.steps s (front.subset hs)
      · cases made

/-- The positions of the regions the states read of a function's row are by-value
parameters of the signature it is entered by. -/
theorem row_values (accepts : Accepted prog states) (hf : f ∈ prog) (hb : f.body = some b)
    {sig : EntrySig σ} {tyOf : T → σ.Ty} (agree : CallViewsAgree sig.fn sig tyOf f.boundary) (x : String) :
    ∀ row ∈ (formalReads σ sig x).rows, ∀ n ∈ row.positions, ∃ ty, (n, ty, false) ∈ sig.params := by
  have form := (ViewsProof.accepted_function accepts hf hb).2.1
  have of_region : ∀ r ∈ rowRegions σ sig.fn x, ∀ n ∈ r.positions, ∃ ty, (n, ty, false) ∈ sig.params := by
    intro r hr n hn
    obtain ⟨e, he, _, written⟩ := region_entry agree form hr
    obtain ⟨s, hs, named⟩ := region_named written n hn
    obtain ⟨p, hp, name⟩ := List.mem_map.mp (entry_named accepts hf hb he s hs n named)
    obtain ⟨hp, owned⟩ := List.mem_filter.mp hp
    have here : n ∈ sig.params.map (·.1) := by
      rw [agree.params]
      exact List.mem_map.mpr ⟨p, hp, name⟩
    obtain ⟨⟨m, ty, isRef⟩, hq, same⟩ := List.mem_map.mp here
    have same : m = n := same
    subst same
    have mode : isRef = (p.mode != .owned) := agree.modes _ hq p hp name.symm
    have value : isRef = false := by rw [mode, bne, owned]; rfl
    rw [value] at hq
    exact ⟨ty, hq⟩
  intro row mem n hn
  rcases List.mem_append.mp mem with read | write
  · refine of_region row.readWord (mem_rowRegions.mpr (.inr (List.mem_map.mpr ⟨row, read, rfl⟩))) n ?_
    unfold RowRegion.readWord
    split
    · rename_i pages
      unfold RowRegion.positions at hn ⊢
      rw [pages] at hn
      exact hn
    · exact hn
  · refine of_region row (mem_rowRegions.mpr (.inl ?_)) n hn
    obtain ⟨⟨y, r⟩, listed, eq⟩ := List.mem_filterMap.mp write
    dsimp only at eq
    split at eq
    · rename_i at_
      cases eq
      rw [← eq_of_beq at_]
      exact listed
    · cases eq

end Accepted

end Kernel.DescribeProof.RowPositions
