module

public import Whitefoot.StateProof.Header.Backedge
public import Whitefoot.StateProof.Writes.Contents

/-!
# Presence before the writes of a loop [STATE-5]

A root that the header takes in part cannot be filled from nothing.
Follow the same version graph as `backedge_differs`, including versions
that still owe a table update. This gives its entering content without
assuming coverage of the header.
-/

@[expose] public section


namespace Kernel.StateProof.HeaderPlaces

open Growing

variable {σ : StateSetting} {cs : List ChangedPlace}

/-- A whole-root change would require the list to contain the whole
root, or to allow every value below a prefix. -/
theorem listed_partial (ok : cs.any ChangedPlace.everyValue = false)
    (part : cs.any ChangedPlace.whole = false) {ds : List ChangedPlace}
    (listed : placesListed cs ds = true) : ds.any ChangedPlace.whole = false := by
  refine List.any_eq_false.2 fun d hd whole => ?_
  obtain ⟨c, hc, takes⟩ := List.any_eq_true.1 (List.all_eq_true.1 listed d hd)
  rw [ChangedPlace.eq_of_whole whole] at takes
  have somePart := List.any_eq_false.1 part c hc
  have someValue := List.any_eq_false.1 ok c hc
  obtain ⟨p, w, a⟩ := c
  cases a <;> cases w <;> cases p <;>
    simp_all [ChangedPlace.whole, ChangedPlace.everyValue, ChangedPlace.takesIn, ChangedPlace.ownTakesIn,
      SPath.anyOffsets, List.range_succ]

/-- Every version approved by the list check needs content in one
of its predecessors to have content of its own. -/
theorem listed_absent {memo : List (String × Option Held)} {types : String → Option σ.Ty}
    {name r : String} {v : SValuation} {ty : σ.Ty} {projection : Option String}
    {known : String → Option Differing} {d : Differing}
    (ok : cs.any ChangedPlace.everyValue = false) (part : cs.any ChangedPlace.whole = false)
    (k : Ver) (prev : ∀ x e, known x = some e → ownedOf (contentIn memo x) = none)
    (checked : k.differing σ r projection cs known = some d) :
    ownedOf (nodeContent σ v memo types ⟨name, .ver k, ty⟩) = none := by
  have absent : ∀ x e, known x = some e → contentValue memo x = none := by
    intro x e h
    rw [Writes.contentValue_eq, prev x e h]
  cases k with
  | base | value => cases checked
  | write old path wk =>
    simp only [Ver.differing] at checked
    split at checked
    · next test =>
      simp only [Bool.and_eq_true, beq_iff_eq] at test
      have partial_ := listed_partial ok part test.2
      have nonempty : path.isEmpty = false := by simpa [ChangedPlace.whole] using partial_
      simp [nodeContent, nonempty, absent _ _ test.1.2, ownedOf]
    · cases checked
  | slots old src path wk =>
    simp only [Ver.differing] at checked
    split at checked
    · next test =>
      simp only [Bool.and_eq_true, beq_iff_eq] at test
      simp [nodeContent, absent _ _ test.1.2, ownedOf]
    · cases checked
  | region old before src row =>
    simp only [Ver.differing] at checked
    split at checked
    · next test =>
      have first := beq_iff_eq.1 (Bool.and_eq_true_iff.1 test).2
      simp [nodeContent, RangeSource.applyRegion, absent _ _ first, ownedOf]
    · cases checked
  | stored old call k t =>
    cases was : known old with
    | none => simp [Ver.differing, was] at checked
    | some e =>
      simp only [nodeContent, absent old e was, Option.bind_none]
      split
      · rfl
      · exact prev old e was
  | cond c choice yes no =>
    have both : ∃ e f, known yes = some e ∧ known no = some f := by
      simp only [Ver.differing] at checked
      split at checked
      · next a b => exact ⟨_, _, a, b⟩
      · next _ _ a b => exact ⟨_, _, a, b⟩
      · next _ _ _ _ _ a b => exact ⟨_, _, a, b⟩
      · cases checked
    obtain ⟨_, _, a, b⟩ := both
    simp only [nodeContent]
    split
    · exact prev _ _ a
    · exact prev _ _ b
  | joined j ins =>
    simp only [Ver.differing] at checked
    split at checked
    · next all =>
      simp only [nodeContent]
      cases which : v.took j with
      | none => rfl
      | some i =>
        dsimp only
        cases found : ins[i]? with
        | none => rfl
        | some x => exact prev x _ (beq_iff_eq.1 (List.all_eq_true.1 all x (List.mem_of_getElem? found)))
    · cases checked
  | header old places projected =>
    simp only [Ver.differing] at checked
    split at checked
    · next test =>
      simp only [Bool.and_eq_true, beq_iff_eq] at test
      have partial_ := listed_partial ok part test.2
      simp only [nodeContent, partial_, Bool.false_eq_true, ↓reduceIte, absent _ _ test.1.1]
      exact prev _ _ test.1.1
    · cases checked

/-- A back edge whose version has a content provides both contents of
the comparison, even for a root with no listed writes. -/
theorem backedge_present (laws : StateLaws σ) {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    {v : SValuation} {r old now : String} {ty : σ.Ty} {y : Owned}
    (wf : E.WellFormed = true) (wi : I.WellFormed = true)
    (kept : h.keptByNexts E nexts = true) (next : I ∈ nexts) (part : h.takesPart r = true)
    (first : E.rootVer r = some old) (last : I.rootVer r = some now) (typed : E.tyOf old = some ty)
    (finish : contentValue (evalAll σ v I) now = some y) :
    ∃ o, contentValue (evalAll σ v E) old = some o := by
  obtain ⟨ok, _, listed⟩ := backedge_listed kept next part first last
  have partial_ : (h.placesOf r).any ChangedPlace.whole = false := by
    have no := (Bool.and_eq_true_iff.1 part).2
    rw [Bool.not_eq_true'] at no
    refine List.any_eq_false.2 fun c hc whole => ?_
    obtain ⟨p, mem, rfl⟩ := List.mem_map.1 hc
    obtain ⟨here, eq⟩ := List.mem_filter.1 mem
    exact List.any_eq_false.1 no p here (Bool.and_eq_true_iff.2 ⟨eq, whole⟩)
  cases start : contentValue (evalAll σ v E) old with
  | some o => exact ⟨o, rfl⟩
  | none =>
    have nodes := backedge_nodes laws kept next
    have has := has_of_tyOf typed
    have tyOld := (tyOf_cases wf wi nodes (.inl has)).trans typed
    have empty := (contentValue_cases v wf wi nodes (.inl has)).trans start
    rw [Writes.contentValue_eq] at empty finish
    have nothing := listed_induction laws v wi typed tyOld listed (fun _ x => ownedOf x = none) empty
      (fun known name k d prev check => listed_absent ok partial_ k (fun x e was => (prev x e was).2) check)
    rw [nothing] at finish
    cases finish

end Kernel.StateProof.HeaderPlaces
