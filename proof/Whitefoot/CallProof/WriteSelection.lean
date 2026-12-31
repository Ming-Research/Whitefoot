module

public import Whitefoot.CallProof.MemberInitial
public import Whitefoot.CallProof.WriteCopies

/-! # A launch selection in the predecessor of a member write [PAR-1] -/

@[expose] public section


namespace Kernel.CallProof

section
variable {c : Started SiteCode} {env : Env}

/-- The listed ancestor and its image in the copy a redirect selects. -/
theorem selected_ancestor {Q : Type} {m : Machine SourcePt} {views : SourcePt → SiteView Q}
    {den : Machine SourcePt → Frame SourcePt → PlaceReading Q}
    {st : Strand SourcePt} {g : Frame SourcePt} {members cells next} {i : Nat} {key : Q} {p d : Place}
    (reach : Reaches c env (Machine.start c) m) (site : AtSite c m st g members cells next)
    (selected : physical c views den m g i key p) (cover : p.covers d = true) :
    ∃ original q, den m g i key original ∧ physical c views den m g i key q ∧
      q.covers d = true ∧ q.path = original.path ∧
      Physical.Image st.redirect (Physical.Ordinary (views g.point) cells.length i key) original q := by
  unfold physical Physical.atLaunch at selected ⊢
  rw [starterRedirect_at reach site, cellCount_at site] at selected ⊢
  obtain ⟨original, at_, image⟩ := selected
  have whole := whole_redirects reach st (List.mem_of_find?_eq_some site.1)
  obtain ⟨q, actual, above, path⟩ := listed_image whole image
  exact ⟨original, q, at_, ⟨original, at_, actual⟩, ov_covers_trans above cover, path, actual⟩

theorem LayerRecord.write_selection {Q T : Type} {m : Machine SourcePt} [DecidableEq T]
    {view : LaunchReading SourcePt Q T} {end_ now : Machine SourcePt}
    {st : Strand SourcePt} {g : Frame SourcePt} {members cells next}
    {y s : StrandId} {k : MemberKey} {a : Access}
    (record : LayerRecord c env view end_ m now g y s k a)
    (reach : Reaches c env (Machine.start c) m) (site : AtSite c m st g members cells next)
    (write : a.writes = true) (out : ¬ OwnRoot y a.place.root) :
    ∃ u ∈ ((view.views g.point).member k.index).accesses, u.own = false ∧ u.use.writes = true ∧
      (u.place = none ∨ ∃ key original q, u.place = some key ∧
        launchDenotes view m g k.index key original ∧
        physical c view.views (launchDenotes view) m g k.index key q ∧ q.covers a.place = true ∧
        q.path = original.path ∧
        Physical.Image st.redirect (Physical.Ordinary (view.views g.point) cells.length k.index key) original q) := by
  obtain ⟨_, u, mem, own, writes, hit⟩ := (record.actual.ofWrite write).resolve_left out
  refine ⟨u, mem, own, writes write, ?_⟩
  rcases hit with unknown | ⟨key, p, place, selected, cover⟩
  · exact .inl unknown
  obtain ⟨original, q, data⟩ := selected_ancestor (views := view.views) (den := launchDenotes view)
    reach site selected cover
  exact .inr ⟨key, original, q, place, data⟩

end

#print axioms LayerRecord.write_selection
#print axioms selected_ancestor

end Kernel.CallProof
