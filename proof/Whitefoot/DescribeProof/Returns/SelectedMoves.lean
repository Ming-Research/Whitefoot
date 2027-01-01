module

public import Whitefoot.DescribeProof.Returns.SelectedOperands
public import Whitefoot.StateProof.Follows

/-! # A selected argument across consumption of an ordinary binding [REF-2, STATE-3] -/

@[expose] public section

namespace Kernel.DescribeProof.Returns

open StateProof StateProof.Growing StateProof.Extend SavedPlaces HeldReferences

variable {σ : StateSetting} {S : State σ} {v w : SValuation} {a b : ArrivalAt σ}
  {r ver x : String} {t : RefTarget} {g : Held}

/-- Even an empty selection has a base in the support of the reference. -/
private theorem selection_off {p : Place} (loc : LocatedSelection S v a x t g)
    (plain : S.formal? t.root = none) (base : v.place t.root = some p)
    (safe : g.endedBy (.consume p) = false) : False := by
  obtain ⟨_, map, keys, selectors, _, _, rfl, _, _, _, proj, _, _, _, _, _, q, _, _, path, _⟩ := loc
  have noProj : t.projection = none := by rw [← proj, State.projectionOf, plain]; rfl
  have lands : LandsFrom t.projection (v.place t.root)
      (t.projection.bind (contentIn (evalAll σ v S))) map q := versionPath_lands path
  rw [noProj] at lands
  obtain ⟨z, atRoot, eq⟩ := lands
  have same : z = p := Option.some.inj (atRoot.symm.trans base)
  subst z
  have over : p.covers map = true := by
    rw [eq]
    exact covers_iff.2 ⟨rfl, q, rfl⟩
  have mem : map ∈ ((Sel.entries map keys).capture selectors).support.places :=
    List.mem_append_left _ List.mem_cons_self
  exact List.any_eq_false.mp (Bool.or_eq_false_iff.mp safe).2 map mem over

/-- The earlier operand still resolves to its chosen target after a
later argument consumes a binding. PlaceApart protects the other roots. -/
theorem selected_move (laws : StateLaws σ) (wf : S.WellFormed = true)
    (formed : (Act.write r [] .consumed ver).formedIn S = true)
    (cover : CoversUnder σ S a v)
    (taken : ActTaken σ S v a b (.write r [] .consumed ver))
    (output : ActOutput S (.write r [] .consumed ver) v w)
    (after : CoversUnder σ (S.perform (.write r [] .consumed ver)) b w)
    (chosen : (S.targetsOf S.nodes.length x).filter (RefTarget.selected v (evalAll σ v S)) = [t])
    (loc : LocatedSelection S v a x t g) (plain : S.formal? t.root = none)
    (safe : ∀ p, placeUnder σ S v r [] = some p → g.endedBy (.consume p) = false) :
    SelectedOperand (S.perform (.write r [] .consumed ver)) w b x g := by
  obtain ⟨p, y, _, under, gives, put, same, _, apart, _⟩ := taken
  obtain rfl : y = none := gives
  have place : w.place = v.place := after.2.1.trans (same.2.1.trans cover.2.1.symm)
  have took : w.took = v.took := after.1.trans (same.2.2.1.trans cover.1.symm)
  have he := FollowsProof.evalAll_kept (wellFormed_iff.1 wf) output.1
  have coverW := FollowsProof.coversUnder_same he took place cover
  obtain ⟨_, _, _, _, W⟩ :=
    Writes.write_wrote laws wf coverW formed he place under (c := none) rfl (fun e => nomatch e) put
  have wt := W.wf.wellFormed
  have sub := W.rooted.adds.nodes
  have formal := formal?_of_eq W.rooted.known W.rooted.names t.root
  have ne : t.root ≠ r := by
    intro eq
    subst r
    refine selection_off loc plain ?_ (safe p under)
    have proj : S.projectionOf t.root = none := by rw [State.projectionOf, plain]; rfl
    change placeAtPath σ S v t.root [] = some p at under
    cases h : v.place t.root <;> simp [placeAtPath, h, W.rootVer, proj] at under ⊢
    exact under
  refine ⟨t, ?_, loc.carried wf wt sub output.1 (congrFun place _) formal ?_ ?_⟩
  · rw [ClauseReads.targets_in wf wt sub (Iterations.has_of_content loc.1)]
    exact (List.filter_congr fun y hy => ClauseReads.selected_alike wf wf wt (fun _ h => h)
      sub output.1 took (targetsOf_ok (wellFormed_iff.1 wf) _ _ y hy)).trans chosen
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ev, ver', _⟩ := loc
    have mem := mem_of_lookup S.roots ver'
    have off := List.all_eq_true.1 (show S.roots.all _ = true from apart) (t.root, ev) mem
    unfold rootContent
    rw [formal, plain, same.2.1]
    cases h : a.place t.root with
    | none => rfl
    | some z =>
      have sep : z.overlaps p = false := by simpa [ne, plain, h] using off
      exact get?_put_apart put ((overlaps_comm p z).trans sep)
  · intro old ver'
    obtain ⟨z, now⟩ := Option.isSome_iff_exists.1 (W.keeps t.root (by rw [ver']; rfl))
    obtain ⟨o, was, content, type⟩ := W.current t.root z ne now
    obtain rfl : old = o := Option.some.inj (ver'.symm.trans was)
    have has := has_of_isVer (wf_rootVer wf (t.root, old) (mem_of_lookup _ ver'))
    exact ⟨z, now, type.trans (tyOf_cases wf wt sub (.inl has)),
      content.trans (content_kept (u := w) (w := w) wf wt sub (fun _ _ => rfl) has).symm⟩

end Kernel.DescribeProof.Returns
