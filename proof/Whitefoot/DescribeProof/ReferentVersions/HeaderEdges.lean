import Whitefoot.DescribeProof.ReferentVersions.HeaderValues
import Whitefoot.DescribeProof.ReferentVersions.Outer
import Whitefoot.DescribeProof.HeaderParts

/-!
# Parameter versions on the two incoming loop edges (#2199)

On entry the overlay mixes two operands already equal at each row
cut. On a back edge use the checked list of changes to compare the
selected input with the entering operand before restricting the overlay.
-/

namespace Kernel.ReferentVersions

open StateProof StateProof.Growing StateProof.Iterations StateProof.HeaderPlaces FormsProof

variable {σ : StateSetting} {row : List RowEntry} {a : ArrivalAt σ} {v w : SValuation}
  {entering input : State σ} {h : HeaderInfo} {nexts : List (State σ)} {prior : Store}

theorem AtFormals.headerEdges (derives : State σ → Obligation → Bool)
    (arrived : ArrivesAtHeader σ entering h nexts input a v)
    (inputs : HeaderInputs σ entering h a v w) (kept : h.keptByNexts entering nexts = true)
    (cover : CoversUnder σ input a v)
    (start : AtFormals entering v (ValueAt σ row prior))
    (incoming : AtFormals input v (ValueAt σ row a.store))
    (stored : ∀ r d, entering.formal? r = some d → r ∈ h.overlayRoots → ∀ ty c,
      input.tyOf (entryVerName r) = some ty → contentIn (evalAll σ v input) d.capture = some c →
      ReferentThere σ a.store ty c)
    (cuts : ∀ r d, entering.formal? r = some d → r ∈ h.overlayRoots →
      (h.placesOf r).any ChangedPlace.whole = false → ∀ ev ty c o x,
      entering.rootVer r = some ev → entering.tyOf ev = some ty →
      contentIn (evalAll σ v entering) d.capture = some c →
      contentValue (evalAll σ v entering) ev = some o → captureContents a.store c = some x →
      let m := headerOverlay σ d.mode.isSome o x ty (h.placesOf r)
      (∀ p, HeaderChange (namedAt σ (h.placesOf r) d.mode.isSome ty)
        (roomsAt σ (h.placesOf r) d.mode.isSome ty) o m p →
        ∃ q, TypedCut σ row d ty c o a.store q ∧ q <+: p) ∧
      (input ∈ nexts → ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter →
        ∀ cut z, CutPath e c cut z → StateProof.Reaches m cut ∧ StateProof.Reaches x cut)) :
    AtFormals (header σ derives entering h).readMeasures w (ValueAt σ row a.store) := by
  obtain ⟨laws, wf, all, formed, arrival⟩ := arrived
  have shares := sharesRoots_of wf all (headerParts_of laws formed) arrival
  have edge : input = entering ∨ input ∈ nexts := by
    cases arrival with
    | base => exact .inl rfl
    | next _ _ _ _ _ _ _ member _ _ _ _ _ _ _ _ _ _ => exact .inr member
  have values : ∀ n ∈ entering.nodes, n ∈ input.nodes := by
    rcases edge with eq | next
    · rw [eq]
      exact fun _ h => h
    exact backedge_nodes laws kept next
  have rooted := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp kept).1).1
  refine AtFormals.atHeader laws derives wf formed shares rooted values kept edge ?_ cover incoming
    inputs.1 inputs.2.2.2 stored ?_
  · intro r d ver formal root
    obtain ⟨_, _, _, old, _, _, val⟩ := start r d formal
    cases old.symm.trans root
    exact val.present
  intro r d formal written partial_ ev ty c prev first type last entryTy cap now there range x actual
  obtain ⟨old, t, saved, oldRoot, oldType, oldCap, before⟩ := start r d formal
  have same := Option.some.inj (oldRoot.symm.trans first)
  subst old
  have hasCap := has_of_isVal (wf_known wf (r, d) (known_of_formal formal)).2
  have savedEq := Option.some.inj (oldCap.symm.trans ((content_cases v wf shares.wf values (.inl hasCap)).symm.trans cap))
  subst saved
  have hasTy := has_of_isVer (wf_known wf (r, d) (known_of_formal formal)).1
  have inputTy := (tyOf_cases wf shares.wf values (.inl hasTy)).trans oldType
  have typeEq := Option.some.inj (inputTy.symm.trans entryTy)
  subst t
  obtain ⟨o, oldVal⟩ := Option.isSome_iff_exists.mp before.present
  rw [oldVal] at before
  refine ⟨o, oldVal, ?_⟩
  obtain ⟨paths, reach⟩ := cuts r d formal written partial_ ev ty c o x first type oldCap oldVal actual
  obtain ⟨_, plan⟩ := CallCuts.of_paths range paths
  have laid := overlay_differs d.mode.isSome o x ty (h.placesOf r)
  have mix := headerOverlay_mix (σ := σ) d.mode.isSome o x ty (h.placesOf r) o (.left o x)
  rcases edge with eq | next
  · subst input
    have eqVer := Option.some.inj (last.symm.trans first)
    subst prev
    rw [oldVal] at now
    apply before.assembled laws actual there (named_closed _ _ _) laid mix plan
    intro e mem cat param cut z path
    have left : o.at? cut = ownedAt a.store z := now.agrees e mem cat param cut z path
    have right := agrees_entry a.store e c cut z path
    rw [actual] at right
    change x.at? cut = ownedAt a.store z at right
    exact (mix.at_same (left.trans right.symm)).trans left
  have part := (partial_list formed formal written (by
    intro b hb eq
    exact Bool.eq_false_iff.mpr (List.any_eq_false.mp partial_ b.2
      (List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb, beq_iff_eq.mpr eq⟩, rfl⟩)))).1
  obtain ⟨y, finish⟩ := Option.isSome_iff_exists.mp now.present
  rw [finish] at now
  have change := backedge_differs laws wf shares.wf formed kept next cover part first last type oldVal finish
  rw [projection_mode formal] at change
  have listed := (backedge_listed kept next part first last).1
  obtain ⟨takes, room⟩ := overlay_takes laws listed d.mode.isSome o x ty
  exact before.header laws now actual there (named_closed _ _ _) change laid takes room mix (reach next) plan

end Kernel.ReferentVersions
