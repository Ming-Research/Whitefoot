module

public import Whitefoot.DescribeProof.Returns.PartsReplaced
public import Whitefoot.DescribeProof.RootsOnce

/-!
# Each root holds values of its type after a call [TYPE-2]

A root the call writes takes the parts the arguments select (`PartsReplaced.lean`).
Every other root observes what it did, since the written places lie apart from it.
A state lists a root once (`OneEach`), so its version there is the one it is looked
up by, and the root has one type.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.Writes StateProof.WholeTyped StateProof.CallWrites OwnWriteTyped RootsMade

variable {σ : StateSetting} {st : State σ} {a a' : ArrivalAt σ} {u : SValuation} {written : List (String × Place)}

/-- What the state observes after a call is typed. `parts` gives, over each written
place, a part that holds values of its type before and after, to which steps of types
lead; `formals` what the state asks of a parameter's referent the call writes to. -/
theorem store_typed (laws : StateLaws σ) (cover : CoversUnder σ st a u) (well : st.WellFormed = true)
    (once : OneEach st) (rooted : st.formalsRooted = true) (same : a.sameBut a')
    (changed : StateProof.CallWrites.Changed (fun q => ∃ r, (r, q) ∈ written) a.store a'.store)
    (quiet : ∀ z, (∀ w ∈ written, w.2.covers z = false) → SameShape a.store a'.store z)
    (separate : ∀ x ∈ written, ∀ y ∈ written, y.2.covers x.2 = true → y.1 = x.1)
    (kept : lookupsKept st a a' written = true) (apart : ∀ w ∈ written, PlaceApart st a' w.1 w.2 true)
    (parts : ∀ w ∈ written, ∃ x : Place × σ.Ty, x.1.covers w.2 = true ∧ Part a.store a'.store x ∧
      ∃ y ∈ rootPlaces st a w.1, ∃ q, x.1 = y.1.below q ∧ TypeLeads σ (tagsAt a.store y.1) y.2 q x.2)
    (formals : ∀ w ∈ written, ∀ d c ty, st.formal? w.1 = some d → a.capture d = some c →
      (st.rootVer w.1).bind st.tyOf = some ty → ReferentThere σ a.store ty c ∧
        ∀ o ∈ d.regions σ (frozenIndex st a.entry (a.inputs d) d) false,
          Selecting σ (fun x => frozenIndex st a.entry (a.inputs d) d (.name x)) o ty) : StoreTyped σ st a' := by
  refine storeTyped_of fun r ver mem => ⟨Growing.wf_rootVer well _ mem, ?_⟩
  have hold := once.listed_ver mem
  obtain ⟨ty, hty⟩ := tyOf_of_has (has_of_isVer (Growing.wf_rootVer well _ mem))
  obtain ⟨p, hp, agree⟩ := cover.2.2.2.1 (r, ver) mem
  replace hp : a.place r = some p := hp
  dsimp only at agree
  obtain ⟨xs, each, over⟩ := parts_over (written := written) (r := r)
    (P := fun x : Place × σ.Ty => Part a.store a'.store x ∧
      ∃ y ∈ rootPlaces st a r, ∃ q, x.1 = y.1.below q ∧ TypeLeads σ (tagsAt a.store y.1) y.2 q x.2)
    fun w hw eq => by
      obtain ⟨x, above, part, led⟩ := parts w hw
      rw [eq] at led
      exact ⟨x, ⟨part, led⟩, above⟩
  have params : ∀ d, st.formal? r = some d → ∀ x ∈ d.parameter :: d.params,
      (a.place x).bind a.entry.get? = contentIn (evalAll σ u st) (entryVerName x) :=
    fun d hd x hx => (parameters_held cover rooted mem hd x hx).2
  cases hd : st.formal? r with
  | none =>
    have roots : rootPlaces st a r = [(p, ty)] := by
      simp only [rootPlaces, hold, Option.bind_some, hty, hd, hp, Option.map_some, Option.toList_some]
    refine ordinary_typed laws hd hp hty same.2.1 (held_typed cover mem hd hp hty) (fun x hx => (each x hx).1)
      (fun x hx => ?_) (fun w hw meet => ?_) quiet
    · obtain ⟨_, y, hy, q, eq, way⟩ := each x hx
      rw [roots] at hy
      obtain rfl := List.mem_singleton.1 hy
      exact ⟨q, eq, way⟩
    · by_cases mine : w.1 = r
      · exact over w hw mine
      · have off := placeApart_ordinary (apart w hw) mem mine hd (by rw [same.2.1]; exact hp)
        rw [off] at meet
        cases meet
  | some d =>
    by_cases mine : ∃ w ∈ written, w.1 = r
    · obtain ⟨w, hw, rfl⟩ := mine
      have agreed := agree
      unfold RootAgreement at agree
      rw [hd] at agree
      dsimp only at agree
      obtain ⟨c, ty', F⟩ := Iterations.formalParts_of laws agree
      obtain rfl := Option.some.inj (hty.symm.trans F.verTy)
      have cap := (formal_frame cover rooted mem hd F).1
      have roots : rootPlaces st a w.1 = c.typedPlaces ty := by
        simp only [rootPlaces, hold, Option.bind_some, hty, hd, cap, Option.map_some, Option.getD_some]
      obtain ⟨there, sel⟩ := formals w hw d c ty hd cap (by rw [hold, Option.bind_some, hty])
      refine formal_typed laws hd mem cap hty same F.held (typed_agreement laws hp agreed params) there sel
        (fun x hx => (each x hx).1) (fun x hx => ?_) over quiet separate kept fun x hx _ => apart x hx
      have led := (each x hx).2
      rw [roots] at led
      exact led
    · refine typed_agreement laws (memo := evalAll σ u st) (p := p) (by rw [same.2.1]; exact hp) ?_ fun d' hd' x hx => ?_
      · rw [same.1]
        exact rootAgreement_store (reads_kept laws cover rooted changed same kept
          (fun y hy => mine ⟨(r, y), hy, rfl⟩) mem
          (fun q ⟨r0, hq⟩ => ⟨r0, fun eq => mine ⟨(r0, q), hq, eq⟩, apart (r0, q) hq⟩) hp) agree
      · rw [same.2.1, same.1]
        exact params d' hd' x hx

end Kernel.DescribeProof.Returns
