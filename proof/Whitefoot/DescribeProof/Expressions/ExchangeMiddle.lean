import Whitefoot.StateProof.Follows
import Whitefoot.DescribeProof.Forms.Writing

/-!
# The versions between the writes of an exchange [OP-11]
-/

namespace Kernel.DescribeProof

open StateProof StateProof.Extend StateProof.Writes StateProof.FollowsProof

variable {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ} {held out : SValuation → Prop}
  {i : Act σ} {l r : PlaceAt} {right fst : String} {p q : Place} {y : Held} {z : SValuation}

/-- The output valuation gives the original nodes the same contents.
Use it to compute the new versions, including the selected version of
a write through a reference. -/
theorem exchange_wrote (laws : StateLaws σ) (wf : st.WellFormed = true)
    (wi : l.writing right fst = some i) (formed : i.formedIn st = true)
    (taken : ActsTaken σ st [i] a b held out) (places : b.place = a.place)
    (put : a.store.put p (some y) = some b.store)
    (written : ∀ v, held v → CoversUnder σ st a v → WrittenAt st v a p (some y) i)
    (hz : out z) (after : CoversUnder σ (st.perform i) b z) :
    ∃ v, held v ∧ CoversUnder σ st a v ∧ evalAll σ z st = evalAll σ v st ∧
      z.place = v.place ∧ z.took = v.took ∧
      ∃ root old ty base path, Wrote st (st.perform i) a z root old ty base p path (some y) := by
  have from_ : FromAct st i a b held z := by
    cases taken with
    | cons _ _ _ _ _ _ _ _ _ rest => cases rest; exact hz
  obtain ⟨v, hv, before, keeps⟩ := FormsProof.fromAct_keeps from_
  have same := evalAll_kept (wellFormed_iff.1 wf) keeps
  have at_ := after.2.1.trans (places.trans before.2.1.symm)
  have took := after.1.trans ((FormsProof.acts_back taken ⟨z, hz, after⟩).2.2.1.trans before.1.symm)
  have covers := coversUnder_same same took at_ before
  have target := written v hv before
  refine ⟨v, hv, before, same, at_, took, ?_⟩
  cases through : l.through with
  | none =>
    cases root : l.root with
    | none => simp [PlaceAt.writing, through, root] at wi
    | some name =>
      simp only [PlaceAt.writing, through, root, Option.map_some, Option.some.injEq] at wi
      subst i
      obtain ⟨place, value⟩ := target
      exact ⟨name, write_wrote laws wf covers formed same at_ place value (by intro e; cases e) put⟩
  | some ref =>
    simp only [PlaceAt.writing, through, Option.some.injEq] at wi
    subst i
    obtain ⟨⟨t, one, place⟩, value⟩ := target
    have selected := (List.mem_filter.1 (show t ∈
      (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) by
        rw [one]; exact List.mem_singleton_self _)).2
    obtain ⟨pre, post, split_, others⟩ := selected_split one
    have holds : z.holds = v.holds := by
      funext c
      unfold SValuation.holds
      rw [took]
    exact ⟨t.root, through_wrote wf covers formed split_ selected others same at_ holds place value
      (by intro e; cases e) put⟩

/-- Replacing the whole value may change its version and all its parts.
The address of the binding itself does not use those parts. -/
theorem exchange_whole (laws : StateLaws σ) (wf : st.WellFormed = true)
    {v : SValuation} (before : CoversUnder σ st a v) (places : z.place = v.place)
    {root old : String} {ty : σ.Ty} {base : Place} {path : Path}
    (change : Wrote st (st.perform i) a z root old ty base p path (some y))
    (direct : r.through = none) (whole : r.path = []) (is_ : r.Is st a v q) :
    r.Is (st.perform i) b z q := by
  refine ⟨fun name named => ?_, fun ref ref_ => by rw [direct] at ref_; cases ref_⟩
  obtain ⟨found, own⟩ := is_.1 name named
  refine ⟨?_, own⟩
  rw [whole] at found ⊢
  change placeAtPath σ st v name [] = some q at found
  obtain ⟨ver, was⟩ := placeAtPath_root found
  have plain := placeAtPath_nil laws wf before was found
  obtain ⟨new, now⟩ := Option.isSome_iff_exists.1 (change.keeps name (by rw [was]; rfl))
  change placeAtPath σ (st.perform i) z name [] = some q
  unfold placeAtPath at found ⊢
  rw [places, now, change.rooted.projectionOf, plain]
  rw [was, plain] at found
  cases loc : v.place name <;> rw [loc] at found <;> exact found

end Kernel.DescribeProof
