module

public import Whitefoot.DescribeProof.HeldReferences.Parts
public import Whitefoot.DescribeProof.WaysKept.HostLayout

/-! # A selection at its point of formation [PRE-1, REF-1] -/

@[expose] public section

namespace Kernel.DescribeProof.HeldReferences
open StateProof Kernel.WaysKept

/-- The input reference is settled at the map. The act supplies the
entry places and dependencies, even when the map has no projection. -/
theorem selection_settled {σ : StateSetting} (laws : StateLaws σ)
    {st : State σ} {v : SValuation} {a : ArrivalAt σ} (cover : CoversUnder σ st a v)
    {name map set : String} {t ty ty0 el : σ.Ty} {extent : Term}
    {A : Place → σ.Ty → Prop} {tg target : RefTarget} {p : Place} {ms : List Place} {h : Held}
    (taken : mapEntriesAt σ st v a name map set t extent = true)
    (made : st.entriesTarget (st.canon map) (st.canon set) tg = some target)
    (input : contentIn (evalAll σ v st) (st.canon map) = some (.ref p ms))
    (output : v.own name = some h) (refers : σ.referent t = some ty)
    (was : Settled σ st v a.store A tg (.ref p ms) ty0)
    (entry : σ.entry ty0 = some el) (elem : σ.element ty = some el)
    (layout : σ.slotsPath ty0 = [Layout.slots])
    (there : (ownedAt a.store p).isSome = true) :
    Settled σ st v a.store (Reached σ a.store A) target h ty ∧
      WalkPlaced st v a.store (Reached σ a.store A) target h ∧
      (∀ x tp, (x, tp) ∈ h.typedPlaces ty → Reached σ a.store A x tp) ∧
      (Aligned σ a.store A → Aligned σ a.store (Reached σ a.store A)) := by
  obtain ⟨_, _, _, q, ss, keys, refTy, held, _, _, _, _, typed, own, _⟩ := mapEntriesAt_parts taken
  rw [input] at held
  cases held
  rw [refers] at refTy
  cases refTy
  rw [output] at own
  cases own
  unfold State.entriesTarget at made
  obtain ⟨ver, _, rfl⟩ := Option.map_eq_some_iff.mp made
  simp only [captureTyped, Bool.and_eq_true] at typed
  have settled := entries_settled laws cover (q := q) (ss := ss) was entry elem layout keys
    typed.1.1.2 there ver (st.canon map) (st.canon set)
  refine ⟨settled, walkPlaced_of_settled settled, ?_, aligned_reached laws⟩
  have parent : A p ty0 := by
    rcases was.places (p, ty0) List.mem_cons_self with present | word
    · exact present
    · exact (word.type.whole none _ _ (.entry 0 el entry)).elim
  intro x tp mem
  obtain ⟨e, declared, mem⟩ := List.mem_flatMap.mp mem
  rw [elem] at declared
  obtain rfl := List.mem_singleton.mp declared
  obtain ⟨place, selected, eq⟩ := List.mem_map.mp mem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  obtain ⟨key, _, rfl⟩ := List.mem_map.mp selected
  refine ⟨p, ty0, parent, σ.toRelSetting.slotPath ty0 (Sparse.index key), ?_, ?_⟩
  · simp only [Place.entry, RelSetting.slotPath, layout, List.cons_append, List.nil_append]
  · have path := TypeLeads.cons (tags := tagsAt a.store p)
      (σ.toRelSetting.slotPath ty0 (Sparse.index key)) [] _ _ (.entry _ _ entry) (.nil _ _)
    rw [List.append_nil] at path
    exact path

end Kernel.DescribeProof.HeldReferences
