import Whitefoot.DescribeStatements
import Whitefoot.DescribeProof.WaysKept.Heads
import Whitefoot.StateProof.Selections
import Whitefoot.OwnProofs.Overlap
import Whitefoot.StateProof.CallWrites.Places

/-! # What a call's return leaves of the store before it

`CallReturned` gives the arrival after a call: what the store holds at a place
that overlaps none the call's row writes is what it held, and each value above
a written place, itself in no written one, keeps its shape. So the head at a place changes only where a
written place covers it (`head_unwritten`). -/

namespace Kernel
namespace WaysKept

variable {σ : StateSetting}

/-! ## The places a call writes -/

section Call

variable {st : State σ} {info : CallInfo σ} {v : SValuation} {a a' : ArrivalAt σ}
  {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}

theorem callPlaces_mem {s : Store} {w : String × RowRegion} {t : RefTarget} {qs : List Place} {q : Place}
    (write : w ∈ callWrites σ info st.canon) (target : t ∈ st.targetsOf st.nodes.length w.1)
    (selected : t.selected v (evalAll σ v st) = true) (rows : rowPlaces σ st v s w.1 t w.2 = some qs)
    (mem : q ∈ qs) : (t.root, q) ∈ callPlaces σ st info v s := by
  unfold callPlaces
  exact List.mem_flatMap.2 ⟨w, write, List.mem_flatMap.2 ⟨t, List.mem_filter.2 ⟨target, selected⟩,
    List.mem_map.2 ⟨q, by rw [rows]; exact mem, rfl⟩⟩⟩

/-- What a place holds that overlaps no written one is what it held. -/
theorem held_unwritten (h : CallReturned σ st info v a a' params result) {p : Place}
    (off : ∀ w ∈ callPlaces σ st info v a.store, w.2.overlaps p = false) : a'.store.get? p = a.store.get? p :=
  h.2.2.1 p fun _ write _ target selected _ rows _ mem over => by
    have := off _ (callPlaces_mem write target selected rows mem)
    rw [this] at over
    cases over

/-- The head at a place no written place covers is the one it had. -/
theorem head_unwritten (h : CallReturned σ st info v a a' params result) {d : Place}
    (off : ∀ w ∈ callPlaces σ st info v a.store, w.2.covers d = false) :
    RowKept.SameHead (a.store.get? d) (a'.store.get? d) := by
  by_cases over : ∃ w ∈ callPlaces σ st info v a.store, d.covers w.2 = true
  · obtain ⟨w, mem, above⟩ := over
    unfold callPlaces at mem
    obtain ⟨x, write, rest⟩ := List.mem_flatMap.1 mem
    obtain ⟨t, selected, more⟩ := List.mem_flatMap.1 rest
    obtain ⟨q, listed, rfl⟩ := List.mem_map.1 more
    obtain ⟨t', qs, one, rows, all⟩ := h.2.2.2.1 x write
    rw [one] at selected
    obtain rfl := List.mem_singleton.1 selected
    rw [rows] at listed
    have ne : d ≠ q := fun eq => by
      have this : q.covers d = false := off _ mem
      rw [← eq, ov_covers_refl] at this
      cases this
    obtain ⟨hp, tg, ps, qs', before, after, length⟩ | ⟨m, n, before, after, numbers⟩ :=
      StateProof.CallWrites.ancestors_agg (all q listed).2.2.2 above ne fun y hy => off _ hy
    · rw [StateProof.ownedAt_get before, StateProof.ownedAt_get after]
      exact .agg length
    · rw [StateProof.ownedAt_get before, StateProof.ownedAt_get after]
      exact .keyed numbers
  · have same := held_unwritten h (p := d) fun w mem => by
      rw [Place.overlaps, off w mem, Bool.false_or]
      exact Bool.eq_false_iff.2 fun above => over ⟨w, mem, above⟩
    rw [same]
    exact .same _

/-- A call that is passed no reference writes no place. -/
theorem writes_none (none_ : info.refs = []) (canon : String → String) : callWrites σ info canon = [] := by
  unfold callWrites
  refine List.filterMap_eq_nil_iff.2 fun w _ => ?_
  unfold CallInfo.actualWrite
  rw [none_]
  rfl

end Call

end WaysKept
end Kernel
