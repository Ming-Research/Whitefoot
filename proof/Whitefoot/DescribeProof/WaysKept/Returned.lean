import Whitefoot.DescribeStatements
import Whitefoot.OwnProofs.Overlap

/-! # What a call's return leaves of the store before it

`CallReturned` gives the arrival after a call: what the store holds at a place
that overlaps none the call's row writes is what it held, and each value above
a written place keeps its shape. So the tag at a place changes only where a
written place covers it (`tag_unwritten`). A call that is passed no reference
writes no place, and leaves every way to a target as it was
(`returned_unwritten`). -/

namespace Kernel
namespace WaysKept

variable {σ : StateSetting}

/-! ## Stores that hold the same values -/

/-- The two stores hold the same value at each place. -/
def SameOwned (s t : Store) : Prop := ownedAt t = ownedAt s

theorem SameOwned.of_get {s t : Store} (h : ∀ p, t.get? p = s.get? p) : SameOwned s t := by
  funext p
  unfold ownedAt
  rw [h p]

theorem SameOwned.tag {s t : Store} (h : SameOwned s t) (d : Place) : tagAt t d = tagAt s d := by
  unfold tagAt
  rw [show ownedAt t = ownedAt s from h]

theorem SameOwned.selected {s t : Store} (h : SameOwned s t) : selectedPlace σ t = selectedPlace σ s := by
  funext idx ty held path
  unfold selectedPlace
  rw [show ownedAt t = ownedAt s from h]

theorem SameOwned.target {s t : Store} (h : SameOwned s t) {st : State σ} {v : SValuation} {r : RefTarget}
    {held : Held} {ty : σ.Ty} : targetAt σ st v t r held ty = targetAt σ st v s r held ty := by
  unfold targetAt
  rw [h.selected, show ownedAt t = ownedAt s from h]

theorem SameOwned.referent {s t : Store} (h : SameOwned s t) {ty : σ.Ty} {held : Held}
    (there : ReferentThere σ s ty held) : ReferentThere σ t ty held := by
  have own : ownedAt t = ownedAt s := h
  obtain ⟨w, content, typed⟩ := there
  refine ⟨w, ?_, ?_⟩
  · cases held with
    | owned _ => cases content
    | ref p ks => exact (congrFun own p).trans content
    | range b es ks =>
      refine Eq.trans ?_ content
      show some (projectRange t es) = some (projectRange s es)
      unfold projectRange projectSlots
      rw [own]
  · cases held with
    | owned _ => exact typed
    | ref p ks => exact typed
    | range b es ks =>
      obtain ⟨nodup, covers, el, element, held⟩ := typed
      exact ⟨nodup, covers, el, element, fun p hp => by rw [own]; exact held p hp⟩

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

/-- A place a call writes keeps the shape of each value above it. -/
theorem ancestors_written (h : CallReturned σ st info v a a' params result) {w : String × Place}
    (mem : w ∈ callPlaces σ st info v a.store) : ancestorsKept a.store a'.store w.2 = true := by
  unfold callPlaces at mem
  obtain ⟨x, write, rest⟩ := List.mem_flatMap.1 mem
  obtain ⟨t, selected, more⟩ := List.mem_flatMap.1 rest
  obtain ⟨q, listed, rfl⟩ := List.mem_map.1 more
  obtain ⟨t', qs, one, rows, all⟩ := h.2.2.2.1 x write
  rw [one] at selected
  obtain rfl := List.mem_singleton.1 selected
  rw [rows] at listed
  exact (all q listed).2.2.2

/-- What a place holds that overlaps no written one is what it held. -/
theorem held_unwritten (h : CallReturned σ st info v a a' params result) {p : Place}
    (off : ∀ w ∈ callPlaces σ st info v a.store, w.2.overlaps p = false) : a'.store.get? p = a.store.get? p :=
  h.2.2.1 p fun _ write _ target selected _ rows _ mem over => by
    have := off _ (callPlaces_mem write target selected rows mem)
    rw [this] at over
    cases over

/-- A value above a place whose ancestors are kept has its tag. -/
theorem tag_above {s t : Store} {d q : Place} (kept : ancestorsKept s t q = true) (above : d.covers q = true)
    (ne : d ≠ q) : tagAt t d = tagAt s d := by
  obtain ⟨root, pre⟩ := ov_covers_iff.mp above
  have lt : d.path.length < q.path.length := by
    rcases Nat.lt_or_ge d.path.length q.path.length with lt | ge
    · exact lt
    · refine absurd ?_ ne
      have same := pre.eq_of_length_le ge
      cases d
      cases q
      simp only at root same
      subst root same
      rfl
  have at_ : (⟨q.root, q.path.take d.path.length⟩ : Place) = d := by
    rw [root, ← List.prefix_iff_eq_take.1 pre]
  have here := List.all_eq_true.1 kept d.path.length (List.mem_range.2 lt)
  simp only [at_] at here
  split at here
  · rename_i old new
    simp only [Bool.and_eq_true, beq_iff_eq] at here
    unfold tagAt ownedAt
    rw [old, new]
    simp [Owned.tag?, here.1.2]
  · cases here

/-- The tag at a place no written place covers is the one it had. -/
theorem tag_unwritten (h : CallReturned σ st info v a a' params result) {d : Place}
    (off : ∀ w ∈ callPlaces σ st info v a.store, w.2.covers d = false) : tagAt a'.store d = tagAt a.store d := by
  by_cases over : ∃ w ∈ callPlaces σ st info v a.store, d.covers w.2 = true
  · obtain ⟨w, mem, above⟩ := over
    refine tag_above (ancestors_written h mem) above fun eq => ?_
    have := off w mem
    rw [← eq, ov_covers_refl] at this
    cases this
  · have same := held_unwritten h (p := d) fun w mem => by
      rw [Place.overlaps, off w mem, Bool.false_or]
      exact Bool.eq_false_iff.2 fun above => over ⟨w, mem, above⟩
    unfold tagAt ownedAt
    rw [same]

/-- A call that is passed no reference writes no place. -/
theorem writes_none (none_ : info.refs = []) (canon : String → String) : callWrites σ info canon = [] := by
  unfold callWrites
  refine List.filterMap_eq_nil_iff.2 fun w _ => ?_
  unfold CallInfo.actualWrite
  rw [none_]
  rfl

/-- So the store after it holds what the one before it did. -/
theorem returned_unwritten (h : CallReturned σ st info v a a' params result) (none_ : info.refs = []) :
    SameOwned a.store a'.store :=
  .of_get fun p => held_unwritten h fun w mem => by
    unfold callPlaces at mem
    rw [writes_none none_] at mem
    cases mem

end Call

end WaysKept
end Kernel
