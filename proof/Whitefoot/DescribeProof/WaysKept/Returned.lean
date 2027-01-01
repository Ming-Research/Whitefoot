module

public import Whitefoot.DescribeStatements.References
public import Whitefoot.DescribeProof.WaysKept.Heads
public import Whitefoot.StateProof.Selections
public import Whitefoot.OwnProofs.Overlap
public import Whitefoot.StateProof.CallWrites.Places

/-! # What a call's return leaves of the store before it

`CallReturned` gives the arrival after a call: what the store holds at a place
that overlaps none the call's row writes is what it held, and each value above
a written place, itself in no written one, keeps its shape. So the head at a place changes only where a
written place covers it (`head_unwritten`). A call that is passed no reference
writes no place, and leaves every way to a target as it was
(`returned_unwritten`). -/

@[expose] public section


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
  have own : ownedAt t = ownedAt s := h
  have runs : projectRange t = projectRange s := by
    funext es
    unfold projectRange projectSlots
    rw [own]
  have number : numberAt σ t = numberAt σ s := by
    funext projected empty parent mapTy h q m
    unfold numberAt
    rw [own, runs]
  have contents : captureContents t = captureContents s := by
    funext held
    cases held with
    | owned _ => rfl
    | ref p _ => exact congrFun own p
    | range b es _ => exact congrArg some (congrFun runs es)
  have stored : ∀ (src : RangeSource) base parent, src.stored base parent t = src.stored base parent s := by
    intro src base parent
    unfold RangeSource.stored
    rw [own, contents]
  unfold targetAt
  simp only [h.selected, own, number, stored]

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

/-- What a place holds that overlaps no written one is what it held. -/
theorem held_unwritten (h : CallReturned σ st info v a a' params result) {p : Place}
    (off : ∀ w ∈ callPlaces σ st info v a.store, w.2.overlaps p = false) : a'.store.get? p = a.store.get? p :=
  h.2.2.1 p fun _ write _ target selected _ rows _ mem over => by
    have := off _ (callPlaces_mem write target selected rows mem)
    rw [this] at over
    cases over

/-- A strict ancestor outside all writes has the same parent shape in both stores. -/
theorem parent_unwritten (h : CallReturned σ st info v a a' params result) {d : Place}
    (off : ∀ w ∈ callPlaces σ st info v a.store, w.2.covers d = false)
    (over : ∃ w ∈ callPlaces σ st info v a.store, d.covers w.2 = true) :
    StateProof.CallWrites.SameParent a.store a'.store d := by
  obtain ⟨w, mem, above⟩ := over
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
  exact StateProof.CallWrites.ancestors_agg (all q listed).2.2.2 above ne fun y hy => off _ hy

/-- The head at a place no written place covers is the one it had. -/
theorem head_unwritten (h : CallReturned σ st info v a a' params result) {d : Place}
    (off : ∀ w ∈ callPlaces σ st info v a.store, w.2.covers d = false) :
    RowKept.SameHead (a.store.get? d) (a'.store.get? d) := by
  by_cases over : ∃ w ∈ callPlaces σ st info v a.store, d.covers w.2 = true
  · rcases parent_unwritten h off over with
      ⟨_, _, _, _, before, after, length⟩ | ⟨_, _, before, after, numbers⟩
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
