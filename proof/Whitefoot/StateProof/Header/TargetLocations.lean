module

public import Whitefoot.StateProof.Header.Locations

/-!
# Locations on the selected path [REF-1, STATE-3]

A join adds a literal to the target, so it admits every parent the
incoming target admitted. Forgetting the filter altogether gives the
locations used for loop summaries.
-/

@[expose] public section


namespace Kernel.StateProof.Locations

open Growing

variable {σ : StateSetting} {S : State σ} {x y : String}

theorem one_mono {keyed : Bool} {f g : String → List HeaderLoc} {t : RefTarget}
    (inc : ∀ y, t.capture.parent? = some y → f y ⊆ g y) : one keyed f t ⊆ one keyed g t := by
  have below : ∀ y, f y ⊆ g y → ∀ (p : HeaderLoc → Bool) (h : HeaderLoc → HeaderLoc),
      ((f y).filter p).map h ⊆ ((g y).filter p).map h := by
    intro y sub p h l hl
    obtain ⟨d, mem, rfl⟩ := List.mem_map.1 hl
    obtain ⟨hd, ok⟩ := List.mem_filter.1 mem
    exact List.mem_map.2 ⟨d, List.mem_filter.2 ⟨sub hd, ok⟩, rfl⟩
  obtain ⟨c, r, ver, path, cap, proj, choice, number, numbers⟩ := t
  cases cap with
  | interval mode lo hi p =>
    cases p with
    | none => exact fun _ h => h
    | some y => exact below y (inc y rfl) _ _
  | element y _ | entries y _ => exact below y (inc y rfl) _ _
  | _ => exact fun _ h => h

theorem filtered_mono (wf : S.WellFormed = true) (hx : S.has x = true) {f g : RefTarget → Bool}
    (inc : ∀ t, f t = true → g t = true) :
    (S.locationsIn f (fun _ l => some l) (S.nodes.length + 1) x []).1 ⊆
    (S.locationsIn g (fun _ l => some l) (S.nodes.length + 1) x []).1 := by
  let loc := fun k y => (S.locationsIn k (fun _ l => some l) (S.nodes.length + 1) y []).1
  suffices all : ∀ n y, Enough S n y → loc f y ⊆ loc g y from all _ _ (enough_of_has hx)
  intro n
  induction n with
  | zero =>
    rintro _ ⟨_, _, _, _, _, h⟩
    exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro y bound l mem
    unfold loc at mem ⊢
    rw [filtered_fold wf bound.has, List.mem_eraseDups, List.mem_flatMap] at mem ⊢
    obtain ⟨t, ht, found⟩ := mem
    obtain ⟨h, ok⟩ := List.mem_filter.1 ht
    exact ⟨t, List.mem_filter.2 ⟨h, inc t ok⟩,
      one_mono (t := t) (f := loc f) (g := loc g)
        (fun z hz => ih z (parent_older wf bound t h z hz)) found⟩

theorem target_all (wf : S.WellFormed = true) (hx : S.has x = true) (t : RefTarget) :
    S.locationsOf t x ⊆ S.allLocations x :=
  filtered_mono (f := State.onTargetPath t) (g := fun _ => true) wf hx (fun _ _ => rfl)

theorem target_joined (wf : S.WellFormed = true) {j : String} {ins : List String} {ty : σ.Ty}
    (joined : (⟨x, .ver (.joined j ins), ty⟩ : SNode σ) ∈ S.nodes)
    (hy : S.has y = true) (type : S.tyOf x = S.tyOf y) {i : Nat} (input : ins[i]? = some y) (t : RefTarget) :
    S.locationsOf t y ⊆ S.locationsOf { t with cond := ⟨j, i⟩ :: t.cond } x := by
  let add := fun u : RefTarget => { u with cond := ⟨j, i⟩ :: u.cond }
  have more : ∀ u, State.onTargetPath t u = true → State.onTargetPath (add t) u = true := by
    intro u ok
    simp only [State.onTargetPath, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, add] at ok ⊢
    exact ⟨ok.1, fun a h => List.mem_cons_of_mem _ (ok.2 a h)⟩
  intro l hl
  rw [target_fold wf hy, List.mem_eraseDups, List.mem_flatMap] at hl
  obtain ⟨u, hu, found⟩ := hl
  obtain ⟨mem, ok⟩ := List.mem_filter.1 hu
  rw [target_fold wf (has_of_mem joined), List.mem_eraseDups, List.mem_flatMap]
  refine ⟨add u, List.mem_filter.2 ⟨?_, ?_⟩, ?_⟩
  · rw [ReadKey.targetsOf_node wf joined]
    exact List.mem_flatMap.2 ⟨(y, i), List.mk_mem_zipIdx_iff_getElem?.2 input, List.mem_map.2 ⟨u, mem, rfl⟩⟩
  · have h := more u ok
    simp only [State.onTargetPath, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, add] at h ⊢
    refine ⟨h.1, fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | old
    · exact List.mem_cons_self
    · exact h.2 a old
  · have keyed : keyedRef S x = keyedRef S y := by
      unfold keyedRef
      rw [type]
    rw [keyed]
    exact one_mono (f := S.locationsOf t) (g := S.locationsOf (add t)) (t := u)
      (fun z hz => filtered_mono wf (parent_older wf ((enough_of_has hy).mono (Nat.le_succ _)) u mem z hz).has more) found

end Kernel.StateProof.Locations
