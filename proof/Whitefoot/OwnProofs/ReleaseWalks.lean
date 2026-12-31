module

public import Whitefoot.OwnProofs.Consequences
public import Whitefoot.Sparse

/-!
# Part L4, block H (#1798): a release walk visits each handle once

The derived walk of a value that fits its type is, as a multiset, the handles
the value holds (`releaseWalk_perm`). A storage is walked by logical offset
while its handles are counted by slot, so the walk is exact only where
distinct offsets below the capacity select distinct slots, which `LawfulCells`
says of every type with an element type [TYPE-12]. The entries of a map are
walked in an order that is an input of the execution, with no slot map
between; every such order visits the same handles.
-/

@[expose] public section


namespace Kernel
namespace ReleaseWalks

variable {Ty : Type} {tc : TypeCells Ty} {n : Nat}

/-- What one part of a storage or an aggregate gives a walk. -/
def cellWalk (g : Owned → List ObjId) (ps : Parts) (j : Nat) : List ObjId :=
  match ps.get? j with
  | some (some v) => g v
  | _ => []

private theorem parts_walk {g : Owned → List ObjId} : ∀ ps : Parts,
    (∀ i v, ps.get? i = some (some v) → (g v).Perm v.handles) →
    ((List.range ps.length).flatMap (cellWalk g ps)).Perm ps.handles
  | .nil, _ => .refl _
  | .vacant r, h => by
    have tail := parts_walk r fun i v hv => h (i + 1) v hv
    rw [Parts.length, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    exact tail
  | .full w r, h => by
    have tail := parts_walk r fun i v hv => h (i + 1) v hv
    rw [Parts.length, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    exact (h 0 w rfl).append tail

private theorem flatMap_filter {α β : Type} (p : α → Bool) (f : α → List β) : ∀ xs : List α,
    (∀ x ∈ xs, p x = false → f x = []) → (xs.filter p).flatMap f = xs.flatMap f
  | [], _ => rfl
  | x :: xs, h => by
    have tail := flatMap_filter p f xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    cases hx : p x with
    | true => simp only [List.filter_cons, hx, ↓reduceIte, List.flatMap_cons, tail]
    | false => simp [hx, tail, h x List.mem_cons_self hx]

/-- Offsets that select distinct slots, among them every slot that holds a
value, visit the values of the storage once each. -/
private theorem slots_walk {g : Owned → List ObjId} {ps : Parts} {is : List Nat} {slot : Nat → Nat}
    (each : ∀ i v, ps.get? i = some (some v) → (g v).Perm v.handles)
    (nodup : (is.map slot).Nodup) (bound : ∀ i ∈ is, slot i < ps.length)
    (filled : ∀ i v, i < ps.length → ps.get? i = some (some v) → i ∈ is.map slot) :
    (is.flatMap fun i => cellWalk g ps (slot i)).Perm ps.handles := by
  have eq : (is.flatMap fun i => cellWalk g ps (slot i)) = (is.map slot).flatMap (cellWalk g ps) := by
    rw [List.flatMap_map]
  have slots : (is.map slot).Perm ((List.range ps.length).filter fun j => (is.map slot).contains j) := by
    refine (List.perm_ext_iff_of_nodup nodup (List.Pairwise.sublist List.filter_sublist List.nodup_range)).mpr
      fun j => ⟨fun hj => ?_, fun hj => List.contains_iff_mem.mp (List.mem_filter.mp hj).2⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (bound i hi), List.contains_iff_mem.mpr hj⟩
  rw [eq]
  refine (slots.flatMap_right (cellWalk g ps)).trans ?_
  rw [flatMap_filter]
  · exact parts_walk ps each
  · intro j hj hn
    unfold cellWalk
    split
    · rename_i w hw
      have yes := List.contains_iff_mem.mpr (filled j w (List.mem_range.mp hj) hw)
      exact (Bool.false_ne_true (hn.symm.trans yes)).elim
    · rfl

private theorem fields_walk {g : Ty → Owned → List ObjId}
    (ih : ∀ t v, fitsF tc n t v [] = true → (g t v).Perm v.handles) :
    ∀ (k : Nat) (ts : List Ty) (ps : Parts), partsFitF (fitsF tc n) [] k ts ps = true →
      (walkParts g ts ps).Perm ps.handles
  | _, [], .nil, _ => .refl _
  | _, [], .vacant _, h => by simp [partsFitF] at h
  | _, [], .full _ _, h => by simp [partsFitF] at h
  | _, _ :: _, .nil, h => by simp [partsFitF] at h
  | _, _ :: _, .vacant _, h => by simp [partsFitF, pathsUnder] at h
  | k, t :: ts, .full w rest, h => by
    simp only [partsFitF, pathsUnder, List.filterMap_nil, show ([] : List Path).contains [] = false from rfl,
      Bool.false_or, Bool.and_eq_true] at h
    have tail := fields_walk ih (k + 1) ts rest h.2
    unfold walkParts at tail ⊢
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    exact (ih t w h.1).append tail

/-- Words hold no handle. -/
theorem words_handles : ∀ ps : Parts, ps.wordsOnly = true → ps.handles = []
  | .nil, _ => rfl
  | .full (.int ..) rest, h => by
    simp only [Parts.wordsOnly] at h
    simp [Parts.handles, Owned.handles, words_handles rest h] <;> rfl
  | .vacant _, h => by simp [Parts.wordsOnly] at h
  | .full (.float ..) _, h => by simp [Parts.wordsOnly] at h
  | .full .unit _, h => by simp [Parts.wordsOnly] at h
  | .full (.keyed _) _, h => by simp [Parts.wordsOnly] at h
  | .full (.handle _) _, h => by simp [Parts.wordsOnly] at h
  | .full (.agg ..) _, h => by simp [Parts.wordsOnly] at h

/-- What follows a shaped storage's slots holds no handle: nothing, or a run
of segments' boundaries. -/
theorem after_handles {t : Ty} {len cap : Int} :
    ∀ rest : Parts, afterSlots tc t len cap rest = true → rest.handles = []
  | .nil, _ => rfl
  | .full (.agg _ _ bounds) .nil, h => by
    simp only [afterSlots, Bool.and_eq_true] at h
    simp [Parts.handles, Owned.handles, words_handles bounds h.2] <;> rfl
  | .vacant _, h => by simp [afterSlots] at h
  | .full (.int ..) _, h => by simp [afterSlots] at h
  | .full (.float ..) _, h => by simp [afterSlots] at h
  | .full .unit _, h => by simp [afterSlots] at h
  | .full (.keyed _) _, h => by simp [afterSlots] at h
  | .full (.handle _) _, h => by simp [afterSlots] at h
  | .full (.agg ..) (.vacant _), h => by simp [afterSlots] at h
  | .full (.agg ..) (.full ..), h => by simp [afterSlots] at h

private theorem cells_walk {g : Owned → List ObjId} {e : Ty}
    (ih : ∀ v, fitsF tc n e v [] = true → (g v).Perm v.handles) : ∀ (s : Sparse) (start : Nat),
    Sparse.fits (fitsF tc n e) [] s start = true →
      ((s.cells start).flatMap fun c => match c.2 with
        | .nil => []
        | _ => g (.agg false 1 c.2)).Perm s.handles
  | .nil _, _, _ => .refl _
  | .cell k ps tail, start, h => by
    simp only [Sparse.fits, pathsUnder, List.filterMap_nil,
      show ([] : List Path).contains [] = false from rfl, Bool.false_or, Bool.and_eq_true] at h
    have rest := cells_walk ih tail (start + k + 1) h.2
    cases ps with
    | nil => cases h.1
    | full v r | vacant r =>
      simp only [Sparse.cells, List.flatMap_cons, Sparse.handles]
      exact (ih _ h.1).append rest

/-- The order of the entries does not change what a release of a map visits. -/
private theorem keyed_walk {g : Owned → List ObjId} {e : Ty} (order : EntryOrder)
    (ih : ∀ v, fitsF tc n e v [] = true → (g v).Perm v.handles) (s : Sparse)
    (h : Sparse.fits (fitsF tc n e) [] s 0 = true) : (Sparse.walk order g s).Perm s.handles :=
  ((order.perm _).flatMap_right _).trans (cells_walk ih s 0 h)

private theorem walkF_perm (law : LawfulCells tc) (n : Nat) :
    ∀ t v, fitsF tc n t v [] = true → (walkF tc n t v).Perm v.handles := by
  induction n with
  | zero => simp [fitsF]
  | succ n ih =>
    intro t v hf
    cases v with
    | agg heap tag ps =>
      simp only [fitsF, show ([] : List Path).contains [] = false from rfl,
        Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hf
      have shape := hf.2
      simp only [walkF, Owned.handles]
      cases he : tc.elem t with
      | none =>
        rw [he] at shape
        cases hv : tc.variants t with
        | nil =>
          simp only [hv] at shape
          split at shape
          · rename_i hk
            have noHandles := words_handles ps (Bool.and_eq_true_iff.mp shape).1
            have empty : tc.fields t = [] := List.isEmpty_iff.mp hk.2
            simp [walkParts, noHandles, empty]
          · exact fields_walk ih 0 _ _ shape
        | cons a ts =>
          simp only [hv] at shape
          cases ht : (a :: ts)[tag]? with
          | none => simp [ht] at shape
          | some us =>
            simp only [ht] at shape
            simp only [ht, Option.getD_some]
            exact fields_walk ih 0 _ _ (Bool.and_eq_true_iff.mp shape).2
      | some e =>
        simp only [he, pathsUnder, List.filterMap_nil] at shape
        cases hk : tc.keyed t with
        | true =>
          simp only [hk, ↓reduceIte] at shape
          split at shape <;> try contradiction
          have fit := (Bool.and_eq_true_iff.mp shape).2
          simpa only [Parts.handles, Owned.handles, Sparse.handles, List.nil_append, List.append_nil]
            using keyed_walk tc.entryOrder (ih e) _ fit
        | false =>
          simp only [hk, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at shape
          obtain ⟨hw, hs, _⟩ := shape
          unfold windowShapedExcept at hw
          split at hw
          · rename_i b1 s1 len b2 s2 cap b3 s3 head sh sg slots rest heq
            cases heq
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
            obtain ⟨⟨⟨size, fill⟩, after⟩, all⟩ := hw
            have hrest := after_handles _ after
            simp only [Parts.handles, Owned.handles, hrest, List.nil_append, List.append_nil]
            have elem : (tc.elem t).isSome = true := by rw [he]; rfl
            have below : ∀ i ∈ offsets 0 (filledEnd tc t len.toNat cap.toNat), i < cap.toNat :=
              fun i hi => Nat.lt_of_lt_of_le (mem_offsets.mp hi).2 fill
            refine slots_walk (g := walkF tc n e) (fun i v hv => ih e v (slot_fit hs hv)) ?_ ?_ ?_
            · exact ov_nodup_map_on _ _ (fun i hi k hk eq =>
                law.slot_inj t elem _ _ i k (below i hi) (below k hk) eq) (ov_offsets_nodup _ _)
            · intro i hi
              rw [size]
              exact law.slot_lt t elem _ _ i (below i hi)
            · intro i v hi hg
              have hm := List.all_eq_true.mp all i (List.mem_range.mpr (size ▸ hi))
              simpa [pathsUnder, hg, List.contains_iff_mem] using hm
          · cases hw
    | keyed => simp [fitsF] at hf
    | _ => simp [walkF, Owned.handles]

/-- The derived walk of a value that fits its type is the handles the value
holds, each as often as the value holds it [STOR-3]. -/
theorem releaseWalk_perm (law : LawfulCells tc) {t : Ty} {v : Owned} (h : fitsTy tc t v = true) :
    (releaseWalk tc t v).Perm v.handles :=
  walkF_perm law _ t v h

/-- A part of parts that hold no handle holds none. -/
private theorem part_bare : ∀ {ps : Parts} {i : Nat} {v : Owned}, ps.handles = [] → ps.get? i = some (some v) →
    v.handles = []
  | .nil, _, _, _, got => by simp [Parts.get?] at got
  | .vacant _, 0, _, _, got => by simp [Parts.get?] at got
  | .vacant r, _ + 1, _, none_, got => part_bare (ps := r) none_ got
  | .full w r, 0, v, none_, got => by
    simp only [Parts.get?, Option.some.injEq] at got
    subst got
    exact (List.append_eq_nil_iff.mp none_).1
  | .full w r, _ + 1, _, none_, got => part_bare (ps := r) (List.append_eq_nil_iff.mp none_).2 got

private theorem cells_bare : ∀ (s : Sparse) (start : Nat), s.handles = [] → ∀ c ∈ s.cells start, c.2.handles = []
  | .nil _, _, _, _, mem => by simp [Sparse.cells] at mem
  | .cell gap ps tail, start, none_, c, mem => by
    obtain ⟨first, rest⟩ := List.append_eq_nil_iff.mp (show ps.handles ++ tail.handles = [] from none_)
    simp only [Sparse.cells, List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact first
    · exact cells_bare tail _ rest c mem

private theorem keyed_bare {g : Owned → List ObjId} (order : EntryOrder)
    (ih : ∀ v : Owned, v.handles = [] → g v = []) (s : Sparse) (none_ : s.handles = []) :
    Sparse.walk order g s = [] := by
  unfold Sparse.walk
  refine List.flatMap_eq_nil_iff.mpr fun c mem => ?_
  have bare := cells_bare s 0 none_ c ((order.perm _).mem_iff.mp mem)
  split
  · rfl
  · exact ih _ bare

private theorem parts_bare {g : Ty → Owned → List ObjId} (ih : ∀ t (v : Owned), v.handles = [] → g t v = [])
    (ts : List Ty) {ps : Parts} (none_ : ps.handles = []) : walkParts g ts ps = [] := by
  unfold walkParts
  refine List.flatMap_eq_nil_iff.mpr fun i _ => ?_
  split
  · rename_i got _
    exact ih _ _ (part_bare none_ got)
  · rfl

private theorem walkF_bare (n : Nat) : ∀ t (v : Owned), v.handles = [] → walkF tc n t v = [] := by
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    intro t v none_
    cases v with
    | handle o => simp [Owned.handles] at none_
    | agg heap tag ps =>
      have none_ : ps.handles = [] := none_
      simp only [walkF]
      cases he : tc.elem t with
      | none =>
        cases tc.variants t with
        | nil => exact parts_bare ih _ none_
        | cons a ts => exact parts_bare ih _ none_
      | some e =>
        dsimp only
        split
        · simp only [Parts.handles, Owned.handles, List.nil_append, List.append_nil, List.append_eq_nil_iff] at none_
          exact keyed_bare tc.entryOrder (ih e) _ none_.1
        · simp only [Parts.handles, Owned.handles, List.nil_append, List.append_eq_nil_iff] at none_
          refine List.flatMap_eq_nil_iff.mpr fun i _ => ?_
          split
          · rename_i got
            exact ih e _ (part_bare none_.1 got)
          · rfl
        · rfl
    | _ => rfl

/-- The derived walk of any type ends nothing in a value that holds no handle,
whether or not the value fits the type. -/
theorem releaseWalk_bare {t : Ty} {v : Owned} (none_ : v.handles = []) : releaseWalk tc t v = [] :=
  walkF_bare _ t v none_

end ReleaseWalks
end Kernel
