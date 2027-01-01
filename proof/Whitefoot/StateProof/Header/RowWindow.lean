module

public import Whitefoot.StateProof.Header.OverlayDiffers
public import Whitefoot.StateProof.Header.Written

/-!
# The window supplied by an operation table row (STATE-3, STATE-5)

The unique selected target supplies the window in the operand list.
The row law compares its replacement with that operand. The location
of the target translates this comparison to the root's coordinates.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace HeaderPlaces

variable {σ : StateSetting} {v : SValuation} {memo : List (String × Option Held)}
  {types : String → Option σ.Ty} {call : TableCall} {t : TableTarget} {k i : Nat}
  {x : String} {ts : List TableTarget} {p : Place} {q : Path} {cs : List ChangedPlace}
  {ty : σ.Ty} {o w a b : Owned}

private theorem same_pick {l : List TableTarget} {u : TableTarget}
    (len : l.length ≤ 1) (ht : t ∈ l) (hu : u ∈ l) : t = u := by
  cases l with
  | nil => cases ht
  | cons h l =>
    have nil : l = [] := by simpa using len
    subst l
    exact (List.mem_singleton.1 ht).trans (List.mem_singleton.1 hu).symm

/-- The operand used by the row is the window held by the selected
target, even when the operand lists several possible targets. -/
theorem row_window (laws : StateLaws σ) (op : σ.rowOp call.callee = some call.op)
    (param : (σ.rowRefs call.callee)[k]? = some (x, i)) (arg : call.operands[i]? = some (.ref ts))
    (mem : t ∈ ts) (picks : call.operands.all (TableOperand.picksOne v memo) = true)
    (active : t.target.selected v memo = true) (place : t.place v memo = some (p, q))
    {ws : List Owned} {result : Owned} (gives : call.gives σ v memo types = some (ws, result)) (out : ws[k]? = some b) :
    ∃ arr w a, (types t.src.ref).bind σ.referent = some arr ∧ contentValue memo t.before = some w ∧
      w.at? q = some a ∧ headerOverlay σ false a b arr (σ.changesOf call.callee x) = b := by
  unfold TableCall.gives at gives
  obtain ⟨os, args, stored⟩ := Option.bind_eq_some_iff.1 gives
  obtain ⟨⟨arr, a⟩, operand, found⟩ := mapM_to args arg
  have found : ts.findSome? (TableTarget.operand σ v memo types) = some (arr, a) := found
  obtain ⟨u, hu, read⟩ := List.exists_of_findSome?_eq_some found
  have taken : u.target.selected v memo = true := by
    cases ha : u.target.selected v memo with
    | false => simp [TableTarget.operand, TableTarget.place, ha] at read
    | true => rfl
  have one := List.all_eq_true.1 picks _ (List.mem_of_getElem? arg)
  have len : (ts.filter fun z => z.target.selected v memo).length ≤ 1 := of_decide_eq_true one
  have eq := same_pick len (List.mem_filter.2 ⟨mem, active⟩) (List.mem_filter.2 ⟨hu, taken⟩)
  subst u
  unfold TableTarget.operand at read
  rw [place] at read
  cases ht : (types t.src.ref).bind σ.referent with
  | none => rw [ht] at read; cases read
  | some el =>
    rw [ht] at read
    cases hw : contentValue memo t.before with
    | none => rw [hw] at read; cases read
    | some w =>
      rw [hw] at read
      obtain ⟨z, hz, e⟩ := Option.map_eq_some_iff.1 read
      cases e
      exact ⟨_, w, _, rfl, rfl, hz, laws.row_changes _ _ _ _ _ _ _ _ _ _ _ op stored param operand out⟩

/-- The listed entries for one parameter. -/
def ListedRows (σ : StateSetting) (fn x : String) (src : RangeSource) (cs : List ChangedPlace) : Prop :=
  ∀ row, (x, row) ∈ σ.rowChanges fn → (src.changes row).any (placesListed cs) = true

variable {fn : String} {src : RangeSource} {ks : List Place} {arr : σ.Ty}

/-- Each change of the operand comes from a row whose locations the
header checked. -/
theorem listed_change (rows : ListedRows σ fn x src cs) {d : ChangedPlace} (hd : d ∈ σ.changesOf fn x) :
    ∃ row : RowRegion, ∃ places, row.changed [] = some d ∧ src.changes row = some places ∧ placesListed cs places = true := by
  obtain ⟨⟨y, row⟩, mem, e⟩ := List.mem_filterMap.1 hd
  dsimp only at e
  split at e
  · next same =>
    have eq : y = x := beq_iff_eq.1 same
    subst y
    obtain ⟨places, h, listed⟩ := CallWrites.any_some (rows row mem)
    exact ⟨row, places, e, h, listed⟩
  · cases e

/-- Without a location, a source can only list a change through the
projected parameter itself, whose capture would be a range. It cannot
be the single place of a window. -/
theorem empty_window_changes (rows : ListedRows σ fn x src cs) (empty : src.locs.isEmpty = true)
    (cap : contentIn memo src.ref = some (.ref p ks))
    (path : src.versionPath (v.place src.root) (src.projection.bind (contentIn memo)) p = some q) :
    σ.changesOf fn x = [] := by
  cases h : σ.changesOf fn x with
  | nil => rfl
  | cons d ds =>
    obtain ⟨row, places, _, changes, _⟩ := listed_change rows (d := d) (by rw [h]; exact List.mem_cons_self)
    unfold RangeSource.changes at changes
    rw [empty, ite_eq_left (rfl : true = true)] at changes
    split at changes
    · next proj => simp [RangeSource.versionPath, beq_iff_eq.1 proj, cap] at path
    · cases changes

/-- Compare the window with the corresponding part on entering the
loop. The operand may include changes made earlier in this iteration. -/
theorem row_part (laws : StateLaws σ) (ok : cs.any ChangedPlace.everyValue = false)
    (rows : ListedRows σ fn x src cs) (locs : src.locs.isEmpty = false)
    {base : Option Place} {parent : Option Held} {refTy : Option σ.Ty}
    (within : src.within σ base parent (some (.ref p ks)) refTy (some ty) (some w) = true)
    (ref : refTy.bind σ.referent = some arr) (path : src.versionPath base parent p = some q)
    (before : DiffersAt (namedAt σ cs src.projection.isSome ty) (roomsAt σ cs src.projection.isSome ty) o w)
    (read : w.at? q = some a) (overlay : headerOverlay σ false a b arr (σ.changesOf fn x) = b) :
    SlotDiffers (placesBelow (namedAt σ cs src.projection.isSome ty) (tagsTo (some o) q))
      (placesBelow (roomsAt σ cs src.projection.isSome ty) (tagsTo (some o) q)) (o.at? q) (some b) := by
  have closed := named_closed cs src.projection.isSome ty
  rcases before.tags closed q with n | eq
  · exact .inl (by simpa [placesBelow] using n)
  rcases before.at_ closed q with n | ⟨_, h⟩ | ⟨u, z, hu, hz, d⟩
  · exact .inl n
  · rw [read] at h
    cases h
  rw [read] at hz
  cases hz
  refine .inr (.inr ⟨u, b, hu, rfl, d.trans ?_⟩)
  rw [eq]
  have localDiff := overlay_differs false a b arr (σ.changesOf fn x)
  rw [overlay] at localDiff
  refine localDiff.mono ?_ ?_
  · rintro s ⟨c0, mem, first, rest, split, n⟩
    obtain ⟨row, places, h0, changes, listed⟩ := listed_change rows mem
    obtain ⟨_, l, root, c, hc, mode, changed, names⟩ := within_loc within locs changes
      (.inl ⟨p, ks, rfl, rfl, ref⟩) (List.mem_singleton.2 rfl) path
    unfold FromEach at n
    rw [changed_above h0] at n
    have own : OwnNames σ l row arr s := by
      intro c1 same
      rw [h0] at same
      cases same
      exact .inl ⟨mode, first, rest, split, n⟩
    exact listed_named ok listed ⟨c, hc, loc_named laws (versionPath_flag path) names changed own⟩
  · rintro s ⟨c0, mem, room⟩
    obtain ⟨row, places, h0, changes, listed⟩ := listed_change rows mem
    obtain ⟨_, l, root, c, hc, mode, changed, names⟩ := within_loc within locs changes
      (.inl ⟨p, ks, rfl, rfl, ref⟩) (List.mem_singleton.2 rfl) path
    unfold FromEach at room
    rw [changed_above h0] at room
    rcases loc_rooms laws (versionPath_flag path) names changed mode h0 room with room' | n
    · exact listed_rooms listed ⟨c, hc, room'⟩
    · exact .inr (listed_named ok listed ⟨c, hc, n⟩)

end HeaderPlaces
end StateProof
end Kernel
