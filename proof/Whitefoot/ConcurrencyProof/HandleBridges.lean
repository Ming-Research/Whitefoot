import Whitefoot.ConcurrencyProof.OwnStep
import Whitefoot.HandlePremises
import Whitefoot.OwnProofs.ReleaseWalks
import Whitefoot.ReadyArrivalsProof

/-!
# Part L4's facts as premises on handles

`RowsKeepHandles` gives what `HandlesNotMade` asks of a row whose control's
handles it counts, and the derived release's walk is of the kind
`CreationsListHandles` asks.
-/

namespace Kernel
namespace HandleBridges

variable {Ty : Type} {tc : TypeCells Ty}

private theorem parts_get : ∀ (ps : Parts) (i : Nat) (v : Owned), ps.get? i = some (some v) →
    ∀ o ∈ v.handles, o ∈ ps.handles
  | .nil, _, _, h => by simp [Parts.get?] at h
  | .vacant _, 0, _, h => by simp [Parts.get?] at h
  | .vacant r, i + 1, v, h => parts_get r i v h
  | .full w r, 0, v, h => by
    have same : w = v := Option.some.inj (Option.some.inj h)
    subst same
    exact fun o mem => List.mem_append_left _ mem
  | .full _ r, i + 1, v, h => fun o mem => List.mem_append_right _ (parts_get r i v h o mem)

private theorem parts_within {g : Ty → Owned → List ObjId} (each : ∀ t v, ∀ o ∈ g t v, o ∈ v.handles)
    (ts : List Ty) (ps : Parts) : ∀ o ∈ walkParts g ts ps, o ∈ ps.handles := by
  intro o mem
  unfold walkParts at mem
  obtain ⟨i, _, here⟩ := List.mem_flatMap.mp mem
  split at here
  · rename_i w u found _
    exact parts_get ps i w found o (each u w o here)
  · cases here

private theorem cells_within {g : Owned → List ObjId} (each : ∀ v, ∀ o ∈ g v, o ∈ v.handles) :
    ∀ (s : Sparse) (start : Nat), ∀ c ∈ s.cells start,
      ∀ o ∈ (match c.2 with
        | .nil => []
        | _ => g (.agg false 1 c.2)), o ∈ s.handles
  | .nil _, _, _, mem => by simp [Sparse.cells] at mem
  | .cell gap ps tail, start, c, mem => by
    intro o here
    simp only [Sparse.handles, List.mem_append]
    simp only [Sparse.cells, List.mem_cons] at mem
    rcases mem with rfl | mem
    · cases ps with
      | nil => cases here
      | full v r | vacant r => exact .inl (each _ o here)
    · exact .inr (cells_within each tail _ c mem o here)

private theorem keyed_within {g : Owned → List ObjId} (order : EntryOrder)
    (each : ∀ v, ∀ o ∈ g v, o ∈ v.handles) (s : Sparse) : ∀ o ∈ Sparse.walk order g s, o ∈ s.handles := by
  intro o mem
  unfold Sparse.walk at mem
  obtain ⟨c, found, here⟩ := List.mem_flatMap.mp mem
  exact cells_within each s 0 c ((order.perm _).mem_iff.mp found) o here

/-- A walk lists only handles its value holds, whatever the value's shape. -/
private theorem walk_within (n : Nat) : ∀ (t : Ty) (v : Owned), ∀ o ∈ walkF tc n t v, o ∈ v.handles := by
  induction n with
  | zero =>
    intro _ _ _ mem
    simp [walkF] at mem
  | succ n ih =>
    intro t v o mem
    cases v with
    | handle a => simpa only [walkF, Owned.handles] using mem
    | agg heap tag ps =>
      simp only [walkF] at mem
      show o ∈ ps.handles
      cases elem : tc.elem t with
      | none =>
        simp only [elem] at mem
        split at mem <;> exact parts_within ih _ ps o mem
      | some e =>
        simp only [elem] at mem
        split at mem
        · simp only [Parts.handles, Owned.handles, List.nil_append, List.mem_append]
          exact .inl (keyed_within tc.entryOrder (ih e) _ o mem)
        · obtain ⟨i, _, here⟩ := List.mem_flatMap.mp mem
          split at here
          · rename_i w found
            have held := parts_get _ _ w found o (ih e w o here)
            simp only [Parts.handles, Owned.handles, List.nil_append, List.mem_append]
            exact .inl held
          · cases here
        · cases mem
    | _ => simp [walkF] at mem

end HandleBridges

theorem derivedWalksListHandles : DerivedWalksListHandles := by
  intro Ty tc t
  refine ⟨fun law v fits => ReleaseWalks.releaseWalk_perm law fits, fun v none_ => ?_⟩
  refine List.eq_nil_iff_forall_not_mem.mpr fun o mem => ?_
  have held := HandleBridges.walk_within _ t v o mem
  rw [none_] at held
  cases held

theorem keptRowsMakeNoHandle : KeptRowsMakeNoHandle := by
  intro C P Ty _ _ _ R m m₀ st f callers fn j s' evs ctl keeps none_ taken mem mode pending frames point row carried o
  obtain ⟨reach, m₁, step, _⟩ := taken
  have look := strand?_of_nodup (strandIds_nodup reach) mem
  have perm := (keeps m₀ st.id st f fn j s' evs ctl
    ⟨⟨reach, ReadyArrivalsProof.running_of_step step, look, pending, mode, callers, frames⟩, none_⟩ point row).1
  -- What a control passes to the host is counted as carried, and `Control.handles` leaves it out.
  have within : ctl.handles.count o ≤ ctl.carriedHandles.count o := by
    cases ctl with
    | overlap => exact absurd carried Bool.false_ne_true
    | host | endExecution => simp [Control.handles, Control.passes]
    | _ =>
      refine Nat.le_of_eq (congrArg (List.count o) ?_)
      simp [Control.handles, Control.passes, Control.carriedHandles, List.flatMap_map, Held.handleList]
  have kept := perm.count_eq o
  rw [List.count_append] at kept ⊢
  omega

end Kernel
