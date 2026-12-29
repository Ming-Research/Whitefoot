import Whitefoot.LaunchFrames
import Whitefoot.MemberSteps
import Whitefoot.OwnProofs.TargetIdentities

/-! # Saved selections in the names of a launching frame [REF-1] -/

namespace Kernel.LaunchTarget

/-- Put a selection saved in machine names into the launching frame's names. -/
def named (g : Root → Root) : Sel → Sel
  | .one p => .one (p.renamed g)
  | .elems b es => .elems ⟨b.toPlace.renamed g, b.keyed⟩ (es.map (·.renamed g))

/-- Reading the actual owner's binding and renaming the selection commutes
with renewal in the renamed store, even when the reference has no elements. -/
theorem arrival (m : Machine SourcePt) (f : Frame SourcePt) (r : String) (k : Nat) (G : TargetMap) :
    ((m.store.root? (.binding (homeIn f.point.inside f.act r) r)).bind Held.sel?).map
      (named (LaunchFrame.rename f)) =
    TargetIdentities.renew k (launchStore m f) f.act G (k, r) := by
  let g := LaunchFrame.rename f
  have key : g (.binding (homeIn f.point.inside f.act r) r) = .binding f.act r := by
    have flip : g (.binding f.act r) = .binding (homeIn f.point.inside f.act r) r := by
      simp [g, LaunchFrame.rename, swapOwner]
    exact (congrArg g flip.symm).trans (LaunchFrame.inverse f _)
  have h := Store.root?_renamed (g := g) (fun _ _ => swapOwner_injective _ _) m.store
    (.binding (homeIn f.point.inside f.act r) r)
  rw [key] at h
  simp only [TargetIdentities.renew, ite_true]
  change _ = ((m.store.renamed g).root? (.binding f.act r)).bind Held.sel?
  rw [h]
  cases m.store.root? (.binding (homeIn f.point.inside f.act r) r) with
  | none => rfl
  | some x => cases x <;> rfl

theorem back (f : Frame SourcePt) (x : Sel) :
    named (LaunchFrame.rename f) (named (LaunchFrame.rename f) x) = x := by
  cases x with
  | one p => exact congrArg Sel.one (LaunchFrame.twice f p)
  | elems b es =>
    cases b
    simp only [named, LaunchFrame.twice, List.map_map, Function.comp_def, List.map_id']

private theorem step {v : Valuation} {before after : Store} {x y : Sel} {a : StepR String}
    (kept : isKept a = true) (shape : x.stepShaped siteCells v after a = true)
    (first : selStep siteCells v before x a = some y) :
    selStep siteCells v after x a = some y := by
  cases x with
  | elems =>
    cases a <;> first | exact first | exact absurd kept (by simp [isKept, isPlain])
  | one p =>
    cases a with
    | field => exact first
    | index | range =>
      cases old : descriptor before p with
      | none => simp [selStep, old] at first
      | some d =>
        cases now : descriptor after p with
        | none => simp [Sel.stepShaped, Sel.lenShaped, now] at shape
        | some d' =>
          rw [selStep, old] at first
          rw [selStep, now]
          exact first
    | _ => exact absurd kept (by simp [isKept, isPlain])

theorem replay {v : Valuation} {before after : Store} {act : ActId} {p : RPlace String}
    (kept : p.steps.all isKept = true)
    (roots : rootSel before act p.root = rootSel after act p.root)
    (shape : shapedAlong siteCells v after act p = true) {x : Sel}
    (first : concretize siteCells v before act p = some x) :
    concretize siteCells v after act p = some x := by
  have walk : ∀ n ≤ p.steps.length, ∀ z,
      concretize siteCells v before act (p.take n) = some z →
      concretize siteCells v after act (p.take n) = some z := by
    intro n
    induction n with
    | zero => simp [concretize, RPlace.take, roots]
    | succ n ih =>
      intro le z endAt
      have lt : n < p.steps.length := le
      have at_ := List.getElem?_eq_getElem lt
      have next (s : Store) : concretize siteCells v s act (p.take (n + 1)) =
          (concretize siteCells v s act (p.take n)).bind fun u => selStep siteCells v s u p.steps[n] := by
        simp only [concretize, RPlace.take, List.take_add_one, at_, Option.toList_some, List.foldl_append]
        rfl
      rw [next] at endAt ⊢
      obtain ⟨u, prev, got⟩ := Option.bind_eq_some_iff.mp endAt
      have there := ih (Nat.le_of_lt lt) u prev
      have ok := List.all_eq_true.mp shape n (List.mem_range.mpr lt)
      rw [at_] at ok
      simp only [there, Option.all_some] at ok
      rw [there, Option.bind_some]
      exact step (List.all_eq_true.mp kept _ (List.getElem_mem lt)) ok got
  have full : p.take p.steps.length = p := by simp [RPlace.take]
  rw [← full] at first ⊢
  exact walk _ (Nat.le_refl _) _ first

theorem reread {L : Ledger} {act : ActId} {loop : SPos} {r : String} {e : LastBound}
    {q : TargetPlace} {v : Valuation} {before after : Store} {base x : Sel}
    (entry : L.headers act (targetName loop r) = some e) (path : e.whole = some q)
    (numbers : offsetValues (q.offsets.map (launchOffset L act)) = some v)
    (kept : q.place.steps.all isKept = true)
    (root : rootSel before act q.place.root = some base)
    (root' : rootSel after act q.place.root = some base)
    (held : (before.root? (.binding act r)).bind Held.sel? = some x)
    (first : concretize siteCells v before act q.place = some x)
    (shape : shapedAlong siteCells v after act q.place = true)
    (k : Nat) (G : TargetMap) :
    headerTarget L after act (targetName loop r) =
      TargetIdentities.renew k before act G (k, r) := by
  have last := replay kept (root.trans root'.symm) shape first
  simp only [headerTarget, entry, Option.bind_some, path, numbers, last,
    TargetIdentities.renew, ite_true, held]

end Kernel.LaunchTarget
