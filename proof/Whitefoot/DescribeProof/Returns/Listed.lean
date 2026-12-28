import Whitefoot.DescribeProof.Returns.Written
import Whitefoot.RowCover
import Whitefoot.StateProof.RowPlaces

/-!
# Finding a physical write in the caller's list

Take the full cut of the callee's write in its entry store. For writes
the cut names only the path itself. A successfully resolved caller row
already checks the types of all observations, including support.
-/

namespace Kernel.DescribeProof.Returns

open StateProof RegionReads

variable {T : Type} [DecidableEq T] {o : OverlapAt T} {val : Valuation} {s : Store}
  {act : ActId} {targets : Nat × String → Option Sel} {e : Entry} {z : Place}
  {ts : List (StepR T)} {x : Sel} {σ : StateSetting}

private theorem full_write (hit : o.CoversDuring val s act targets true ⟨.refParam e.root, e.steps⟩ z)
    (res : o.resolve ⟨.refParam e.root, e.steps⟩ = some (.path ⟨.refParam e.root, ts⟩))
    (root : rootSel s act (.refParam e.root) = some x) :
    ∃ y, walkFrom o.tc val s (some x) (stepsDuringCall ts) = some y ∧
      ∃ p ∈ y.places, p.covers z = true := by
  obtain ⟨l, mem, y, hy, under⟩ := hit e.steps.length (Nat.le_refl _)
  change l ∈ o.reached true ⟨.refParam e.root, e.steps.take e.steps.length⟩ at mem
  rw [List.take_length, OverlapAt.reached, res] at mem
  have eq : l = .path ⟨.refParam e.root, ts⟩ := List.mem_singleton.mp mem
  subst l
  refine ⟨y, ?_, under⟩
  rw [← root]
  exact hy

private theorem parts_typed {row : RowRegion} {idx : String → Option Int} {ty : σ.Ty}
    {h : Held} {w : Option Owned} {ps : List Place} (resolved : row.places σ idx ty h w = some ps) :
    ∀ y ∈ row.parts σ idx ty w (heldRange h), y.typed = true := by
  have opened : row.places σ idx ty h w =
      ((guard ((row.parts σ idx ty w (heldRange h)).all (fun y => y.typed && y.backed) = true) : Option Unit).bind
        fun _ => ((row.parts σ idx ty w (heldRange h)).filter fun y => !y.support).mapM (physicalObservation h)) := by
    cases h <;> rfl
  rw [opened] at resolved
  have good := StateProof.of_guard resolved
  exact fun y hy => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp good y hy)).1

/-- The row that the caller resolved covers the edit. Only the captured
contents need agree with the entry store, since binding the parameters
changes the store. -/
theorem listed_place {row : RowRegion} {idx : String → Option Int} {ty : σ.Ty} {u : T}
    {h : Held} {ps : List Place} {d : FormalReads} {before : Store}
    (hit : o.CoversDuring val s act targets true ⟨.refParam e.root, e.steps⟩ z)
    (res : o.resolve ⟨.refParam e.root, e.steps⟩ = some (.path ⟨.refParam e.root, ts⟩))
    (root : rootSel s act (.refParam e.root) = some x)
    (sel : h.sel? = some x) (mode : heldRange h = d.mode.isSome)
    (contents : captureContents before h = captureContents s h)
    (resolved : row.places σ idx ty h (captureContents before h) = some ps)
    (goes : RegionReads.Goes σ o.tc d idx val ty u (row.region (fun t => match t with | .name n => idx n | _ => none))
      (stepsDuringCall ts))
    (whole : RegionReads.Whole val (row.region (fun t => match t with | .name n => idx n | _ => none)) (stepsDuringCall ts))
    (fits : FitsAlong o.tc val s (Shaped o.tc) x (stepsDuringCall ts))
    (held : stepsHeld o.tc val s x (stepsDuringCall ts) = true)
    (vs : VariantsHeld o.tc val s x (stepsDuringCall ts))
    (above : ∀ (c : Place) (l : Path), l ≠ [] → (c.below l).covers z = true → (ownedAt s c).isSome = true) :
    ∃ p ∈ ps, p.covers z = true := by
  rw [contents] at resolved
  obtain ⟨y, walk, p, hp, cov⟩ := full_write hit res root
  obtain ⟨qs, eq, under⟩ := RowPlaces.row_covers (row := row)
    (eval := fun t => match t with | .name n => idx n | _ => none)
    goes whole mode sel fits (.inl ⟨held, walk⟩) vs hp cov above (parts_typed resolved)
  rw [resolved] at eq
  rw [Option.some.inj eq]
  exact under

end Kernel.DescribeProof.Returns
