import Whitefoot.DescribeProof.Returns.Positions
import Whitefoot.DescribeProof.Returns.Written
import Whitefoot.RowCover
import Whitefoot.StateProof.CallAttributed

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

/-- The row that the caller resolved covers the edit. Only the captured
contents need agree with the entry store, since binding the parameters
changes the store. -/
theorem listed_place {row : RowRegion} {eval : Term → Option Int} {ty : σ.Ty} {u : T}
    {h : Held} {ps : List Place} {d : FormalReads} {before : Store}
    (hit : o.CoversDuring val s act targets true ⟨.refParam e.root, e.steps⟩ z)
    (res : o.resolve ⟨.refParam e.root, e.steps⟩ = some (.path ⟨.refParam e.root, ts⟩))
    (root : rootSel s act (.refParam e.root) = some x)
    (sel : h.sel? = some x) (mode : heldRange h = d.mode.isSome)
    (contents : captureContents before h = captureContents s h)
    (resolved : row.reached.places σ (fun n => eval (.name n)) ty h (captureContents before h) = some ps)
    (counted : CountedRow σ o.tc d eval val ty u row ts)
    (nat : ∀ n ∈ row.positions, ∃ k : Nat, eval (.name n) = some (k : Int))
    (fits : FitsAlong o.tc val s (Shaped o.tc) x (stepsDuringCall ts))
    (held : stepsHeld o.tc val s x (stepsDuringCall ts) = true)
    (vs : VariantsHeld o.tc val s x (stepsDuringCall ts))
    (above : ∀ (c : Place) (l : Path), l ≠ [] → (c.below l).covers z = true → (ownedAt s c).isSome = true) :
    ∃ p ∈ ps, p.covers z = true := by
  rw [contents] at resolved
  obtain ⟨y, walk, p, hp, cov⟩ := full_write hit res root
  exact CallAttributed.counted_places counted nat mode sel (.inl ⟨held, walk⟩) vs fits hp cov above resolved

/-- A write counted at the callee's entry has a covering place in the
caller's list. Use the very row counted for this path, since a different
entry of the same parameter can have different position arguments. -/
theorem listed_entry {st : State σ} {info : CallInfo σ} {v : SValuation} {before : Store}
    {params : List (RootEntry σ.toRelSetting)} {d : FormalReads} {u : T}
    {row : RowRegion} {eval : Term → Option Int}
    (body : σ.rowOp info.callee = none) (well : st.WellFormed = true)
    (formed : info.formedIn st = true) (args : ReturnArgs σ st info v params)
    (one : ∀ w ∈ callWrites σ info st.canon, ∃ t qs, StateProof.CallWrites.chosenTargets st v w = [t] ∧
      rowPlaces σ st v before w.1 t w.2 = some qs)
    (mem : (e.root, row) ∈ σ.rowWrites info.callee)
    (hit : o.CoversDuring val s act targets true ⟨.refParam e.root, e.steps⟩ z)
    (res : o.resolve ⟨.refParam e.root, e.steps⟩ = some (.path ⟨.refParam e.root, ts⟩))
    (root : rootSel s act (.refParam e.root) = some x)
    (param : ∀ a ∈ params, a.name = e.root → ∀ ty, σ.referent a.ty = some ty →
      a.held.sel? = some x ∧ heldRange a.held = d.mode.isSome ∧
      captureContents before a.held = captureContents s a.held ∧ CountedRow σ o.tc d eval val ty u row ts)
    (nat : ∀ n ∈ row.positions, ∃ k : Nat, eval (.name n) = some (k : Int))
    (same : ∀ n ∈ row.positions,
      contentIndex (evalAll σ v st) (((info.values.lookup n).map st.canon).getD n) = eval (.name n))
    (fits : FitsAlong o.tc val s (Shaped o.tc) x (stepsDuringCall ts))
    (held : stepsHeld o.tc val s x (stepsDuringCall ts) = true)
    (vs : VariantsHeld o.tc val s x (stepsDuringCall ts))
    (above : ∀ (c : Place) (l : Path), l ≠ [] → (c.below l).covers z = true → (ownedAt s c).isSome = true) :
    ∃ w ∈ callPlaces σ st info v before, w.2.covers z = true := by
  obtain ⟨r, region, _, actual, a, ha, name, ty, t, ps, refers, _, places, listed⟩ :=
    written_places well formed args one mem
  obtain ⟨sel, mode, contents, counted⟩ := param a ha name ty refers
  obtain ⟨called, eq, goes, offsets⟩ :=
    Positions.actual_counted (contentIndex (evalAll σ v st)) body actual counted nat same
  subst region
  obtain ⟨p, hp, covers⟩ := listed_place hit res root sel mode contents places goes offsets fits held vs above
  exact ⟨(t.root, p), listed p hp, covers⟩

end Kernel.DescribeProof.Returns
