import Whitefoot.CallProof.Covers
import Whitefoot.DescribeProof.Returns.Positions
import Whitefoot.DescribeProof.Returns.Written
import Whitefoot.EntryRegions
import Whitefoot.RowCover
import Whitefoot.StateProof.Entry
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

/-- A position read as an integer from the entry arguments must come
from a value argument. Its caller name is the one substitution uses. -/
theorem position_value {st : State σ} {info : CallInfo σ} {v : SValuation}
    {params : List (RootEntry σ.toRelSetting)} {sig : EntrySig σ} {d : FormalReads}
    {n : String} {z : Int} (args : ReturnArgs σ st info v params) (localName : σ.constant n = none)
    (read : entryIndex σ sig s params d (.name n) = some z) :
    contentIndex (evalAll σ v st) (((info.values.lookup n).map st.canon).getD n) = some z := by
  let memo := params.map fun a => (entryVerName a.name, some a.held)
  have found : contentIndex memo (entryVerName n) = some z := frozen_name localName read
  unfold contentIndex contentValue contentIn at found
  cases look : memo.lookup (entryVerName n) with
  | none => rw [look] at found; cases found
  | some value =>
    obtain ⟨a, mem, eq⟩ := List.mem_map.mp (show (_, _) ∈ memo from RelSubst.mem_of_lookup look)
    have name : a.name = n := entryVerName_inj (congrArg Prod.fst eq)
    have same : some a.held = value := congrArg Prod.snd eq
    rw [look, ← same] at found
    rcases (args.2.2 a mem).2 with ⟨x, _, arg, _, held, _⟩ | ⟨_, _, _, _, _, _, ref⟩
    · rw [← name, arg]
      change contentIndex _ (st.canon x) = some z
      unfold contentIndex contentValue
      rw [held]
      exact found
    · rcases ref with ⟨_, _, ref⟩ | ⟨_, _, _, ref⟩ <;> rw [ref] at found <;> cases found

/-- Use the reverse direction of the parameter comparison at the node
that witnesses coverage. This picks a single written region before
substituting its value arguments in the caller. -/
theorem listed_parameter {K : Type} [TypeSys T] [ContractReads K]
    {st : State σ} {info : CallInfo σ} {v : SValuation} {before : Store}
    {params : List (RootEntry σ.toRelSetting)} {sig : EntrySig σ} {own : Boundary T K}
    {ty : σ.Ty} {u : T} {r : String}
    (body : σ.rowOp info.callee = none) (well : st.WellFormed = true)
    (formed : info.formedIn st = true) (args : ReturnArgs σ st info v params)
    (one : ∀ w ∈ callWrites σ info st.canon, ∃ t qs, StateProof.CallWrites.chosenTargets st v w = [t] ∧
      rowPlaces σ st v before w.1 t w.2 = some qs)
    (fn : sig.fn = info.callee) (mem : e ∈ own.row) (kind : e.cat = .writes)
    (known : (r, formalReads σ sig e.root) ∈ (entryRoots σ sig).known)
    (positions : EntryPositionsRead σ own o val sig params s)
    (localNames : ∀ row ∈ (formalReads σ sig e.root).writes, ∀ n ∈ row.positions, σ.constant n = none)
    (listed : ParameterListed σ o.tc own o (formalReads σ sig e.root) ty u)
    (hit : o.CoversDuring val s act targets true ⟨.refParam e.root, e.steps⟩ z)
    (res : o.resolve ⟨.refParam e.root, e.steps⟩ = some (.path ⟨.refParam e.root, ts⟩))
    (root : rootSel s act (.refParam e.root) = some x)
    (param : ∀ a ∈ params, a.name = e.root → ∀ t, σ.referent a.ty = some t →
      a.held.sel? = some x ∧ heldRange a.held = (sig.ranges.lookup e.root).isSome ∧
      captureContents before a.held = captureContents s a.held ∧ t = ty)
    (fits : FitsAlong o.tc val s (Shaped o.tc) x (stepsDuringCall ts))
    (held : stepsHeld o.tc val s x (stepsDuringCall ts) = true)
    (vs : VariantsHeld o.tc val s x (stepsDuringCall ts))
    (above : ∀ (c : Place) (l : Path), l ≠ [] → (c.below l).covers z = true → (ownedAt s c).isSome = true) :
    ∃ w ∈ callPlaces σ st info v before, w.2.covers z = true := by
  have cover : (true, (⟨.refParam e.root, e.steps⟩ : CodePath)) ∈ comparedCovers own := by
    have h := CallProof.row_cover mem
    rw [kind] at h
    exact h
  obtain ⟨row, hr, counted⟩ := listed.counted _ _ (positions.positions r _ known) _ _ cover res
  have written : (e.root, row) ∈ σ.rowWrites info.callee := by
    rw [← fn]
    obtain ⟨⟨y, p⟩, hp, eq⟩ := List.mem_filterMap.mp hr
    change (if y == e.root then some p else none) = some row at eq
    split at eq
    · rename_i yes
      rw [← eq_of_beq yes, ← Option.some.inj eq]
      exact hp
    · cases eq
  have nat := positions.counted r _ known row (List.mem_append_right _ hr)
  refine listed_entry (d := formalReads σ sig e.root) (u := u) body well formed args one written hit res root
    ?_ nat ?_ fits held vs above
  · intro a ha name t refers
    obtain ⟨sel, mode, contents, rfl⟩ := param a ha name t refers
    exact ⟨sel, mode, contents, counted⟩
  · intro n hn
    obtain ⟨k, read⟩ := nat n hn
    exact (position_value args (localNames row hr n hn) read).trans read.symm

end Kernel.DescribeProof.Returns
