import Whitefoot.StateProof.Entry
import Whitefoot.StateProof.Extend
import Whitefoot.StateProof.ReadMap
import Whitefoot.StateProof.ValuesFor

/-!
# The values available to measure at entry

The entry versions are complete snapshots. Later formal versions agree
only at observations, so the step below uses the entry version explicitly.
The clause inputs extend the very valuation giving these snapshots.
-/

namespace Kernel.StateProof

open PointReads PointValues

variable {σ : StateSetting} {sig : EntrySig σ} {a : ArrivalAt σ} {v : SValuation}

/-- The capture and its physical typing at the entry version, even
after the fresh inputs for the clauses have been supplied. -/
theorem entry_capture_at (entry : EntryArrival σ sig a)
    (covered : CoversUnder σ (entryRoots σ sig) a v)
    {r ver : String} {d : FormalReads} {ty : σ.Ty}
    (formal : (entryRoots σ sig).formal? r = some d)
    (root : (entryRoots σ sig).rootVer r = some ver)
    (type : (entryRoots σ sig).tyOf ver = some ty) :
    ∃ p h, a.place r = some p ∧ contentIn (evalAll σ v (entryRoots σ sig)) d.capture = some h ∧
      captureTyped σ ty d.mode a.entry p h = true ∧
      contentValue (evalAll σ v (entryRoots σ sig)) ver = captureContents a.entry h := by
  obtain ⟨rfl, isVer⟩ := entryRoots_rootVer entry.1 r ver root
  obtain ⟨p, placed, agreement⟩ := covered.2.2.2.1 (r, entryVerName r) (mem_of_lookup _ root)
  have snapshot := version_entry agreement (has_of_isVer isVer)
  unfold VersionOf at snapshot
  dsimp only at snapshot
  rw [formal] at snapshot
  obtain ⟨h, t, value, typed, capture, same⟩ := snapshot
  rw [type] at typed
  cases typed
  exact ⟨p, h, placed, value, capture, same⟩

theorem entry_single_bases (entry : EntryArrival σ sig a)
    (covered : CoversUnder σ (entryRoots σ sig) a v) :
    SingleBases (entryRoots σ sig) v := by
  intro r d ver ty formal single root type w value
  obtain ⟨p, h, _, _, capture, same⟩ := entry_capture_at entry covered formal root type
  rw [value] at same
  cases h with
  | owned => cases capture
  | range => simp [captureTyped, single] at capture
  | ref q ks =>
    change some w = ownedAt a.entry q at same
    simp only [captureTyped, Bool.and_eq_true, ← same, Option.any_some, typedHeld] at capture
    exact capture.2.2

/-- A projected element is addressed by its ordinal in the original
capture. An empty capture has no such ordinal. -/
theorem entry_element_at (entry : EntryArrival σ sig a)
    (covered : CoversUnder σ (entryRoots σ sig) a v)
    {r ver : String} {d : FormalReads} {ty : σ.Ty}
    (formal : (entryRoots σ sig).formal? r = some d)
    (root : (entryRoots σ sig).rootVer r = some ver)
    (type : (entryRoots σ sig).tyOf ver = some ty)
    {b : RunBase} {es ks : List Place}
    (range : contentIn (evalAll σ v (entryRoots σ sig)) d.capture = some (.range b es ks))
    {i : Nat} {q : Place} (slot : es[i]? = some q) :
    ∃ el w, σ.element ty = some el ∧ ownedAt a.entry q = some w ∧
      ((contentValue (evalAll σ v (entryRoots σ sig)) ver).bind (·.at? [i])) = some w ∧
      typedHeld σ (.owned w) el = true := by
  obtain ⟨p, h, _, held, capture, same⟩ := entry_capture_at entry covered formal root type
  rw [range] at held
  cases held
  simp only [captureTyped, Bool.and_eq_true] at capture
  cases he : σ.element ty with
  | none => rw [he] at capture; cases capture.2
  | some el =>
    rw [he] at capture
    have all := capture.2
    simp only [Option.any_some] at all
    have atSlot := List.all_eq_true.1 all q (List.mem_of_getElem? slot)
    simp only [Bool.and_eq_true] at atSlot
    cases hw : ownedAt a.entry q with
    | none => rw [hw] at atSlot; cases atSlot.2
    | some w =>
      rw [hw] at atSlot
      refine ⟨el, w, rfl, hw, ?_, atSlot.2⟩
      rw [same, captureContents, Option.bind_some, projectRange_get, slot, Option.bind_some, hw]

/-- Entry before measure closure, with the clause inputs and the
typing of each single selection in the state that allocated it. -/
theorem entry_inputs (laws : StateLaws σ) (entry : EntryArrival σ sig a) :
    let st := entryRoots σ sig
    let pair := st.valuesFor (entryNames σ sig) st.rootVer (some (entryUses σ sig))
    let initial := entryValuation σ sig a
    let w := initial.supply (pair.2.batch σ (pointFrame σ st initial a))
    KeepsInputs st initial w ∧ CoversUnder σ st a w ∧ CoversUnder σ (stateAtEntry σ sig) a w ∧
      SingleBases st w ∧
      ∀ u ∈ entryUses σ sig, ∀ b y, u.selection = some b → u.mapped pair.2 = some y →
        pair.2.length u.root = none → ∃ x ty, Holds1 pair.1 w y x ty ∧ typedHeld σ (.owned x) ty = true := by
  have wf := entryRoots_wellFormed laws entry.1
  have versions := entryRoots_rootVer entry.1
  have held := entryRoots_heldAt entry (entryNames σ sig)
  obtain ⟨keeps, roots, own, raw⟩ := entryCovered_at_roots transfersExtend readMapMeans valuesForCovered
    laws entry wf versions (entryRoots_apart entry.1 _) held (entryRoots_covered_at laws entry)
    (entryRoots_sources laws entry) (entryRoots_frame entry)
  have bases := entry_single_bases entry roots
  refine ⟨keeps, roots, raw, bases, ?_⟩
  intro u member b y sel mapped len
  have ev : EntryVers (entryRoots σ sig) (entryRoots σ sig).rootVer :=
    fun r ver h => ⟨(versions r ver h).1, (versions r ver h).2, fun cur hr => by
      rw [Option.some.inj (h.symm.trans hr)]⟩
  let pair := (entryRoots σ sig).valuesFor (entryNames σ sig) (entryRoots σ sig).rootVer (some (entryUses σ sig))
  exact (covered_with_selections laws wf ev roots held (entryRoots_sources laws entry _ roots)
    (t := pair.1) (m := pair.2) rfl own).2.2.2.2 u member b y sel mapped len bases

end Kernel.StateProof
