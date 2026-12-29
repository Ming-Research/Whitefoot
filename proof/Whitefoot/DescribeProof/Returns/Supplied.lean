import Whitefoot.DescribeProof.ClauseReads.PassedTyped
import Whitefoot.DescribeProof.Returns.Parameters
import Whitefoot.DescribeProof.WaysKept.Paths
import Whitefoot.OwnProofs.RowCreate
import Whitefoot.OwnProofs.WrittenFits

/-! # References across a supplied call

The caller supplies the selection and the empty destinations. The definition
gives typing on return for a written parameter only. For a read through a
different parameter use the separation of the actual edits instead.
-/

namespace Kernel.DescribeProof.Returns.Supplied

open StateProof ClauseReads

variable {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
  {env : Env} {start : EntryStart} {received : start.Formed}
  {before after : Store} {v : Held} {chosen : Place → Prop}

private theorem fits_one (h : StaticPremises w permits src env start received)
    {ty : (R.setting src).Ty} {t : R.BodyTy} (own : R.ownType src ty = some t)
    {p : Place} (at_ : (ownedAt after p).any (fun u => typedHeld (R.setting src) (.owned u) ty) = true) :
    holdsFitExcept (R.cells src) after t p [] = true := by
  obtain ⟨u, there, typed⟩ := Option.any_eq_true_iff.mp at_
  have fit := typed_of_typedHeld typed
  rw [h.typed ty t own u] at fit
  simpa [holdsFitExcept, exemptUnder, ownedAt_get there, fitsTyExcept, fitsTy] using fit

/-- The range element type comes from the call, including for an empty
range. The capture is the very same value at the two stores. -/
theorem capture_fits (h : StaticPremises w permits src env start received)
    {ty : (R.setting src).Ty} {t : R.BodyTy} (own : R.ownType src ty = some t)
    (old : selFitsExcept (R.cells src) before [] t v.sel? = true)
    {mode : Option RangeMode} {q : Place} (typed : captureTyped (R.setting src) ty mode after q v = true) :
    selFitsExcept (R.cells src) after [] t v.sel? = true := by
  cases v with
  | owned => cases typed
  | ref p ks =>
    simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at typed
    obtain ⟨⟨_, rfl⟩, value⟩ := typed
    exact fits_one h own value
  | range b es ks =>
    simp only [Held.sel?, selFitsExcept] at old ⊢
    cases elem : (R.cells src).rangeElem? t with
    | none => rw [elem] at old; cases old
    | some e =>
      simp only [captureTyped, Bool.and_eq_true] at typed
      obtain ⟨el, found, each⟩ := Option.any_eq_true_iff.mp typed.2
      obtain ⟨e', translate, eq⟩ := h.types.elements ty el t own found
      obtain rfl : e = e' := Option.some.inj ((rangeElem_eq elem).symm.trans eq)
      exact List.all_eq_true.mpr fun p hp =>
        fits_one h translate (Bool.and_eq_true_iff.mp (List.all_eq_true.mp each p hp)).2

private theorem same_fit {T : Type} {tc : TypeCells T} {t : T}
    (same : ∀ p ∈ heldPlaces v, after.get? p = before.get? p)
    (old : selFitsExcept tc before [] t v.sel? = true) : selFitsExcept tc after [] t v.sel? = true := by
  cases v with
  | owned => cases old
  | ref p ks =>
    simp only [Held.sel?, selFitsExcept, holdsFitExcept, same p (List.mem_singleton_self p)] at *
    exact old
  | range b es ks =>
    simp only [Held.sel?, selFitsExcept] at old ⊢
    split at old
    · rename_i e elem
      rw [elem]
      refine List.all_eq_true.mpr fun p hp => ?_
      simpa only [holdsFitExcept, same p hp] using List.all_eq_true.mp old p hp
    · cases old

/-- The type check on the return row is needed only if this parameter
was written. Otherwise its selected values survive every edit. -/
theorem across (h : StaticPremises w permits src env start received)
    {ty : (R.setting src).Ty} {t : R.BodyTy} (own : R.ownType src ty = some t)
    {dests : List Place} {ts : List Place} (targets : v.targets = some ts)
    (whole : ∃ r : Root, rangeHeldOk (r, v) = true)
    (old : selFitsExcept (R.cells src) before [] t v.sel? = true)
    (clear : ∀ d ∈ dests, before.get? d = none → ∀ p ∈ heldPlaces v, d.overlaps p = false)
    (edits : ∀ p ∈ heldPlaces v, FrameStep.Edits (WritesUnder.Under chosen) p.root before after)
    {mode : Option RangeMode} {q : Place} {written : Prop}
    (typed : written → captureTyped (R.setting src) ty mode after q v = true)
    (apart : ¬ written → ∀ c, chosen c → ∀ p ∈ heldPlaces v, c.overlaps p = false) :
    CallWrites.FitsAcross (R.cells src) before after dests t v ts := by
  have places : heldPlaces v = ts := by cases v <;> cases targets <;> rfl
  refine ⟨places ▸ clear, whole, old, ?_⟩
  by_cases writes : written
  · exact capture_fits h own old (typed writes)
  refine same_fit (fun p hp => ?_) old
  by_contra change
  obtain ⟨a, _, ⟨c, hc, over⟩, hit⟩ := (edits p hp).changes rfl change
  exact Bool.false_ne_true ((ov_apart_of_covers (apart writes c hc p hp) over (ov_covers_refl p)).symm.trans hit)

private theorem head {p : Place} (ed : FrameStep.Edits (WritesUnder.Under chosen) p.root before after)
    (off : ∀ c, chosen c → c.covers p ≠ true) :
    RowKept.SameHead (before.get? p) (after.get? p) := by
  induction ed with
  | refl => exact .same _
  | put _ under _ put ih =>
    obtain ⟨c, hc, over⟩ := under
    exact ih.trans (RowKept.Edit.head (.inr ⟨_, put⟩) fun hit => off c hc (ov_covers_trans over hit))
  | same _ eq ih => rw [FrameStep.get?_of_root (q := p) eq]; exact ih

private theorem shorter {p z : Place} (above : z.covers p = true) (ne : z ≠ p) :
    z.path.length < p.path.length := by
  obtain ⟨root, pre⟩ := ov_covers_iff.mp above
  exact Nat.lt_of_not_le fun back => ne (by
    have paths := pre.eq_of_length (Nat.le_antisymm pre.length_le back)
    cases z; cases p; simp_all)

/-- A write may replace the selected value itself. -/
theorem ancestors {p z : Place} (ed : FrameStep.Edits (WritesUnder.Under chosen) p.root before after)
    (safe : WritesUnder.Spared chosen p) (above : z.covers p = true) (strict : p.covers z = false) :
    (after.get? z).map Held.shape = (before.get? z).map Held.shape := by
  have ne : z ≠ p := by rintro rfl; rw [above] at strict; cases strict
  exact WritesUnder.shape_after ed (ov_covers_iff.mp above).1 fun c hc =>
    safe c hc z above (shorter above ne)

/-- The base and selecting sets, unlike a writable target, also keep
their own head. This includes the base of a range with no elements. -/
theorem heads (edits : ∀ p ∈ heldPlaces v ++ v.support.places,
      FrameStep.Edits (WritesUnder.Under chosen) p.root before after)
    (safe : ∀ p ∈ heldPlaces v, WritesUnder.Spared chosen p)
    (support : ∀ p ∈ v.support.places, ∀ c, chosen c → c.covers p ≠ true) :
    WaysKept.HeadsKept before after v := by
  intro p z above which
  have root := (ov_covers_iff.mp above).1
  rcases which with ⟨hp, ne⟩ | hp
  · apply head (chosen := chosen) (root.symm ▸ edits p (List.mem_append_left _ hp))
    exact fun c hc => safe p hp c hc z above (shorter above ne)
  · apply head (chosen := chosen) (root.symm ▸ edits p (List.mem_append_right _ hp))
    exact fun c hc hit => support p hp c hc (ov_covers_trans hit above)

end Kernel.DescribeProof.Returns.Supplied
