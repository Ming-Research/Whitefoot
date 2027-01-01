module

public import Whitefoot.CallProof.MemberCompanion
public import Whitefoot.CallProof.MemberListed
public import Whitefoot.CallProof.MemberWalk

/-! # The length alongside a page or window part [EFF-1, REF-4] -/

@[expose] public section


namespace Kernel.CallProof

variable {T Q : Type} [DecidableEq T] {tc : TypeCells T} {val : Valuation}
  {S : Store} {act : ActId} {tg : Nat × String → Option Sel} {l : Loc T} {i : Nat}
  {w : Place} {view : LaunchReading SourcePt Q T} {m end_ : Machine SourcePt}
  {g : Frame SourcePt} {y : StrandId} {k : MemberKey}

/-- The path to the storage before step i. In a suffix keep the
captured target. For a word on the anchor, l is already a path. -/
def walkCut (l : Loc T) (i : Nat) : Loc T :=
  match l with
  | .path p => .path { p with steps := (stepsDuringCall p.steps).take i }
  | .cover a t ss m => .cover a t ((stepsDuringCall ss).take i) m

theorem walkCut.selected
    (cut : ((walkSteps l).take i).foldl (ovStep tc val S) (walkBase S act tg l) = some (.one w)) :
    (walkCut l i).select tc val S act tg = some (.one w) := by
  cases l <;> exact cut

/-- The companion resolves to the length, or stops at or above
the storage. Only the latter case needs the target of a summary. -/
def NamesBoundary (base companion : Loc T) : Prop :=
  companion = base.extend [.measure Layout.len] ∨ companion.CutOf base

theorem NamesBoundary.hit {base companion : Loc T}
    (h : NamesBoundary base companion) (nf : w.root.isFrozen = false)
    (sel : base.select tc val S act tg = some (.one w))
    (plain : PlainSteps base.allSteps) (nd : .deref ∉ base.allSteps)
    (target : base.targetHeld tc val S act tg = true) :
    Hit tc val S act tg false (w.below [Layout.len]) companion.duringCall := by
  rcases h with rfl | above
  · refine ⟨.one (w.below [Layout.len]), ?_, _, List.mem_singleton.mpr rfl, ov_covers_refl _⟩
    rw [extend_during sel plain]
    rfl
  · exact cut_hits (d := w.below [Layout.len]) nf (write := false) sel ⟨w, List.mem_singleton.mpr rfl, ov_covers_below w [Layout.len]⟩ plain nd target
      (fun h => nomatch h) above

/-- The reader identifies the entry, its offsets and the location at
the member node. No physical access or claim of coverage occurs here. -/
def ContributionReading (view : LaunchReading SourcePt Q T) (m : Machine SourcePt)
    (g : Frame SourcePt) (index : Nat) (tc : TypeCells T) (val : Valuation)
    (tg : Nat × String → Option Sel) (whole : Loc T) (write : Bool)
    (store : Store := m.store) (physical : Sel → Sel := id) : Prop :=
  ∃ u q loc v sel, ListedSelection view m g index u q loc v sel ∧
    u.use.cell? = none ∧ (write = true → u.use.writes = true) ∧
    ReadTogether view m g tc val tg whole loc v sel store physical

/-- A synthetic read used only to compare against the sibling's
actual write. It has no event and does not extend the trace. -/
theorem ContributionReading.length {companion : Loc T} {write : Bool}
    (reading : ContributionReading view m g k.index tc val tg companion write)
    (outside : ∀ z h, (z, h) ∈ end_.members → h.origin = k.origin → h.site = k.site → ¬ OwnRoot z w.root)
    (writable : w.root.immutableB = false)
    (cut : ((walkSteps l).take i).foldl (ovStep tc val S) (walkBase S act tg l) = some (.one w))
    (path : NamesBoundary (walkCut l i) companion)
    (plain : PlainSteps (walkCut l i).allSteps) (nd : .deref ∉ (walkCut l i).allSteps)
    (target : (walkCut l i).targetHeld tc val S act tg = true)
    (initial : ∀ x, companion.duringCall.select tc val S act tg = some x →
      companion.duringCall.select tc val m.store g.act tg = some x) :
    ∃ b : Access, b.place.covers (w.below [Layout.len]) = true ∧
      ListedAt view.views (launchDenotes view) end_ m g y k b := by
  obtain ⟨u, q, loc, v, sel, listed, ordinary, _, same⟩ := reading
  have nf : w.root.isFrozen = false := by
    cases h : w.root <;> first | rfl | simp [h, Root.immutableB] at writable
  obtain ⟨x, chosen, over⟩ := path.hit nf (walkCut.selected cut) plain nd target
  refine ⟨{ kind := .read, place := w.below [Layout.len] }, ov_covers_refl _, ?_⟩
  exact listed.of_hit same outside ordinary writable (fun h => nomatch h) (.inl rfl)
    ⟨x, initial x chosen, over⟩

end Kernel.CallProof
