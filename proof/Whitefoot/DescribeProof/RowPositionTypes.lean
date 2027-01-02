module

public import Whitefoot.ChapterSetting
public import Whitefoot.CellTypes
public import Whitefoot.DescribeProof.RowPositions

/-!
# The positions of a function's row hold integers that are no less than zero [EFF-1]

EFF-1 admits a position of a row only by the name of a value parameter of type
`u64`. So it holds of every function EFF-1's check accepts, one without a body
too, that each position of its row is such a parameter in the states' signature
as well, and that the range the states read of its type starts at zero.
-/

@[expose] public section


namespace Kernel.DescribeProof.RowPositionTypes

/-- Each position of what the states read of a row is one of a region of it. -/
theorem region_position {σ : StateSetting} {sig : EntrySig σ} {x : String} {row : RowRegion}
    (mem : row ∈ (formalReads σ sig x).rows) {n : String} (hn : n ∈ row.positions) :
    ∃ r ∈ rowRegions σ sig.fn x, n ∈ r.positions := by
  rcases List.mem_append.mp mem with read | write
  · refine ⟨row.readWord, mem_rowRegions.mpr (.inr (List.mem_map.mpr ⟨row, read, rfl⟩)), ?_⟩
    unfold RowRegion.readWord
    split
    · rename_i pages
      unfold RowRegion.positions at hn ⊢
      rw [pages] at hn
      exact hn
    · exact hn
  · refine ⟨row, mem_rowRegions.mpr (.inl ?_), hn⟩
    obtain ⟨⟨y, r⟩, listed, eq⟩ := List.mem_filterMap.mp write
    dsimp only at eq
    split at eq
    · rename_i at_
      cases eq
      rw [← eq_of_beq at_]
      exact listed
    · cases eq

/-- Where the states read the range of an integer type as chapter 9 does, each
position of the row they read of a function EFF-1 accepts is a by-value
parameter whose type has a range that starts no lower than zero. -/
theorem row_types {σ : StateSetting} {T K : Type} [TypeSys T] [ContractReads K] {b : Boundary T K}
    {sig : EntrySig σ} {tyOf : T → σ.Ty} (agree : CallViewsAgree sig.fn sig tyOf b)
    (form : eff1Check b.params b.row = none)
    (ranges : ∀ t bounds, TypeSys.intRange t = some bounds → σ.range (tyOf t) = some bounds) (x : String) :
    ∀ row ∈ (formalReads σ sig x).rows, ∀ n ∈ row.positions,
      ∃ ty lo hi, (n, ty, false) ∈ sig.params ∧ σ.range ty = some (lo, hi) ∧ 0 ≤ lo := by
  intro row mem n hn
  obtain ⟨r, hr, hn⟩ := region_position mem hn
  obtain ⟨e, he, _, written⟩ := region_entry agree form hr
  obtain ⟨s, hs, named⟩ := RowPositions.region_named written n hn
  obtain ⟨p, hp, name, owned, range⟩ := eff1Check_names form he s hs n named
  have here : n ∈ sig.params.map (·.1) := by
    rw [agree.params]
    exact List.mem_map.mpr ⟨p, hp, name⟩
  obtain ⟨⟨m, ty, isRef⟩, hq, same⟩ := List.mem_map.mp here
  have same : m = n := same
  subst same
  have mode : isRef = (p.mode != .owned) := agree.modes _ hq p hp name.symm
  have value : isRef = false := by simp [mode, owned]
  subst value
  have type : some ty = some (tyOf p.type) := agree.types _ hq p hp name.symm
  have reads : σ.range ty = some (0, 18446744073709551615) := by
    rw [Option.some.inj type]
    exact ranges _ _ range
  exact ⟨ty, 0, _, hq, reads, Int.le_refl 0⟩

/-- The chapters' setting reads the range of an integer type as part L3 gives
it to chapter 9. -/
theorem chapter_range (inv : Inventory) (carried : Ty → String → Bool → List FootRead) (t : Ty)
    (bounds : Int × Int) (h : (L3.typeSys inv carried).intRange t = some bounds) :
    MT.range (.owned t) = some bounds := by
  cases t with
  | int bits signed =>
    have h : some (L3.intBounds bits signed) = some bounds := h
    rw [← h]
    cases signed <;> rfl
  | _ =>
    have h : (none : Option (Int × Int)) = some bounds := h
    cases h

/-- Each position of the row the chapters' states read of a function of an
accepted program, with a body or without one, is a by-value parameter of an
integer type that holds no value below zero. -/
theorem accepted_row_types {K : Type} [DecidableEq Ty] [ContractReads K] (I : ChapterInput) (inv : Inventory)
    (carried : Ty → String → Bool → List FootRead) {prog : Prog Ty K} {states : Nat → OverlapAt Ty} {f : Fn Ty K}
    {sig : EntrySig I.chapterSetting}
    (checked : letI := L3.typeSys inv carried; fnCheck prog states f = none)
    (agree : letI := L3.typeSys inv carried; CallViewsAgree sig.fn sig MT.owned f.boundary) (x : String) :
    ∀ row ∈ (formalReads I.chapterSetting sig x).rows, ∀ n ∈ row.positions,
      ∃ ty lo hi, (n, ty, false) ∈ sig.params ∧ I.chapterSetting.range ty = some (lo, hi) ∧ 0 ≤ lo := by
  letI := L3.typeSys inv carried
  exact row_types agree (fnCheck_row checked) (chapter_range inv carried) x

end Kernel.DescribeProof.RowPositionTypes
