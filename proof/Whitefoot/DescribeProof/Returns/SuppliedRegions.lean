module

public import Whitefoot.DescribeProof.Returns.ComparedWrites
public import Whitefoot.DescribeProof.Returns.Positions
public import Whitefoot.DescribeProof.Returns.Written
public import Whitefoot.ChapterSetting
public import Whitefoot.DescribeStatements.SuppliedTables

/-! # The caller's physical places for supplied writes -/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.CallWrites

theorem chapter_window_slots (I : ChapterInput) : WindowSlotsFixed I.chapterSetting := by
  intro ty a part i j
  change I.rowSlots ty a (.window part) i = I.rowSlots ty a (.window part) j
  cases ty <;> rfl

variable {σ : StateSetting} {info : CallInfo σ} {name r : String} {row region : RowRegion}

theorem SuppliedRegion.actual (shape : SuppliedRegion (σ.rowOp info.callee) row)
    {canon : String → String} (actual : info.actualWrite canon (name, row) = some (r, region)) :
    region = row := by
  have eq := Positions.actual_write actual
  dsimp only at eq
  rw [eq]
  cases shape with
  | whole | measure => split <;> rfl
  | window part precise =>
    split
    · rfl
    · next body =>
      have fixed := precise.resolve_left body
      have kept : (SRowSelection.window part).atBody = .window part := by
        unfold SRowSelection.atBody
        dsimp only
        split
        · next either =>
          rcases Bool.or_eq_true_iff.1 either with last | next_
          · rw [beq_iff_eq.1 last] at fixed
            simp [reachedPart] at fixed
          · rw [beq_iff_eq.1 next_] at fixed
            simp [reachedPart] at fixed
        · rfl
      exact congrArg (fun sel => ({ path := [], selection := sel } : RowRegion)) kept

theorem SuppliedRegion.parts {op : Option String} (shape : SuppliedRegion op row)
    (slots : WindowSlotsFixed σ) (i j : String → Option Int) (ty : σ.Ty) (w : Option Owned) (proj : Bool) :
    row.parts σ i ty w proj = row.parts σ j ty w proj := by
  cases shape with
  | whole => rfl
  | measure x => rfl
  | window part _ =>
    have same : ∀ t a, σ.rowSlots t a (.window part) i = σ.rowSlots t a (.window part) j :=
      fun t a => slots t a part i j
    simp only [RowRegion.parts, RowRegion.region_window, observePath, LayoutQuery.group, same]

/-- A comparison write made under the declaration signature selects
a place listed by the caller under the actual reference. -/
theorem ComparedWrite.call_place {sig : EntrySig σ} {s : Store}
    {params : List (RootEntry σ.toRelSetting)} {p : ComparedPart} {st : State σ} {v : SValuation}
    (w : ComparedWrite σ sig s params p) (valid : sig.formed = true) (named : sig.fn = info.callee)
    (slots : WindowSlotsFixed σ) (shape : SuppliedRegion (σ.rowOp info.callee) w.row)
    (well : st.WellFormed = true) (formed : info.formedIn st = true) (args : ReturnArgs σ st info v params)
    (one : ∀ x ∈ callWrites σ info st.canon, ∃ t qs, chosenTargets st v x = [t] ∧
      rowPlaces σ st v s x.1 t x.2 = some qs) :
    ∃ root, (root, p.place) ∈ callPlaces σ st info v s := by
  have mem := w.in_row valid
  rw [named] at mem
  obtain ⟨r, region, _, actual, e, he, name, ty, t, ps, refers, _, resolved, listed⟩ :=
    written_places well formed args one mem
  have argName : w.argument.name = w.reads.parameter := by simpa using List.find?_some w.found
  have same := eq_of_name (·.name) (List.nodup_cons.1 args.2.1).2 he (List.mem_of_find?_eq_some w.found)
    (name.trans argName.symm)
  subst e
  obtain rfl := Option.some.inj (refers.symm.trans w.refers)
  rw [shape.actual actual] at resolved
  refine ⟨t.root, listed _ ?_⟩
  refine (CallAttributed.places_parts resolved).2 w.part ?_ w.terminal _ w.physical
  rw [shape.parts slots _ (fun x => RegionReads.entryIndex σ sig s params w.reads (.name x))]
  exact w.shown

end Kernel.DescribeProof.Returns
