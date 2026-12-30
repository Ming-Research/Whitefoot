import Whitefoot.DescribeProof.BodyKept
import Whitefoot.DescribeProof.EntriesProof
import Whitefoot.DescribeProof.Returns.Compared
import Whitefoot.DescribeProof.Returns.WindowEvaluation

/-! # Table evaluation across entry bindings and restored caller storage -/

namespace Kernel.DescribeProof.Returns

open StateProof EntryRows

variable {σ : StateSetting} {s t : Store} {params bound : List (RootEntry σ.toRelSetting)}

/-- Entry may change the binding roots. Both the ordered window places
and the entire list passed to the evaluator remain the same. -/
structure TableStores (σ : StateSetting) (s t : Store)
    (params bound : List (RootEntry σ.toRelSetting)) : Prop where
  places : windowPlaces params = windowPlaces bound
  operands : params.mapM (storeOperand σ s) = bound.mapM (storeOperand σ t)

theorem table_rebind (root : RootEntry σ.toRelSetting → Root)
    (held : ∀ e ∈ params, FramesAlike.HeldAgree s t e.held) :
    TableStores σ s t params (params.map fun e => {e with root := root e}) := by
  induction params with
  | nil => exact ⟨rfl, rfl⟩
  | cons e es ih =>
    obtain ⟨places, operands⟩ := ih fun x hx => held x (List.mem_cons_of_mem _ hx)
    have first : storeOperand σ s e = storeOperand σ t {e with root := root e} := by
      cases h : e.held with
      | owned | range => simp [storeOperand, h]
      | ref p ks =>
        have eq := held e List.mem_cons_self p (by simp [h, heldPlaces])
        have read : ownedAt s p = ownedAt t p := by
          unfold ownedAt
          rw [eq]
        cases refers : σ.referent e.ty with
        | none => simp [storeOperand, h, refers]
        | some ty => simp [storeOperand, h, refers, read]
    constructor
    · unfold windowPlaces at places ⊢
      simp only [List.map_cons, List.filterMap_cons, places]
    · rw [List.map_cons, List.mapM_cons, List.mapM_cons, first, operands]

theorem window_held {p : Place} (mem : p ∈ windowPlaces params) :
    ∃ e ∈ params, p ∈ heldPlaces e.held := by
  obtain ⟨e, he, found⟩ := List.mem_filterMap.mp mem
  refine ⟨e, he, ?_⟩
  cases h : e.held <;> simp [h] at found
  subst p
  simp [heldPlaces]

theorem table_entry_stores {R : Reader} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {next : Machine SourcePt}
    {prior : List (Machine SourcePt)} {caller : StrandId} {f : Frame SourcePt}
    {sig : EntrySig (R.setting src)} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {v : SValuation} {ps : List (RootEntry (R.setting src).toRelSetting)}
    (ex : Execution (R.started src start received) env (next :: prior))
    (arrives : Reader.Arrives (next :: prior) caller f) (first : R.lastPoint src prior caller f = none)
    (entered : EntryFrame.Entered sig info) (args : ReturnArgs (R.setting src) st info v ps)
    (arrived : EntryFrame.Arrived ps sig (R.reading src next prior caller f))
    (held : ∀ e ∈ ps, FramesAlike.HeldAgree s next.store e.held) :
    TableStores (R.setting src) s next.store ps (R.enteredWith src sig next caller f) := by
  unfold Reader.enteredWith
  rw [← entry_reading ex arrives first, entry_roots entered args arrived]
  exact table_rebind _ held

theorem TableStores.gives (same : TableStores σ s t params bound) (op : String) :
    storeGives σ op s params = storeGives σ op t bound := by
  unfold storeGives
  rw [same.operands]

theorem TableStores.complete (same : TableStores σ s t params bound) (op : String) :
    completeWindows σ op s params = completeWindows σ op t bound := by
  unfold completeWindows
  rw [same.gives, same.places]

/-- The result binder may be renamed. The value and each delivered
window come from this execution, before the destinations are refilled. -/
theorem TableStores.executed {name op : String} {result returned : RootEntry σ.toRelSetting}
    {last restored : Store} {Z : Root → Prop} {vacated : List Place}
    (same : TableStores σ s t params bound) (selected : σ.rowOp name = some op)
    (value : result.held = returned.held)
    (kept : StrandLocal.SameOn Z last (restored.emptied vacated))
    (apart : ∀ p ∈ windowPlaces params, Z p.root ∧ ∀ d ∈ vacated, d.overlaps p = false)
    (ran : rowExecuted σ name bound returned t last = true) :
    rowExecuted σ name params result s restored = true := by
  simp only [rowExecuted, selected, Option.all_some, same.gives, value, ← same.places] at ran ⊢
  rw [Option.all_eq_true] at ran ⊢
  rintro ⟨ws, r⟩ answer
  have check := ran _ answer
  rw [Bool.and_eq_true] at check ⊢
  refine ⟨check.1, List.all_eq_true.mpr ?_⟩
  rintro ⟨p, w⟩ mem
  have hp := List.of_mem_zip mem
  obtain ⟨root, away⟩ := apart p hp.1
  have eq := place_of_emptied kept (q := p) root away
  have there := List.all_eq_true.mp check.2 (p, w) mem
  apply decide_eq_true
  have read : ownedAt last p = some w := of_decide_eq_true there
  unfold ownedAt at read ⊢
  rw [eq]
  exact read

end Kernel.DescribeProof.Returns
