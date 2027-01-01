module

public import Whitefoot.DescribeProof.Returns.WindowOperands
public import Whitefoot.DescribeProof.Returns.WindowPaths
public import Whitefoot.DescribeProof.Returns.WholeSelection
public import Whitefoot.DescribeProof.Returns.WholePositions

/-! # Row agreement when the observed operands agree whole -/

@[expose] public section


namespace Kernel.DescribeProof.Returns

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
  {a a' : ArrivalAt σ} {params : List (RootEntry σ.toRelSetting)} {op : String}

theorem identical_part (w : Option Owned) (part : ObservedPart) :
    partAlike w w part = true := by
  unfold partAlike
  rw [Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr (fun _ _ => by simp), ?_⟩
  split
  · simp
  · split <;> simp

/-- Even identical results need a write to this root, a window shape,
and a readable capture and type for a formal. -/
structure WindowRoot (st : State σ) (a : ArrivalAt σ) (written : List (String × Place))
    (root : String) : Prop where
  listed : written.any (·.1 == root) = true
  formal : ∀ d, st.formal? root = some d →
    ∃ h ty, a.capture d = some h ∧ (st.rootVer root).bind st.tyOf = some ty

theorem WindowRoot.identical {written : List (String × Place)} {root : String}
    (ready : WindowRoot st a written root) (a' : ArrivalAt σ) (p : Place) {w : Owned}
    (shape : w.shape.isSome = true) : windowAlike σ st a a' written root p w w = true := by
  unfold windowAlike
  simp only [ready.listed, shape, beq_self_eq_true, Bool.true_and]
  cases formal : st.formal? root with
  | none => simp
  | some d =>
    obtain ⟨h, ty, capture, typed⟩ := ready.formal d formal
    simp only [capture, typed]
    apply List.all_eq_true.mpr
    intro part _
    rw [Option.all_eq_true]
    intro z _
    split
    · exact Bool.and_eq_true_iff.mpr ⟨identical_part _ _, beq_self_eq_true _⟩
    · simp

private theorem place_selected {t : TableTarget} {memo : List (String × Option Held)}
    {p : Place} {q : Path} (found : t.place v memo = some (p, q)) :
    t.target.selected v memo = true := by
  unfold TableTarget.place at found
  split at found
  · assumption
  · contradiction

/-- The construction case does not require an answer from the
evaluator. For a row that changes less than it writes, the actual
evaluation and its count supply an output at every selected target. -/
theorem whole_agreement (selected : σ.rowOp info.callee = some op)
    (inputs : WholeInputs σ v (evalAll σ v st) st.tyOf a.store (tableCall st info op).operands params)
    (bounds : ∀ k t, (k, t) ∈ (tableCall st info op).windows →
      t.target.selected v (evalAll σ v st) = true →
      t.src.within σ (v.place t.src.root) (t.src.projection.bind (contentIn (evalAll σ v st)))
        (contentIn (evalAll σ v st) t.src.ref) (st.tyOf t.src.ref) (st.tyOf t.before)
        (contentValue (evalAll σ v st) t.before) = true)
    (complete : σ.changesLess info.callee = true → completeWindows σ op a.store params = true)
    (written : ∀ k t, (k, t) ∈ (tableCall st info op).windows →
      ∀ p q, t.place v (evalAll σ v st) = some (p, q) → ∀ ws r,
      storeGives σ op a.store params = some (ws, r) → ∀ w, ws[k]? = some w →
      WindowRoot st a (callPlaces σ st info v a.store) t.src.root ∧ w.shape.isSome = true) :
    rowAgrees σ st info v a a' params = true := by
  simp only [rowAgrees, selected, Option.all_some, Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    rintro ⟨k, t⟩ mem
    rw [Bool.not_eq_true']
    exact inputs.sufficient mem (bounds k t mem) complete
  rw [Option.all_eq_true]
  rintro ⟨ws, r⟩ gave
  have store : storeGives σ op a.store params = some (ws, r) := inputs.gives.symm.trans gave
  rw [store, Option.any_some, Bool.and_eq_true]
  refine ⟨by simp, List.all_eq_true.mpr ?_⟩
  rintro ⟨k, t⟩ mem
  rw [Option.all_eq_true]
  rintro ⟨p, q⟩ found
  rw [Option.all_eq_true]
  intro w atOutput
  have chosen := place_selected found
  obtain ⟨_, _, place, index⟩ := inputs.position store mem chosen
  obtain ⟨root, shape⟩ := written k t mem p q found ws r store w atOutput
  cases place.symm.trans found
  rw [Bool.and_eq_true, atOutput, Option.any_some]
  refine ⟨decide_eq_true index, ?_⟩
  rw [Bool.and_eq_true]
  exact ⟨root.identical a' _ shape, identical_leads⟩

private theorem unchanged_record (outside : windowRows.find? (·.op.spelling == op) = none)
    (writes : List (String × RowRegion)) : changedPlaces op writes = writes := by
  unfold changedPlaces
  split <;> subst_vars <;> first | rfl | exact absurd outside (by decide +kernel)

/-- A construction has no single-window operand. Its value arguments
are evaluated in the same order on both sides. Ranges still owe their
selection bounds even though neither evaluator can read them as windows. -/
theorem construction_agreement
    (selected : σ.rowOp info.callee = some op)
    (outside : windowRows.find? (·.op.spelling == op) = none)
    {entry : ArrivalAt σ} {sig : EntrySig σ}
    (met : EntryMeets σ sig entry)
    (ranges : ∀ x ty, (x, ty, true) ∈ sig.params → ∃ mode, sig.ranges.lookup x = some mode)
    (stores : TableStores σ a.store entry.entry params (entryFrame σ sig entry).roots)
    (call : TableInputs σ st info v a.store params)
    (bounds : ∀ k t, (k, t) ∈ (tableCall st info op).windows →
      t.target.selected v (evalAll σ v st) = true →
      t.src.within σ (v.place t.src.root)
        (t.src.projection.bind (contentIn (evalAll σ v st)))
        (contentIn (evalAll σ v st) t.src.ref) (st.tyOf t.src.ref) (st.tyOf t.before)
        (contentValue (evalAll σ v st) t.before) = true) :
    rowAgrees σ st info v a a' params = true := by
  have order := ordered_operands call.well call.formed call.args call.initial op
  have empty := stores.places.trans (construction_places met ranges)
  apply whole_agreement selected (order.withoutWindows empty) bounds
  · intro less
    simp [StateSetting.changesLess, StateSetting.rowChanges, selected, unchanged_record outside] at less
  intro k t mem p q placed _ _ store _ _
  have inputs := order.withoutWindows empty
  obtain ⟨_, _, _, index⟩ := WholeInputs.position (call := tableCall st info op)
    inputs store mem (place_selected placed)
  rw [empty] at index
  cases k <;> cases index

end Kernel.DescribeProof.Returns
