import Whitefoot.DescribeProof.Returns.WindowComparison
import Whitefoot.DescribeProof.Returns.PartialObservations

/-! # Comparing table calls that may retain different hidden elements -/

namespace Kernel.DescribeProof.Returns

open WindowRecords

/-- The evaluator compares two ordered vectors independently of the
caller's state. The index in the output counts only references. -/
def WindowComparisonLaw (σ : StateSetting)
    (related : WinOp → List (σ.Ty × Owned) → List (σ.Ty × Owned) → Prop) : Prop :=
  ∀ op row, windowRows.find? (·.op.spelling == op) = some row →
    ∀ xs ys ws us x y, σ.rowStored op xs = some (ws, x) → σ.rowStored op ys = some (us, y) →
    related row.op xs ys → x = y ∧ ws.length = (windowRefs row.op).length ∧
      us.length = (windowRefs row.op).length ∧ ComparedOutputs row.op (xs.map Prod.snd) ws us

def ChapterOperands (I : ChapterInput) (op : WinOp) (xs ys : List (MT × Owned)) : Prop :=
  xs.map Prod.fst = ys.map Prod.fst ∧
    ∀ ts, (xs.map Prod.fst).mapM MT.ownedTy? = some ts →
      ComparedOperands I op ts (xs.map Prod.snd) (ys.map Prod.snd)

theorem chapter_comparison (I : ChapterInput) :
    WindowComparisonLaw I.chapterSetting (ChapterOperands I) := by
  intro op row found xs ys ws us x y left right inputs
  exact stored_comparison (I := I) found left right inputs.1 inputs.2

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
  {a a' : ArrivalAt σ} {params : List (RootEntry σ.toRelSetting)} {op : String}
  {row : WindowRow} {related : WinOp → List (σ.Ty × Owned) → List (σ.Ty × Owned) → Prop}

/-- Here the actual evaluation is required even if the version has
no answer. The four rows requiring a version answer use whole_agreement. -/
theorem partial_agreement (law : WindowComparisonLaw σ related)
    (selected : σ.rowOp info.callee = some op)
    (found : windowRows.find? (·.op.spelling == op) = some row)
    (exactRecord : σ.changesLess info.callee = false)
    (complete : completeWindows σ op a.store params = true)
    (unique : (tableCall st info op).operands.all (TableOperand.picksOne v (evalAll σ v st)) = true)
    (bounds : ∀ k t, (k, t) ∈ (tableCall st info op).windows →
      t.target.selected v (evalAll σ v st) = true →
      t.src.within σ (v.place t.src.root) (t.src.projection.bind (contentIn (evalAll σ v st)))
        (contentIn (evalAll σ v st) t.src.ref) (st.tyOf t.src.ref) (st.tyOf t.before)
        (contentValue (evalAll σ v st) t.before) = true)
    (inputs : ∀ xs ys, (tableCall st info op).operands.mapM
        (TableOperand.operand σ v (evalAll σ v st) st.tyOf) = some xs →
      params.mapM (storeOperand σ a.store) = some ys → related row.op xs ys)
    (positions : ∀ k t, (k, t) ∈ (tableCall st info op).windows → ∀ p q,
      t.place v (evalAll σ v st) = some (p, q) →
      (windowPlaces params)[k]? = some p ∧
        WindowRoot st a (callPlaces σ st info v a.store) t.src.root)
    (shapes : ∀ us y, storeGives σ op a.store params = some (us, y) →
      ∀ w ∈ us, w.shape.isSome = true)
    (retained : ∀ k t, (k, t) ∈ (tableCall st info op).windows → ∀ p q,
      t.place v (evalAll σ v st) = some (p, q) →
      ∀ xs, (tableCall st info op).operands.mapM
        (TableOperand.operand σ v (evalAll σ v st) st.tyOf) = some xs →
      ∀ name i, (windowRefs row.op)[k]? = some (name, i) →
      ∀ old actual out, (xs.map Prod.snd)[i]? = some old →
      ∀ ws x, σ.rowStored op xs = some (ws, x) → ws[k]? = some out →
      ownedAt a'.store p = some actual → PartialOutputs old actual out →
      RetainedReads st a a' t.src.root p old actual out)
    (result : RootEntry σ.toRelSetting)
    (ran : rowExecuted σ info.callee params result a.store a'.store = true) :
    rowAgrees σ st info v a a' params = true := by
  obtain ⟨us, y, store, _, _, delivered⟩ := window_outputs selected complete ran
  simp only [rowAgrees, selected, Option.all_some, Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    rintro ⟨k, t⟩ mem
    rw [Bool.not_eq_true']
    unfold TableCall.lacks
    cases chosen : t.target.selected v (evalAll σ v st) with
    | false => rfl
    | true =>
      rw [unique, bounds k t mem chosen]
      have full : σ.changesLess (tableCall st info op).callee = false := exactRecord
      rw [full]
      rfl
  rw [Option.all_eq_true]
  rintro ⟨ws, x⟩ gave
  obtain ⟨xs, left, ver⟩ := Option.bind_eq_some_iff.mp gave
  obtain ⟨ys, right, machine⟩ := Option.bind_eq_some_iff.mp store
  obtain ⟨eq, count, _, outputs⟩ := law op row found xs ys ws us x y ver machine (inputs xs ys left right)
  rw [store, Option.any_some, Bool.and_eq_true]
  refine ⟨decide_eq_true eq, List.all_eq_true.mpr ?_⟩
  rintro ⟨k, t⟩ mem
  rw [Option.all_eq_true]
  rintro ⟨p, q⟩ placed
  rw [Option.all_eq_true]
  intro out atOutput
  obtain ⟨index, root⟩ := positions k t mem p q placed
  obtain ⟨actual, atActual, held⟩ := delivered k p index
  rw [Bool.and_eq_true, atActual, Option.any_some]
  refine ⟨decide_eq_true index, ?_⟩
  have inside : k < (windowRefs row.op).length := by
    rw [← count]
    exact (List.getElem?_eq_some_iff.mp atOutput).1
  obtain ⟨name, i, ref⟩ : ∃ name i, (windowRefs row.op)[k]? = some (name, i) :=
    ⟨(windowRefs row.op)[k].1, (windowRefs row.op)[k].2, List.getElem?_eq_getElem inside⟩
  rcases outputs k name i ref with same | ⟨old, _, _, first, second, third, partialWrite⟩
  · cases Option.some.inj (atOutput.symm.trans (same.trans atActual))
    exact root.identical a' p (shapes us y store _ (List.mem_of_getElem? atActual))
  · cases Option.some.inj (second.symm.trans atActual)
    cases Option.some.inj (third.symm.trans atOutput)
    exact partialWrite.window_alike root (retained k t mem p q placed xs left name i ref
      old _ _ first ws x ver atOutput held partialWrite)

end Kernel.DescribeProof.Returns
