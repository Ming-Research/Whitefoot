module

public import Whitefoot.DescribeProof.CallWriteApart
public import Whitefoot.DescribeProof.Returns.TableStores
public import Whitefoot.DescribeProof.Returns.PairedOperands
public import Whitefoot.DescribeProof.Returns.WindowComparison
public import Whitefoot.DescribeProof.Returns.PartialObservations
public import Whitefoot.DescribeProof.Returns.WindowDeclaration
public import Whitefoot.DescribeProof.Returns.WindowShapes
public import Whitefoot.DescribeProof.Returns.WindowWrites

/-! # Comparing table calls that may retain different hidden elements -/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open WindowRecords

/-- The evaluator compares two ordered vectors independently of the
caller's state. The index in the output counts only references. -/
structure WindowComparisonLaw (σ : StateSetting)
    (related : WinOp → List (σ.Ty × Owned) → List (σ.Ty × Owned) → Prop) : Prop where
  shapes : ∀ op row, windowRows.find? (·.op.spelling == op) = some row →
    ∀ xs ws x, σ.rowStored op xs = some (ws, x) → ∀ w ∈ ws, w.shape.isSome = true
  compare : ∀ op row, windowRows.find? (·.op.spelling == op) = some row →
    ∀ xs ys ws us x y, σ.rowStored op xs = some (ws, x) → σ.rowStored op ys = some (us, y) →
    xs.map Prod.fst = ys.map Prod.fst → related row.op xs ys → x = y ∧ ws.length = (windowRefs row.op).length ∧
      us.length = (windowRefs row.op).length ∧ ComparedOutputs row.op (xs.map Prod.snd) ws us

def ChapterOperands (I : ChapterInput) (op : WinOp) (xs ys : List (MT × Owned)) : Prop :=
  ∀ ts, (xs.map Prod.fst).mapM MT.ownedTy? = some ts →
      ComparedOperands I op ts (xs.map Prod.snd) (ys.map Prod.snd)

theorem chapter_comparison (I : ChapterInput) :
    WindowComparisonLaw I.chapterSetting (ChapterOperands I) := by
  constructor
  · intro op row found xs ws x ran
    exact chapter_window_shapes (I := I) (os := xs) found ran
  · intro op row found xs ys ws us x y left right types inputs
    exact stored_comparison (I := I) found left right types inputs

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
  {a a' : ArrivalAt σ} {params : List (RootEntry σ.toRelSetting)} {op : String}
  {row : WindowRow} {related : WinOp → List (σ.Ty × Owned) → List (σ.Ty × Owned) → Prop}

private theorem held_positions (formed : info.formedIn st = true)
    (args : ReturnArgs σ st info v params) :
    heldRefs (σ := σ) params 0 = info.ctx.params.zipIdx.filterMap (fun p =>
      if (σ.referent p.1.2).isSome then some (p.1.1, p.2) else none) := by
  have kind : ∀ e ∈ params, e.held.targets.isSome = (σ.referent e.ty).isSome := by
    intro e mem
    have facts : info.argumentsFormed st = true := (Bool.and_eq_true_iff.mp formed).1
    obtain ⟨_, given⟩ := (EntryFrame.given facts args).2 e mem
    rcases given.kind with ⟨plain, _, held⟩ | ⟨ref, _, casesHeld⟩
    · simp [plain, held, Held.targets]
    · rw [ref]
      rcases casesHeld with ⟨_, _, eq⟩ | ⟨_, _, _, eq⟩ <;> simp [eq, Held.targets]
  rw [← args.1]
  clear args
  unfold heldRefs
  generalize (0 : Nat) = base
  induction params generalizing base with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.zipIdx_cons, List.filterMap_cons, kind e List.mem_cons_self]
    rw [ih (fun x hx => kind x (List.mem_cons_of_mem _ hx))]

/-- At an actual call the caller's write cuts identify each selected
window. The surrounding root can still differ outside those cuts. -/
theorem retained_agreement (law : WindowComparisonLaw σ related)
    (selected : σ.rowOp info.callee = some op)
    (found : windowRows.find? (·.op.spelling == op) = some row)
    (values : WindowValues st info op v a.store)
    {entry : Store} {bound : List (RootEntry σ.toRelSetting)}
    (stores : TableStores σ a.store entry params bound)
    (executed : completeWindows σ op entry bound = true)
    (laws : StateLaws σ) (cov : CoversUnder σ st a v)
    (records : RecordRows σ) (retains : σ.rowRefs info.callee ≠ [])
    (indices : info.ctx.params.zipIdx.filterMap (fun p =>
      if (σ.referent p.1.2).isSome then some (p.1.1, p.2) else none) = σ.rowRefs info.callee)
    (call : TableInputs σ st info v a.store params)
    : rowAgrees σ st info v a a' params = true := by
  have shapes : ∀ ws x, storeGives σ op a.store params = some (ws, x) →
      ∀ w ∈ ws, w.shape.isSome = true := by
    intro ws x store
    obtain ⟨xs, _, answer⟩ := Option.bind_eq_some_iff.mp store
    exact law.shapes op row found xs ws x answer
  have complete := (stores.complete op).trans executed
  obtain ⟨well, formed, args, initial, one⟩ := call
  have rooted := CallWriteApart.formed_roots formed
  obtain ⟨writes, refs⟩ := retained_record (info := info) records selected found
    ((held_positions formed args).trans indices) retains complete
  have positions := indices.trans refs
  have rows := WindowParameters.of_context formed args writes positions
  have ordered := ordered_operands well formed args initial op
  have bounds := fun k t (mem : (k, t) ∈ (tableCall st info op).windows) =>
    retained_bounds laws rows well formed args initial one mem
  have allInputs := ordered.whole (call := tableCall st info op) fun t member chosen =>
    retained_selection rows well formed args one member chosen values
  apply whole_agreement selected allInputs bounds (fun _ => complete)
  intro k t mem p q placed ws x store w atOutput
  exact ⟨retained_root laws cov rooted rows well formed args one mem placed,
    shapes ws x store w (List.mem_of_getElem? atOutput)⟩

/-- Independent comparison when the input windows themselves differ.
The evaluator must still succeed at the store, even if the version fails. -/
theorem partial_agreement (law : WindowComparisonLaw σ related)
    (selected : σ.rowOp info.callee = some op)
    (found : windowRows.find? (·.op.spelling == op) = some row)
    (complete : completeWindows σ op a.store params = true)
    (laws : StateLaws σ) (cov : CoversUnder σ st a v)
    (rows : WindowParameters info row.op)
    (positions : info.ctx.params.zipIdx.filterMap (fun p =>
      if (σ.referent p.1.2).isSome then some (p.1.1, p.2) else none) = windowRefs row.op)
    (call : TableInputs σ st info v a.store params)
    (exactRecord : σ.changesLess info.callee = false)
    (inputs : ∀ xs ys,
      PairedOperands σ st v a.store (tableCall st info op).operands params xs ys →
      related row.op xs ys)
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
  have shapes : ∀ ws x, storeGives σ op a.store params = some (ws, x) →
      ∀ w ∈ ws, w.shape.isSome = true := by
    intro ws x store
    obtain ⟨xs, _, answer⟩ := Option.bind_eq_some_iff.mp store
    exact law.shapes op row found xs ws x answer
  obtain ⟨well, formed, args, initial, one⟩ := call
  have rooted := CallWriteApart.formed_roots formed
  have ordered := ordered_operands well formed args initial op
  have bounds := fun k t (mem : (k, t) ∈ (tableCall st info op).windows) =>
    retained_bounds laws rows well formed args initial one mem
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
      rw [ordered.unique, bounds k t mem chosen]
      have full : σ.changesLess (tableCall st info op).callee = false := exactRecord
      rw [full]
      rfl
  rw [Option.all_eq_true]
  rintro ⟨ws, x⟩ gave
  obtain ⟨xs, left, ver⟩ := Option.bind_eq_some_iff.mp gave
  obtain ⟨ys, right, machine⟩ := Option.bind_eq_some_iff.mp store
  have pair := ordered.paired left right
  obtain ⟨eq, count, _, outputs⟩ :=
    law.compare op row found xs ys ws us x y ver machine pair.types (inputs xs ys pair)
  rw [store, Option.any_some, Bool.and_eq_true]
  refine ⟨decide_eq_true eq, List.all_eq_true.mpr ?_⟩
  rintro ⟨k, t⟩ mem
  rw [Option.all_eq_true]
  rintro ⟨p, q⟩ placed
  rw [Option.all_eq_true]
  intro out atOutput
  have index := pair.position mem placed
  have root := retained_root laws cov rooted rows well formed args one mem placed
  obtain ⟨actual, atActual, held⟩ := delivered k p index
  rw [Bool.and_eq_true, atActual, Option.any_some]
  refine ⟨decide_eq_true index, ?_⟩
  rw [Bool.and_eq_true]
  have inside : k < (windowRefs row.op).length := by
    rw [← count]
    exact (List.getElem?_eq_some_iff.mp atOutput).1
  obtain ⟨name, i, ref⟩ : ∃ name i, (windowRefs row.op)[k]? = some (name, i) :=
    ⟨(windowRefs row.op)[k].1, (windowRefs row.op)[k].2, List.getElem?_eq_getElem inside⟩
  rcases outputs k name i ref with same | ⟨old, _, _, first, second, third, partialWrite⟩
  · cases Option.some.inj (atOutput.symm.trans (same.trans atActual))
    exact ⟨root.identical a' p (shapes us y store _ (List.mem_of_getElem? atActual)), identical_leads⟩
  · cases Option.some.inj (second.symm.trans atActual)
    cases Option.some.inj (third.symm.trans atOutput)
    have version := pair.version mem placed (name := name) (i := i) (by rw [held_positions formed args, positions]; exact ref)
    rw [← version, first]
    exact ⟨partialWrite.window_alike root (retained k t mem p q placed xs left name i ref
      old _ _ first ws x ver atOutput held partialWrite), partialWrite.leads⟩

end Kernel.DescribeProof.Returns
