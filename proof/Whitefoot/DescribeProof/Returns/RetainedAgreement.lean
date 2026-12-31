module

public import Whitefoot.DescribeProof.CallWriteApart
public import Whitefoot.DescribeProof.Returns.TableStores
public import Whitefoot.DescribeProof.Returns.WindowComparison
public import Whitefoot.DescribeProof.Returns.WindowDeclaration
public import Whitefoot.DescribeProof.Returns.WindowShapes
public import Whitefoot.DescribeProof.Returns.WindowWrites

/-! # Comparing a call of a retained operation with its evaluation at the store -/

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
  {row : WindowRow}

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
theorem retained_agreement (shaped : WindowResultsShaped σ)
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
    exact shaped op row found xs ws x answer
  have complete := (stores.complete op).trans executed
  obtain ⟨well, formed, args, initial, one⟩ := call
  have rooted := CallWriteApart.formed_roots formed
  obtain ⟨writes, refs⟩ := retained_record (info := info) records selected found
    ((held_positions formed args).trans indices) retains complete
  have positions := indices.trans refs
  have rows := WindowParameters.of_context formed args writes positions
  have ordered := ordered_operands well formed args initial op
  have bounds := fun k t (mem : (k, t) ∈ (tableCall st info op).windows) =>
    retained_bounds rows well formed args initial one mem
  have allInputs := ordered.whole (call := tableCall st info op) fun t member chosen =>
    retained_selection rows well formed args one member chosen values
  apply whole_agreement selected allInputs bounds (fun _ => complete)
  intro k t mem p q placed ws x store w atOutput
  exact ⟨retained_root laws cov rooted rows well formed args one mem placed,
    shapes ws x store w (List.mem_of_getElem? atOutput)⟩

end Kernel.DescribeProof.Returns
