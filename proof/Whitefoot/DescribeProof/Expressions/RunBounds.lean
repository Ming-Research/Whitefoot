module

public import Whitefoot.DescribeProof.Expressions.PlaceViews
public import Whitefoot.DescribeProof.Expressions.RunTaken
public import Whitefoot.DescribeProof.Operations

/-!
# The bound on a storage interval at the act that forms it (#2272)

The row can return slot places without reading the storage length.
Take the upper comparison from the judgment at the final act, with
the projection already performed for a slice below a reference.
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof

section Edge

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {past : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}
  {out : SValuation → Prop} {later : List (Act (R.setting src))}
  {name len root lo hi : String} {path : SPath} {mode : RangeMode} {ty : (R.setting src).Ty} {e : Term}

private theorem ranges_accepted (accepts : R.Accepts src) :
    rangeRejections (R.symbolic src) (R.derives src) = [] := by
  have judged := accepts.states
  unfold stateRejections at judged
  simp only [List.append_eq_nil_iff] at judged
  exact judged.1.1.1.1.1.2

theorem root_interval_judged (accepts : R.Accepts src) {parent : Option String}
    (edge : Kernel.OnEdge R src m past s f
      (.formRange name len root path ty (.interval mode lo hi parent) e :: later) st a out) :
    judgeRange (R.derives src) st root path (.interval mode lo hi parent) = [] := by
  obtain ⟨start, _, before, after, _, transfer, rfl, _⟩ := edge
  rw [List.append_assoc, List.cons_append] at transfer
  exact act_judged (ranges_accepted accepts) transfer rfl

theorem slice_interval_judged (accepts : R.Accepts src) {ref : String}
    (edge : Kernel.OnEdge R src m past s f (.slice name len ref mode lo hi ty e :: later) st a out) :
    judgeRange (R.derives src) st "" [] (.interval mode lo hi (some ref)) = [] := by
  obtain ⟨start, _, before, after, _, transfer, rfl, _⟩ := edge
  rw [List.append_assoc, List.cons_append] at transfer
  exact act_judged (ranges_accepted accepts) transfer rfl

end Edge

variable {σ : StateSetting} {st : State σ} {v : SValuation} {a : ArrivalAt σ}
  {derives : State σ → Obligation → Bool} {root lo hi : String} {path : SPath}
  {mode : RangeMode} {parent : Option String} {u : Int}

/-- Both constructors ask the same second comparison. Its length
view is the parent's for a slice and the root's for direct storage. -/
theorem interval_upper_asked
    (judged : judgeRange derives st root path (.interval mode lo hi parent) = []) :
    ∃ r, st.lengthAt (match parent with
        | some ref => ⟨.through ref, []⟩
        | none => ⟨.root root, path⟩) = some r ∧
      askRel derives (r.1.bindOperand "the upper endpoint" "the upper endpoint's version" hi).1
        (.cmp .le (r.1.bindOperand "the upper endpoint" "the upper endpoint's version" hi).2 r.2) = [] := by
  simp only [judgeRange, List.append_eq_nil_iff] at judged
  have asked := judged.2
  clear judged
  cases parent <;> dsimp only at asked ⊢ <;> split at asked
  · next view len eq => exact ⟨(view, len), eq, asked⟩
  · cases asked
  · next view len eq => exact ⟨(view, len), eq, asked⟩
  · cases asked

/-- The length can be equal to the upper endpoint, including at the
empty suffix of a nonempty array. No act following the cut is assumed. -/
theorem upper_within (laws : StateLaws σ) (sound : DerivesSound σ derives)
    (folds : StoresFold a) (judged : judgeRange derives st root path (.interval mode lo hi parent) = [])
    (upper : OperandHolds σ st v hi (.owned (.int 64 false u))) {base : σ.Ty} {atBase : PathBase} {steps : SPath}
    (source : (match parent with
      | some ref => (⟨.through ref, []⟩ : ActPath)
      | none => ⟨.root root, path⟩) = ⟨atBase, steps⟩)
    (whole : steps ≠ [] ∨ st.startsInRun atBase = false) {n : Int}
    (based : LengthBased σ st a v ⟨atBase, steps⟩ n base) : u ≤ n := by
  obtain ⟨r, len, asked⟩ := interval_upper_asked judged
  rw [source] at len
  have bound := based.bound laws sound folds
    (fun bits sign z ok => laws.count_words.unmeasured bits sign z base "len" ok)
    whole upper (madeName_of (by decide)) (madeName_of (by decide)) len asked
  exact of_decide_eq_true bound

/-- So the storage is at least as long as the run's upper endpoint. -/
theorem Storage.of_judged (laws : StateLaws σ) (sound : DerivesSound σ derives)
    (folds : StoresFold a) (judged : judgeRange derives st root path (.interval mode lo hi parent) = [])
    (upper : OperandHolds σ st v hi (.owned (.int 64 false u)))
    {tc : TypeCells σ.Ty} {b : Place} {base el : σ.Ty} {w : Owned}
    (kind : tc.rangeKind base = some mode) (element : σ.element base = some el)
    (stored : a.store.get? b = some (.owned w)) (typed : σ.typed w base = true)
    {atBase : PathBase} {steps : SPath}
    (source : (match parent with
      | some ref => (⟨.through ref, []⟩ : ActPath)
      | none => ⟨.root root, path⟩) = ⟨atBase, steps⟩)
    (whole : steps ≠ [] ∨ st.startsInRun atBase = false)
    (based : ∀ n, σ.measure base "len" w = some n → LengthBased σ st a v ⟨atBase, steps⟩ n base) :
    Storage tc a.store b base el mode u w :=
  ⟨kind, element, stored, typed, fun n long => upper_within laws sound folds judged upper source whole (based n long)⟩

end Kernel.DescribeProof
