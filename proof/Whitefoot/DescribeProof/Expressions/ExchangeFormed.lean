module

public import Whitefoot.DescribeProof.Expressions.EdgeTypes

/-!
# Which runs can be written at the second exchange cut [PRE-1, OP-11]

This is a boundary of the current symbolic paths. Computing the holders
after a write does not show that the edge containing the write is formed.
-/

@[expose] public section


namespace Kernel.DescribeProof

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
  {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
  {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {held : SValuation → Prop}

/-- Check every possible target, including the arms not chosen by the
valuation. At this cut the two reads and the first write precede the
indirect write of the saved left value. -/
theorem exchange_run_formed (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) {i j c : Act (R.setting src)}
    {ref left ver : String} {path : SPath} {rest : List (Act (R.setting src))}
    (edge : OnEdge R src m prior s f
      (i :: j :: c :: .through ref path (.value left) ver :: rest) st a held)
    {t : RefTarget}
    (mem : t ∈ (st.applyAll [i, j, c]).targetsOf (st.applyAll [i, j, c]).nodes.length ref)
    (run : t.capture.isRun = true) :
    State.startsAtOffset path = true ∧ (st.applyAll [i, j, c]).fromMap t = false := by
  have tail := (RootTypes.formed_append (xs := [i, j, c])
    (ys := .through ref path (.value left) ver :: rest) (edge.formed accepts reads laws).2).2
  rw [State.actsFormed, Bool.and_eq_true] at tail
  have write := tail.1
  simp only [Act.formedIn, Bool.and_eq_true] at write
  have guard_ := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp write.1.1.1.2 t mem)).2).1
  simpa only [run, Bool.not_true, Bool.false_or, State.offsetHeld, Bool.and_eq_true,
    Bool.not_eq_true'] using guard_

variable {σ : StateSetting} {u : State σ} {t : RefTarget}

/-- A local selection fails the run guard even for a singleton list. -/
theorem exchange_local_excluded (allowed : u.fromMap t = false) {map set : String}
    (local_ : t.capture = .entries map set) : False := by
  simp [State.fromMap, local_] at allowed

/-- An Entries choice at a header must still name a whole Entries
version. The choice type alone does not give this fact. -/
theorem exchange_saved_view (allowed : u.fromMap t = false) {l : HeaderLoc}
    (saved : t.capture = .saved l)
    (view : ((t.choice.bind u.tyOf).bind σ.referent).any
      (fun ty => (σ.entryElement ty).isSome) = true) :
    l.cover = false ∧ t.path.isEmpty = true ∧
      ((u.rootVer t.root).bind u.tyOf).any (fun ty => (σ.entryElement ty).isSome) = true := by
  simp only [State.fromMap, saved, view, Bool.true_and, Bool.or_eq_false_iff,
    Bool.not_eq_false'] at allowed
  exact ⟨allowed.1.1, allowed.1.2, allowed.2⟩

end Kernel.DescribeProof
