module

public import Whitefoot.ReadProgram.RowInputs
public import Whitefoot.TypeProof.Names

/-!
# The answer the rows have for a step of the source

`selectedOf` keeps what each step selects under the offset of its first token.
In a source that is read no offset is a key twice, so the answer found for a
step is the one its own place gave, at the type before it.
-/

@[expose] public section

namespace Kernel.ReadProgram

open ReadBodies (BodyTypes)

/-! ## Keys that stand once -/

theorem rising_pairwise : ∀ {l : List Nat}, rising l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    rw [rising, Bool.and_eq_true, decide_eq_true_eq] at h
    have tail := rising_pairwise h.2
    refine List.pairwise_cons.2 ⟨fun x mem => ?_, tail⟩
    rcases List.mem_cons.1 mem with rfl | mem
    · exact h.1
    · exact Nat.lt_trans h.1 ((List.pairwise_cons.1 tail).1 x mem)

theorem onceKeyed_nodup {ks : List Nat} (h : onceKeyed ks = true) : ks.Nodup :=
  (List.mergeSort_perm ks _).nodup_iff.1 ((rising_pairwise h).imp Nat.ne_of_lt)

theorem lookup_once {α : Type} {k : Nat} {v : α} : ∀ {l : List (Nat × α)}, (l.map (·.1)).Nodup → (k, v) ∈ l →
    l.lookup k = some v
  | [], _, mem => by cases mem
  | (j, w) :: l, once, mem => by
    rw [List.map_cons, List.nodup_cons] at once
    rw [List.lookup_cons]
    rcases List.mem_cons.1 mem with same | mem
    · cases same
      simp
    · have other : (k == j) = false := beq_eq_false_iff_ne.2 fun same =>
        once.1 (List.mem_map.2 ⟨_, mem, same⟩)
      rw [other]
      exact lookup_once once.2 mem

variable {b : Built}

/-- A source whose places are read keeps one answer under an offset. -/
theorem keys_once (ok : (selectedOf b).unread = []) :
    ((selectedOf b).steps.map (·.1)).Nodup ∧ ((selectedOf b).arms.map (·.1)).Nodup ∧
      ((selectedOf b).storage.map (·.1)).Nodup := by
  unfold selectedOf at ok ⊢
  dsimp only at ok ⊢
  have first := (List.append_eq_nil_iff.1 ok).1
  split at first
  · rename_i once
    rw [Bool.and_eq_true, Bool.and_eq_true] at once
    exact ⟨onceKeyed_nodup once.1.1, onceKeyed_nodup once.1.2, onceKeyed_nodup once.2⟩
  · cases first

/-! ## The answer of a step -/

variable {f : SourceFn} {bt : BodyTypes Ty} {pos : SPos} {stmt place s : Tree} {r : StepRead} {k : Nat}

/-- What a place of a statement gives for a step is kept under the step's
offset. -/
theorem step_listed (hf : f ∈ b.source.fns) (types : b.types f.name = some bt) (at_ : pos ∈ fnPositions f)
    (here : stmtAt f.body pos = some stmt) (own : place ∈ ownNodes true ((stmt.tokens.length + 1) * 128) stmt)
    (prod : place.prod = "place") (mem : (s, some r) ∈ placeReads b.relationInput.cells bt pos place)
    (first : startOf s = some k) : (k, r) ∈ (selectedOf b).steps := by
  unfold selectedOf
  dsimp only
  refine List.mem_filterMap.2 ⟨.inl (s, some r), ?_, by dsimp only; rw [first]; rfl⟩
  refine List.mem_flatMap.2 ⟨f, hf, List.mem_flatMap.2 ⟨pos, at_, List.mem_flatMap.2 ⟨stmt, ?_, ?_⟩⟩⟩
  · rw [here]
    exact List.mem_singleton.2 rfl
  · refine List.mem_append_left _ (List.mem_map.2 ⟨(s, some r), ?_, rfl⟩)
    refine List.mem_flatMap.2 ⟨place, List.mem_filter.2 ⟨own, beq_iff_eq.2 prod⟩, ?_⟩
    rw [types]
    exact mem

/-- The rows have for a step what its own place gives. -/
theorem step_answer (ok : (selectedOf b).unread = []) (hf : f ∈ b.source.fns) (types : b.types f.name = some bt)
    (at_ : pos ∈ fnPositions f) (here : stmtAt f.body pos = some stmt)
    (own : place ∈ ownNodes true ((stmt.tokens.length + 1) * 128) stmt) (prod : place.prod = "place")
    (mem : (s, some r) ∈ placeReads b.relationInput.cells bt pos place) (first : startOf s = some k) :
    (startOf s).bind ((selectedOf b).steps.lookup ·) = some r := by
  rw [first]
  exact lookup_once (keys_once ok).1 (step_listed hf types at_ here own prod mem first)

/-- The step at an index of a place reads at the type before it, where the
step before it is no page selector. -/
theorem placeReads_typed {tc : TypeCells Ty} {n : Nat} {t : Ty} {mode : BindMode}
    (there : place.kids[n + 1]? = some s) (typed : bt.place pos place n = some (t, mode))
    (past : ∀ m s' t' mode', n = m + 1 → place.kids[m + 1]? = some s' → bt.place pos place m = some (t', mode') →
      selectsPages tc bt t' s' = false) : (s, typedStep tc bt pos t s) ∈ placeReads tc bt pos place := by
  have step : ∀ m, (place.kids.drop 1)[m]? = place.kids[m + 1]? := fun m => by
    rw [List.getElem?_drop, Nat.add_comm]
  unfold placeReads
  refine List.mem_map.2 ⟨(n, s), L3.indexed_iff.2 (by rw [step]; exact there), ?_⟩
  dsimp only
  have after : (if n == 0 then none else
      ((bt.place pos place (n - 1)).map (·.1)).filter fun t =>
        ((place.kids.drop 1)[n - 1]?).any (selectsPages tc bt t)) = none := by
    cases n with
    | zero => rfl
    | succ m =>
      rw [show ((m + 1 == 0) = false) from rfl, Nat.add_sub_cancel, step]
      cases base : bt.place pos place m with
      | none => rfl
      | some x =>
        obtain ⟨t', mode'⟩ := x
        cases prior : place.kids[m + 1]? with
        | none => simp
        | some s' => simp [past m s' t' mode' rfl prior base]
  rw [after, typed]
  rfl

end Kernel.ReadProgram
