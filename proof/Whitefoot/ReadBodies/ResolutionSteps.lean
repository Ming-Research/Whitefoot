module

public import Whitefoot.ReadBodies.RowReads

/-!
# The static reads of a place, step by step

`resolveWith` lists the reads of a whole written place. A row makes them while
it goes through the place from its base. `resolveWith_snoc` cuts the list in
front of the last step, so that the walk and the list can be compared by one
induction over the steps. `offset_composite` opens a recorded operand once: its
reads are those of its own place read by value, at every depth.
-/

@[expose] public section

namespace Kernel.ReadBodies

variable {Ty : Type} {c : Ctx Ty} {st : AState Ty} {kw : ReadWidths} {off off' : Sym → List (SAccess Ty)}
  {p : RPlace Ty} {e : StepR Ty}

/-- The steps whose reads are the same wherever the place goes on. A referent
step below the head is the row's read of the place before it, and a segment or
all segments read the run's extent only where the place ends. -/
def goesOn : StepR Ty → Bool
  | .field _ | .payload .. | .measure _ | .index .. | .key _ | .range .. => true
  | _ => false

/-- What one more step adds to the reads of the place before it. -/
def stepReads (off : Sym → List (SAccess Ty)) (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) :
    StepR Ty → List (SAccess Ty)
  | .index t i =>
    off i ++
      if !(resolve st p).any Loc.elems && (c.tc.subscript t).reads then
        [wordRead (resolve st p) p Layout.head, wordRead (resolve st p) p Layout.cap]
      else []
  | .key i => keyAccesses kw c.body st i
  | .range t lo hi =>
    off lo ++ off hi ++
      if !(resolve st p).any Loc.elems && (c.tc.subscript t).reads then
        [wordRead (resolve st p) p Layout.head, wordRead (resolve st p) p Layout.cap]
      else []
  | _ => []

private theorem flatMap_same {α β : Type} {f g : α → List β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x List.mem_cons_self,
      flatMap_same fun y mem => h y (List.mem_cons_of_mem _ mem)]

theorem holder_snoc (step : e ≠ .deref) : holderOf c (p.extend [e]) = holderOf c p := by
  rcases p with ⟨root, steps⟩
  cases steps with
  | nil => cases root <;> cases e <;> first | rfl | exact absurd rfl step
  | cons x rest => cases root <;> cases x <;> rfl

theorem written_snoc (step : e ≠ .deref) :
    writtenSteps c (p.extend [e]) = ((writtenSteps c p).1, (writtenSteps c p).2 ++ [e]) := by
  unfold writtenSteps
  rw [holder_snoc step]
  rcases p with ⟨root, steps⟩
  cases held : holderOf c ⟨root, steps⟩ with
  | none => rfl
  | some r =>
    cases steps with
    | nil => cases root <;> cases held
    | cons x rest => rfl

theorem written_length :
    (writtenSteps c p).1 + (writtenSteps c p).2.length = p.steps.length := by
  unfold writtenSteps
  rcases p with ⟨root, steps⟩
  cases held : holderOf c ⟨root, steps⟩ with
  | none => simp
  | some r =>
    cases steps with
    | nil => cases root <;> cases held
    | cons x rest => simp [Nat.add_comm]

theorem written_last {x : StepR Ty} (h : (writtenSteps c p).2.getLast? = some x) :
    p.steps.getLast? = some x := by
  unfold writtenSteps at h
  rcases p with ⟨root, steps⟩
  cases held : holderOf c ⟨root, steps⟩ with
  | none => simpa [held] using h
  | some r =>
    cases steps with
    | nil => cases root <;> cases held
    | cons y rest =>
      simp only [held] at h
      simp [List.getLast?_cons, h]

/-- The reads of a place with one more step are those of the place, and then
the step's. A step that selects a whole run is the last of its place, for it
reads the run's extent only there. -/
theorem resolveWith_snoc (on : goesOn e = true)
    (open_ : ∀ x, p.steps.getLast? = some x → (∀ t i, x ≠ .segment t i) ∧ ∀ t, x ≠ .segAll t) :
    resolveWith off kw c st (p.extend [e]) = resolveWith off kw c st p ++ stepReads off kw c st p e := by
  have step : e ≠ .deref := by rintro rfl; cases on
  have len := written_length (c := c) (p := p)
  have last := fun x => written_last (c := c) (p := p) (x := x)
  unfold resolveWith
  simp only [written_snoc step, holder_snoc step]
  generalize writtenSteps c p = split at len last ⊢
  obtain ⟨d, w⟩ := split
  dsimp only at len last ⊢
  rw [List.length_append, List.length_singleton, List.range_succ, List.flatMap_append, ← List.append_assoc]
  refine congr (congrArg _ (congrArg _ (flatMap_same fun n mem => ?_))) ?_
  · have lt : n < w.length := List.mem_range.mp mem
    have cut : (p.extend [e]).take (d + n) = p.take (d + n) := by
      simp only [RPlace.take, RPlace.extend]
      rw [List.take_append_of_le_length (by omega)]
    have inner : (n + 1 == w.length + 1) = false := by
      rw [beq_eq_false_iff_ne]
      omega
    rw [cut, List.getElem?_append_left lt, inner]
    cases hit : w[n]? with
    | none => rfl
    | some x =>
      have ends : (n + 1 == w.length) = true → w.getLast? = some x := fun eq => by
        rw [List.getLast?_eq_getElem?, ← hit]
        congr 1
        have := beq_iff_eq.mp eq
        omega
      cases x with
      | segment t i =>
        cases at_ : n + 1 == w.length with
        | false => rfl
        | true => exact absurd rfl ((open_ _ (last _ (ends at_))).1 t i)
      | segAll t =>
        cases at_ : n + 1 == w.length with
        | false => rfl
        | true => exact absurd rfl ((open_ _ (last _ (ends at_))).2 t)
      | _ => rfl
  · have whole : (p.extend [e]).take (d + w.length) = p := by
      simp only [RPlace.take, RPlace.extend]
      rw [len, List.take_left]
    rw [List.flatMap_singleton, whole, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    cases e <;> first | rfl | cases on

/-- Only the operands a place writes matter to its reads. -/
theorem resolveWith_congr (same : ∀ i ∈ p.steps.flatMap StepR.syms, off i = off' i) :
    resolveWith off kw c st p = resolveWith off' kw c st p := by
  have inside : ∀ x ∈ (writtenSteps c p).2, x ∈ p.steps := by
    intro x mem
    unfold writtenSteps at mem
    split at mem
    · next eq => rw [eq]; exact List.mem_cons_of_mem _ mem
    · exact mem
  unfold resolveWith
  generalize writtenSteps c p = split at inside ⊢
  obtain ⟨d, w⟩ := split
  dsimp only at inside ⊢
  refine congrArg _ (flatMap_same fun n _ => ?_)
  cases hit : w[n]? with
  | none => rfl
  | some x =>
    have at_ : ∀ i ∈ x.syms, off i = off' i := fun i mem =>
      same i (List.mem_flatMap.mpr ⟨x, inside x (List.mem_of_getElem? hit), mem⟩)
    cases x <;> simp only [StepR.syms, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      false_implies, implies_true] at at_ <;> simp_all

/-- A recorded operand is read as its place is read by value, each of its own
operands by the same rule [OP-4]. -/
theorem offset_composite {n : Nat} {sp : Spell} (formed : c.body.offsetsFormed = true)
    (slot : c.body.offset? (.at n) = some (p, sp)) :
    offsetReads kw c st (.at n) = resolveAccesses kw c st p ++ valueRead kw c st p := by
  have lt : n < c.body.offsets.size := by
    refine Nat.lt_of_not_ge fun h => ?_
    rw [Body.offset?, Array.getElem?_eq_none h] at slot
    cases slot
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp formed).2 n (List.mem_range.mpr lt)
  rw [slot, Option.all_some] at ok
  obtain ⟨none_, below⟩ := Bool.and_eq_true_iff.mp ok
  have unread : symRead c.body (.at n) = [] := by
    unfold symRead
    cases hit : c.body.syms.find? (·.1 == .at n) with
    | none => rfl
    | some y =>
      have some_ : c.body.syms.any (·.1 == .at n) = true :=
        List.any_eq_true.mpr ⟨y, List.mem_of_find?_eq_some hit, List.find?_some (p := fun z : Sym × String => z.1 == .at n) hit⟩
      rw [some_] at none_
      cases none_
  unfold offsetReads
  rw [unread, List.nil_append]
  unfold nestedReads
  rw [Body.foldOffset]
  simp only [slot]
  refine congrArg (· ++ _) (resolveWith_congr fun i mem => ?_)
  have small := List.all_eq_true.mp below i mem
  cases i with
  | header => cases small
  | «at» m =>
    have lt : m < n := of_decide_eq_true small
    simp only [lt, ↓reduceDIte]
    rfl

/-- A binding named as an offset is read once. -/
theorem offset_variable {i : Sym} {x : String} (slot : c.body.offset? i = none)
    (sym : c.body.syms.find? (·.1 == i) = some (i, x)) :
    offsetReads kw c st i = [⟨.read, [bindingLoc x], false, none, none⟩] := by
  have rest : nestedReads c st i kw = [] := by
    unfold nestedReads
    cases i with
    | header => rw [Body.foldOffset]
    | «at» n => rw [Body.foldOffset, slot]
  rw [offsetReads, rest, List.append_nil, symRead, sym]

/-- A literal is read from no storage. -/
theorem offset_literal {i : Sym} (slot : c.body.offset? i = none)
    (sym : c.body.syms.find? (·.1 == i) = none) : offsetReads kw c st i = [] := by
  have rest : nestedReads c st i kw = [] := by
    unfold nestedReads
    cases i with
    | header => rw [Body.foldOffset]
    | «at» n => rw [Body.foldOffset, slot]
  rw [offsetReads, rest, List.append_nil, symRead, sym]

#print axioms resolveWith_snoc
#print axioms offset_composite
#print axioms offset_variable

end Kernel.ReadBodies
