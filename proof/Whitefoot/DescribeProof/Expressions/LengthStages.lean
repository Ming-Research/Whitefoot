import Whitefoot.DescribeProof.Expressions.LengthCounts
import Whitefoot.DescribeProof.Forms.Holding

/-!
# Range lengths in the first row of a part move (#2272)

Earlier held operands have already declared their bindings. Split at
the exact occurrence in the current operand and compose the counts
of completed declarations only.
-/

namespace Kernel.DescribeProof

open FormsProof Formed

variable {σ : StateSetting} {rd : ActReads σ} {st : State σ}
  {xs ys : List (Act σ)}

def LengthStages (rd : ActReads σ) (st : State σ) (acts : List (Act σ)) : Prop :=
  ∀ first rest name ref, acts = first ++ .lengthOf name ref :: rest →
    ∃ pre inside tail, first = pre ++ inside ∧ KeepsCounts st pre ∧ OperandActs inside ∧
      LengthWalk rd (inside ++ .lengthOf name ref :: tail)

theorem LengthStages.operands (ops : OperandActs xs) (walk : LengthWalk rd xs) : LengthStages rd st xs := by
  intro first rest name ref eq
  subst xs
  exact ⟨[], first, rest, rfl, .operands operand_nil, fun a mem => ops a (List.mem_append_left _ mem), walk⟩

theorem LengthStages.free (no : ∀ act ∈ xs, readsLength act = false) : LengthStages rd st xs := by
  intro first rest name ref eq
  subst xs
  have bad := no _ (List.mem_append_right first List.mem_cons_self)
  cases bad

theorem length_split {first rest : List (Act σ)} {name ref : String}
    (eq : xs ++ ys = first ++ .lengthOf name ref :: rest) :
    (∃ tail, xs = first ++ .lengthOf name ref :: tail) ∨
      ∃ before, first = xs ++ before ∧ ys = before ++ .lengthOf name ref :: rest := by
  rcases List.append_eq_append_iff.1 eq with ⟨more, left, right⟩ | ⟨more, left, right⟩
  · exact .inr ⟨more, left, right⟩
  · cases more with
    | nil => exact .inr ⟨[], by rw [left, List.append_nil, List.append_nil], right.symm⟩
    | cons act more =>
      rw [List.cons_append] at right
      obtain ⟨same, _⟩ := List.cons.inj right
      subst same
      exact .inl ⟨more, left⟩

theorem LengthStages.append (front : LengthStages rd st xs) (kept : KeepsCounts st xs)
    (back : LengthStages rd (st.applyAll xs) ys) : LengthStages rd st (xs ++ ys) := by
  intro first rest name ref eq
  rcases length_split eq with ⟨tail, left⟩ | ⟨before, rfl, right⟩
  · exact front _ _ _ _ left
  · obtain ⟨pre, inside, tail, rfl, prior, ops, walk⟩ := back _ _ _ _ right
    exact ⟨xs ++ pre, inside, tail, (List.append_assoc _ _ _).symm, kept.append prior, ops, walk⟩

/-- A declaration cannot itself be the length read. -/
theorem LengthStages.declare (ops : OperandActs xs) (walk : LengthWalk rd xs) (y r x ver : String) :
    LengthStages rd st (xs ++ [.declare y r x ver]) :=
  LengthStages.append (.operands ops walk) (.operands ops) (.free fun _ mem => by rw [List.mem_singleton.1 mem]; rfl)

/-- The count obligation is on each evaluated atom at its own prefix.
The declaration checks that its source is a value at that point. -/
theorem held_length_stages (laws : StateLaws σ) {fuel : Nat} {pos : SPos} {nm : String → String}
    {ops : List (String × Tree)} {holds : List (List (Act σ))}
    (made : ops.mapM (heldActs rd fuel pos nm) = some holds)
    (well : st.WellFormed = true) (formed : st.actsFormed holds.flatten = true)
    (counts : ∀ item ∈ ops, ∀ S : State σ, (∃ before after, holds.flatten = before ++ after ∧ S = st.applyAll before) → S.WellFormed = true →
      ∀ as x y r ver, heldActs rd fuel pos nm item = some (as ++ [.declare y r x ver]) →
      S.actsFormed as = true → (S.applyAll as).readsVal x = true → OperandCount S as x) :
    LengthStages rd st holds.flatten ∧ KeepsCounts st holds.flatten := by
  induction ops generalizing st holds with
  | nil =>
    have empty : holds = [] := by simpa using made.symm
    subst holds
    exact ⟨.operands operand_nil length_nil, .operands operand_nil⟩
  | cons item ops ih =>
    obtain ⟨x, a⟩ := item
    obtain ⟨one, more, rfl, first, others⟩ := DomainAtom.mapM_cons_some made
    obtain ⟨as, v, atom, rfl, _⟩ := heldActs_some first
    rw [List.flatten_cons, actsFormed_append, Bool.and_eq_true] at formed
    obtain ⟨stages, kept⟩ := ih others (acts_wellFormed laws well formed.1) formed.2
      (by
        intro i mem S cut
        obtain ⟨before, after, split, rfl⟩ := cut
        refine counts i (List.mem_cons_of_mem _ mem) _ ⟨_, after, ?_, (State.applyAll_append _ _ before).symm⟩
        simp only [List.flatten_cons, split, List.append_assoc])
    have head := formed.1
    rw [actsFormed_append, Bool.and_eq_true] at head
    have operand := atom_operands atom
    have count := counts _ List.mem_cons_self st ⟨[], _, rfl, rfl⟩ well _ _ _ _ _ first head.1
      (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 head.2).1).2
    have bound := count.bind operand x (binderName x pos) (nm s!"{x} version")
    rw [List.flatten_cons]
    exact ⟨(LengthStages.declare operand ((length_walks rd fuel).atom _ _ _ atom) _ _ _ _).append bound stages, bound.append kept⟩

/-- The final consumptions of a part move introduce no lengths. -/
theorem LengthStages.ending (front : LengthStages rd st xs) (no : ∀ act ∈ ys, readsLength act = false) :
    LengthStages rd st (xs ++ ys) := by
  intro first rest name ref eq
  rcases length_split eq with ⟨_, left⟩ | ⟨before, _, right⟩
  · exact front _ _ _ _ left
  · subst ys
    have bad := no _ (List.mem_append_right before List.mem_cons_self)
    cases bad

/-- The final write follows all subscripts of the destination. -/
theorem target_stages {fuel : Nat} {name v : String} {p : Tree}
    (h : targetActs rd fuel name v p = some xs) : LengthStages rd st xs := by
  unfold targetActs at h
  obtain ⟨⟨acts, q⟩, place, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨put, written, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  have front := LengthStages.operands (st := st) ((operand_walks rd fuel).place _ _ _ place)
    ((length_walks rd fuel).place _ _ _ place)
  exact front.ending fun a mem => by
    rw [List.mem_singleton.1 mem]
    exact writing_length_free q v name put written

/-- Both exchange operands precede both writes. No conclusion about
the contents of the exchanged bindings is needed at these lengths. -/
theorem exchange_stages {fuel : Nat} {name x : String} {first second : Tree}
    (h : exchangeActs rd fuel name first second = some (xs, x)) : LengthStages rd st xs := by
  unfold exchangeActs at h
  obtain ⟨⟨as, p⟩, left, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨bs, q⟩, right, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, read1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, read2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, write1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, write2, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  have ops := operand_walks rd fuel
  have walks := length_walks rd fuel
  have front := LengthStages.operands (st := st) (operand_append (ops.place _ _ _ left) (ops.place _ _ _ right))
    (length_append (walks.place _ _ _ left) (walks.place _ _ _ right))
  apply front.ending
  intro act mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact reading_length_free p _ _ read1
  · exact reading_length_free q _ _ read2
  · exact writing_length_free p _ _ _ write1
  · exact writing_length_free q _ _ _ write2
  · rfl

theorem expr_stages {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {truth : σ.Ty}
    {fuel : Nat} {name x : String} {e : Tree}
    (h : exprActs prm sp src rd truth fuel name e = some (xs, x)) : LengthStages rd st xs := by
  by_cases exchange : ∃ ck, e.kids = [.node "call" ck] ∧ resolveCall prm src (.node "call" ck) = .exchange
  · obtain ⟨ck, kids, exchanged⟩ := exchange
    simp only [exprActs, kids, exchanged] at h
    obtain ⟨⟨_, _⟩, _, found⟩ := Option.bind_eq_some_iff.1 h
    exact exchange_stages found
  · exact .operands (expr_operands (fun ck kids ex => exchange ⟨ck, kids, ex⟩) h) (expr_lengths h)

theorem call_stages {fuel : Nat} {dc : DeclaredCall σ} {nm : String → String}
    {result site : String} {info : CallInfo σ}
    (made : callInfoOf rd fuel dc nm result site = some (xs, info)) : LengthStages rd st xs :=
  .operands (WaysKept.given_operands made).operands (call_lengths made)

theorem update_stages {fuel : Nat} {dc : DeclaredCall σ} {nm : String → String}
    {param result site ver : String} {place : Tree} {info : CallInfo σ} {put : Act σ}
    (made : updateActs rd fuel dc param place nm result site ver = some (xs, info, put)) :
    LengthStages rd st xs :=
  .operands (WaysKept.update_operands made).operands (update_lengths made)

theorem part_move_stages (laws : StateLaws σ) {fuel : Nat} {pos : SPos} {nm : String → String}
    {move : PartMove} (made : partMoveActs rd fuel pos move nm = some xs)
    (well : st.WellFormed = true) (formed : st.actsFormed xs = true)
    (counts : ∀ item ∈ move.held, ∀ S : State σ, (∃ before after, xs = before ++ after ∧ S = st.applyAll before) →
      S.WellFormed = true → ∀ as x y r ver, heldActs rd fuel pos nm item = some (as ++ [.declare y r x ver]) →
      S.actsFormed as = true → (S.applyAll as).readsVal x = true → OperandCount S as x) :
    LengthStages rd st xs := by
  obtain ⟨holds, held, rfl⟩ := partMoveActs_some made
  rw [actsFormed_append, Bool.and_eq_true] at formed
  have front := held_length_stages laws held well formed.1 (by
    intro i mem S cut
    obtain ⟨before, after, split, eq⟩ := cut
    refine counts i mem S ⟨before, _, ?_, eq⟩
    rw [split, List.append_assoc])
  apply front.1.ending
  intro act mem
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
  rfl

/-- Select the reading at the occurrence. The handles and the guard of
one atomic statement use different scopes. -/
def LengthAt (rd : ActReads σ) (st : State σ) (before : List (Act σ)) (name ref : String) : Prop :=
  ∃ pre inside tail, before = pre ++ inside ∧ KeepsCounts st pre ∧ OperandActs inside ∧
    LengthWalk rd (inside ++ .lengthOf name ref :: tail)

theorem LengthAt.after {first inside : List (Act σ)} {name ref : String}
    (kept : KeepsCounts st first) (atRead : LengthAt rd (st.applyAll first) inside name ref) :
    LengthAt rd st (first ++ inside) name ref := by
  obtain ⟨pre, rest, tail, rfl, prior, ops, walk⟩ := atRead
  exact ⟨first ++ pre, rest, tail, (List.append_assoc _ _ _).symm, kept.append prior, ops, walk⟩

theorem stages_counted {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {past : List (Machine SourcePt)}
    {s : StrandId} {f : Frame SourcePt} (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (counts : StoreCounts m.store)
    (stages : ∀ (S : State (R.setting src)) (before after : List (Act (R.setting src))) (name ref : String),
      S.WellFormed = true → Referents S →
      (SPt.of f.point, some S, before ++ .lengthOf name ref :: after) ∈ (R.symbolic src).transfers (R.derives src) →
      ∃ fn tree reading fuel q written, (R.source src).fn? f.point.fn = some fn ∧
        (tree, reading, fuel, q, written) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point ∧
        LengthAt reading S before name ref) :
    LengthsCounted R src m past s f := by
  apply lengths_of_producers accepts reads laws counts
  apply length_producers_of_walks
  intro S before after name ref well roots listed
  obtain ⟨fn, tree, reading, fuel, q, written, found, row, stage⟩ := stages S before after name ref well roots listed
  obtain ⟨pre, inside, tail, split, kept, ops, walk⟩ := stage
  exact ⟨fn, tree, reading, fuel, q, written, pre, inside, tail, found, row, split, kept, ops, walk⟩

end Kernel.DescribeProof
