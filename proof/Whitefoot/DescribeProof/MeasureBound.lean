module

public import Whitefoot.DescribeProof.Transfers
public import Whitefoot.StateProof.JudgedViews

/-! # Comparing an operand with a measure in the view of its base -/

@[expose] public section


namespace Kernel.FormsProof
open DescribeProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend

variable {σ : StateSetting}

/-- The literal a type fixes for `len`, by whatever name the value is read, is the length
of each value of it. -/
theorem fixedLen_named (laws : StateLaws σ) {ty : σ.Ty} {base : String} (apart : base ≠ lenProbe) {l : Term}
    (h : fixedLen σ ty (.name base) = some l) {w : Owned} {n : Int} (measure : σ.measure ty "len" w = some n)
    (f : RelFrame σ.toRelSetting) : ∃ b s, l = .lit b s n := by
  unfold fixedLen at h
  obtain ⟨rel, listed, found⟩ := List.exists_of_findSome?_eq_some h
  let g : RelFrame σ.toRelSetting :=
    { f with roots := [⟨base, .constant "", .owned w, ty⟩], bound := [(lenProbe, n)] }
  have true_ : evalRel σ.toRelSetting g rel = some true := by
    have other : (base == lenProbe) = false := by simpa using apart
    refine laws.literal_measures ty "len" (.name base) (.name lenProbe) g w n ?_ measure ?_ rel listed
    · simp [evalVal, g, RelFrame.lookup, List.lookup, other]
    · simp [evalVal, g]
  split at found
  · next y b s z =>
    split at found
    · next is_ =>
      cases found
      have is_ : y = lenProbe := by simpa using is_
      subst is_
      have same : n = z := by simpa [evalRel, evalVal, g, Cmp.eval] using true_
      subst same
      exact ⟨b, s, rfl⟩
    · cases found
  · cases found

/-- For a literal length only the offset needs a binding in the view. -/
theorem asked_fixed (laws : StateLaws σ) {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives)
    {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v)
    (folds : StoresFold a) {op : Cmp} {x root ver : String} {U : Owned} {ty : σ.Ty} {b : Nat} {g : Bool} {z n : Int}
    (holds : OperandHolds σ st v x (.owned (.int b g z))) (measure : σ.measure ty "len" U = some n)
    (made : MadeName root) (made' : MadeName ver) {len : Term}
    (fixed : fixedLen σ ty (.name "%array") = some len)
    (asked : askRel derives (st.bindOperand root ver x).1 (.cmp op (st.bindOperand root ver x).2 len) = []) :
    op.eval z n = true := by
  have V0 := OperandView.refl (σ := σ) well
  obtain ⟨_, hasOffset, _⟩ := holds_in_view well V0 holds
  obtain ⟨bs, V, grown, reads⟩ := bindOperandViews σ st st [] root ver x V0 made made' hasOffset
  obtain ⟨content, _, _, type, _, typed⟩ := holds_in_view well V holds
  have bound : BoundTyped σ st (st.bindOperand root ver x).1 v bs := by
    intro e inside c t held isType
    have which : e.2 = st.canon x := by
      rcases grown.only e inside with old | new
      · cases old
      · simpa using new
    rw [which, content] at held
    rw [which, type] at isType
    cases held
    cases isType
    exact typed
  have described := view_models laws well covers folds V bound boundRoot
  have offset := reads.holds V (a := a) (root := boundRoot) content type
  let f := viewFrame σ st (st.bindOperand root ver x).1 v a boundRoot bs
  have value : evalVal σ.toRelSetting f (st.bindOperand root ver x).2 = some (.int z) := offset.value
  obtain ⟨bits, sign, rfl⟩ := fixedLen_named laws (by decide : "%array" ≠ lenProbe) fixed measure f
  have holds_ := derived_holds sound described (askRel_nil asked) (by
    intro t inside
    rcases List.mem_append.1 (show t ∈ Term.reads _ ++ (Term.lit bits sign n).reads from inside) with h | h
    · exact offset.reads _ h
    · simp [Term.reads, Term.norm, Term.normAt, Term.formedReads] at h) (by
    intro u inside
    rcases List.mem_append.1 (show u ∈ Term.readUses [] _ ++ (Term.lit bits sign n).readUses [] from inside) with h | h
    · exact offset.uses _ h
    · simp [Term.readUses, Term.norm, Term.normAt, Term.usesIn] at h)
  dsimp only [f] at value
  simpa [evalRel, evalVal, value] using holds_

/-- A comparison of an operand with a measure of a value, asked in a view of both, holds
of the operand's value and the value's measure `len`. -/
theorem asked_measure_bound (laws : StateLaws σ) {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives)
    {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v)
    (folds : StoresFold a) {op : Cmp} {y x root ver : String} {U : Owned} {ty : σ.Ty} {b : Nat} {g : Bool} {z n : Int}
    (content : contentIn (evalAll σ v st) (st.canon y) = some (.owned U)) (type : st.tyOf (st.canon y) = some ty)
    (typed : σ.typed U ty = true) (noInt : ∀ b s z, U ≠ .int b s z) (holds : OperandHolds σ st v x (.owned (.int b g z)))
    {m : String} (measure : σ.measure ty m U = some n) (made : MadeName root) (made' : MadeName ver) {len : Term}
    (is_ : m = "len" ∧ fixedLen σ ty (st.bindOperand "the base" "the base's version" y).2 = some len ∨
      len = .measure (st.bindOperand "the base" "the base's version" y).2 m)
    (asked : askRel derives ((st.bindOperand "the base" "the base's version" y).1.bindOperand root ver x).1
      (.cmp op ((st.bindOperand "the base" "the base's version" y).1.bindOperand root ver x).2 len) = []) :
    op.eval z n = true := by
  have fits : typedHeld σ (.owned U) ty = true := by
    unfold typedHeld
    rw [Bool.and_eq_true]
    exact ⟨inTypeRange_of_typed laws typed, typed⟩
  have base : OperandHolds σ st v y (.owned U) := ⟨content, ty, type, fits⟩
  have V0 := OperandView.refl (σ := σ) well
  obtain ⟨_, hasBase, _⟩ := holds_in_view well V0 base
  obtain ⟨_, hasOffset, _⟩ := holds_in_view well V0 holds
  obtain ⟨bs1, V1, grown1, reads1⟩ := bindOperandViews σ st st [] "the base" "the base's version" y V0
    (madeName_of (by decide)) (madeName_of (by decide)) hasBase
  obtain ⟨bs2, V2, grown2, reads2⟩ := bindOperandViews σ st _ bs1 root ver x V1 made made'
    (by rw [V1.canon]; exact V1.has hasOffset)
  obtain ⟨baseIs, _, tyB, typeB, stB, _⟩ := holds_in_view well V2 base
  rw [type] at stB
  cases stB
  obtain ⟨offsetIs, _, tyO, typeO, _, typedO⟩ := holds_in_view well V2 holds
  have bound : BoundTyped σ st ((st.bindOperand "the base" "the base's version" y).1.bindOperand root ver x).1 v bs2 := by
    intro e inside c t held isType
    have which : e.2 = st.canon y ∨ e.2 = st.canon x := by
      rcases grown2.only e inside with old | new
      · rcases grown1.only e old with none_ | new
        · cases none_
        · exact .inl (by simpa using new)
      · exact .inr (by simpa using new)
    rcases which with which | which
    · rw [which] at held isType
      rw [baseIs] at held
      rw [typeB] at isType
      cases held
      cases isType
      exact fits
    · rw [which] at held isType
      rw [offsetIs] at held
      rw [typeO] at isType
      cases held
      cases isType
      exact typedO
  have described := view_models laws well covers folds V2 bound boundRoot
  have offset := reads2.holds V2 (a := a) (root := boundRoot) offsetIs typeO
  have offsetVal : evalVal σ.toRelSetting (viewFrame σ st
      ((st.bindOperand "the base" "the base's version" y).1.bindOperand root ver x).1 v a boundRoot bs2)
      ((st.bindOperand "the base" "the base's version" y).1.bindOperand root ver x).2 = some (.int z) := offset.value
  have close : evalVal σ.toRelSetting (viewFrame σ st
      ((st.bindOperand "the base" "the base's version" y).1.bindOperand root ver x).1 v a boundRoot bs2) len = some (.int n) →
      (∀ t ∈ len.reads, readHolds σ.toRelSetting (viewFrame σ st
        ((st.bindOperand "the base" "the base's version" y).1.bindOperand root ver x).1 v a boundRoot bs2) t = true) →
      (∀ u ∈ len.readUses [], u.selection = none ∧ u.available σ (viewFrame σ st
        ((st.bindOperand "the base" "the base's version" y).1.bindOperand root ver x).1 v a boundRoot bs2)) →
      op.eval z n = true := by
    intro value reads uses
    have true_ := derived_holds sound described (askRel_nil asked) (by
      intro t inside
      rcases List.mem_append.1 (show t ∈ Term.reads _ ++ len.reads from inside) with here | here
      · exact offset.reads _ here
      · exact reads _ here) (by
      intro u inside
      rcases List.mem_append.1 (show u ∈ Term.readUses [] _ ++ len.readUses [] from inside) with here | here
      · exact offset.uses _ here
      · exact uses _ here)
    simpa [evalRel, offsetVal, value] using true_
  rcases reads1.mono grown2 with ⟨r, name_, listed⟩ | ⟨b', s', z', u, lit, node⟩
  · have apart : r ≠ lenProbe := by
      intro same
      obtain ⟨c, t, chars, _, space⟩ := V2.made _ listed
      rw [show (r, st.canon y).1 = "%len" from same, show "%len".toList = ['%', 'l', 'e', 'n'] by decide] at chars
      cases chars
      exact absurd space (by decide)
    rw [name_] at is_
    rcases is_ with ⟨rfl, fixed⟩ | rfl
    · obtain ⟨b', s', rfl⟩ := fixedLen_named laws apart fixed measure (viewFrame σ st
        ((st.bindOperand "the base" "the base's version" y).1.bindOperand root ver x).1 v a boundRoot bs2)
      refine close (by simp only [evalVal]) (fun t inside => ?_) (fun u inside => ?_)
      · simp [Term.reads, Term.norm, Term.normAt, Term.formedReads] at inside
      · simp [Term.readUses, Term.norm, Term.normAt, Term.usesIn] at inside
    · have looked := V2.lookup_bound (a := a) (root := boundRoot) listed baseIs typeB
      have free : (viewFrame σ st ((st.bindOperand "the base" "the base's version" y).1.bindOperand root ver x).1 v a boundRoot
        bs2).bound = [] := rfl
      have there : readAt σ.toRelSetting (viewFrame σ st
          ((st.bindOperand "the base" "the base's version" y).1.bindOperand root ver x).1 v a boundRoot bs2)
          false (.name r) = some (.held (boundRoot r) (.owned U), ty, false) := by
        simp [readAt, free, looked]
      have value : evalVal σ.toRelSetting (viewFrame σ st
          ((st.bindOperand "the base" "the base's version" y).1.bindOperand root ver x).1 v a boundRoot bs2)
          (.measure (.name r) m) = some (.int n) := by
        rw [rel_evalVal_measure, there]
        show ((Cursor.measure σ.toRelSetting (.held (boundRoot r) (.owned U)) ty m).map Val.int) = _
        rw [show Cursor.measure σ.toRelSetting (.held (boundRoot r) (.owned U)) ty m = some n from measure]
        rfl
      refine close value (fun t inside => ?_) (fun u inside => ?_)
      · have which : t = .name r ∨ t = .measure (.name r) m := by
          simpa [Term.reads, Term.norm, Term.normAt, Term.formedReads] using inside
        rcases which with rfl | rfl
        · unfold readHolds
          rw [there]
        · unfold readHolds
          rw [rel_readAt_measure, value]
          rfl
      · have which : u = ⟨[], r, .measure (.name r) m, none⟩ := by
          simpa [Term.readUses, Term.norm, Term.normAt, Term.usesIn] using inside
        subst which
        refine ⟨rfl, ?_, fun e found _ => ?_⟩
        · unfold readHolds
          dsimp only
          rw [there]
        · dsimp only at found
          rw [looked] at found
          cases found
          exact ⟨U, rfl⟩
  · have same := lit_content V2 node baseIs
    cases same
    exact absurd rfl (noInt _ _ _)

end Kernel.FormsProof
