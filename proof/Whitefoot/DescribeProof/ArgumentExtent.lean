module

public import Whitefoot.DescribeProof.ArgumentBlocks
public import Whitefoot.DescribeProof.Expressions.SelectedEntries

/-! # The fresh extent immediately before a descriptor capture -/

@[expose] public section

namespace Kernel.DescribeProof.ArgumentReplay

open StateProof StateProof.Growing

variable {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ} {v u : SValuation}
  {x : String}

/-- Integer evaluation drops width and signedness. Recover both from
the operation table's reading of the type of the new node. -/
def CountType (σ : StateSetting) : Prop :=
  ∀ y, σ.typed y (σ.int 64 false) = true → ∃ z, y = .int 64 false z

theorem count_type {R : Reader} {src : SourceProgram} (reads : R.Reads src) :
    CountType (R.setting src) := by
  obtain ⟨_, ints, queries, _⟩ := reads.occurrence
  exact fun _ typed => ints _ _ _ _ (queries.ints 64 false) typed

private theorem count_word (laws : StateLaws σ) (counts : CountType σ)
    (h : Held) (typed : typedHeld σ h (σ.int 64 false) = true) :
    ∃ z, h = .owned (.int 64 false z) := by
  cases h with
  | owned y =>
    obtain ⟨z, rfl⟩ := counts y (Bool.and_eq_true_iff.mp typed).2
    exact ⟨z, rfl⟩
  | _ => simp [typedHeld, laws.int_no_referent] at typed

abbrev withExtent (st : State σ) (x : String) := st.perform (.own x (σ.int 64 false))

private theorem extent_nodes (fresh : st.fresh x = true) :
    (withExtent st x).nodes = ⟨x, .val .own, σ.int 64 false⟩ :: st.nodes :=
  addValue_new_nodes st x .own _ (fresh_parts fresh).1

theorem extent_word (laws : StateLaws σ) (counts : CountType σ)
    (wf : st.WellFormed = true) (fresh : st.fresh x = true)
    (trace : ActInputs σ st [.own x (σ.int 64 false)] a b v u) :
    b = a ∧ ∃ z, contentIn (evalAll σ u (withExtent st x)) x = some (.owned (.int 64 false z)) ∧
      evalInt σ.toRelSetting (frameOf σ (withExtent st x) (evalAll σ u (withExtent st x))
        a.entry a.store a.history) ((withExtent st x).canonTerm (.name x)) = some z := by
  let T := withExtent st x
  have well : T.WellFormed = true :=
    (Identities.perform_ok (act := .own x (σ.int 64 false)) laws wf fresh).2
  have mem : (⟨x, .val .own, σ.int 64 false⟩ : SNode σ) ∈ T.nodes := by
    rw [extent_nodes fresh]
    exact List.mem_cons_self
  have val : T.isVal x = true := isVal_of_node (wf_parts well).1 mem rfl
  cases trace with
  | cons _ taken output _ rest =>
    cases rest
    obtain ⟨same, nodes⟩ := taken
    obtain ⟨some_, typed⟩ := nodes _ mem (fresh_parts fresh).1
    obtain ⟨h, there⟩ := Option.isSome_iff_exists.mp some_
    obtain ⟨z, rfl⟩ := count_word laws counts h (typed h there)
    have content := (output.2 x val).symm.trans there
    refine ⟨same, z, content, ?_⟩
    have canon : T.canon x = x :=
      addValue_canon_self (Option.isNone_iff_eq_none.mp (fresh_parts fresh).2.1) _ _
    have node : T.node? x = some ⟨x, .val .own, σ.int 64 false⟩ :=
      node?_of_mem (wf_parts well).1 mem
    have term : T.canonTerm (.name x) = .name x := by
      rw [FormsProof.canonTerm_name, State.termOf, canon, node]
    rw [term]
    exact congrArg (fun val : Option Val => val.bind Val.asInt)
      (ValueActs.evalVal_node well mem rfl content a.entry a.store a.history)

/-- At the cut all previously named values agree. The fresh extent
is the only possible disagreement, including for absent names. -/
theorem before_extent {a' b' : ArrivalAt σ} {w z : SValuation}
    (laws : StateLaws σ) (wf : st.WellFormed = true) (fresh : st.fresh x = true)
    (eq : Agree st a a' v w)
    (left : ActInputs σ st [.own x (σ.int 64 false)] a b v u)
    (right : ActInputs σ st [.own x (σ.int 64 false)] a' b' w z)
    (i : String) (ne : i ≠ x) :
    contentIn (evalAll σ u (withExtent st x)) i = contentIn (evalAll σ z (withExtent st x)) i := by
  have ok : st.actsFormed [.own x (σ.int 64 false)] = true := by
    exact Bool.and_eq_true_iff.mpr ⟨fresh, rfl⟩
  obtain ⟨sub, well⟩ := Identities.perform_ok (act := .own x (σ.int 64 false)) laws wf fresh
  cases has : (withExtent st x).has i with
  | false => rw [contentIn_of_not_has has, contentIn_of_not_has has]
  | true =>
    obtain ⟨n, mem, rfl⟩ := node_of_has has
    rw [extent_nodes fresh] at mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact False.elim (ne rfl)
    · rw [content_sub u wf well sub n old, content_sub z wf well sub n old,
        ← left.keeps laws wf ok n old, ← right.keeps laws wf ok n old, eq.memo]

/-- Compare the ordered selections using only positions that precede
the extent. The extent is then forced by the length of that selection. -/
private theorem extent_eq {a' b' : ArrivalAt σ} {w z : SValuation}
    {name len root : String} {path : SPath} {ty : σ.Ty} {sel : Capture}
    (place : a.place = a'.place) (entry : a.entry = a'.entry) (store : a.store = a'.store)
    (older : ∀ i, i ≠ x → contentIn (evalAll σ v st) i = contentIn (evalAll σ w st) i)
    (base : x ∉ (path.canonical st.canon).subscripts)
    (args : x ∉ (sel.canonical st.canon).operands)
    (left : ActInputs σ st [.formRange name len root path ty sel (.name x)] a b v u)
    (right : ActInputs σ st [.formRange name len root path ty sel (.name x)] a' b' w z) :
    evalInt σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history) (st.canonTerm (.name x)) =
    evalInt σ.toRelSetting (frameOf σ st (evalAll σ w st) a'.entry a'.store a'.history) (st.canonTerm (.name x)) := by
  cases left with
  | cons fresh one _ _ _ =>
    cases right with
    | cons fresh' two _ _ _ =>
      obtain ⟨_, _, l, _⟩ := one
      obtain ⟨_, _, r, _⟩ := two
      have own := range_of_positions place entry store (by
        intro i hi
        rw [evalAll_supply _ _ _ fresh, evalAll_supply _ _ _ fresh']
        unfold contentIndex contentValue
        rw [older i (fun h => base (h ▸ hi))]) (by
        intro i hi
        rw [evalAll_supply _ _ _ fresh, evalAll_supply _ _ _ fresh']
        exact older i (fun h => args (h ▸ hi))) l r
      have eq := range_extent l r own
      rw [evalAll_supply _ _ _ fresh, evalAll_supply _ _ _ fresh'] at eq
      exact eq

theorem replay_extent {a' b' : ArrivalAt σ} {w z : SValuation}
    {name len root : String} {path : SPath} {ty : σ.Ty} {sel : Capture}
    (laws : StateLaws σ) (counts : CountType σ) (wf : st.WellFormed = true)
    (formed : st.actsFormed [.own x (σ.int 64 false), .formRange name len root path ty sel (.name x)] = true)
    (base : x ∉ (path.canonical (withExtent st x).canon).subscripts)
    (args : x ∉ (sel.canonical (withExtent st x).canon).operands)
    (eq : Agree st a a' v w) (cv : CoversUnder σ st a v) (cw : CoversUnder σ st a' w)
    (left : ActInputs σ st [.own x (σ.int 64 false), .formRange name len root path ty sel (.name x)] a b v u)
    (right : ActInputs σ st [.own x (σ.int 64 false), .formRange name len root path ty sel (.name x)] a' b' w z) :
    Agree ((withExtent st x).perform (.formRange name len root path ty sel (.name x))) b b' u z := by
  let first : List (Act σ) := [.own x (σ.int 64 false)]
  let last : Act σ := .formRange name len root path ty sel (.name x)
  obtain ⟨_, l, one, cl, next⟩ := cut (xs := first) (ys := [last]) left cv
  obtain ⟨_, r, two, cr, next'⟩ := cut (xs := first) (ys := [last]) right cw
  obtain ⟨fresh, ok⟩ := RootTypes.formed_cons formed
  have well := (Identities.perform_ok laws wf fresh).2
  obtain ⟨rfl, i, il, li⟩ := extent_word laws counts wf fresh one
  obtain ⟨rfl, j, jr, rj⟩ := extent_word laws counts wf fresh two
  have old := before_extent laws wf fresh eq one two
  have same := extent_eq eq.place eq.entry eq.store old base args next next'
  obtain rfl := Option.some.inj (li.symm.trans (same.trans rj))
  have memo : evalAll σ l (withExtent st x) = evalAll σ r (withExtent st x) := by
    apply memo_eq well (cl.2.1.trans (eq.place.trans cr.2.1.symm)) (cl.1.trans (eq.took.trans cr.1.symm))
    intro n _ _
    by_cases h : n.name = x
    · rw [h, il, jr]
    · exact old _ h
  have replay : Replayable [last] := Replayable.one rfl (by intro _ _ h; cases h)
  exact replay laws well ok ⟨eq.entry, eq.store, eq.place, eq.took, memo⟩ cl cr next next'

end Kernel.DescribeProof.ArgumentReplay
