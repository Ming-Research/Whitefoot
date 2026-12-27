import Whitefoot.DescribeProof.LedLengths
import Whitefoot.DescribeProof.Forms.Names
import Whitefoot.DescribeProof.Transfers

/-!
# Recovering the valuation at a subscript (part L8, #2191)

Use the witnesses of the acts that led to the given valuation. Choosing
an arbitrary covered valuation at the earlier state would lose the link
to the offset that the later walk uses.
-/

namespace Kernel.LedAlike

open StateProof StateProof.Growing FormsProof

variable {σ : StateSetting}

/-- The old nodes and their contents under the two valuations. -/
structure Earlier (st : State σ) (v : SValuation) (later : State σ) (w : SValuation) : Prop where
  sub : ∀ n ∈ st.nodes, n ∈ later.nodes
  content : ∀ n ∈ st.nodes, contentIn (evalAll σ v st) n.name = contentIn (evalAll σ w later) n.name

theorem earlier (laws : StateLaws σ) {st : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} {w : SValuation}
    (taken : ActsTaken σ st acts a b prior out) (well : st.WellFormed = true)
    (formed : st.actsFormed acts = true) (held : out w) (covers : CoversUnder σ (st.applyAll acts) b w) :
    ∃ v, prior v ∧ CoversUnder σ st a v ∧ Earlier st v (st.applyAll acts) w := by
  induction taken with
  | nil => exact ⟨w, held, covers, fun _ h => h, fun _ _ => rfl⟩
  | cons st act acts a a' b prior out here rest ih =>
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨extends_, next⟩ := (transfersExtend σ (fun _ _ => false) laws).2.1 st act well formed.1
    obtain ⟨u, from_, _, kept⟩ := ih next formed.2 held covers
    obtain ⟨v, before, covered, inputs⟩ := fromAct_keeps from_
    refine ⟨v, before, covered, fun n mem => kept.sub n (extends_.1.1 n mem), ?_⟩
    intro n mem
    exact (inputs n mem).trans ((content_sub u well next extends_.1.1 n mem).symm.trans
      (kept.content n (extends_.1.1 n mem)))

theorem Earlier.value {st later : State σ} {v w : SValuation} (h : Earlier st v later w)
    {x : String} (has : st.has x = true) :
    contentIn (evalAll σ v st) x = contentIn (evalAll σ w later) x := by
  obtain ⟨n, mem, rfl⟩ := node_of_has has
  exact h.content n mem

/-- Split the executed prefix at the earlier check, including the
case of no acts between the check and the walk. -/
theorem earlier_cut (laws : StateLaws σ) {st : State σ} {done rest : List (Act σ)} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} {w : SValuation}
    (taken : ActsTaken σ st (done ++ rest) a b prior out) (well : st.WellFormed = true)
    (folds : StoresFold a) (formed : st.actsFormed (done ++ rest) = true) (held : out w)
    (covers : CoversUnder σ (st.applyAll (done ++ rest)) b w) :
    ∃ c mid v, ActsTaken σ st done a c prior mid ∧ ActsTaken σ (st.applyAll done) rest c b mid out ∧
      mid v ∧ CoversUnder σ (st.applyAll done) c v ∧ StoresFold c ∧ c.entry = b.entry ∧
      Earlier (st.applyAll done) v (st.applyAll (done ++ rest)) w := by
  obtain ⟨c, mid, left, right⟩ := taken_split done taken
  rw [actsFormed_append, Bool.and_eq_true] at formed
  rw [State.applyAll_append] at covers ⊢
  obtain ⟨v, before, covered, kept⟩ := earlier laws right (acts_wellFormed laws well formed.1) formed.2 held covers
  obtain ⟨_, entry, constants⟩ := acts_keepConstants left before
  obtain ⟨_, same, _⟩ := acts_keepConstants right held
  exact ⟨c, mid, v, left, right, before, covered, storesFold_kept folds entry constants, same.symm, kept⟩

/-- A prefix through the last act giving a name, with the actions
that follow it giving none of the names. -/
theorem evaluating_split (names : List String) (acts : List (Act σ)) :
    ∃ rest, acts = evaluating names acts ++ rest ∧
      ∀ act ∈ rest, ∀ n ∈ names, act.gives n = false := by
  rw [← List.reverse_reverse acts]
  generalize acts.reverse = rev
  induction rev with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons last tail ih =>
    rw [List.reverse_cons]
    let init := tail.reverse
    cases gives : names.any last.gives with
    | true =>
      have eq := DescribeProof.evaluating_append (init := init) (rest := []) gives (by simp)
      rw [List.append_nil] at eq
      exact ⟨[], by rw [eq, List.append_nil], by simp⟩
    | false =>
      obtain ⟨rest, split, none_⟩ := ih
      have eq : evaluating names (init ++ [last]) = evaluating names init := by
        simp [evaluating, List.dropWhile_cons, gives]
      refine ⟨rest ++ [last], by rw [eq, ← List.append_assoc, ← split], ?_⟩
      intro act mem n inside
      rcases List.mem_append.1 mem with earlier_ | one
      · exact none_ act earlier_ n inside
      obtain rfl := List.mem_singleton.1 one
      exact Bool.eq_false_iff.2 (List.any_eq_false.1 gives n inside)

/-- Future acts do not affect where the check is made if none of
them gives one of its offsets. -/
theorem evaluating_done {names : List String} {done future : List (Act σ)}
    (past : ∀ act ∈ future, ∀ n ∈ names, act.gives n = false) :
    evaluating names (done ++ future) = evaluating names done := by
  have none_ : ∀ act ∈ future.reverse, (!names.any act.gives) = true := by
    intro act mem
    have eq : names.any act.gives = false := List.any_eq_false.2 (fun n inside => Bool.eq_false_iff.1 (past act (List.mem_reverse.1 mem) n inside))
    rw [eq]
    rfl
  unfold evaluating
  rw [List.reverse_append, List.dropWhile_append_of_pos none_]

end Kernel.LedAlike
