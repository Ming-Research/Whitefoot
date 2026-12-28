import Whitefoot.DescribeProof.Expressions.Exchange

/-!
# A stopped subscript before the other operand [OP-4, OP-11]

The first use of either place can be separated from its evaluation by
the other offsets or a read. Those acts give no name used by a failing
run subscript. The undefined act therefore still has the same last giver.
-/

namespace Kernel.DescribeProof

open StateProof StateProof.Extend RootTypes FormsProof
open _root_.Kernel.DescribeProof.Formed (outsideOperand OperandActs)

variable {σ : StateSetting} {st : State σ} {v : SValuation} {act : Act σ}

private theorem operand_fresh (inside : outsideOperand act = false) (formed : act.formedIn st = true)
    {n : String} (gives : act.gives n = true) : st.fresh n = true := by
  cases act <;> try (solve | cases inside | cases gives)
  all_goals
    simp only [Act.gives, Bool.or_eq_true, beq_iff_eq] at gives
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    grind only

private theorem operand_keeps (hl : StateLaws σ) {acts : List (Act σ)} (wf : WF st)
    (formed : st.actsFormed acts = true) (inside : OperandActs acts) {n : String} (known : Known st n) :
    ∀ b ∈ acts, b.gives n = false := by
  intro b mem
  obtain ⟨front, back, rfl⟩ := List.append_of_mem mem
  obtain ⟨prefix_, rest⟩ := formed_append formed
  have made : b.formedIn (st.applyAll front) = true := (Bool.and_eq_true_iff.mp rest).1
  cases gives : b.gives n with
  | false => rfl
  | true => exact (fresh_unknown (operand_fresh (inside b mem) made gives)
      ((keeps_acts hl wf prefix_).names.known known)).elim

private theorem past_names {names : List String} (past : PastRun σ st v act names) :
    ∀ n ∈ names, Known st n := by
  obtain ⟨⟨base, path⟩, i, rest, es, z, _, eq, rfl, _, run, offset, _⟩ := past
  have eq : path = .index i :: rest := eq
  subst path
  have index := known_of_content offset.1
  cases base with
  | root r =>
    intro n mem
    have mem : n ∈ [i] := mem
    exact List.mem_singleton.mp mem ▸ index
  | through ref =>
    have known : Known st ref := by
      unfold runElements at run
      cases content : contentIn (evalAll σ v st) (st.canon ref) with
      | none => simp [content] at run
      | some h => exact known_of_content content
    intro n mem
    have mem : n ∈ [ref, i] := mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact known
    · exact List.mem_singleton.mp tail ▸ index

private theorem reading_path {q : PlaceAt} {x : String} (read : q.reading x = some act) :
    (∃ p ∈ q.paths, act.place? = some p) ∧ ¬ SiteUndefined σ st v act := by
  have simple : ∀ a : Act σ, a.interval? = none → (∀ n r args ty, a ≠ .row n r args ty) →
      ¬ SiteUndefined σ st v a := by
    rintro a none_ other (⟨n, r, args, ty, _, eq, _⟩ | ⟨_, _, _, _, _, interval, _⟩)
    · exact other n r args ty eq
    · rw [none_] at interval
      cases interval
  unfold PlaceAt.reading at read
  split at read
  · next r hr =>
    cases read
    exact ⟨⟨⟨.root r, q.path⟩, by simp [PlaceAt.paths, hr], rfl⟩, simple _ rfl (by intros; contradiction)⟩
  · next hr =>
    obtain ⟨ref, through, rfl⟩ := Option.map_eq_some_iff.mp read
    exact ⟨⟨⟨.through ref, q.path⟩, by simp [PlaceAt.paths, hr, through], rfl⟩,
      simple _ rfl (by intros; contradiction)⟩

/-- Discharge either place's delayed failure at its own read. -/
theorem exchange_stopped (hl : StateLaws σ) {xs between post : List (Act σ)} {q : PlaceAt} {x why : String}
    {a : ArrivalAt σ} {held : SValuation → Prop} {α β : Type}
    {leaves : List RowEvent → ArrivalAt σ → Prop} {says : ArrivalAt σ → SValuation → α → Prop}
    (walk : WalkTaken st xs a held leaves says q.paths (.stops why))
    (read : q.reading x = some act) (wf : WF st) (formed : st.actsFormed (xs ++ between) = true)
    (inside : OperandActs between) (leaves' : List RowEvent → ArrivalAt σ → Prop)
    (says' : ArrivalAt σ → SValuation → β → Prop) :
    WalkTaken st (xs ++ between ++ act :: post) a held leaves' says' [] (.stops why) := by
  intro owner
  rcases walk owner with ⟨pre, rest, bad, after, b, out, rfl, taken, undefined⟩ |
    ⟨pre, rest, b, out, rfl, taken, _, undefined⟩
  · exact .inl ⟨pre, rest, bad, after ++ between ++ act :: post, b, out, by simp, taken, undefined⟩
  refine .inl ⟨pre, rest ++ between, act, post, b, out, by simp, taken, ?_⟩
  intro v hv covers
  obtain ⟨⟨p, mem, uses⟩, defined⟩ := reading_path (st := st.applyAll pre) (v := v) read
  rcases undefined v hv covers act p mem uses with now | ⟨names, past, last, untouched⟩
  · exact (defined now.2).elim
  obtain ⟨before, formed'⟩ := formed_append formed
  obtain ⟨start, rest_⟩ := formed_append before
  refine .inr ⟨names, past, last, ?_⟩
  intro b hb n hn
  rcases List.mem_append.mp hb with earlier | later
  · exact untouched b earlier n hn
  rw [State.applyAll_append] at formed'
  exact operand_keeps hl (applyAll_wf hl (applyAll_wf hl wf start) rest_) formed' inside
    ((keeps_acts hl (applyAll_wf hl wf start) rest_).names.known (past_names past n hn)) b later

end Kernel.DescribeProof
