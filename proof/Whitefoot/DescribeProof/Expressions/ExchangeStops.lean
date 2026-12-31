module

public import Whitefoot.DescribeProof.Expressions.Exchange

/-!
# A stopped subscript before the other operand [OP-4, OP-11]

The first use of either place can be separated from its evaluation by
the other offsets or a read. Those acts give no name used by a failing
run subscript. The undefined act therefore still has the same last giver.
-/

@[expose] public section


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
  have simple : ∀ a : Act σ, a.interval? = none → ¬ PastDescriptor σ st v a → (∀ n r args ty, a ≠ .row n r args ty) →
      ¬ SiteUndefined σ st v a := by
    rintro a none_ descriptor other (⟨n, r, args, ty, _, eq, _⟩ | past | ⟨_, _, _, _, _, interval, _⟩)
    · exact other n r args ty eq
    · exact descriptor past
    · rw [none_] at interval
      cases interval
  unfold PlaceAt.reading at read
  split at read
  · next r hr =>
    cases read
    exact ⟨⟨⟨.root r, q.path⟩, by simp [PlaceAt.paths, hr], rfl⟩, simple _ rfl (fun h => h) (fun _ _ _ _ eq => nomatch eq)⟩
  · next hr =>
    obtain ⟨ref, through, rfl⟩ := Option.map_eq_some_iff.mp read
    exact ⟨⟨⟨.through ref, q.path⟩, by simp [PlaceAt.paths, hr, through], rfl⟩,
      simple _ rfl (fun h => h) (fun _ _ _ _ eq => nomatch eq)⟩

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

/-- A stop in the first place skips the other place's acts. A stop in
the second skips just the first read and retains the first place's prefix. -/
theorem exchange_places_stopped (hl : StateLaws σ) {xs ys post : List (Act σ)}
    {rd : ActReads σ} {fuel : Nat} {p : Tree} {l r : PlaceAt} {x y why : String}
    {i j : Act σ} {a : ArrivalAt σ} {held : SValuation → Prop}
    (right : placeActs rd y fuel p = some (ys, r))
    (ri : l.reading x = some i) (rj : r.reading y = some j)
    (wf : WF st) (formed : st.actsFormed (xs ++ ys ++ i :: j :: post) = true)
    (stop : WalkTaken (α := KeyedPlace) st xs a held (fun _ _ => True) (fun _ _ _ => True) l.paths (.stops why) ∨
      ∃ b out, ActsTaken σ st xs a b held out ∧
        WalkTaken (α := KeyedPlace) (st.applyAll xs) ys b out (fun _ _ => True) (fun _ _ _ => True)
          r.paths (.stops why))
    (leaves : List RowEvent → ArrivalAt σ → Prop) (says : ArrivalAt σ → SValuation → Held → Prop) :
    WalkTaken st (xs ++ ys ++ i :: j :: post) a held leaves says [] (.stops why) := by
  rcases stop with first | ⟨b, out, taken, second⟩
  · exact exchange_stopped hl first ri wf (formed_append formed).1
      ((Formed.operand_walks rd fuel).place _ _ _ right) leaves says
  have read : OperandActs [i] := by
    intro u mem
    obtain rfl := List.mem_singleton.mp mem
    unfold PlaceAt.reading at ri
    split at ri
    · cases ri; rfl
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ri
      rfl
  have full : st.actsFormed (xs ++ ((ys ++ [i]) ++ j :: post)) = true := by simpa using formed
  obtain ⟨one, rest⟩ := formed_append full
  rw [show xs ++ ys ++ i :: j :: post = xs ++ ((ys ++ [i]) ++ j :: post) by simp]
  exact WalkTaken.after (e := .stops why) [] taken
    (exchange_stopped hl second rj (applyAll_wf hl wf one) (formed_append rest).1 read _ _)

end Kernel.DescribeProof
