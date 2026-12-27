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
        simp [evaluating, gives]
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

/-- Over acts of an expression, a known name retains its canonical
node. An alias can be present even when there is no node of that name. -/
theorem canon_kept (laws : StateLaws σ) {st : State σ} {acts : List (Act σ)}
    (well : st.WellFormed = true) (formed : st.actsFormed acts = true)
    (named : ∀ act ∈ acts, naming act = true) {i : String} (known : Known st i) :
    (st.applyAll acts).canon i = st.canon i ∧ Known (st.applyAll acts) i := by
  induction acts generalizing st with
  | nil => exact ⟨rfl, known⟩
  | cons act acts ih =>
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨extends_, wf⟩ := (transfersExtend σ (fun _ _ => false) laws).2.1 st act well formed.1
    have alias_ := act_names laws well formed.1 (named act List.mem_cons_self) known
    have next : Known (st.perform act) i := by
      unfold Known
      rw [alias_]
      exact known.imp_left (has_of_sub extends_.1.1)
    obtain ⟨eq, last⟩ := ih wf formed.2 (fun a h => named a (List.mem_cons_of_mem _ h)) next
    refine ⟨eq.trans ?_, last⟩
    unfold State.canon
    rw [alias_]

/-- A through-write uses its version name as a stem for the versions
of its alternatives. Its formation checks those suffixed names. -/
theorem gives_fresh {st : State σ} {act : Act σ} (formed : act.formedIn st = true)
    {i : String} (gives : act.gives i = true) (apart : ∀ r path w, act ≠ .through r path w i) :
    st.fresh i = true := by
  cases act <;> simp only [Act.gives, Bool.or_eq_true, beq_iff_eq] at gives
  all_goals try contradiction
  all_goals simp only [Act.formedIn, Bool.and_eq_true, and_assoc] at formed
  all_goals first
    | (rcases gives with rfl | rfl <;> first | exact formed.1 | exact formed.2.1)
    | (obtain rfl := gives; first | exact formed | exact formed.1 | exact absurd rfl (apart _ _ _))

/-- No later act can give a name already in use. -/
theorem not_given (laws : StateLaws σ) {st : State σ} {acts : List (Act σ)}
    (well : st.WellFormed = true) (formed : st.actsFormed acts = true)
    (named : ∀ act ∈ acts, naming act = true) {i : String} (known : Known st i)
    (apart : ∀ act ∈ acts, ∀ r path w, act ≠ .through r path w i) :
    ∀ act ∈ acts, act.gives i = false := by
  intro act mem
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem mem
  rw [actsFormed_append, Bool.and_eq_true] at formed
  have next := formed.2
  rw [State.actsFormed, Bool.and_eq_true] at next
  have first := next.1
  have still := (canon_kept laws well formed.1 (fun a h => named a (List.mem_append_left _ h)) known).2
  exact Bool.eq_false_iff.2 fun given_ => fresh_unknown (gives_fresh first given_
    (apart act (List.mem_append_right _ List.mem_cons_self))) still

theorem known_offset {st : State σ} {v : SValuation} {i : String} {z : Int}
    (value : offsetAt st v i = some z) : Known st i := by
  cases h : contentIn (evalAll σ v st) (st.canon i) with
  | none => simp [offsetAt, contentIndex, contentValue, h] at value
  | some c => exact known_of_content h

/-- Locate the actual check of a step within the prefix already
taken. The rest of the edge can include further offsets. -/
theorem checked_before (laws : StateLaws σ) {c : SrcCode σ} {derives : State σ → Obligation → Bool}
    (listed : PartReadsListed derives (c.transfers derives)) (accepted : subscriptRejections c derives = [])
    {p : SPt} {st : State σ} {done future post : List (Act σ)} {act : Act σ}
    (transfer : (p, some st, (done ++ future) ++ act :: post) ∈ c.transfers derives)
    {root : String} {front tail : SPath} {s : SStep}
    (place : act.place? = some ⟨.root root, front ++ s :: tail⟩)
    {a b : ArrivalAt σ} {prior out : SValuation → Prop} {w : SValuation}
    (taken : ActsTaken σ st done a b prior out) (well : st.WellFormed = true)
    (folds : StoresFold a) (formed : st.actsFormed (done ++ future) = true)
    (held : out w) (covers : CoversUnder σ (st.applyAll done) b w)
    (indexed : Indexed (st.applyAll done) w (front ++ [s]))
    (named : ∀ x ∈ future, naming x = true)
    (apart : ∀ i ∈ (front ++ [s]).subscripts, ∀ x ∈ future, ∀ r path what, x ≠ .through r path what i) :
    ∃ pre rest, done = pre ++ rest ∧
      (∀ x ∈ rest, ∀ i ∈ (front ++ [s]).subscripts, x.gives i = false) ∧
      (st.applyAll pre).partListed derives root front s = true ∧
      (∀ i, s = .index i → Bounded derives (st.applyAll pre) root front i) ∧
      ∃ a₀ mid v, ActsTaken σ st pre a a₀ prior mid ∧ ActsTaken σ (st.applyAll pre) rest a₀ b mid out ∧
        mid v ∧ CoversUnder σ (st.applyAll pre) a₀ v ∧ StoresFold a₀ ∧ a₀.entry = b.entry ∧
        Earlier (st.applyAll pre) v (st.applyAll done) w := by
  rw [actsFormed_append, Bool.and_eq_true] at formed
  have past : ∀ x ∈ future, ∀ i ∈ (front ++ [s]).subscripts, x.gives i = false := by
    intro x mem i inside
    obtain ⟨_, offset⟩ := indexed i inside
    exact not_given laws (acts_wellFormed laws well formed.1) formed.2 named (known_offset offset)
      (apart i inside) x mem
  have names : (⟨.root root, front ++ s :: tail⟩ : ActPath).namesTo (front.length + 1) =
      (front ++ [s]).subscripts := by
    have eq : (front ++ s :: tail).take (front.length + 1) = front ++ [s] := by
      have left : ((front ++ [s]) ++ tail).take (front ++ [s]).length = front ++ [s] := List.take_left
      simpa using left
    simp [ActPath.namesTo, eq]
  have facts := step_checked listed accepted transfer place
  dsimp only at facts
  rw [names, evaluating_done past] at facts
  obtain ⟨rest, split, later⟩ := evaluating_split (front ++ [s]).subscripts done
  refine ⟨_, rest, split, later, facts.1, facts.2, ?_⟩
  generalize evaluating (front ++ [s]).subscripts done = pre at split ⊢
  subst done
  exact earlier_cut laws taken well folds formed.1 held covers

end Kernel.LedAlike
