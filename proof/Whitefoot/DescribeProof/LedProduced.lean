import Whitefoot.DescribeProof.LedSources

/-!
# Types of offsets supplied by the taken prefix (#2191)

Read the witness at the producing act, before any later writes.
A new node has the type guaranteed by that act. Only an alias to a node
already present before the act needs a separate argument.
-/

namespace Kernel.LedAlike

open DescribeProof FormsProof StateProof StateProof.Extend StateProof.Growing

variable {σ : StateSetting} {st : State σ} {v : SValuation} {i : String}
  {act : Act σ} {a b : ArrivalAt σ} {prior out : SValuation → Prop}

theorem producer_nodes (result : RootTypes.atomResult act = some i)
    (took : ActTaken σ st v a b act) : NewNodesTaken σ st v act := by
  cases act with
  | form _ _ _ _ extent =>
    cases extent with
    | some _ => cases result
    | none => exact took.2.1
  | lit => exact took.2
  | _ => first | exact took.2.1 | cases result

theorem fresh_result (result : RootTypes.atomResult act = some i)
    (from_ : FromAct st act a b prior v) (well : (st.perform act).WellFormed = true)
    (read : (st.perform act).readsVal i = true)
    (fresh : st.has ((st.perform act).canon i) = false) : ValueTyped (st.perform act) v i := by
  obtain ⟨u, batch, _, _, _, took, _, output⟩ := from_
  have isVal : (st.perform act).isVal ((st.perform act).canon i) = true := read
  obtain ⟨n, mem, name⟩ := node_of_has (has_of_isVal isVal)
  intro h ty content type
  rw [← output _ isVal, ← name] at content
  rw [← name] at fresh type
  rw [tyOf_of_mem (wf_parts well).1 mem] at type
  cases type
  exact (producer_nodes result took n mem fresh).2 _ content

/-- The only remaining case at the producer is an old canonical node.
The type and actual integer are those of that node *before* the act. -/
def Reused (st : State σ) (done : List (Act σ)) (a : ArrivalAt σ) (prior : SValuation → Prop)
    (i : String) (z : Int) : Prop :=
  ∀ pre act rest, done = pre ++ act :: rest → RootTypes.atomResult act = some i →
    ∀ c mid, ActsTaken σ st pre a c prior mid →
    ∀ u, mid u → CoversUnder σ (st.applyAll pre) c u →
    let s := st.applyAll pre
    let x := (s.perform act).canon i
    s.has x = true → ∀ bits signed ty,
      contentIn (evalAll σ u s) x = some (.owned (.int bits signed z)) →
      s.tyOf x = some ty → typedHeld σ (.owned (.int bits signed z)) ty = true

theorem supplied_typed (laws : StateLaws σ) {done : List (Act σ)} {z : Int}
    (supplied : Supplied done i) (well : st.WellFormed = true) (formed : st.actsFormed done = true)
    (taken : ActsTaken σ st done a b prior out) (held : out v) (covers : CoversUnder σ (st.applyAll done) b v)
    (read : (st.applyAll done).readsVal i = true) (value : offsetAt (st.applyAll done) v i = some z)
    (reuse : Reused st done a prior i z) : ValueTyped (st.applyAll done) v i := by
  obtain ⟨act, mem, result⟩ := supplied
  obtain ⟨pre, rest, rfl⟩ := List.append_of_mem mem
  obtain ⟨c, mid, left, right⟩ := taken_split pre taken
  cases right with
  | cons _ _ _ _ d _ _ _ _ tail =>
    rw [actsFormed_append, Bool.and_eq_true, State.actsFormed, Bool.and_eq_true] at formed
    rw [State.applyAll_append, show (st.applyAll pre).applyAll (act :: rest) =
      ((st.applyAll pre).perform act).applyAll rest from rfl] at covers read value ⊢
    have wf := acts_wellFormed laws well formed.1
    obtain ⟨ext, next⟩ := (transfersExtend σ (fun _ _ => false) laws).2.1 _ _ wf formed.2.1
    obtain ⟨w, from_, _, past⟩ := earlier laws tail next formed.2.2 held covers
    obtain ⟨_, ty, node⟩ := producer laws (wellFormed_iff.1 wf) formed.2.1 result
    let s := st.applyAll pre
    let t := s.perform act
    let x := t.canon i
    have atX : t.tyOf x = some ty := node
    have kept := RootTypes.keeps_acts laws (wellFormed_iff.1 next) formed.2.2
    have canon := kept.names.canon (RootTypes.known_of_ty node)
    have isVal : t.readsVal i = true := by
      obtain ⟨n, found, _⟩ := node?_of_tyOf atX
      rw [State.readsVal, canon, State.isVal, kept.nodes _ _ found] at read
      rw [State.readsVal, State.isVal, found]
      exact read
    intro h kind content type
    rw [canon, ← past.value (has_of_tyOf atX)] at content
    rw [canon, kept.nodes.tyOf ty atX] at type
    cases type
    cases old : s.has x with
    | false => exact fresh_result result from_ next isVal old h ty content atX
    | true =>
      obtain ⟨u, input, covered, inputs⟩ := fromAct_keeps from_
      obtain ⟨n, hn, name⟩ := node_of_has old
      have before : contentIn (evalAll σ u s) x = some h := by
        rw [← name, inputs n hn, ← content_sub w wf next ext.1.1 n hn, name]
        exact content
      obtain ⟨t0, ht⟩ := tyOf_of_has old
      have same := (RootTypes.keeps_act laws (wellFormed_iff.1 wf) formed.2.1).nodes.tyOf t0 ht
      rw [atX] at same
      cases same
      unfold offsetAt contentIndex at value
      rw [canon] at value
      split at value
      · next bits signed _ found =>
        cases value
        have actual := contentValue_some found
        rw [← past.value (has_of_tyOf atX)] at actual
        cases content.symm.trans actual
        exact reuse pre act rest rfl result c mid left u input covered old bits signed ty before ht
      · cases value

end Kernel.LedAlike
