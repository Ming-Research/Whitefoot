module

public import Whitefoot.StateProof.Identities
public import Whitefoot.DescribeProof.LedCounts

/-!
# Types of offsets supplied by the taken prefix (#2191)

Read the witness at the producing act, before any later writes.
A new node has the type guaranteed by that act. A read that names an older
node says itself that the value has its type, and a measure is a count.
-/

@[expose] public section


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

/-- The two reads that can name an older node, beside a measure. -/
def CanReuse (st : State σ) : Act σ → Prop
  | .read _ r path => st.versionRead r path = true ∧ ∃ ver, st.rootVer r = some ver ∧ st.projectionOf r = none
  | .readThrough .. => True
  | _ => False

theorem reused_producer (laws : StateLaws σ) (counts : CountsFit σ) (well : st.WellFormed = true)
    (formed : act.formedIn st = true) (result : RootTypes.atomResult act = some i)
    (next : (st.perform act).WellFormed = true)
    (old : st.has ((st.perform act).canon i) = true) : CanReuse st act ∨ ValueTyped (st.perform act) v i := by
  have fresh := fresh_name (gives_fresh formed (producer laws (wellFormed_iff.1 well) formed result).1
    (by rintro _ _ _ rfl; cases result))
  have changed : (st.perform act).canon i ≠ st.canon i := by
    intro same
    rw [same, canon_of_free fresh.free, fresh.new] at old
    cases old
  cases act with
  | read name r path =>
    left
    simp only [State.perform, State.readPlace] at changed
    split at changed
    · next version =>
      unfold State.readInto at changed
      split at changed
      · next ver root =>
        split at changed
        · next plain => exact ⟨version, ver, root, plain⟩
        · split at changed
          · exact False.elim (changed (addValue_canon ..))
          · exact False.elim (changed rfl)
      · exact False.elim (changed rfl)
    · split at changed
      · exact False.elim (changed (addValue_canon ..))
      · exact False.elim (changed rfl)
  | form _ _ _ _ extent =>
    cases extent with
    | some _ => cases result
    | none =>
      simp only [State.perform, State.formRef] at changed
      split at changed
      · exact False.elim (changed (addValue_canon ..))
      · exact False.elim (changed rfl)
  | formRange =>
    simp only [State.perform, State.formRange] at changed
    split at changed
    · exact False.elim (changed rfl)
    · exact False.elim (changed (by rw [addFact_canon, addValue_canon, addValue_canon]))
  | lit => exact False.elim (changed (by rw [State.perform, addValue_canon]))
  | refPart => exact False.elim (changed (by rw [State.perform, State.refPart, addValue_canon]))
  | slice => exact False.elim (changed (by simp only [State.perform, State.slice, addFact_canon, addValue_canon]))
  | entries => exact False.elim (changed (by simp only [State.perform, State.selectEntries, addFact_canon, addValue_canon]))
  | measureAt | measureThrough | lengthOf =>
    exact .inr (measured_result laws counts well formed result next True.intro)
  | readThrough => exact .inl True.intro
  | _ => cases result

/-- A read says that the value it names has its type, also where that is an older value. -/
theorem read_typed (result : RootTypes.atomResult act = some i) (kind : CanReuse st act)
    (took : ActTaken σ st v a b act) : ValueTyped (st.perform act) v i := by
  cases act with
  | read =>
    cases result
    exact took.2.2.2.2.2.2
  | readThrough =>
    cases result
    obtain ⟨_, _, _, _, _, _, _, _, _, _, typed⟩ := took
    exact typed
  | _ => cases kind

theorem supplied_value_typed (laws : StateLaws σ) (counts : CountsFit σ) {done : List (Act σ)}
    (supplied : Supplied done i) (well : st.WellFormed = true) (formed : st.actsFormed done = true)
    (taken : ActsTaken σ st done a b prior out) (held : out v)
    (read : (st.applyAll done).readsVal i = true) :
    ValueTyped (st.applyAll done) v i := by
  obtain ⟨act, mem, result⟩ := supplied
  obtain ⟨pre, rest, rfl⟩ := List.append_of_mem mem
  obtain ⟨c, mid, left, right⟩ := taken_split pre taken
  obtain ⟨d, _, fromAct, tail⟩ := taken_cons right
  rw [actsFormed_append, Bool.and_eq_true, State.actsFormed, Bool.and_eq_true] at formed
  rw [State.applyAll_append, show (st.applyAll pre).applyAll (act :: rest) =
    ((st.applyAll pre).perform act).applyAll rest from rfl] at read ⊢
  have wf := acts_wellFormed laws well formed.1
  obtain ⟨ext, next⟩ := (transfersExtend σ (fun _ _ => false) laws).2.1 _ _ wf formed.2.1
  obtain ⟨w, admitted, past⟩ := Identities.acts_keep laws tail next formed.2.2 v held
  have from_ := fromAct w admitted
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
  have along := Identities.acts_ok laws rest t next formed.2.2
  have priorValues : Earlier t w (t.applyAll rest) v :=
    ⟨along.1, fun n mem => (past n mem).trans (content_sub v next along.2 along.1 n mem).symm⟩
  rw [canon, ← priorValues.value (has_of_tyOf atX)] at content
  rw [canon, kept.nodes.tyOf ty atX] at type
  cases type
  cases old : s.has x with
  | false => exact fresh_result result from_ next isVal old h ty content atX
  | true =>
    rcases reused_producer (v := w) laws counts wf formed.2.1 result next old with readKind | measured
    · obtain ⟨u, batch, _, _, _, took, _, output⟩ := from_
      exact read_typed result readKind took h ty ((output _ isVal).trans content) atX
    · exact measured h ty content atX

end Kernel.LedAlike
