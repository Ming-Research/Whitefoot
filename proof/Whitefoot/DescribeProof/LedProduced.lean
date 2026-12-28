import Whitefoot.DescribeProof.LedHolders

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

/-- The two reads still needing evidence after accounting for measured offsets. -/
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
  | measureAt | measureThrough | lengthOf =>
    exact .inr (measured_result laws counts well formed result next True.intro)
  | readThrough => exact .inl True.intro
  | _ => cases result

/-- A direct read only needs further evidence when a write or a choice
can hide the version from which it obtained its value. -/
def NeedsRead (st : State σ) (v : SValuation) (a : ArrivalAt σ) : Act σ → Prop
  | .read _ r path => path ≠ [] ∧ ∃ ver, st.rootVer r = some ver ∧ MaySkip st ver ∧
      contentValue (evalAll σ v st) ver = none
  | .readThrough _ ref _ => ¬ OffsetReferent st v a ref ∧
      (TypesAt st v a → st.holdersOf ref = [] ∨ IntermediateHolder st ref)
  | _ => False

theorem reused_read (laws : StateLaws σ) (well : st.WellFormed = true)
    (covers : CoversUnder σ st a v) (formed : act.formedIn st = true)
    {batch : List (String × Option Held)} (fresh : ∀ n ∈ st.nodes, batch.lookup n.name = none)
    (taken : ActTaken σ st (v.supply batch) a b act)
    (result : RootTypes.atomResult act = some i) (kind : CanReuse st act)
    (old : st.has ((st.perform act).canon i) = true)
    {u : Owned} {ty : σ.Ty}
    (content : contentIn (evalAll σ v st) ((st.perform act).canon i) = some (.owned u))
    (type : st.tyOf ((st.perform act).canon i) = some ty) :
    NeedsRead st v a act ∨ typedHeld σ (.owned u) ty = true := by
  cases act with
  | read name root path =>
    cases result
    obtain ⟨known, ver, version, plain⟩ := kind
    by_cases more : NeedsRead st v a (.read i root path)
    · exact .inl more
    right
    refine direct_reused laws well covers formed known version plain ?_ old content type
    intro steps skipped
    cases value : contentValue (evalAll σ v st) ver with
    | some => rfl
    | none => exact False.elim (more ⟨steps, ver, version, skipped, value⟩)
  | readThrough name ref path =>
    cases result
    by_cases there : OffsetReferent st v a ref
    · exact .inr (through_reused laws well formed fresh taken there old content type)
    · exact .inl ⟨there, fun types => taken_offset laws well types formed fresh taken there⟩
  | _ => cases kind

/-- The only remaining case at the producer is an old canonical node.
The type and actual integer are those of that node *before* the act. -/
def Reused (st : State σ) (done : List (Act σ)) (a : ArrivalAt σ) (prior : SValuation → Prop)
    (i : String) (z : Int) : Prop :=
  ∀ pre act rest, done = pre ++ act :: rest → RootTypes.atomResult act = some i →
    ∀ c mid, ActsTaken σ st pre a c prior mid →
    ∀ u, mid u → CoversUnder σ (st.applyAll pre) c u →
    let s := st.applyAll pre
    let x := (s.perform act).canon i
    act.formedIn s = true → CanReuse s act → NeedsRead s u c act → s.has x = true →
    ∀ d (batch : List (String × Option Held)), (∀ n ∈ s.nodes, batch.lookup n.name = none) →
    ActTaken σ s (u.supply batch) c d act → ∀ bits signed ty,
      contentIn (evalAll σ u s) x = some (.owned (.int bits signed z)) →
      s.tyOf x = some ty → typedHeld σ (.owned (.int bits signed z)) ty = true

theorem supplied_typed (laws : StateLaws σ) (counts : CountsFit σ) {done : List (Act σ)} {z : Int}
    (supplied : Supplied done i) (well : st.WellFormed = true) (formed : st.actsFormed done = true)
    (taken : ActsTaken σ st done a b prior out) (held : out v) (covers : CoversUnder σ (st.applyAll done) b v)
    (read : (st.applyAll done).readsVal i = true) (value : offsetAt (st.applyAll done) v i = some z)
    (reuse : Reused st done a prior i z) : ValueTyped (st.applyAll done) v i := by
  obtain ⟨act, mem, result⟩ := supplied
  obtain ⟨pre, rest, rfl⟩ := List.append_of_mem mem
  obtain ⟨c, mid, left, right⟩ := taken_split pre taken
  cases right with
  | cons _ _ _ _ d _ _ _ prepare tail =>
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
      rcases reused_producer (v := w) laws counts wf formed.2.1 result next old with readKind | measured
      · obtain ⟨u, input, covered, inputs⟩ := fromAct_keeps from_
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
          obtain ⟨batch, fresh, took⟩ := prepare u input covered
          rcases reused_read laws wf covered formed.2.1 fresh took result readKind old before ht with needed | typed
          · exact reuse pre act rest rfl result c mid left u input covered formed.2.1
              readKind needed old d batch fresh took bits signed ty before ht
          · exact typed
        · cases value
      · exact measured h ty content atX

end Kernel.LedAlike
