module

public import Whitefoot.DescribeProof.Expressions.Handles

/-!
# An offset at the act that uses it (part L8, #2200)

A place's offsets are evaluated before the act that uses the place, which reads each as
a value of the state it is made in. What stood for an offset where it was evaluated
still does there: the acts between are formed and change no value's content or type
(`offset_later`). The name may be of a value an earlier read gave, so nothing is asked
of a node the offset's own acts add.
-/

@[expose] public section


namespace Kernel.FormsProof

open StateProof DescribeProof

variable {σ : StateSetting} {st : State σ} {rd : ActReads σ} {i : String} {n : Tree} {h : Held}

/-- A value that stands for the offset has the type its expression has, where the name's
node is of that type. -/
theorem offset_typed {v : SValuation} {ty : σ.Ty} (expr : rd.exprTy (atomExpr n) = some ty)
    (node : st.tyOf (st.canon i) = some ty) (value : StandsFor rd st (atomExpr n) i v h) :
    contentIn (evalAll σ v st) (st.canon i) = some h ∧ ValueTyped st v i := by
  refine ⟨value.1, ?_⟩
  intro other t content given
  cases value.1.symm.trans content
  cases node.symm.trans given
  exact value.2 ty expr

/-- Whether a name reads a value is settled where the name is given. -/
theorem readsVal_acts (laws : StateLaws σ) (well : st.WellFormed = true)
    {ty : σ.Ty} (node : st.tyOf (st.canon i) = some ty) {more : List (Act σ)}
    (formed : st.actsFormed more = true) :
    (st.applyAll more).readsVal i = st.readsVal i := by
  have keeps := RootTypes.keeps_acts laws (Extend.wellFormed_iff.mp well) formed
  obtain ⟨entry, at_, _⟩ := Extend.node?_of_tyOf node
  unfold State.readsVal State.isVal
  rw [keeps.names.canon (RootTypes.known_of_ty (x := i) (st := st) node), keeps.nodes _ _ at_, at_]

theorem offset_later (laws : StateLaws σ) (well : st.WellFormed = true)
    {ty : σ.Ty} (expr : rd.exprTy (atomExpr n) = some ty) (node : st.tyOf (st.canon i) = some ty)
    {a b : ArrivalAt σ} {prior out : SValuation → Prop}
    (value : ∀ v, prior v → CoversUnder σ st a v → StandsFor rd st (atomExpr n) i v h)
    {more : List (Act σ)} (formed : st.actsFormed more = true)
    (roots : Formed.Rootless more) (taken : ActsTaken σ st more a b prior out)
    (read : (st.applyAll more).readsVal i = true) :
    st.readsVal i = true ∧ ∀ v, out v → CoversUnder σ (st.applyAll more) b v →
      contentIn (evalAll σ v (st.applyAll more)) ((st.applyAll more).canon i) = some h ∧
        ValueTyped (st.applyAll more) v i :=
  ⟨(readsVal_acts laws well node formed).symm.trans read,
    valued_kept laws taken well formed roots fun v hv cov => offset_typed expr node (value v hv cov)⟩

end Kernel.FormsProof
