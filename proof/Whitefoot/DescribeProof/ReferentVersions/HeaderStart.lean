module

public import Whitefoot.DescribeProof.ReferentVersions.ProjectedHeader
public import Whitefoot.DescribeProof.ReferentVersions.Steps

/-!
# The entering operand on a later loop edge (#2199)

Remember the covering valuation at entry. The loop can change the store
at a captured place but keeps the values of the entering nodes. In
particular the original range count comes from that first coverage.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Growing StateProof.Iterations FormsProof

variable {σ : StateSetting} {row : List RowEntry} {alive : String → Prop} {st : State σ}
  {a : ArrivalAt σ} {v u : SValuation}

/-- The parameter's capture in the entering valuation fixes the size
of a projection even when it is no longer observed as a whole. -/
theorem entering_count {entering : State σ} {prior : ArrivalAt σ} {initial : SValuation}
    (laws : StateLaws σ) (wf : entering.WellFormed = true)
    (entry : CoversUnder σ entering prior initial) (keeps : KeepsInputs entering initial v)
    {r ev : String} {d : FormalReads} {c : Held} {o : Owned}
    (formal : entering.formal? r = some d) (first : entering.rootVer r = some ev)
    (cap : contentIn (evalAll σ v entering) d.capture = some c)
    (old : contentValue (evalAll σ v entering) ev = some o)
    (base : RunBase) (es ks : List Place) (eq : c = .range base es ks) : o.partCount = es.length := by
  have mem : (r, ev) ∈ entering.roots := mem_of_lookup _ first
  obtain ⟨_, _, agree⟩ := entry.2.2.2.1 (r, ev) mem
  unfold RootAgreement at agree
  dsimp only at agree
  rw [formal] at agree
  obtain ⟨saved, _, F⟩ := formalParts_of laws agree
  have kept : ∀ z, entering.has z = true →
      contentIn (evalAll σ v entering) z = contentIn (evalAll σ initial entering) z :=
    fun _ has => content_carried wf wf (fun _ h => h) keeps has
  rw [kept _ (has_of_isVal (wf_known wf (r, d) (known_of_formal formal)).2)] at cap
  obtain ⟨w, value, size⟩ := F.count base es ks ((Option.some.inj (F.capture.symm.trans cap)).trans eq)
  unfold contentValue at old
  rw [kept _ (has_of_isVer (wf_rootVer wf (r, ev) mem))] at old
  cases value.symm.trans old
  exact size

structure HeaderStart (row : List RowEntry) (alive : String → Prop) (st : State σ) (v : SValuation)
    (a : ArrivalAt σ) (u : SValuation) : Prop where
  cover : CoversUnder σ st a u
  keeps : KeepsInputs st u v
  values : AtFormals st u (ValueAt σ row alive a.store)

theorem HeaderStart.carried (start : HeaderStart row alive st v a u) (wf : st.WellFormed = true) :
    AtFormals st v (ValueAt σ row alive a.store) :=
  start.values.kept wf wf (fun _ h => h) rfl rfl start.keeps

theorem HeaderStart.projected (start : HeaderStart row alive st v a u)
    (laws : StateLaws σ) (wf : st.WellFormed = true)
    {r ev : String} {d : FormalReads} {c : Held} {o : Owned}
    (formal : st.formal? r = some d) (first : st.rootVer r = some ev)
    (cap : contentIn (evalAll σ v st) d.capture = some c)
    (value : contentValue (evalAll σ v st) ev = some o)
    (mode : d.mode.isSome = true)
    (written : ∃ e ∈ row, e.cat = .writes ∧ e.path.param = d.parameter ∧ e.path.steps = []) :
    ProjectedHeader row d c o := by
  have mem : (r, ev) ∈ st.roots := mem_of_lookup _ first
  obtain ⟨p, _, agree⟩ := start.cover.2.2.2.1 (r, ev) mem
  unfold RootAgreement at agree
  dsimp only at agree
  rw [formal] at agree
  obtain ⟨saved, ty, F⟩ := formalParts_of laws agree
  have kept : ∀ y, st.has y = true → contentIn (evalAll σ v st) y = contentIn (evalAll σ u st) y :=
    fun _ has => content_carried wf wf (fun _ h => h) start.keeps has
  rw [kept _ (has_of_isVal (wf_known wf (r, d) (known_of_formal formal)).2)] at cap
  have same := Option.some.inj (F.capture.symm.trans cap)
  subst saved
  obtain ⟨b, es, ks, eq, _⟩ := range_of_mode F.held mode
  obtain ⟨x, atEntry, count⟩ := F.count b es ks eq
  unfold contentValue at value
  rw [kept _ (has_of_isVer (wf_rootVer wf (r, ev) mem))] at value
  cases atEntry.symm.trans value
  exact ⟨mode, ⟨b, es, ks, eq, count⟩, written⟩

end Kernel.ReferentVersions
