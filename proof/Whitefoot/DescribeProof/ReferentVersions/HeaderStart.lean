import Whitefoot.DescribeProof.ReferentVersions.ProjectedHeader
import Whitefoot.DescribeProof.ReferentVersions.Steps

/-!
# The entering operand on a later loop edge (#2199)

Remember the covering valuation at entry. The loop can change the store
at a captured place but keeps the values of the entering nodes. In
particular the original range count comes from that first coverage.
-/

namespace Kernel.ReferentVersions

open StateProof StateProof.Growing StateProof.Iterations FormsProof

variable {σ : StateSetting} {row : List RowEntry} {alive : String → Prop} {st : State σ}
  {a : ArrivalAt σ} {v u : SValuation}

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

theorem header_start_of_arrival {h : HeaderInfo} {nexts : List (State σ)} {input : State σ}
    (arrived : ArrivesAtHeader σ st h nexts input a v)
    (base : ∀ b w, FromFirst st h b w a v → AtFormals st w (ValueAt σ row alive b.store)) :
    ∃ b w, HeaderStart row alive st v b w := by
  obtain ⟨laws, _, _, formed, arrival⟩ := arrived
  have parts := headerParts_of laws formed
  obtain ⟨b, w, first⟩ := fromFirst (fun e he x hx => (parts.params e he x hx).1) arrival
  exact ⟨b, w, first.covers, first.inputs, base b w first⟩

end Kernel.ReferentVersions
