import Whitefoot.DescribeProof.ReferentVersions.Separation
import Whitefoot.DescribeProof.ReferentVersions.Regions

/-! # Other roots at a call (#2199)

The caller authorizes nested writes with the reached row, including
measures. Compare these writes with the saved cut of the other parameter.
-/

namespace Kernel.ReferentVersions

open StateProof StateProof.Growing StateProof.CallWrites DescribeProof.FormalsApart

variable {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ} {v : SValuation}
  {info : CallInfo σ} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
  {α : Type} {body : Body α} {saved : Store} {act : ActId}

def ReachedRows (st : State σ) (a : ArrivalAt σ) (body : Body α) : Prop :=
  ∀ r d ver ty h, st.formal? r = some d → st.rootVer r = some ver →
    st.tyOf ver = some ty → a.capture d = some h →
    ∀ row ∈ d.writes, ∃ e ∈ body.row, e.cat = .writes ∧ e.path.param = d.parameter ∧
      CutSelects σ ty h (row.reached.region (frozenIndex st a.entry (a.inputs d) d)) e.path

theorem other_at_apart (laws : StateLaws σ) (well : st.WellFormed = true)
    (formed : info.formedIn st = true) (cover : CoversUnder σ st a v)
    (returned : CallReturned σ st info v a b params result)
    {P : String → FormalReads → σ.Ty → Held → Option Owned → Prop} (before : AtFormals st v P)
    (separate : Separate st a)
    (savedAt : ∀ r d, st.formal? r = some d →
      saved.root? (.binding act (entryName d.parameter)) = a.capture d)
    (reached : ReachedRows st a body) (apart : ParameterWritesApart saved body act)
    {r : String} {d : FormalReads} {h : Held} (formal : st.formal? r = some d) (cap : a.capture d = some h)
    {e : RowEntry} (mem : ProtectedCut body.row e) (name : e.path.param = d.parameter)
    {q : Path} {z p : Place} (cut : CutPath e h q z) (other : OtherAt st info v a.store r p) :
    p.overlaps z = false := by
  obtain ⟨w, listed, t, ps, chosen, places, ne, member⟩ := other
  have rooted := call_rooted formed
  obtain ⟨_, _, _, _, _, _, _, hw, _, _, _, each⟩ := rowPlaces_spec places
  obtain ⟨old, ver, _⟩ := Option.bind_eq_some_iff.mp hw
  have entry : (t.root, old) ∈ st.roots := mem_of_lookup _ ver
  cases dest : st.formal? t.root with
  | none =>
    obtain ⟨base, placed, _⟩ := cover.2.2.2.1 (t.root, old) entry
    dsimp only at placed
    obtain ⟨path, land, _⟩ := each p member
    unfold pathOf at land
    rw [cover.2.1, placed] at land
    have plain : (st.rangeSource t.root w.1).projection = none := by
      simp [State.rangeSource, State.projectionOf, dest]
    have eq := path_plain (ks := []) plain land
    simp only [placeOf, Option.some.injEq] at eq
    obtain ⟨slot, inside, above⟩ := cut.held
    obtain ⟨first, _, _, root, _⟩ := before r d formal
    have off := separate.beside laws well cover rooted t.root old entry dest base placed
      (r, first) (mem_of_lookup _ root) d formal h cap slot inside
    apply ov_apart_of_covers off _ above
    rw [← eq]
    exact covers_append base path
  | some target =>
    obtain ⟨t', ps', picked, found, authorized⟩ := returned.2.2.2.1 w listed
    have eq := List.singleton_inj.mp (chosen.symm.trans picked)
    subst t'
    have eq := Option.some.inj (places.symm.trans found)
    subst ps'
    obtain ⟨first, _, c, root, _, capture, _⟩ := before t.root target dest
    have held := captured laws cover dest root (parameter_root rooted dest root) capture
    obtain ⟨ty, type⟩ := tyOf_of_has (has_of_isVer (wf_rootVer well (t.root, old) entry))
    have under : ∃ f ∈ body.row, f.cat = .writes ∧ f.path.param = target.parameter ∧
        UnderEntry saved act f p := by
      refine attributed_region dest held ver type ?_ (authorized p member).1
      intro region listedRegion _
      obtain ⟨f, hf, cat, param, selects⟩ := reached _ _ _ _ _ dest ver type held region listedRegion
      exact ⟨f, hf, cat, param, by rw [param, savedAt _ _ dest, held], selects⟩
    obtain ⟨f, hf, cat, param, below⟩ := under
    have different : e.path.param ≠ f.path.param := by
      intro same
      have key := separate.named r d ((Iterations.formal?_known well r).symm.trans formal)
      have other := separate.named t.root target ((Iterations.formal?_known well t.root).symm.trans dest)
      exact ne (other.trans ((congrArg referentName (param.symm.trans (same.symm.trans name))).trans key.symm))
    exact apart f hf cat e (mem f hf cat different) different p z below
      (cut.under (by rw [name, savedAt _ _ formal, cap]))

end Kernel.ReferentVersions
