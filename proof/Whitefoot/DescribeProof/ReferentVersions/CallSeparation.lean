module

public import Whitefoot.DescribeProof.ReferentVersions.Separation
public import Whitefoot.DescribeProof.ReferentVersions.Regions

/-! # Other roots at a call (#2199)

The caller authorizes nested writes with the reached row, including
measures. Compare these writes with the saved cut of the other parameter.
-/

@[expose] public section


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

/-- Keep the authorizing parameter even when the target has the
observed root. Nonformal writes miss the captured place itself. -/
theorem listed_origin (laws : StateLaws σ) (well : st.WellFormed = true)
    (formed : info.formedIn st = true) (cover : CoversUnder σ st a v)
    (returned : CallReturned σ st info v a b params result)
    {P : String → FormalReads → σ.Ty → Held → Option Owned → Prop} (before : AtFormals st v P)
    (separate : Separate st a)
    (savedAt : ∀ r d, st.formal? r = some d →
      saved.root? (.binding act (entryName d.parameter)) = a.capture d)
    (reached : ReachedRows st a body)
    {r : String} {d : FormalReads} {h : Held} (formal : st.formal? r = some d) (cap : a.capture d = some h)
    {slot p : Place} (inside : slot ∈ heldPlaces h)
    {w : String × RowRegion} (listed : w ∈ callWrites σ info st.canon)
    {t : RefTarget} {ps : List Place} (chosen : chosenTargets st v w = [t])
    (places : rowPlaces σ st v a.store w.1 t w.2 = some ps) (member : p ∈ ps) :
    p.overlaps slot = false ∨ ∃ f ∈ body.row, f.cat = .writes ∧ UnderEntry saved act f p ∧
      (t.root ≠ r → d.parameter ≠ f.path.param) := by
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
    obtain ⟨first, _, _, root, _⟩ := before r d formal
    have off := separate.beside laws well cover rooted t.root old entry dest
      (CallWrites.chosen_plain formed listed (by rw [chosen]; exact List.mem_singleton_self t)) base placed
      (r, first) (mem_of_lookup _ root) d formal h cap slot inside
    left
    apply ov_apart_of_covers off _ (ov_covers_refl slot)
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
    refine .inr ⟨f, hf, cat, below, ?_⟩
    intro ne same
    have key := separate.named r d ((Iterations.formal?_known well r).symm.trans formal)
    have other := separate.named t.root target ((Iterations.formal?_known well t.root).symm.trans dest)
    exact ne (other.trans ((congrArg referentName (param.symm.trans same.symm)).trans key.symm))

theorem other_at_apart_of (laws : StateLaws σ) (well : st.WellFormed = true)
    (formed : info.formedIn st = true) (cover : CoversUnder σ st a v)
    (returned : CallReturned σ st info v a b params result)
    {P : String → FormalReads → σ.Ty → Held → Option Owned → Prop} (before : AtFormals st v P)
    (separate : Separate st a)
    (savedAt : ∀ r d, st.formal? r = some d →
      saved.root? (.binding act (entryName d.parameter)) = a.capture d)
    (reached : ReachedRows st a body)
    {r : String} {d : FormalReads} {h : Held} (formal : st.formal? r = some d) (cap : a.capture d = some h)
    {e : RowEntry} (name : e.path.param = d.parameter)
    {q : Path} {z p : Place} (cut : CutPath e h q z) (other : OtherAt st info v a.store r p)
    (clear : ∀ f ∈ body.row, f.cat = .writes → e.path.param ≠ f.path.param →
      UnderEntry saved act f p → UnderEntry saved act e z → p.overlaps z = false) :
    p.overlaps z = false := by
  obtain ⟨w, listed, t, ps, chosen, places, ne, member⟩ := other
  obtain ⟨slot, inside, above⟩ := cut.held
  rcases listed_origin laws well formed cover returned before separate savedAt reached formal cap inside
      listed chosen places member with off | ⟨f, hf, cat, below, distinct⟩
  · exact ov_apart_of_covers off (ov_covers_refl p) above
  have different : e.path.param ≠ f.path.param := by rw [name]; exact distinct ne
  exact clear f hf cat different below (cut.under (by rw [name, savedAt _ _ formal, cap]))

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
  exact other_at_apart_of laws well formed cover returned before separate savedAt reached formal cap name cut other
    fun f hf cat different => apart f hf cat e (mem f hf cat different) different p z

end Kernel.ReferentVersions
