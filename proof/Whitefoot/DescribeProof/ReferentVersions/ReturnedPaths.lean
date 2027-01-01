module

public import Whitefoot.DescribeProof.ReferentVersions.RunCases
public import Whitefoot.DescribeProof.ReferentVersions.WindowOperands

/-! # Caller entries above a returned write (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.CallWrites StateProof.Growing DescribeProof

variable {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ} {v : SValuation}
  {info : CallInfo σ} {r old : String} {d : FormalReads} {ty : σ.Ty} {h : Held}
  {α : Type} {body : Body α} {act : ActId} {known : List (String × FormalReads)}
  {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting} {q : Path}

/-- Retain the actual written place. The row comparison uses the region
reached by the nested call, including a possible measure. -/
theorem RowStart.written_path (S : RowStart known body act st a) (laws : StateLaws σ)
    (selected : RowsSelected σ st body.row) (formed : info.formedIn st = true)
    (cover : CoversUnder σ st a v) (ret : CallReturned σ st info v a b params result)
    (formal : st.formal? r = some d) (cap : a.capture d = some h)
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (path : PathAt st info v a.store r q) :
    ∃ p, (r, p) ∈ callPlaces σ st info v a.store ∧ placeOf h q = some p ∧
      BelowCut body.row d h p q := by
  obtain ⟨w, listed, t, ps, one, places, eq, p, member, atPath⟩ := path
  have mem : (r, p) ∈ callPlaces σ st info v a.store := mem_callPlaces.mpr
    ⟨w, listed, t, by rw [one]; exact List.mem_cons_self, eq, by rw [places]; exact member⟩
  have writes := (returned_of (u := v) rfl rfl rfl ret).attributed w listed t ps one places p member
  rw [eq] at writes
  have rooted := call_rooted formed
  have reached := (S.rows laws selected cover rooted).2
  have saved := (S.saved r d (S.formal formal)).trans cap
  have under : ∃ e ∈ body.row, e.cat = .writes ∧ e.path.param = d.parameter ∧
      UnderEntry a.entry act e p := by
    refine attributed_region formal cap root type ?_ writes
    intro region inRow _
    obtain ⟨e, he, write, param, cut⟩ := reached r d old ty h formal root type cap region inRow
    exact ⟨e, he, write, param, by rw [param]; exact saved, cut⟩
  obtain ⟨e, he, write, param, below⟩ := under
  obtain ⟨c, capture, fixed⟩ := root_capture laws cover rooted ret.1 (mem_of_lookup _ root)
  have same := Option.some.inj ((fixed d formal).symm.trans cap)
  subst c
  have physical := capture.path w.1 p q atPath
  exact ⟨p, mem, physical, BelowCut.of_under he write param saved below capture.apart physical⟩

/-- For a projected parameter the cut is a slot in the original capture,
independent of the current layout of its container. -/
theorem RowStart.projected_path (S : RowStart known body act st a) (laws : StateLaws σ)
    (selected : RowsSelected σ st body.row) (formed : info.formedIn st = true)
    (cover : CoversUnder σ st a v) (ret : CallReturned σ st info v a b params result)
    (formal : st.formal? r = some d) (cap : a.capture d = some h)
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    (mode : d.mode.isSome = true) (w : Owned) (path : PathAt st info v a.store r q) :
    ∃ cut, TypedCut σ body.row d ty h w b.store cut ∧ cut <+: q := by
  obtain ⟨_, _, _, e, mem, write, param, cut, z, tail, atCut, eq, _⟩ :=
    S.written_path laws selected formed cover ret formal cap root type path
  exact ⟨cut, ⟨⟨e, mem, write, param, z, atCut⟩, by simp [mode]⟩, tail, eq.symm⟩

/-- Every selected path needs attribution, even if both parts are absent.
For ordinary references it suffices to type the differing outermost writes. -/
theorem RowStart.returned_path (S : RowStart known body act st a) (laws : StateLaws σ)
    (selected : RowsSelected σ st body.row) (formed : info.formedIn st = true)
    (cover : CoversUnder σ st a v) (ret : CallReturned σ st info v a b params result)
    (formal : st.formal? r = some d) (cap : a.capture d = some h)
    (root : st.rootVer r = some old) (type : st.tyOf old = some ty)
    {w y : Owned} (actual : captureContents b.store h = some y)
    (outer : d.mode = none → ∀ x, PathAt st info v a.store r x →
      (∀ z, PathAt st info v a.store r z → z <+: x → z = x) → w.at? x ≠ y.at? x →
      ∃ cut, TypedCut σ body.row d ty h w b.store cut ∧ cut <+: x)
    (path : PathAt st info v a.store r q) :
    ReturnedPath body.row st info v a b r d ty h w q := by
  refine ⟨S.written_path laws selected formed cover ret formal cap root type path, ?_⟩
  rw [actual]
  by_cases same : w.at? q = y.at? q
  · exact Or.inl same
  right
  cases mode : d.mode with
  | some _ =>
    exact S.projected_path laws selected formed cover ret formal cap root type (by simp [mode]) w path
  | none =>
    obtain ⟨x, written, pre, first⟩ := outermost (Q := PathAt st info v a.store r) q.length q (Nat.le_refl _) path
    have diff : w.at? x ≠ y.at? x := by
      intro eq
      apply same
      obtain ⟨tail, rfl⟩ := pre
      rw [rel_at?_append, rel_at?_append, eq]
    obtain ⟨cut, typed, above⟩ := outer mode x written first diff
    exact ⟨cut, typed, above.trans pre⟩

end Kernel.ReferentVersions
