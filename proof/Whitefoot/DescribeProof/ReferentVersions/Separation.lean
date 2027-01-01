module

public import Whitefoot.DescribeProof.ReferentVersions.Values
public import Whitefoot.DescribeProof.FormalsApart

/-!
# The other parameters at an edit (#2199)

For a local or an opened state, separation is by placement. For a
parameter use its actual attributed region and the other parameter's
cut entry. The two captures themselves need not be disjoint.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Growing StateProof.Writes DescribeProof.FormalsApart

variable {σ : StateSetting} {st T : State σ} {a b : ArrivalAt σ} {v u : SValuation}
  {r root old : String} {d : FormalReads} {ty : σ.Ty} {h : Held} {p : Place}

theorem parameter_root (rooted : st.formalsRooted = true) (formal : st.formal? r = some d)
    (ver : st.rootVer r = some old) : ParameterRoot st d := by
  have all := List.all_eq_true.mp (show st.roots.all _ = true from rooted) (r, old) (mem_of_lookup _ ver)
  dsimp only at all
  rw [formal] at all
  have head := List.all_eq_true.mp (show (d.parameter :: d.params).all _ = true from all)
    d.parameter List.mem_cons_self
  simp only [Bool.and_eq_true] at head
  obtain ⟨name, atRoot⟩ := Option.isSome_iff_exists.mp head.1.1
  exact ⟨⟨name, mem_of_lookup _ atRoot⟩, Option.isNone_iff_eq_none.mp head.1.2⟩

theorem CutPath.held {e : RowEntry} {q : Path} (cut : CutPath e h q p) :
    ∃ z ∈ heldPlaces h, z.covers p = true := by
  cases h with
  | owned => exact False.elim cut
  | ref z =>
    obtain ⟨_, rfl⟩ := cut
    exact ⟨z, List.mem_cons_self, covers_append z q⟩
  | range =>
    obtain ⟨_, _, _, found⟩ := cut
    exact ⟨p, List.mem_of_getElem? found, ov_covers_refl p⟩

variable {α : Type} {body : Body α} {saved : Store} {act : ActId} {alive : String → Prop}

/-- Match the symbolic row to the ownership frame. This comparison
uses the saved argument, even after an assignment to the parameter.
Only non-measure entries can authorize an individual store act. -/
structure CutRows (st : State σ) (a : ArrivalAt σ) (saved : Store) (body : Body α) (act : ActId) : Prop where
  entry : ∀ r d, st.formal? r = some d →
    saved.root? (.binding act (entryName d.parameter)) = a.capture d
  writes : ∀ r d ver ty h, st.formal? r = some d → st.rootVer r = some ver →
    st.tyOf ver = some ty → a.capture d = some h →
    ∀ row ∈ d.writes, row.measured = false → ∃ e ∈ body.row, e.cat = .writes ∧
      e.path.param = d.parameter ∧ CutSelects σ ty h (row.region (frozenIndex st a.entry (a.inputs d) d)) e.path

theorem CutRows.attributed (rows : CutRows st a saved body act) (formal : st.formal? root = some d)
    (cap : a.capture d = some h) (ver : st.rootVer root = some old) (type : st.tyOf old = some ty)
    (attr : attributedWrite st a root p true = true) :
    ∃ e ∈ body.row, e.cat = .writes ∧ e.path.param = d.parameter ∧ UnderEntry saved act e p := by
  refine attributed_under formal cap ver type ?_ attr
  intro region mem plain
  obtain ⟨e, he, cat, name, cut⟩ := rows.writes _ _ _ _ _ formal ver type cap region mem plain
  exact ⟨e, he, cat, name, by rw [name, rows.entry _ _ formal, cap], cut⟩

/-- Only a write through a different parameter needs an actual row
entry on the observed side. For a sole writer this also protects the
empty path, without changing the function's row. -/
def ProtectedCut (row : List RowEntry) (e : RowEntry) : Prop :=
  ∀ f ∈ row, f.cat = .writes → e.path.param ≠ f.path.param → e ∈ row

theorem Edit.separated_of {wk : WriteKind} {c : Option Held}
    (edit : Edit st T a b u wk root p c)
    (laws : StateLaws σ) (well : st.WellFormed = true) (rooted : st.formalsRooted = true)
    (cover : CoversUnder σ st a v) (keeps : KeepsInputs st v u)
    (separate : Separate st a) (rows : CutRows st a saved body act)
    (ne : r ≠ root) (formal : st.formal? r = some d) (ver : st.rootVer r = some old)
    (cap : contentIn (evalAll σ u st) d.capture = some h)
    {e : RowEntry} (name : e.path.param = d.parameter)
    {q : Path} {z : Place} (cut : CutPath e h q z)
    (clear : ∀ f ∈ body.row, f.cat = .writes → e.path.param ≠ f.path.param →
      UnderEntry saved act f p → UnderEntry saved act e z → p.overlaps z = false) : p.overlaps z = false := by
  rw [FollowsProof.evalAll_kept (Extend.wellFormed_iff.mp well) keeps] at cap
  have held := captured laws cover formal ver (parameter_root rooted formal ver) cap
  obtain ⟨o, t, base, path, W⟩ := edit.wrote
  cases dest : st.formal? root with
  | none =>
    have lands := W.lands
    unfold Lands at lands
    rw [show st.projectionOf root = none by simp [State.projectionOf, dest]] at lands
    have under : base.covers p = true := by
      dsimp only at lands
      rw [lands]
      exact covers_append base path
    obtain ⟨slot, inside, above⟩ := cut.held
    have off := separate.beside laws well cover rooted root o (mem_of_lookup _ W.rootVer) dest W.plain base W.place
      (r, old) (mem_of_lookup _ ver) d formal h held slot inside
    exact ov_apart_of_covers off under above
  | some target =>
    obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (root, o) (mem_of_lookup _ W.rootVer)
    dsimp only at agree
    unfold RootAgreement at agree
    rw [dest] at agree
    obtain ⟨value, _, parts⟩ := Iterations.formalParts_of laws agree
    have targetHeld := captured laws cover dest W.rootVer (parameter_root rooted dest W.rootVer) parts.capture
    obtain ⟨f, hf, cat, param, under⟩ := rows.attributed dest targetHeld W.rootVer W.oldTy edit.attributed
    have different : e.path.param ≠ f.path.param := by
      intro same
      have key := separate.named r d ((Iterations.formal?_known well r).symm.trans formal)
      have other := separate.named root target ((Iterations.formal?_known well root).symm.trans dest)
      exact ne (key.trans ((congrArg referentName (name.symm.trans (same.trans param))).trans other.symm))
    exact clear f hf cat different under (cut.under (by rw [name, rows.entry _ _ formal, held]))

theorem Edit.separated {wk : WriteKind} {c : Option Held}
    (edit : Edit st T a b u wk root p c)
    (laws : StateLaws σ) (well : st.WellFormed = true) (rooted : st.formalsRooted = true)
    (cover : CoversUnder σ st a v) (keeps : KeepsInputs st v u)
    (separate : Separate st a) (rows : CutRows st a saved body act)
    (apart : ParameterWritesApart saved body act)
    (ne : r ≠ root) (formal : st.formal? r = some d) (ver : st.rootVer r = some old)
    (cap : contentIn (evalAll σ u st) d.capture = some h)
    {e : RowEntry} (mem : ProtectedCut body.row e) (name : e.path.param = d.parameter)
    {q : Path} {z : Place} (cut : CutPath e h q z) : p.overlaps z = false := by
  exact edit.separated_of laws well rooted cover keeps separate rows ne formal ver cap name cut
    fun f hf cat different => apart f hf cat e (mem f hf cat different) different p z

/-- A local write need not give a value. In particular consuming a
binding has no typing obligation for a referent. -/
theorem Edit.values {wk : WriteKind} {c : Option Held} (edit : Edit st T a b u wk root p c)
    (laws : StateLaws σ) (well : st.WellFormed = true) (rooted : st.formalsRooted = true)
    (cover : CoversUnder σ st a v) (after : CoversUnder σ T b u) (keeps : KeepsInputs st v u)
    (separate : Separate st a) (rows : CutRows st a saved body act)
    (apart : ParameterWritesApart saved body act)
    (before : AtFormals st v (ValueAt σ body.row alive a.store))
    (filled : (st.formal? root).isSome = true → (∃ y, c = some (.owned y)) ∧ (ownedAt a.store p).isSome = true) :
    AtFormals T u (ValueAt σ body.row alive b.store) := by
  refine values_written laws well rooted cover after before keeps edit filled ?_
  intro r d ne formal h cap e mem _ name path z cut
  obtain ⟨ver, _, _, found, _⟩ := before r d formal
  exact edit.separated laws well rooted cover keeps separate rows apart ne formal found cap
    (fun _ _ _ _ => mem) name cut

end Kernel.ReferentVersions
