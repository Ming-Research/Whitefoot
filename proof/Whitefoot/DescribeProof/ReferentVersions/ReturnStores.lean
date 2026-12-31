module

public import Whitefoot.DescribeProof.ReferentVersions.ReturnFields

/-! # Comparing the actual end store with a parameter version (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.CallWrites StateProof.Writes StateProof.Growing DescribeProof

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
  {a b : ArrivalAt σ} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
  {α : Type} {body : Body α} {act : ActId} {known : List (String × FormalReads)}
  {alive : String → Prop} {last : Store}

/-- Only compare a measure when no other write to the same parameter
covers a strict ancestor, and only under the entry that a written region
goes by to what the call wrote. The comparison concerns the actual place
at the end of the call, independently of the supplied version. -/
def MeasuresKeptAtReturn (row : List RowEntry) (st : State σ) (info : CallInfo σ)
    (v : SValuation) (a : ArrivalAt σ) (last : Store) : Prop :=
  ∀ r d z keys, st.formal? r = some d → a.capture d = some (.ref z keys) →
    ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter →
      (∃ i, RowStep.measure i ∈ e.path.steps) → WrittenCut σ st a r d z e.path.steps →
      (∀ other ∈ row, other.cat = .writes → other.path.param = d.parameter →
        other.path.below <+: e.path.below → other.path.below = e.path.below) →
      ∀ p, (r, p) ∈ callPlaces σ st info v a.store → (z.below e.path.below).covers p = true →
        ownedAt a.store p = ownedAt last p

/-- The equality branch uses the end store only at an actual write.
The other places in the two stores need not coincide. -/
theorem RowStart.return_writes (S : RowStart known body act st a) (laws : StateLaws σ)
    (selected : RowsSelected σ st body.row) (formed : info.formedIn st = true)
    (cover : CoversUnder σ st a v) (ret : CallReturned σ st info v a b params result)
    (before : AtFormals st v (ValueAt σ body.row alive a.store))
    (windows : WindowCuts body.row st info v a)
    (endStore : ∀ w ∈ callPlaces σ st info v a.store, b.store.get? w.2 = last.get? w.2)
    (kept : MeasuresKeptAtReturn body.row st info v a last)
    (present : ∀ r d h old new ty, st.formal? r = some d → Tracked body.row alive r d → a.capture d = some h →
      st.rootVer r = some old → st.tyOf old = some ty → (callWritten σ st info).rootVer r = some new →
      contentIn (evalAll σ (v.supply (newInputs st (callWritten σ st info) (rootContent st b)))
        (callWritten σ st info)) new ≠ contentIn (evalAll σ v st) old → ReferentThere σ b.store ty h) :
    ReturnWrites body.row alive st info v a b where
  window := windows
  changed := by
    intro r d h old new ty formal tracked cap root type next changed
    have there := present r d h old new ty formal tracked cap root type next changed
    refine ⟨there, ?_⟩
    intro w ver q path
    obtain ⟨y, actual, ok⟩ := there
    refine S.returned_path laws selected formed cover ret formal cap root type actual ?_ path
    intro mode x written first diff
    have mem : (r, old) ∈ st.roots := mem_of_lookup _ root
    obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (r, old) mem
    unfold RootAgreement at agree
    dsimp only at agree
    rw [formal] at agree
    obtain ⟨saved, _, F⟩ := Iterations.formalParts_of laws agree
    have same := Option.some.inj ((formal_frame cover (call_rooted formed) mem formal F).1.symm.trans cap)
    subst saved
    have single := capture_mode F.held
    rw [mode] at single
    obtain ⟨z, keys, rfl⟩ : ∃ z keys, h = .ref z keys := by
      have held := F.held
      cases h with
      | ref => exact ⟨_, _, rfl⟩
      | range => cases single
      | owned => cases held
    obtain ⟨o, t, c, ho, ht, hc, value⟩ := before.current laws cover formal
    have oldEq := Option.some.inj (ho.symm.trans root)
    subst o
    have tyEq := Option.some.inj (ht.symm.trans type)
    subst t
    have capEq := Option.some.inj (hc.symm.trans F.capture)
    subst c
    rw [ver] at value
    rcases S.field_or_measure laws selected formed cover ret formal cap root type
        (by rw [mode]; rfl) ver value ⟨y, actual, ok⟩ actual written first diff with
      typed | ⟨e, he, write, param, pre, measured, selected, isolated⟩
    · exact typed
    obtain ⟨p, listed, physical, below⟩ := S.written_path laws selected formed cover ret formal cap root type written
    have over : (z.below e.path.below).covers p = true := by
      obtain ⟨tail, eq⟩ := pre
      rw [← eq] at physical
      have atCut : placeOf (.ref z keys) e.path.below = some (z.below e.path.below) := rfl
      rw [Option.some.inj (physical.symm.trans (placeOf_append atCut tail))]
      exact ov_covers_below _ _
    apply False.elim
    apply diff
    have stored := content_placeOf b.store physical
    rw [actual, Option.bind_some] at stored
    exact (show w.at? x = ownedAt a.store p from below.window value.agrees).trans
      ((kept r d z keys formal cap e he write param measured selected isolated p listed over).trans (by
        rw [stored, ownedAt_eq, ownedAt_eq]
        exact congrArg ownedOf (endStore (r, p) listed).symm))

end Kernel.ReferentVersions
