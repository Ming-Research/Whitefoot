module

public import Whitefoot.DescribeProof.LedAlike
public import Whitefoot.DescribeProof.Returns.FormalWrites
public import Whitefoot.DescribeProof.Returns.Projected

/-! # Whole writes from argument evidence alone

A host can use these adapters before constructing the ordered write list.
The range case obtains its ordinals from the argument's own capture. -/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.CallWrites ReferentVersions

variable {σ : StateSetting} {st : State σ} {v : SValuation} {a : ArrivalAt σ}
  {x : String × RowRegion} {t : RefTarget} {arg : Held} {ty : σ.Ty}
  {mode : Option RangeMode} {p : Place} {actual : Owned}

/-- A plain target below an ordinary root follows typed parts, even
when there are no locations from which to read unmappedness. -/
theorem plain_unmapped {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    {t : RefTarget} {ty : σ.Ty} {q : Place} {ks : List Place} {actual : Owned}
    (laws : StateLaws σ) (cover : CoversUnder σ st a v) (ordinary : st.formal? t.root = none)
    (plain : t.capture = .plain) (target : targetAt σ st v a.store t (.ref q ks) ty = true)
    (here : ownedAt a.store q = some actual) (steps : t.path ≠ [])
    (p : Place) (w : Owned) (r : Path) (hp : v.place t.root = some p) (stored : ownedAt a.store p = some w)
    (place : q = ⟨p.root, p.path ++ r⟩) : w.unmapped r = true := by
  obtain ⟨_, _, _, _, _, _, base, _, _, value, eq, walk, _, _, typed⟩ :=
    plain_walk cover ordinary plain target here
  cases Option.some.inj (base.symm.trans hp)
  cases Option.some.inj (value.symm.trans stored)
  cases List.append_cancel_left (congrArg Place.path (eq.symm.trans place))
  exact partAt_unmapped (LedAlike.walk_inside laws typed steps walk)

private theorem whole_range_places {base : RunBase} {es ks : List Place} {s : Store}
    (typed : captureTyped σ ty mode s p (.range base es ks) = true) (idx : String → Option Int) :
    ∃ ps, RowRegion.places σ { path := [] } idx ty (.range base es ks) (some (projectRange s es)) = some ps ∧
      ∀ z ∈ ps, ∃ (i : Nat) (q : Place) (tail : Path), es[i]? = some q ∧ z = q.below tail ∧
        StateProof.CallWrites.Takes (projectRange s es) (projectRange s es) (i :: tail) := by
  have elements : ElementsHeld σ s ty es := by
    rw [captureTyped, Bool.and_eq_true] at typed
    obtain ⟨el, elem, all⟩ := (Option.any_eq_true _ _).mp typed.2
    refine ⟨el, elem, fun q mem => ?_⟩
    exact (Option.any_eq_true _ _).mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all q mem)).2
  exact ProjectedRow.places (row := { path := [] }) (idx := idx) (range_whole elements) base ks

theorem whole_ordinary (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    (whole : x.2 = { path := [] }) (ordinary : st.formal? t.root = none)
    (target : targetAt σ st v a.store t arg ty = true)
    (held : contentIn (evalAll σ v st) (st.rangeSource t.root x.1).ref = some arg)
    (typed : captureTyped σ ty mode a.store p arg = true)
    (here : captureContents a.store arg = some actual)
    (locs : t.capture ≠ .plain ∨ (∃ b es ks, arg = .range b es ks) →
      ∀ q ∈ heldPlaces arg, (st.writeSource (st.locationsOf t) t.root x.1).locs ≠ [])
    (within : (st.writeSource (st.locationsOf t) t.root x.1).locs ≠ [] → heldWithin σ st v t x.1 = true) :
    ResolveParts st v a.store x t arg ty actual := by
  cases arg with
  | owned => cases typed
  | ref q ks =>
    unfold ResolveParts
    rw [ordinary]
    by_cases plain : t.capture = .plain
    · rw [plain]
      exact ⟨fun _ => plain_unmapped laws cover ordinary plain target here, within, fun ne => (ne whole).elim⟩
    have named := locs (.inl plain) q List.mem_cons_self
    have parts := WriteParts.ref_ordinary (x := x) (ps := [q]) (ty := ty) cover ordinary held here
      (by rw [whole]; exact whole_places _ typed here) named (within named) (by
        intro z hz
        obtain rfl := List.mem_singleton.mp hz
        exact ⟨[], by simp, Takes.whole _ _⟩)
    cases cap : t.capture
    case plain => exact (plain cap).elim
    all_goals exact parts
  | range base es ks =>
    change some (projectRange a.store es) = some actual at here
    cases Option.some.inj here
    have named := locs (.inr ⟨base, es, ks, rfl⟩)
    obtain ⟨ps, places, below⟩ := whole_range_places typed (fun _ => none)
    exact WriteParts.range_guarded (x := x) (ps := ps) cover ordinary held target typed
      (by rw [whole]; exact places) named within below

/-- A formal root needs the caller's comparison at the argument valuation.
For an empty range only tracking remains of the cut obligations. -/
theorem whole_formal {rows : List RowEntry} {alive : String → Prop} {d : FormalReads}
    {rootTy : σ.Ty} {h : Held} {ver : String} {b : Place} {entry : Store} {stored : Owned}
    (laws : StateLaws σ) (whole : x.2 = { path := [] })
    (formal : st.formal? t.root = some d) (root : st.rootVer t.root = some ver)
    (loc : v.place t.root = some b) (cap : contentIn (evalAll σ v st) d.capture = some h)
    (original : captureTyped σ rootTy d.mode entry b h = true)
    (contents : captureContents a.store h = some stored)
    (value : ValueAt σ rows alive a.store t.root d rootTy h (contentValue (evalAll σ v st) ver))
    (tracked : d.mode.isSome = true ∨ Tracked rows alive t.root d)
    (held : contentIn (evalAll σ v st) (st.rangeSource t.root x.1).ref = some arg)
    (typed : captureTyped σ ty mode a.store p arg = true)
    (here : captureContents a.store arg = some actual)
    (locs : ∀ q ∈ heldPlaces arg, (st.writeSource (st.locationsOf t) t.root x.1).locs ≠ [])
    (within : (st.writeSource (st.locationsOf t) t.root x.1).locs ≠ [] → heldWithin σ st v t x.1 = true)
    (cuts : ∀ q ∈ heldPlaces arg, ∃ r, BelowCut rows d h q r) :
    ResolveParts st v a.store x t arg ty actual := by
  unfold ResolveParts
  rw [formal]
  cases arg with
  | owned => cases typed
  | ref q ks =>
    obtain ⟨r, cut⟩ := cuts q List.mem_cons_self
    have placed : placeOf h r = some q := by
      obtain ⟨_, _, _, _, _, _, tail, path, rfl, rfl⟩ := cut
      exact placeOf_append path.place tail
    have argTyped : captureTyped σ ty none a.store q (.ref q ks) = true := by
      simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at typed
      obtain ⟨⟨_, rfl⟩, okTy⟩ := typed
      simpa [captureTyped] using okTy
    refine value.ref_write_parts (x := x) (ps := [q]) laws formal root loc cap original
      placed here contents held (locs q List.mem_cons_self) argTyped within ?_ ?_ ?_
    · intro z hz
      obtain rfl := List.mem_singleton.mp hz
      exact ⟨[], by simp [Place.below], Takes.whole _ _⟩
    · rw [whole]
      exact whole_places _ typed here
    · exact Or.inl ⟨[], .stop, by simpa [Place.below] using cut⟩
  | range base es ks =>
    change some (projectRange a.store es) = some actual at here
    cases Option.some.inj here
    obtain ⟨ps, places, below⟩ := whole_range_places typed (fun _ => none)
    exact value.range_write_parts (x := x) (ps := ps) tracked formal root loc cap original
      contents held locs typed within (by rw [whole]; exact places) below cuts

end Kernel.DescribeProof.Returns
