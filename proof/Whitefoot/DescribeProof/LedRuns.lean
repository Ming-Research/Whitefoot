import Whitefoot.DescribeProof.LedReads

/-!
# Paths below a captured run (part L8, #2191)

The two stores of a path proof are the version and the store at the read.
A slot is a part even when vacant. Only a continued path needs the
version's element, and only at the selected offset. The existence of
the physical root comes from the prefix of the running row.
-/

namespace Kernel
namespace LedAlike

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend StateProof.Bounds

variable {σ : StateSetting}

/-- Restrict the direct-use condition to a prefix of the act's path. -/
theorem projected_prefix {st : State σ} {v : SValuation} {a : ArrivalAt σ}
    {later : List (Act σ)} {act : Act σ} {root i ver : String} {rest tail : SPath} {d : FormalReads}
    {V : Owned} (holds : ProjectedElementsHeld σ st v a later) (mem : act ∈ later)
    (place : act.place? = some ⟨.root root, (.index i :: rest) ++ tail⟩)
    (formal : st.formal? root = some d) (mode : d.mode.isSome = true) (valid : formalValid st a root = true)
    (at_ : st.rootVer root = some ver) (value : contentValue (evalAll σ v st) ver = some V) :
    ∀ b es ks, a.capture d = some (.range b es ks) →
      ∀ z q, contentIndex (evalAll σ v st) (st.canon i) = some z → 0 ≤ z → es[z.toNat]? = some q →
        rest ≠ [] → (V.at? [z.toNat]).isSome = true := by
  intro b es ks cap z q offset nonneg selected more
  have steps : rest ++ tail ≠ [] := fun h => more (List.append_eq_nil_iff.1 h).1
  exact holds act mem root i (rest ++ tail) place steps d formal mode valid b es ks cap
    z q offset nonneg selected ver V at_ value

theorem root_of_owned {S : Store} {p : Place} {X : Owned}
    (live : ∀ r, (S.root? r).isSome = true → S.rootExists r = true)
    (held : ownedAt S p = some X) : S.rootExists p.root = true := by
  obtain ⟨r, path⟩ := p
  obtain ⟨v, get, _⟩ := rel_get?_owned (ownedAt_get held)
  exact live r (Option.isSome_iff_exists.2 ⟨.owned v, get⟩)

/-- The two selections after resolving the capture and the version.
The premise about the walks is used only below a selected element. -/
theorem run_selection (laws : StateLaws σ) {S : Store} {idx : String → Option Int}
    {src : RangeSource} {ref : String} {base : Option Place} {b : RunBase} {es ks : List Place}
    {refTy : Option σ.Ty} {ty el : σ.Ty} {V : Owned} {i : String} {rest : SPath}
    (projection : src.projection = some ref) (apart : placesApart es = true)
    (refers : refTy.bind σ.referent = some ty) (element : σ.element ty = some el)
    (count : V.partCount = es.length) (store : ElementsHeld σ S ty es)
    (live : ∀ r, (S.root? r).isSome = true → S.rootExists r = true)
    (below : ∀ z p, idx i = some z → 0 ≤ z → es[z.toNat]? = some p → rest ≠ [] →
      ∀ X, ownedAt S p = some X → σ.typed X el = true →
        ∃ W, V.at? [z.toNat] = some W ∧ σ.typed W el = true ∧
          walkPath σ idx W el rest = walkPath σ idx X el rest) :
    let parent := Held.range b es ks
    ((src.address σ idx base (some parent) (some parent) refTy (some V) (.index i :: rest)).bind
      fun a => if V.partAt a.2 then some a else none).map Prod.fst =
        (selectedPlace σ S idx ty parent (.index i :: rest)).filter S.placeExists := by
  dsimp only
  cases hz : idx i with
  | none => simp [RangeSource.address, RangeSource.elementAddress, selectedPlace, hz]
  | some z =>
    by_cases nonneg : 0 ≤ z
    · cases picked : es[z.toNat]? with
      | none =>
        simp [RangeSource.address, RangeSource.elementAddress, selectedPlace, hz, nonneg, guard,
          derefStep, picked, element]
      | some p =>
        obtain ⟨_, el', held⟩ := store
        rw [element] at el'
        cases el'
        obtain ⟨X, actual, typed⟩ := held p (List.mem_of_getElem? picked)
        have fitsX := typed_of_typedHeld typed
        have root := root_of_owned live actual
        have loc := versionPath_projected projection base (b := b) (ks := ks) apart picked
        have room : z.toNat < V.partCount := by
          rw [count]
          exact (List.getElem?_eq_some_iff.1 picked).1
        have inside : V.partAt [z.toNat] = true := by
          cases V <;> first | rfl | exact absurd room (Nat.not_lt_zero _)
        cases rest with
        | nil =>
          have slot := setAt_lt room none
          have present := (rel_placeExists_of_root root (ownedAt_get actual)).1
          simp [RangeSource.address, RangeSource.elementAddress, selectedPlace, hz, nonneg, guard,
            derefStep, picked, loc, refers, element, slot, inside, Option.filter, present]
        | cons s tail =>
          obtain ⟨W, first, fitsW, alike⟩ := below z p hz nonneg picked (by simp) X actual fitsX
          cases walk : walkPath σ idx X el (s :: tail) with
          | none =>
            have missing := alike.trans walk
            simp [RangeSource.address, RangeSource.elementAddress, selectedPlace, hz, nonneg, guard,
              derefStep, picked, loc, refers, element, first, actual, missing, walk]
          | some pair =>
            obtain ⟨q, t⟩ := pair
            have walked := alike.trans walk
            have inside := FormsProof.partAt_below first (partAt_unmapped inside) (walk_inside laws fitsW (by simp) walked)
              (Writes.walk_ne_nil (by simp) walked)
            obtain ⟨u, here, _⟩ := walk_present laws fitsX walk
            have found : ownedAt S ⟨p.root, p.path ++ q⟩ = some u := by
              rw [ownedAt_suffix, actual, Option.bind_some, here]
            have present := (rel_placeExists_of_root (p := ⟨p.root, p.path ++ q⟩) root (ownedAt_get found)).1
            have address := address_of (σ := σ) (b := b) (ks := ks) hz nonneg picked loc refers element
              (by simp) first walked
            rw [List.singleton_append] at inside address
            simp [address, inside, selectedPlace, hz, nonneg, guard, derefStep, picked, element,
              actual, walk, Option.filter, present]
    · simp [RangeSource.address, RangeSource.elementAddress, selectedPlace, hz, nonneg, guard, option_failure]

/-- A prefix starting at a range parameter. The store and version types
are needed for the suffix, while the count follows from agreement even
when the row names no element. -/
theorem projected_path (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true)
    {v : SValuation} {a : ArrivalAt σ} {root ver i : String} {p : Place} {d : FormalReads}
    {ty : σ.Ty} {V : Owned} {rest : SPath}
    (agrees : RootAgreement st (evalAll σ v st) a.entry a.store root ver p)
    (formal : st.formal? root = some d) (mode : d.mode.isSome = true)
    (placed : v.place root = some p) (at_ : st.rootVer root = some ver) (typed : st.tyOf ver = some ty)
    (value : contentValue (evalAll σ v st) ver = some V) (based : ReadBase σ ty (some V) true)
    (capture : a.capture d = contentIn (evalAll σ v st) d.capture)
    (there : ∀ h, a.capture d = some h → ReferentThere σ a.store ty h)
    (live : ∀ r, (a.store.root? r).isSome = true → a.store.rootExists r = true)
    (present : ∀ b es ks, a.capture d = some (.range b es ks) →
      ∀ z q, contentIndex (evalAll σ v st) (st.canon i) = some z → 0 ≤ z → es[z.toNat]? = some q →
        rest ≠ [] → (V.at? [z.toNat]).isSome = true)
    (below : ∀ b es ks, a.capture d = some (.range b es ks) →
      ∀ z q, contentIndex (evalAll σ v st) (st.canon i) = some z → 0 ≤ z → es[z.toNat]? = some q →
      rest ≠ [] → ∀ el W X, σ.element ty = some el → V.at? [z.toNat] = some W → ownedAt a.store q = some X →
        σ.typed W el = true → σ.typed X el = true →
        walkPath σ (contentIndex (evalAll σ v st)) W el (rest.canonical st.canon) =
          walkPath σ (contentIndex (evalAll σ v st)) X el (rest.canonical st.canon)) :
    placeUnder σ st v root (.index i :: rest) =
      (formalPlace σ st v a root (.index i :: rest)).filter a.store.placeExists := by
  have projection : st.projectionOf root = some d.capture := by
    rw [projection_of_formal formal, ite_eq_left mode]
  obtain ⟨has_, refers⟩ := formal_base laws well agrees projection typed
  have holds := versionOf_of_agreement laws agrees
  obtain ⟨keyed, es, ks, el, _, saved, _, element, _, _⟩ :=
    versionOf_projected holds formal mode typed
  have actual := capture.trans saved
  have apart := versionOf_apart holds formal saved
  have count : V.partCount = es.length := by
    unfold VersionOf at holds
    rw [formal] at holds
    obtain ⟨_, _, cap, _, _, counted⟩ := holds
    rw [saved] at cap
    cases cap
    rw [ite_eq_right Bool.false_ne_true] at counted
    obtain ⟨_, eq, len⟩ := counted.2.2.1 _ _ _ rfl
    rw [value] at eq
    cases eq
    exact len
  obtain ⟨_, _, _, _, store⟩ := there _ actual
  have source : st.rangeSource root d.capture = ⟨root, d.capture, some d.capture, []⟩ := by
    unfold State.rangeSource
    rw [projection, canon_of_has well has_]
  unfold placeUnder placeAtPath formalPlace
  rw [placed, at_, formal]
  simp only [projection, source, rangeAddress, at_, Option.bind_eq_bind, Option.bind_some, value, saved,
    Option.any_some, typed, actual]
  apply run_selection (src := ⟨root, d.capture, some d.capture, []⟩) (ref := d.capture)
    (i := st.canon i) (rest := rest.canonical st.canon) laws rfl apart refers element count store live
  intro z q offset nonneg picked more X held fitsX
  have steps : rest ≠ [] := by
    intro empty
    subst rest
    exact more rfl
  obtain ⟨W, first⟩ := Option.isSome_iff_exists.1 (present _ _ _ actual z q offset nonneg picked steps)
  obtain ⟨_, _, same, eq, fits⟩ := based
  rw [element] at same
  cases same
  cases eq
  have fitsW := fits _ W first
  exact ⟨W, first, fitsW, below _ _ _ actual z q offset nonneg picked steps el W X element first held fitsW fitsX⟩

end LedAlike
end Kernel
