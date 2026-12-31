module

public import Whitefoot.DescribeProof.Headers.Stretch
public import Whitefoot.DescribeProof.Headers.Further

/-!
# What a further iteration leaves in the store (part L8, #2265)

Compare both visits with the first entry. The earlier visits already have
`FromFirst`. For the new one, the stretch gives presence at the versions,
and coverage gives it at the corresponding places in the store.
-/

@[expose] public section


namespace Kernel.DescribeProof.Headers

open StateProof StateProof.Iterations StateProof.Growing FormsProof

variable {σ : StateSetting} {E T : State σ} {i : HeaderInfo} {nexts : List (State σ)}
  {a0 a b : ArrivalAt σ} {v0 u v : SValuation} {r : String}

theorem Stay.owned_kept {x y : Option Held} (h : Stay True x y) (replaced : Bool) :
    OwnedKept replaced x y := by
  cases hx : ownedOf x with
  | none => exact .inl (h.2 trivial hx)
  | some o =>
    have present := h.1.symm
    rw [hx] at present
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 present
    exact .inr (.inr ⟨o, p, CallWrites.owned_of_some hx, CallWrites.owned_of_some hp⟩)

theorem owned_reverse {x y : Option Held} {replaced : Bool} (h : OwnedKept replaced x y) :
    OwnedKept replaced y x := by
  rcases h with eq | all | ⟨o, p, hx, hy⟩
  · exact .inl eq.symm
  · exact .inr (.inl all)
  · exact .inr (.inr ⟨p, o, hy, hx⟩)

/-- The formal's capture at entry and the presence of what it observes.
Only the existence of an observation is needed, for any frozen indices. -/
theorem formal_presence (laws : StateLaws σ) (cover : CoversUnder σ T b v) {d : FormalReads}
    (formal : T.formal? r = some d) {ver : String} (mem : (r, ver) ∈ T.roots)
    (parameter : ∃ pv, (d.parameter, pv) ∈ T.roots) (plain : T.formal? d.parameter = none) :
    ∃ c, b.capture d = some c ∧ ((∀ eval, d.regions σ eval false ≠ []) →
      (ownedOf (contentIn (evalAll σ v T) ver)).isSome = (captureContents b.store c).isSome) := by
  obtain ⟨p, _, agree⟩ := cover.2.2.2.1 (r, ver) mem
  unfold RootAgreement at agree
  dsimp only at agree
  rw [formal] at agree
  obtain ⟨c, ty, H⟩ := formalParts_of laws agree
  obtain ⟨pv, pm⟩ := parameter
  have cap := entry_held cover pm plain (has_of_content H.parameter)
  refine ⟨c, cap.symm.trans H.parameter, fun sees => ?_⟩
  rw [← Writes.contentValue_eq]
  by_cases range : ∃ base es ks, c = .range base es ks
  · obtain ⟨base, es, ks, eq⟩ := range
    obtain ⟨_, held, _⟩ := H.count base es ks eq
    rw [held, eq]
    rfl
  · exact (H.plain (fun base es ks eq => range ⟨base, es, ks, eq⟩) (CallWrites.observed_some (sees _))).1

/-- Presence at the versions suffices for the store comparison. -/
theorem unwritten_of_versions (laws : StateLaws σ) (wf : E.WellFormed = true)
    (parts : HeaderParts E i nexts) (shares : SharesRoots E T) (F : FromFirst E i a0 v0 a u)
    (cover : CoversUnder σ T b v) (place : ∀ r, i.hasRoot E r → b.place r = a.place r)
    (entry : b.entry = a.entry) (constants : ConstantsKept σ.toRelSetting a.store b.store)
    (versions : ∀ r old now, i.replacesBinding r = false → E.rootVer r = some old → T.rootVer r = some now →
      ∀ plain, Visible E a r plain → Stay plain (contentIn (evalAll σ v0 E) old) (contentIn (evalAll σ v T) now)) :
    UnwrittenKept σ E i a b := by
  refine ⟨place, entry, constants, ?_⟩
  rintro ⟨r, ver⟩ mem p atP
  dsimp only at atP ⊢
  have start : a0.place r = some p := (F.place r ⟨ver, mem⟩).symm.trans atP
  have finish : b.place r = some p := (place r (.inl ⟨ver, mem⟩)).trans atP
  obtain ⟨old, first⟩ := version_there mem
  obtain ⟨_, tm, _⟩ := shares.roots _ mem
  obtain ⟨now, last⟩ := version_there tm
  have same : ∀ x, T.formal? x = E.formal? x := fun x => by
    rw [formal?_known shares.wf, shares.known, ← formal?_known wf]
  cases formal : E.formal? r with
  | none =>
    cases spared : i.replacesBinding r with
    | true => exact .inr (.inl rfl)
    | false =>
      have alone := (Bool.or_eq_false_iff.1 spared).2
      have stay := versions r old now spared first last True (by intro d found; rw [formal] at found; cases found)
      obtain ⟨x, hx, one⟩ := F.covers.2.2.2.1 (r, old) (mem_of_lookup _ first)
      obtain ⟨y, hy, two⟩ := cover.2.2.2.1 (r, now) (mem_of_lookup _ last)
      have eq1 := Option.some.inj (start.symm.trans hx)
      have eq2 := Option.some.inj (finish.symm.trans hy)
      subst x y
      unfold RootAgreement at one two
      dsimp only at one two
      rw [formal] at one
      rw [same, formal] at two
      rw [← one.1, ← two.1] at stay
      have kept := (owned_reverse (F.owned _ mem alone formal p start)).trans (stay.owned_kept (i.replacesBinding r))
      rw [spared] at kept
      exact kept
  | some d =>
    have known := known_of_formal formal
    obtain ⟨⟨pv, pm⟩, plain, _⟩ := parts.params _ known d.parameter List.mem_cons_self
    obtain ⟨pv', pm', _⟩ := shares.roots _ pm
    obtain ⟨c, cap, before⟩ := formal_presence laws F.covers formal (mem_of_lookup _ first) ⟨pv, pm⟩ plain
    have atA : a.capture d = some c := (capture_of_places (F.place _ ⟨pv, pm⟩) F.entry).trans cap
    obtain ⟨ty, type⟩ := tyOf_of_has (has_of_isVer ((Extend.wellFormed_iff.1 wf).rootsVer _ mem))
    refine ⟨c, ty, atA, type, ?_⟩
    cases spared : i.replacesBinding r with
    | true => exact .inr (.inl rfl)
    | false =>
      by_cases sees : ∀ eval, d.regions σ eval false ≠ []
      · obtain ⟨c', cap', after⟩ := formal_presence laws cover ((same r).trans formal) (mem_of_lookup _ last)
          ⟨pv', pm'⟩ ((same _).trans plain)
        have eq := Option.some.inj (cap'.symm.trans
          ((capture_of_places (place _ (.inl ⟨pv, pm⟩)) entry).trans atA))
        subst c'
        have stay := versions r old now spared first last False (by
          intro d' found
          rw [formal] at found
          cases found
          exact ⟨id, sees _⟩)
        have initial := (before sees).symm.trans (stay.1.trans (after sees))
        rcases F.formal _ mem (Bool.or_eq_false_iff.1 spared).2 d formal p ty c start type cap with kept | all | none_
        · exact .inl (kept.symm.trans initial)
        · exact absurd all (Bool.eq_false_iff.1 spared)
        · exact absurd none_ (CallWrites.observed_some (sees _))
      · refine .inr (.inr ?_)
        obtain ⟨eval, empty⟩ := Classical.not_forall.mp sees
        have nil := Classical.byContradiction empty
        unfold observedEach
        dsimp only
        apply List.map_eq_nil_iff.2
        simpa only [FormalReads.regions, List.append_eq_nil_iff, List.map_eq_nil_iff] using nil

end Kernel.DescribeProof.Headers
