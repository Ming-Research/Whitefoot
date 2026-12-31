module

public import Whitefoot.StateProof.Header.LookupLed

/-! # Preserving the lookup through the header's actual root version [STATE-5]

The index reader stays fixed until the separate renaming step. No
membership of the holder in this loop's summaries is required.
-/

@[expose] public section


namespace Kernel.StateProof.HeaderLookup

open Growing HeaderSummary HeaderArrived HeaderPlaces Iterations NamedPlaces
open DescribeProof.SavedPlaces

variable {σ : StateSetting} {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}
  {a : ArrivalAt σ} {v : SValuation}

/-- Growth is local to the loop whose overlay may add room. -/
def Fits (E : State σ) (h : HeaderInfo) (v : SValuation) (r : String) (ty : σ.Ty) (x : Owned)
    (ds : List Need) : Prop :=
  h.takesPart r = true → ∀ old, E.rootVer r = some old → ∀ o, contentValue (evalAll σ v E) old = some o →
    ∀ d ∈ ds, GrowthFits (roomsAt σ (h.placesOf r) (E.projectionOf r).isSome ty) o x d.path

def Incoming (I : State σ) (v : SValuation) (a : ArrivalAt σ)
    (fits : String → σ.Ty → Owned → List Need → Prop) (t : RefTarget) (g : Held) : Prop :=
  let memo := evalAll σ v I
  ∃ now base ty proj y x ds, I.rootVer t.root = some now ∧ I.tyOf now = some ty ∧
    v.place t.root = some base ∧ ProjectionAt memo I.tyOf (I.projectionOf t.root) proj ∧
    contentValue memo now = some y ∧ rootContent I a t.root = some (.owned x) ∧
    Lookup σ (contentIndex memo) t.path base ty proj g ds y x ∧ fits t.root ty x ds

/-- Keep the same demands, store, base, projection and captured offsets. -/
theorem through_header (laws : StateLaws σ) (wf : E.WellFormed = true) (wi : I.WellFormed = true)
    (formed : h.formedIn E nexts = true) (cover : CoversUnder σ I a v)
    {r now : String} {base : Place} {ty : σ.Ty} {proj : Option (Projection σ)}
    {y x : Owned} {ds : List Need} {g : Held} {idx : String → Option Int} {path : SPath}
    (visit : I = E ∨ (I ∈ nexts ∧ h.keptByNexts E nexts = true ∧ Fits E h v r ty x ds))
    (formal : (I.formal? r).isSome = true) (located : ∃ old, E.rootVer r = some old)
    (last : I.rootVer r = some now) (current : I.tyOf now = some ty) (place : v.place r = some base)
    (parent : ProjectionAt (evalAll σ v I) I.tyOf (I.projectionOf r) proj)
    (finish : contentValue (evalAll σ v I) now = some y) (store : rootContent I a r = some (.owned x))
    (lk : Lookup σ idx path base ty proj g ds y x) :
    let B := headerBases E h
    let S := headerSummaries E h
    let w := h.atArrival E I a v (h.indexValues I v)
    let memo := evalAll σ w S
    ∃ bv z, B.rootVer r = some bv ∧ S.rootVer r = some bv ∧ S.tyOf bv = some ty ∧
      w.place r = some base ∧ ProjectionAt memo S.tyOf (B.projectionOf r) proj ∧
      contentValue memo bv = some z ∧ Lookup σ idx path base ty proj g ds z x := by
  intro B S w memo
  obtain ⟨old, first⟩ := located
  obtain ⟨u, hu⟩ := HeaderInvariants.root_typed (Extend.wellFormed_iff.1 wf) first
  have ok := headerFormed_of formed
  have known : I.known = E.known := by
    rcases visit with rfl | ⟨next, _⟩
    · rfl
    · exact (headerParts_of laws formed).known I next
  have nodes : ∀ n ∈ E.nodes, n ∈ I.nodes := by
    rcases visit with rfl | ⟨next, kept, _⟩
    · exact fun _ hm => hm
    · exact backedge_nodes laws kept next
  have typed : E.tyOf old = some ty := by
    rcases visit with eq | ⟨next, _⟩
    · rw [eq, first] at last
      rw [eq, ← Option.some.inj last] at current
      exact current
    · obtain ⟨ver, hv, ht⟩ := next_types laws formed next r old u first hu
      rw [last] at hv
      rw [← Option.some.inj hv] at ht
      exact hu.trans (ht.symm.trans current)
  rw [formal_known wf wi known] at formal
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 formal
  have outside : r ∉ h.summaries.map (·.1) := by
    intro mem
    obtain ⟨⟨s, ls⟩, hs, he⟩ := List.mem_map.1 mem
    change s = r at he
    subst s
    rw [(ok.typed r ls hs).2] at hd
    cases hd
  obtain ⟨bv, summed, type⟩ := HeaderBinder.summaries_typed laws wf formed first typed
  have baseVer := ((summariesShape ok).others r outside).symm.trans summed
  have inputs : HeaderInputs σ E h a v w := (atArrival_inputs ok _ cover.1 cover.2.1).1
  have ext := headerExtends σ (fun _ _ => false) laws E h nexts wf formed
  have made := Extend.headerBases_made (Extend.wellFormed_iff.1 wf) (Extend.headerOk_of formed)
  have par : ProjectionAt memo S.tyOf (B.projectionOf r) proj := by
    rw [projection_known wf wi known] at parent
    unfold B
    rw [projection_known wf made.wf.wellFormed made.rooted.known]
    cases hp : E.projectionOf r with
    | none => rw [hp] at parent; cases proj <;> exact parent
    | some c =>
      rw [hp] at parent
      obtain ⟨f, hf, _, rfl⟩ := projection_formal hp
      have has := has_of_isVal (wf_known wf (r, f) (known_of_formal hf)).2
      cases proj with
      | none => exact False.elim parent
      | some cap =>
        have val := (FormsProof.content_carried wf ext.2.1 ext.1.1.1 inputs.1 has).trans
          (content_cases v wf wi nodes (.inl has)).symm
        have typ := (tyOf_cases wf ext.2.1 ext.1.1.1 (.inl has)).trans (tyOf_cases wf wi nodes (.inl has)).symm
        exact ⟨val.trans parent.1, typ.trans parent.2⟩
  have placed : w.place r = some base := by rw [inputs.2.2.1, ← cover.2.1]; exact place
  suffices hz : ∃ z, contentValue memo bv = some z ∧ Lookup σ idx path base ty proj g ds z x by
    obtain ⟨z, value, keep⟩ := hz
    exact ⟨bv, z, baseVer, summed, type, placed, par, value, keep⟩
  rcases visit with eq | ⟨next, kept, fits⟩
  · subst I
    rw [first] at last
    have same : old = now := Option.some.inj last
    subst now
    have has := has_of_tyOf typed
    have carried : contentValue memo old = some y := by
      unfold contentValue memo
      rw [FormsProof.content_carried wf ext.2.1 ext.1.1.1 inputs.1 has]
      exact finish
    rcases base_cases laws wf formed inputs first typed baseVer (fun _ => summed) with ⟨rfl, _⟩ | ⟨own, node⟩
    · exact ⟨y, carried, lk⟩
    have mix := version_mix ext.2.1 w node ((tyOf_cases wf ext.2.1 ext.1.1.1 (.inl has)).trans typed)
    change OMix (contentValue memo _) _ (contentValue memo _) at mix
    rw [carried, own, store, ownedOf] at mix
    rcases mix with eq | eq | ⟨_, _, z, hy, hx, hz, m⟩
    · exact ⟨y, eq, lk⟩
    · exact ⟨x, eq, lk.whole⟩
    cases hy
    cases hx
    exact ⟨z, hz, fun e he => (lk.version e he).mixed (lk.store e he) m, lk.store, lk.resolve⟩
  · have unsummed := owned_unsummed laws wf wi formed next cover first typed last current finish
    have away : h.counted.map (·.root) ≠ some r := by
      intro eq
      obtain ⟨b, hb, eq⟩ := Option.map_eq_some_iff.1 eq
      rw [← eq, counter_plain formed hb] at hd
      cases hd
    rcases next_value laws wf wi formed next inputs first typed unsummed away baseVer summed with whole | ⟨part, make⟩
    · rw [store, ownedOf] at whole
      exact ⟨x, whole, lk.whole⟩
    obtain ⟨o, start, keep⟩ := further_lookup laws wf wi formed kept next cover part first last typed finish lk
      (fits part old first)
    exact ⟨_, make o x start store, keep⟩

theorem entering_led (laws : StateLaws σ) (wf : E.WellFormed = true) (formed : h.formedIn E nexts = true)
    (describes : h.describesInput E = true) (cover : CoversUnder σ E a v) (counts : Counted E v a)
    (lookup : LivePlain E v a (Incoming E v a fun _ _ _ _ => True)) : HeaderLed σ E E h v a := by
  apply led_of_resolves laws wf wf formed describes rfl (fun _ ev _ first typed => ⟨ev, first, typed⟩) counts
  intro r x mem known ref p hp valid t one plain formal g hg located
  obtain ⟨now, base, ty, proj, y, u, ds, last, current, place, parent, finish, store, lk, _⟩ :=
    lookup r x mem known ref p hp valid t one plain formal g hg
  obtain ⟨bv, z, hb, _, ht, placed, par, hz, keep⟩ :=
    through_header laws wf wf formed cover (.inl rfl) formal located last current place parent finish store lk
  exact ⟨base, ty, proj, z, placed, by rw [hb]; exact ht, by rw [hb]; exact hz, par, keep.resolve z keep.version⟩

theorem further_led (laws : StateLaws σ) (wf : E.WellFormed = true) (wi : I.WellFormed = true)
    (formed : h.formedIn E nexts = true) (kept : h.keptByNexts E nexts = true)
    (next : I ∈ nexts) (describes : h.describesInput I = true) (cover : CoversUnder σ I a v)
    (counts : Counted I v a) (lookup : LivePlain I v a (Incoming I v a (Fits E h v))) : HeaderLed σ E I h v a := by
  apply led_of_resolves laws wf wi formed describes ((headerParts_of laws formed).known I next)
    (next_types laws formed next) counts
  intro r x mem known ref p hp valid t one plain formal g hg located
  obtain ⟨now, base, ty, proj, y, u, ds, last, current, place, parent, finish, store, lk, fits⟩ :=
    lookup r x mem known ref p hp valid t one plain formal g hg
  obtain ⟨bv, z, hb, _, ht, placed, par, hz, keep⟩ :=
    through_header laws wf wi formed cover (.inr ⟨next, kept, fits⟩) formal located last current place parent finish store lk
  exact ⟨base, ty, proj, z, placed, by rw [hb]; exact ht, by rw [hb]; exact hz, par, keep.resolve z keep.version⟩

#print axioms through_header
#print axioms entering_led
#print axioms further_led

end Kernel.StateProof.HeaderLookup
