import Whitefoot.DescribeProof.SavedPlaces.Backedge

/-!
# Bringing an input witness to a further iteration [STATE-5]

The target root is present on entry by formation of the selected
location. If there is a held place, the input version of that root
contains an owned value. In particular the root cannot itself be
one of the reference bindings summarized by the header.
-/

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.HeaderSummary StateProof.HeaderArrived
open StateProof.HeaderPlaces StateProof.Iterations StateProof.SavedInput

variable {σ : StateSetting} {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}
  {a : ArrivalAt σ} {v w : SValuation} {r old now : String} {ty : σ.Ty}

theorem next_types (laws : StateLaws σ) (formed : h.formedIn E nexts = true) (next : I ∈ nexts)
    (r old : String) (ty : σ.Ty) (first : E.rootVer r = some old) (typed : E.tyOf old = some ty) :
    ∃ now, I.rootVer r = some now ∧ I.tyOf now = some ty := by
  obtain ⟨ver, t, u, last, before, after, same⟩ :=
    (headerFormed_of formed).incoming I next r old (mem_of_lookup _ first)
  have eq := Option.some.inj (typed.symm.trans before)
  exact ⟨ver, last, by rw [eq, laws.same_ty _ _ same]; exact after⟩

theorem owned_unsummed (laws : StateLaws σ) (wf : E.WellFormed = true) (wi : I.WellFormed = true)
    (formed : h.formedIn E nexts = true) (next : I ∈ nexts) (cover : CoversUnder σ I a v)
    (first : E.rootVer r = some old) (typed : E.tyOf old = some ty)
    (last : I.rootVer r = some now) (current : I.tyOf now = some ty)
    {x : Owned} (value : contentValue (evalAll σ v I) now = some x) :
    h.summaries.any (·.1 == r) = false := by
  refine List.any_eq_false.2 ?_
  rintro ⟨s, ls⟩ mem eq
  have same : s = r := beq_iff_eq.1 eq
  subst s
  have ok := headerFormed_of formed
  have formal := (formal_known wf wi ((headerParts_of laws formed).known I next) r).trans (ok.typed r ls mem).2
  obtain ⟨p, _, actual, check⟩ := HeaderBinder.plain_agrees cover formal last
  rw [Writes.contentValue_eq] at value
  have ref := ok.referent r ls mem
  rw [HeaderBinder.type_of_version (Extend.wellFormed_iff.1 wf) first typed, Option.bind_some] at ref
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 ref
  exact reference_not_owned laws hu (check _ _ (actual.trans (CallWrites.owned_of_some value)) current)

/-- A partial write may leave the version node unchanged when the
write list is empty. Both forms compute the same overlay. -/
theorem next_value (laws : StateLaws σ) (wf : E.WellFormed = true) (wi : I.WellFormed = true)
    (formed : h.formedIn E nexts = true) (next : I ∈ nexts) (inputs : HeaderInputs σ E h a v w)
    (first : E.rootVer r = some old) (typed : E.tyOf old = some ty)
    (unsummed : h.summaries.any (·.1 == r) = false) (uncounted : h.counted.map (·.root) ≠ some r)
    {bv : String} (base : (headerBases E h).rootVer r = some bv)
    (summed : (headerSummaries E h).rootVer r = some bv) :
    let z := contentValue (evalAll σ w (headerSummaries E h)) bv
    z = ownedOf (rootContent I a r) ∨
      (h.takesPart r = true ∧ ∀ o x, contentValue (evalAll σ v E) old = some o →
        rootContent I a r = some (.owned x) →
        z = some (headerOverlay σ (E.projectionOf r).isSome o x ty (h.placesOf r))) := by
  have ext := headerExtends σ (fun _ _ => false) laws E h nexts wf formed
  have ws := ext.2.1
  have sub := ext.1.1.1
  have has := has_of_tyOf typed
  have oldType := (tyOf_cases wf ws sub (.inl has)).trans typed
  have agree : rootContent I a r = rootContent E a r := by
    unfold rootContent
    rw [formal_known wf wi ((headerParts_of laws formed).known I next)]
  have cases_ := base_cases laws wf formed inputs first typed base (fun _ => summed)
  dsimp only
  cases whole : (h.placesOf r).any ChangedPlace.whole with
  | true =>
    left
    rcases cases_ with ⟨_, alt⟩ | ⟨own, node⟩
    · rw [alt.resolve_left (by simp [unsummed])] at whole
      cases whole
    · rw [Writes.contentValue_eq, header_own ws w node whole, own, agree]
  | false =>
    right
    refine ⟨?_, fun o x start held => ?_⟩
    · unfold HeaderInfo.takesPart
      rw [unsummed, bne_iff_ne.2 uncounted]
      simp only [Bool.not_false, Bool.true_and, Bool.not_eq_true', List.any_eq_false]
      intro c hc both
      obtain ⟨eq, all⟩ := Bool.and_eq_true_iff.1 both
      exact List.any_eq_false.1 whole c.2 (List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hc, eq⟩, rfl⟩) all
    · have carried : contentValue (evalAll σ w (headerSummaries E h)) old = some o := by
        unfold contentValue at start ⊢
        rw [FormsProof.content_carried wf ws sub inputs.1 has]
        exact start
      apply partial_value ws oldType carried whole
      rcases cases_ with ⟨same, alt⟩ | ⟨own, node⟩
      · exact .inl ⟨same, alt.resolve_left (by simp [unsummed])⟩
      · exact .inr ⟨node, own.trans (agree.symm.trans held)⟩

/-- A counted binding is an ordinary root. It cannot be one of
the parameter referents, even in the input of a later iteration. -/
theorem counter_plain (formed : h.formedIn E nexts = true) {b : Counted} (hb : h.counted = some b) :
    E.formal? b.root = none := by
  cases hf : E.formal? b.root with
  | none => rfl
  | some d =>
    exact ((Extend.headerOk_of formed).binder b hb (b.root, d) (known_of_formal hf) rfl).elim

/-- Only a formal with a nonempty row and a listed measure can
require agreement of slot kinds and tags at a growth. -/
def GrowthAt (E I : State σ) (h : HeaderInfo) (a : ArrivalAt σ) (v : SValuation) : Prop :=
  ∀ r old ty, E.rootVer r = some old → E.tyOf old = some ty → h.takesPart r = true →
    ∀ d, I.formal? r = some d → d.rows ≠ [] → (∃ c ∈ h.placesOf r, c.word ≠ none) →
    ∀ x g, NamedReference I v a x r g (I.allLocations x) → ∀ p ∈ heldPlaces g, ∀ q,
    RangeSource.versionPath ⟨r, "", E.projectionOf r, []⟩ (v.place r)
      ((E.projectionOf r).bind (contentIn (evalAll σ v I))) p = some q →
    ∀ o u, contentValue (evalAll σ v E) old = some o → rootContent I a r = some (.owned u) →
      NamedPlaces.GrowthFits (namedAt σ (h.placesOf r) (E.projectionOf r).isSome ty)
        (roomsAt σ (h.placesOf r) (E.projectionOf r).isSome ty) o u q

theorem named_base (laws : StateLaws σ) (wf : E.WellFormed = true) (wi : I.WellFormed = true)
    (formed : h.formedIn E nexts = true) (next : I ∈ nexts) (cover : CoversUnder σ I a v)
    {root x ev bv : String} {g : Held} {locs : List HeaderLoc} {p : Place}
    (first : E.rootVer root = some ev) (typed : E.tyOf ev = some ty)
    (summed : (headerSummaries E h).rootVer root = some bv)
    (ref : NamedReference I v a x root g locs) (hp : p ∈ heldPlaces g) :
    h.summaries.any (·.1 == root) = false ∧ (headerBases E h).rootVer root = some bv := by
  obtain ⟨now, last, current⟩ := next_types laws formed next root ev ty first typed
  obtain ⟨ver, at_, named⟩ := ref
  have eq : ver = now := Option.some.inj (at_.symm.trans last)
  subst ver
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, all⟩ := named p hp
  obtain ⟨u, value, _⟩ := all _ List.mem_cons_self
  have unsummed := owned_unsummed laws wf wi formed next cover first typed last current value
  have outside : root ∉ h.summaries.map (·.1) := by
    intro mem
    obtain ⟨z, hz, he⟩ := List.mem_map.1 mem
    exact List.any_eq_false.1 unsummed z hz (beq_iff_eq.2 he)
  exact ⟨unsummed, ((summariesShape (headerFormed_of formed)).others root outside).symm.trans summed⟩

/-- Only the ordinary case changes when using this comparison for
a previously covered header. Its version is then supplied by coverage.
A formal uses the same comparison on both kinds of visit. -/
theorem next_named (laws : StateLaws σ) (wf : E.WellFormed = true) (wi : I.WellFormed = true)
    (formed : h.formedIn E nexts = true) (kept : h.keptByNexts E nexts = true) (next : I ∈ nexts)
    (cover : CoversUnder σ I a v) (inputs : HeaderInputs σ E h a v w) (growth : GrowthAt E I h a v)
    {root x ev : String} {g : Held} {locs : List HeaderLoc} {z : Option Owned}
    (first : E.rootVer root = some ev) (subset : locs ⊆ I.allLocations x)
    (ref : NamedReference I v a x root g locs)
    (ordinary : ∀ bv, (headerSummaries E h).rootVer root = some bv → E.formal? root = none →
      h.summaries.any (·.1 == root) = false → z = ownedOf (rootContent I a root))
    (shared : ∀ bv, (headerSummaries E h).rootVer root = some bv → (E.formal? root).isSome = true →
      z = contentValue (evalAll σ w (headerSummaries E h)) bv) :
    NamesHeld σ locs root (I.projectionOf root) (v.place root)
      ((I.projectionOf root).bind (contentIn (evalAll σ v I))) ((E.rootVer root).bind E.tyOf)
      (I.tyOf x) g [z, ownedOf (rootContent I a root)] := by
  by_cases has : ∃ p, p ∈ heldPlaces g
  case neg => exact fun p hp => (has ⟨p, hp⟩).elim
  obtain ⟨p, hp⟩ := has
  obtain ⟨ty, typed⟩ := HeaderInvariants.root_typed (Extend.wellFormed_iff.1 wf) first
  obtain ⟨bv, summed, _⟩ := HeaderBinder.summaries_typed laws wf formed first typed
  obtain ⟨unsummed, base⟩ := named_base laws wf wi formed next cover first typed summed ref hp
  obtain ⟨now, last, current⟩ := next_types laws formed next root ev ty first typed
  obtain ⟨ver, at_, named⟩ := ref
  have eq : ver = now := Option.some.inj (at_.symm.trans last)
  subst ver
  have ip := projection_known wf wi ((headerParts_of laws formed).known I next) root
  have original : NamedReference I v a x root g (I.allLocations x) :=
    ⟨now, last, named.weaken subset (fun _ hm => hm)⟩
  rw [ip, current] at named
  rw [ip, first, Option.bind_some, typed]
  cases formal : E.formal? root with
  | none =>
    rw [ordinary bv summed formal unsummed]
    exact named.weaken (fun _ hm => hm) (by simp)
  | some d =>
    rw [shared bv summed (by rw [formal]; rfl)]
    have away : h.counted.map (·.root) ≠ some root := by
      intro eq
      obtain ⟨b, hb, eq⟩ := Option.map_eq_some_iff.1 eq
      rw [← eq, counter_plain formed hb] at formal
      cases formal
    rcases next_value laws wf wi formed next inputs first typed unsummed away base summed with whole | ⟨part, made⟩
    · rw [whole]
      exact named.weaken (fun _ hm => hm) (by simp)
    have hd := (formal_known wf wi ((headerParts_of laws formed).known I next) root).trans formal
    refine partial_held laws wf wi formed kept next cover part first last typed ?_ named made
    by_cases measure : ∃ c ∈ h.placesOf root, c.word ≠ none
    · have nonempty : (h.placesOf root).isEmpty = false := by
        obtain ⟨c, hc, _⟩ := measure
        cases he : (h.placesOf root).isEmpty with
        | false => rfl
        | true => rw [List.isEmpty_iff.1 he] at hc; cases hc
      have rows := (backedge_listed kept next part first last).2.1 nonempty d formal
      exact growth root ev ty first typed part d hd rows measure x g original
    intro _ _ q _ o u _ _
    exact NamedPlaces.GrowthFits.noMeasures
      (fun c hc => Classical.byContradiction fun ne => measure ⟨c, hc, ne⟩) o u q

theorem further_placed (laws : StateLaws σ) (wf : E.WellFormed = true) (wi : I.WellFormed = true)
    (formed : h.formedIn E nexts = true) (kept : h.keptByNexts E nexts = true) (next : I ∈ nexts)
    (empty : NoSuffix h) (describes : h.describesInput I = true) (cover : CoversUnder σ I a v)
    {a0 : ArrivalAt σ} {v0 : SValuation} (from_ : FromFirst E h a0 v0 a v)
    (n : PlacesNamed I v a) (growth : GrowthAt E I h a v) : HeaderPlaced σ E I h v a := by
  apply placed_of_named laws wf wi formed empty describes (next_types laws formed next) n
  rintro x root g ⟨ev, first⟩ ref
  obtain ⟨ty, typed⟩ := HeaderInvariants.root_typed (Extend.wellFormed_iff.1 wf) first
  obtain ⟨bv, summed, type⟩ := HeaderBinder.summaries_typed laws wf formed first typed
  let w := h.atArrival E I a v (h.indexValues I v)
  have inputs : HeaderInputs σ E h a v w := (atArrival_inputs (headerFormed_of formed) _ cover.1 cover.2.1).1
  by_cases has : ∃ p, p ∈ heldPlaces g
  case neg => exact fun p hp => (has ⟨p, hp⟩).elim
  obtain ⟨p, hp⟩ := has
  have base := (named_base laws wf wi formed next cover first typed summed ref hp).2
  have ext := headerExtends σ (fun _ _ => false) laws E h nexts wf formed
  have made := Extend.headerBases_made (Extend.wellFormed_iff.1 wf) (Extend.headerOk_of formed)
  have proj := projection_known wf made.wf.wellFormed made.rooted.known root
  have ip := projection_known wf wi ((headerParts_of laws formed).known I next) root
  have parent : (E.projectionOf root).bind (contentIn (evalAll σ w (headerSummaries E h))) =
      (E.projectionOf root).bind (contentIn (evalAll σ v I)) := by
    cases hh : E.projectionOf root with
    | none => rfl
    | some c =>
      obtain ⟨d, formal, _, rfl⟩ := projection_formal hh
      have known := has_of_isVal (wf_known wf (root, d) (known_of_formal formal)).2
      exact (FormsProof.content_carried wf ext.2.1 ext.1.1.1 inputs.1 known).trans
        (content_cases v wf wi (backedge_nodes laws kept next) (.inl known)).symm
  have place : w.place = v.place := inputs.2.2.1.trans cover.2.1.symm
  have moved := next_named laws wf wi formed kept next cover inputs growth first
    (fun _ h => h) ref
    (z := contentValue (evalAll σ w (headerSummaries E h)) bv)
    (fun other found formal unsummed => by
      have eq := Option.some.inj (summed.symm.trans found)
      subst other
      have parts := headerParts_of laws formed
      have A : Arrived E I h nexts a0 a v0 v w :=
        ⟨laws, wf, formed, ⟨wi, parts.known _ next, parts.roots _ next,
          fun k hk y hy => (parts.params k hk y hy).2.2 _ next⟩,
          next_types laws formed next, cover, from_, describes, rfl⟩
      obtain ⟨b, hb, same⟩ := A.follows summed formal unsummed
      have stored : contentValue (evalAll σ w (headerSummaries E h)) bv = ownedOf (rootContent I a root) := by
        rw [Writes.contentValue_eq, ← same]
        simp only [rootContent, formal_known wf wi (parts.known _ next), formal, hb, Option.bind_some]
      exact stored)
    (fun other found _ => by rw [Option.some.inj (summed.symm.trans found)])
  rw [first, Option.bind_some, typed, ip] at moved
  dsimp only
  rw [base, Option.getD_some, type, proj, parent, place]
  exact moved.weaken (fun _ hm => hm) (by simp [w])

end Kernel.DescribeProof.SavedPlaces
