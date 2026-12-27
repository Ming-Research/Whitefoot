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
    (unsummed : h.summaries.any (·.1 == r) = false)
    {bv : String} (base : (headerBases E h).rootVer r = some bv)
    (summed : (headerSummaries E h).rootVer r = some bv) :
    let z := contentValue (evalAll σ w (headerSummaries E h)) bv
    z = ownedOf (rootContent I a r) ∨
      ((h.counted.map (·.root) = some r ∨ h.takesPart r = true) ∧ ∀ o x, contentValue (evalAll σ v E) old = some o →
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
    · by_cases uncounted : h.counted.map (·.root) = some r
      · exact .inl uncounted
      right
      unfold HeaderInfo.takesPart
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

/-- The lower endpoint is read on entry. The entering binder has
that endpoint's value, even if a later iteration changes the binder. -/
theorem counter_first (laws : StateLaws σ) (formed : h.formedIn E nexts = true)
    (cover : CoversUnder σ E a v) (binder : BinderHolds σ h E a false)
    (reads : ReadsHeld σ E a (E.valueReads h.endpoints))
    (first : E.rootVer r = some old) (counted : h.counted.map (·.root) = some r) :
    ∃ o, contentValue (evalAll σ v E) old = some o := by
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 counted
  obtain ⟨rl, _, vl, _, _, ok⟩ := HeaderBinder.countedOk_of laws formed hb
  obtain ⟨pl, hpl, _, check⟩ := HeaderBinder.plain_agrees cover (formal?_of_name ok.nameLower) ok.verLower
  have hr := reads v cover
  rw [show h.endpoints = [b.lower, b.upper] by unfold HeaderInfo.endpoints; rw [hb]; rfl] at hr
  have held := heldAt_of_readsHeld cover (constant_none_of_bindingsApart ok.apart) hr
  obtain ⟨dl, hgl⟩ := HeaderBinder.heldAt_content held List.mem_cons_self ok.nameLower ok.verLower hpl
  obtain ⟨_, _, _, rfl⟩ := HeaderBinder.int_of_range ok.range (check _ _ hgl ok.tyLower)
  obtain ⟨p, q, hp, hq, same⟩ := binder b hb
  have eq : a.place rl = some q := by simpa [ok.nameLower] using hq
  obtain rfl := Option.some.inj (hpl.symm.trans eq)
  obtain ⟨p', hp', agree, _⟩ := HeaderBinder.plain_agrees cover (counter_plain formed hb) first
  obtain rfl := Option.some.inj (hp.symm.trans hp')
  exact ⟨_, contentValue_of (agree.symm.trans (same.trans hgl))⟩

/-- The counter is an integer, so a held place on it has empty
path. Any occupied version names that same place. -/
theorem counter_held (laws : StateLaws σ) (wf : E.WellFormed = true) (wi : I.WellFormed = true)
    (formed : h.formedIn E nexts = true) (next : I ∈ nexts) (cover : CoversUnder σ I a v)
    (first : E.rootVer r = some old) (typed : E.tyOf old = some ty)
    (last : I.rootVer r = some now) (current : I.tyOf now = some ty)
    (counted : h.counted.map (·.root) = some r) {o : Owned}
    (present : contentValue (evalAll σ v E) old = some o)
    {locs : List HeaderLoc} {base : Option Place} {parent : Option Held}
    {refTy : Option σ.Ty} {g : Held} {z : Option Owned}
    (n : NamesHeld σ locs r (E.projectionOf r) base parent (some ty) refTy g
      [contentValue (evalAll σ v I) now, ownedOf (rootContent I a r)])
    (made : ∀ o x, contentValue (evalAll σ v E) old = some o → rootContent I a r = some (.owned x) →
      z = some (headerOverlay σ (E.projectionOf r).isSome o x ty (h.placesOf r))) :
    NamesHeld σ locs r (E.projectionOf r) base parent (some ty) refTy g [z] := by
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 counted
  obtain ⟨_, _, _, _, _, ok⟩ := HeaderBinder.countedOk_of laws formed hb
  have range := ok.range
  rw [← ok.root ty (HeaderBinder.type_of_version (Extend.wellFormed_iff.1 wf) first typed)] at range
  have formal := (formal_known wf wi ((headerParts_of laws formed).known I next) b.root).trans (counter_plain formed hb)
  obtain ⟨p, hp, actual, check⟩ := HeaderBinder.plain_agrees cover formal last
  intro place mem
  obtain ⟨d, hd, root, mode, q, T, t, el, path, ht, he, all⟩ := n place mem
  obtain ⟨y, value, named⟩ := all _ List.mem_cons_self
  have stored := actual.trans (contentValue_some value)
  obtain ⟨_, _, _, kind⟩ := HeaderBinder.int_of_range range (check _ _ stored current)
  have here : rootContent I a b.root = some (.owned y) := by
    simp only [rootContent, formal, hp, Option.bind_some, stored]
  have empty : q = [] := by
    cases q with
    | nil => rfl
    | cons i s =>
      obtain ⟨_, _, _, eq, _⟩ := named.stands [] i s rfl
      cases kind
      cases eq
  subst q
  refine ⟨d, hd, root, mode, [], T, t, el, path, ht, he, fun c hc => ?_⟩
  rw [List.mem_singleton.1 hc]
  refine ⟨_, made o y present here, named.kept ?_ rfl⟩
  intro u i s eq
  cases u <;> cases eq

/-- The two obligations specific to a back edge. The counter has a
separate version, and a window can grow at a listed measure. -/
structure NextPaths (E I : State σ) (h : HeaderInfo) (a : ArrivalAt σ) (v : SValuation) : Prop where
  counter : ∀ r old, E.rootVer r = some old → h.counted.map (·.root) = some r →
    ∃ o, contentValue (evalAll σ v E) old = some o
  growth : ∀ r old ty, E.rootVer r = some old → E.tyOf old = some ty → h.takesPart r = true →
    ∀ d, I.formal? r = some d → ∀ x g, NamedReference I v a x r g → ∀ p ∈ heldPlaces g, ∀ q,
    RangeSource.versionPath ⟨r, "", E.projectionOf r, []⟩ (v.place r)
      ((E.projectionOf r).bind (contentIn (evalAll σ v I))) p = some q →
    ∀ o u, contentValue (evalAll σ v E) old = some o → rootContent I a r = some (.owned u) →
      NamedPlaces.GrowthFits (roomsAt σ (h.placesOf r) (E.projectionOf r).isSome ty) o u q

theorem further_placed (laws : StateLaws σ) (wf : E.WellFormed = true) (wi : I.WellFormed = true)
    (formed : h.formedIn E nexts = true) (kept : h.keptByNexts E nexts = true) (next : I ∈ nexts)
    (empty : NoSuffix h) (describes : h.describesInput I = true) (cover : CoversUnder σ I a v)
    (n : PlacesNamed I v a) (paths : NextPaths E I h a v) : HeaderPlaced σ E I h v a := by
  apply placed_of_named laws wf formed empty describes (next_types laws formed next) n
  rintro x root g ⟨ev, first⟩ ref
  by_cases has : ∃ p, p ∈ heldPlaces g
  case neg => exact fun p hp => (has ⟨p, hp⟩).elim
  obtain ⟨p, hp⟩ := has
  obtain ⟨ty, typed⟩ := HeaderInvariants.root_typed (Extend.wellFormed_iff.1 wf) first
  obtain ⟨now, last, current⟩ := next_types laws formed next root ev ty first typed
  obtain ⟨ver, at_, named⟩ := ref
  have eq : ver = now := Option.some.inj (at_.symm.trans last)
  subst ver
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, all⟩ := named p hp
  obtain ⟨u, value, _⟩ := all _ List.mem_cons_self
  have unsummed := owned_unsummed laws wf wi formed next cover first typed last current value
  obtain ⟨bv, summed, type⟩ := HeaderBinder.summaries_typed laws wf formed first typed
  have outside : root ∉ h.summaries.map (·.1) := by
    intro mem
    obtain ⟨z, hz, he⟩ := List.mem_map.1 mem
    exact List.any_eq_false.1 unsummed z hz (beq_iff_eq.2 he)
  have base := ((summariesShape (headerFormed_of formed)).others root outside).symm.trans summed
  let w := h.atArrival E I a v (h.indexValues I v)
  have inputs : HeaderInputs σ E h a v w := (atArrival_inputs (headerFormed_of formed) _ cover.1 cover.2.1).1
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
  have original : NamedReference I v a x root g := ⟨now, last, named⟩
  rw [ip, current] at named
  dsimp only
  rw [base, Option.getD_some, type, proj, parent, place]
  rcases next_value laws wf wi formed next inputs first typed unsummed base summed with whole | ⟨part, made⟩
  · rw [whole]
    exact named.weaken (fun _ hm => hm) (by simp)
  · rcases part with counted | part
    · obtain ⟨o, present⟩ := paths.counter root ev first counted
      exact counter_held laws wf wi formed next cover first typed last current counted present named made
    exact partial_held laws wf wi formed kept next cover part first last typed
      (fun d hd => paths.growth root ev ty first typed part d hd x g original) named made

end Kernel.DescribeProof.SavedPlaces
