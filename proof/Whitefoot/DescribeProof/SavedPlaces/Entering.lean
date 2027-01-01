module

public import Whitefoot.DescribeProof.HeldReferences.NumberSummary
public import Whitefoot.DescribeProof.HeldReferences.NumberArrival
public import Whitefoot.StateProof.Header.SelectionOverlay
public import Whitefoot.StateProof.Header.ReturnedPlaces
public import Whitefoot.StateProof.Header.HeadsAbove
public import Whitefoot.DescribeProof.VersionsKept
public import Whitefoot.DescribeProof.HeldReferences.HeaderPaths

/-!
# Naming the incoming places on entering a loop [REF-1, STATE-5]

A reference keeps one witness for each held place, common to the
version and the store. On entering a loop the version being overlaid
is the input's own, so the resulting version has those witnesses too.
This does not use coverage of the header.
-/

@[expose] public section


namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.HeaderSummary StateProof.HeaderArrived
open StateProof.Iterations StateProof.SavedInput

variable {σ : StateSetting} {E : State σ} {h : HeaderInfo} {nexts : List (State σ)}
  {a : ArrivalAt σ} {v w : SValuation}

/-- The two contents of the target's root that a live reference needs.
The reference's own version supplies the locations, including steps
inherited from parents that no binding holds any longer. -/
def NamedReference (S : State σ) (v : SValuation) (a : ArrivalAt σ)
    (x root : String) (g : Held) (locs : List HeaderLoc) : Prop :=
  let memo := evalAll σ v S
  let proj := S.projectionOf root
  ∃ ev, S.rootVer root = some ev ∧
    NamesHeld σ locs root proj (v.place root) (proj.bind (contentIn memo))
      (S.tyOf ev) (S.tyOf x) g [contentValue memo ev, ownedOf (rootContent S a root)]

/-- A write needs a witness on the selected arm. A location from
another arm at the same offset cannot justify a payload write, and the length of
selected entries is no place a write has. -/
theorem NamedReference.heldWithin (laws : StateLaws σ) {ref : String} {t : RefTarget} {g : Held}
    (n : NamedReference E v a (E.canon ref) t.root g (E.locationsOf t (E.canon ref)))
    (value : contentIn (evalAll σ v E) (E.canon ref) = some g) (ordinary : t.entriesLength = false) :
    Kernel.heldWithin σ E v t ref = true := by
  obtain ⟨ev, ver, named⟩ := n
  unfold Kernel.heldWithin
  dsimp only [State.writeSource, State.rangeSource]
  rw [ver, Option.any_some, value, ordinary]
  exact named.within laws (E.canon ref) List.mem_cons_self

/-- `Under` in the view a state has of a root. -/
def SourceUnder (S : State σ) (v : SValuation) (root : String) (h g : Held) : Prop :=
  Under (S.projectionOf root) (v.place root) ((S.projectionOf root).bind (contentIn (evalAll σ v S))) h g

/-- What a target records of its source, beside the names of the reference `g` itself: the
values above one of the places of `g` are above all of them, and where the target is a part
of another reference `y`, the locations of `y` name each place `y` holds. It does not say
that a binding holds `y`, nor that `y` is valid. -/
def Sourced (S : State σ) (v : SValuation) (a : ArrivalAt σ) (t : RefTarget) (g : Held) : Prop :=
  SourceUnder S v t.root g g ∧ ∀ y below, t.capture = .element y below →
    ∃ h, S.has y = true ∧ contentIn (evalAll σ v S) y = some h ∧ (∃ c, c ∈ heldPlaces g) ∧
      SourceUnder S v t.root h g ∧ NamedReference S v a y t.root h (S.locationsOf t y)

/-- The names of a reference at its selected target, and of that target's source. -/
def NamedTarget (S : State σ) (v : SValuation) (a : ArrivalAt σ) (x : String) (t : RefTarget) (g : Held) : Prop :=
  NamedReference S v a x t.root g (S.locationsOf t x) ∧ Sourced S v a t g

/-- A length of selected entries is named by its own place in a map's table. So is one below
a cover, which no write goes through either. An ordinary target uses the version and the
source witnesses above. -/
def NamedCase (S : State σ) (v : SValuation) (a : ArrivalAt σ) (x : String) (t : RefTarget) (g : Held) : Prop :=
  NamedTarget S v a x t g ∨
    t.writable = false ∧ t.capture ≠ .plain ∧ (S.tyOf x).bind σ.referent = some (σ.int 64 false) ∧
      ∃ word : EntriesWord, g = word.held ∧ word.count < 2 ^ 64

theorem NamedCase.ordinary {x : String} {t : RefTarget} {g : Held}
    (n : NamedCase E v a x t g) (writes : t.writable = true) : NamedTarget E v a x t g :=
  n.resolve_right fun scalar => Bool.noConfusion (writes.symm.trans scalar.1)

/-- A number has no part, so what a path selects something of has the names of its own places. -/
theorem NamedCase.whole {x : String} {t : RefTarget} {g : Held} (n : NamedCase E v a x t g)
    (more : (E.tyOf x).bind σ.referent ≠ some (σ.int 64 false)) : NamedTarget E v a x t g :=
  n.resolve_right fun scalar => more scalar.2.2.1

theorem NamedCase.map {x y : String} {t : RefTarget} {g : Held} {T : State σ} {b : ArrivalAt σ}
    (n : NamedCase E v a x t g) (type : T.tyOf y = E.tyOf x) (move : NamedTarget E v a x t g → NamedTarget T w b y t g) :
    NamedCase T w b y t g := by
  refine Or.imp move (fun scalar => ?_) n
  rw [type]
  exact scalar

/-- The path of a place in a root's version, read in another list of contents that has
the same parent of the root. -/
theorem version_path_kept {proj : Option String} {root ref : String} {locs : List HeaderLoc}
    {memo : List (String × Option Held)} {p q : Place} {parent : Held} (cap : parentIn memo proj p = some parent)
    (inside : (RangeSource.versionPath ⟨root, ref, proj, locs⟩ (some p) (some parent) q).isSome = true) :
    (RangeSource.versionPath ⟨root, "", proj, []⟩ (some p) (proj.bind (contentIn memo)) q).isSome = true := by
  cases proj with
  | none => exact inside
  | some c =>
    have cap : contentIn memo c = some parent := cap
    rw [Option.bind_some, cap]
    exact inside

/-- The assertion at a point of a run. Only a reference actually held
at a valid binding is required here. -/
def PlacesNamed (S : State σ) (v : SValuation) (a : ArrivalAt σ) : Prop :=
  ∀ r x, (r, x) ∈ S.roots → S.placesKnown x = true → ((S.tyOf x).bind σ.referent).isSome = true →
    ∀ p, a.place r = some p → σ.refValid a.history p.root = true →
    ∀ t, (S.targetsOf S.nodes.length x).filter (RefTarget.selected v (evalAll σ v S)) = [t] →
    ∀ g, a.store.get? p = some g →
      NamedCase S v a x t g

/-- The content of one version made by the header. This includes an
unoccupied root and an input that has no parts. -/
theorem version_mix {S : State σ} (wf : S.WellFormed = true) (w : SValuation)
    {name ev : String} {pats : List ChangedPlace} {pj : Bool} {ty : σ.Ty}
    (node : (⟨name, .ver (.header ev pats pj), ty⟩ : SNode σ) ∈ S.nodes)
    (typed : S.tyOf ev = some ty) :
    OMix (contentValue (evalAll σ w S) ev) (ownedOf (w.own name)) (contentValue (evalAll σ w S) name) := by
  by_cases whole : pats.any (·.whole) = true
  · right
    left
    rw [Writes.contentValue_eq, header_own wf w node whole]
  have old : contentValue (evalAll σ w S) ev = none ∨ (∀ x, w.own name ≠ some (.owned x)) →
      contentValue (evalAll σ w S) name = contentValue (evalAll σ w S) ev := by
    intro absent
    rw [Writes.contentValue_eq, header_entering wf w node whole absent, Writes.contentValue_eq]
  cases prev : contentValue (evalAll σ w S) ev with
  | none => exact .inl ((old (.inl prev)).trans prev)
  | some o =>
    by_cases has : ∃ x, w.own name = some (.owned x)
    · obtain ⟨x, hx⟩ := has
      rw [Writes.contentValue_eq, header_over wf w node whole prev typed hx, hx]
      exact .inr (.inr ⟨o, x, _, rfl, rfl, rfl, headerOverlay_mix pj o x ty pats⟩)
    · exact .inl ((old (.inr (fun x hx => has ⟨x, hx⟩))).trans prev)

/-- Before the summaries are added, the target's version is the
entering version or the overlay node for that root. -/
theorem base_cases (laws : StateLaws σ) (wf : E.WellFormed = true)
    (formed : h.formedIn E nexts = true) (inputs : HeaderInputs σ E h a v w)
    {r ev bv : String} {ty : σ.Ty}
    (first : E.rootVer r = some ev) (type : E.tyOf ev = some ty)
    (base : (headerBases E h).rootVer r = some bv)
    (summed : h.summaries.any (·.1 == r) = false → (headerSummaries E h).rootVer r = some bv) :
    (bv = ev ∧ (h.summaries.any (·.1 == r) = true ∨ h.placesOf r = [])) ∨
      (w.own bv = rootContent E a r ∧
      (⟨bv, .ver (.header ev (patterns h r) (E.projectionOf r).isSome), ty⟩ : SNode σ) ∈
        (headerSummaries E h).nodes) := by
  cases hs : h.summaries.any (·.1 == r) with
  | true =>
    obtain ⟨x, hx, eq⟩ := List.any_eq_true.1 hs
    have mem : r ∈ h.summaries.map (·.1) := List.mem_map.2 ⟨x, hx, beq_iff_eq.1 eq⟩
    have eq := (summariesShape (headerFormed_of formed)).summarized r mem
    exact .inl ⟨Option.some.inj (base.symm.trans (eq.trans first)), .inl rfl⟩
  | false =>
    have now := summed hs
    rcases root_cases wf (headerParts_of laws formed)
        (rv := (r, bv)) (mem_of_lookup _ now) hs with
      ⟨_, empty⟩ | ⟨written, x, u, found, typed, named, node⟩
    · have no : ∀ z ∈ h.writes, z.1 ≠ r := by
        intro z hz eq
        have one : z.2 ∈ patterns h r :=
          List.mem_map.2 ⟨z, List.mem_filter.2 ⟨hz, beq_iff_eq.2 eq⟩, rfl⟩
        rw [show patterns h r = [] from empty] at one
        cases one
      exact .inl ⟨Option.some.inj (now.symm.trans ((HeaderBinder.headerSummaries_rootVer hs no).trans first)),
        .inr empty⟩
    · have eq : bv = versionName h r := named
      have sameVer : x = ev := Option.some.inj (found.symm.trans first)
      subst x
      have sameType : u = ty := Option.some.inj (typed.symm.trans type)
      subst u
      rw [eq]
      refine .inr ⟨inputs.2.2.2 (versionName h r, _) ?_, node⟩
      refine List.mem_filterMap.2 ⟨r, written, ?_⟩
      show (if (E.rootVer r).isNone = true then none else _) = _
      rw [first]
      rfl

theorem entering_mix (laws : StateLaws σ) (wf : E.WellFormed = true)
    (formed : h.formedIn E nexts = true) (inputs : HeaderInputs σ E h a v w)
    {root ev bv : String} {ty : σ.Ty}
    (first : E.rootVer root = some ev) (typed : E.tyOf ev = some ty)
    (base : (headerBases E h).rootVer root = some bv)
    (summed : h.summaries.any (·.1 == root) = false → (headerSummaries E h).rootVer root = some bv) :
    OMix (contentValue (evalAll σ v E) ev) (ownedOf (rootContent E a root))
      (contentValue (evalAll σ w (headerSummaries E h)) bv) := by
  have ext := headerExtends σ (fun _ _ => false) laws E h nexts wf formed
  have kept := FormsProof.content_carried wf ext.2.1 ext.1.1.1 inputs.1 (has_of_tyOf typed)
  rcases base_cases laws wf formed inputs first typed base summed with ⟨rfl, _⟩ | ⟨own, node⟩
  · left
    unfold contentValue
    rw [kept]
  · have oldType := (tyOf_cases wf ext.2.1 ext.1.1.1 (.inl (has_of_tyOf typed))).trans typed
    have result := version_mix ext.2.1 w node oldType
    rw [own] at result
    unfold contentValue at result ⊢
    rw [kept] at result
    exact result

/-- At first entry use the version actually chosen for the root of
the map, independently of the summary binding for the selection. -/
theorem selection_entering (A : Arrived E E h nexts a a v v w)
    {r ver ev : String} {ls : List HeaderLoc} {l : HeaderLoc} {t target : RefTarget}
    {p : Place} {el : σ.Ty}
    (first : E.rootVer t.root = some ev)
    (n : NamesSelection E t ver (v.place t.root) (t.projection.bind (contentIn (evalAll σ v E)))
      (E.tyOf ev) p el [contentValue (evalAll σ v E) ev, ownedOf (rootContent E a t.root)])
    (hr : (r, ls) ∈ h.summaries) (hl : l ∈ ls) (hv : E.rootVer r = some ver)
    (root : t.root = l.root) (empty : l.suffix = []) (projection : target.projection = t.projection)
    (ordinary : target.entriesLength = false)
    (apart : HeaderPlaces.ApartIn (t.projection.bind (contentIn (evalAll σ v E))))
    (keys : Prelude.KeySet) (selectors : List Place) :
    let S := headerSummaries E h
    let bv := ((headerBases E h).rootVer t.root).getD ""
    ∀ e ∈ heldPlaces (.range p.keyedBase (keys.keys.map p.entry) selectors),
      target.placed σ l (v.place t.root) (t.projection.bind (contentIn (evalAll σ v E)))
        (S.tyOf bv) (contentValue (evalAll σ w S) bv) (some el) e = true := by
  obtain ⟨ty, typed⟩ := HeaderInvariants.root_typed (Extend.wellFormed_iff.1 A.wf) first
  obtain ⟨bv, base, type, summed⟩ := A.base_version first typed
  have mix := entering_mix A.laws A.wf A.formed A.inputs first typed base summed
  dsimp only
  rw [base, Option.getD_some, type, ← typed]
  exact n.placed A.laws A.wf (headerFormed_of A.formed) A.describes hr hl hv root empty
    projection ordinary apart mix keys selectors

/-- The entry case of the comparison, for a single reference. -/
theorem named_entering (A : Arrived E E h nexts a a v v w) {x root : String} {g : Held}
    (n : NamedReference E v a x root g (E.allLocations x)) :
    let B := headerBases E h
    let S := headerSummaries E h
    let memo := evalAll σ w S
    let proj := B.projectionOf root
    let ver := (B.rootVer root).getD ""
    NamesHeld σ (E.allLocations x) root proj (w.place root) (proj.bind (contentIn memo))
      (S.tyOf ver) (E.tyOf x) g [contentValue memo ver] := by
  obtain ⟨ev, first, named⟩ := n
  have wf := Extend.wellFormed_iff.1 A.wf
  obtain ⟨ty, typed⟩ := HeaderInvariants.root_typed wf first
  obtain ⟨bv, base, type, summed⟩ := A.base_version first typed
  have mix := entering_mix A.laws A.wf A.formed A.inputs first typed base summed
  have made := Extend.headerBases_made wf (Extend.headerOk_of A.formed)
  have proj := projection_known A.wf made.wf.wellFormed made.rooted.known root
  have parent : (E.projectionOf root).bind (contentIn (evalAll σ w (headerSummaries E h))) =
      (E.projectionOf root).bind (contentIn (evalAll σ v E)) := by
    cases hp : E.projectionOf root with
    | none => rfl
    | some c =>
      obtain ⟨d, formal, _, rfl⟩ := projection_formal hp
      exact A.kept (has_of_isVal (wf_known A.wf (root, d) (known_of_formal formal)).2)
  have place : w.place = v.place := A.inputs.2.2.1.trans A.covers.2.1.symm
  dsimp only
  rw [base, Option.getD_some, type, ← typed, proj, parent, place]
  have both := named.mixed List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) mix
  exact both.weaken (fun _ hm => hm) (by
    intro z hz
    rw [List.mem_singleton] at hz
    rw [hz]
    exact List.mem_cons_self)

theorem incoming_eq {S : State σ} {u : SValuation} {r x : String} (hx : S.rootVer r = some x) :
    incomingTargets S u r = (S.targetsOf S.nodes.length x).filter (RefTarget.selected u (evalAll σ u S)) := by
  unfold incomingTargets
  rw [hx, show (some x).toList.flatMap (S.targetsVia u.holds S.nodes.length) =
    S.targetsVia u.holds S.nodes.length x from List.append_nil _]
  exact via_selected S u _ _ x

/-- The incoming holder can have a different version on a back edge.
Only its type has to agree with the entering holder's type. The part
specific to the edge is how the referent's version is computed. The live reference selects
no length of selected entries, so neither does the header's location for its root. -/
theorem placed_of_named {I : State σ} (laws : StateLaws σ) (wf : E.WellFormed = true) (wi : I.WellFormed = true)
    (formed : h.formedIn E nexts = true) (empty : NoSuffix h) (describes : h.describesInput I = true)
    (roots : ∀ r ev ty, E.rootVer r = some ev → E.tyOf ev = some ty →
      ∃ ver, I.rootVer r = some ver ∧ I.tyOf ver = some ty)
    (known : I.known = E.known) (cover : CoversUnder σ I a v) (alive : ∃ A, HeldReferences.AliveNumbers I v a A)
    (n : PlacesNamed I v a)
    {a0 : ArrivalAt σ} {v0 : SValuation}
    (A : Arrived E I h nexts a0 a v0 v (h.atArrival E I a v (h.indexValues I v)))
    (transfer : ∀ x root g, (∃ old, E.rootVer root = some old) → NamedReference I v a x root g (I.allLocations x) →
      let B := headerBases E h
      let S := headerSummaries E h
      let w := h.atArrival E I a v (h.indexValues I v)
      let memo := evalAll σ w S
      let proj := B.projectionOf root
      let ver := (B.rootVer root).getD ""
      NamesHeld σ (I.allLocations x) root proj (w.place root) (proj.bind (contentIn memo))
        (S.tyOf ver) (I.tyOf x) g [contentValue memo ver]) :
    HeaderPlaced σ E I h v a := by
  have ok := headerFormed_of formed
  apply HeldReferences.headerPlaced_with_numbers laws wf formed empty describes
  dsimp only
  intro r ls hr p hp live t incoming located x hx g hg l hl same
  have check := List.all_eq_true.1 describes (r, ls) hr
  dsimp only at check
  rw [hx, Option.any_some] at check
  simp only [Bool.and_eq_true] at check
  obtain ⟨rt, hrt⟩ := (ok.typed r ls hr).1
  obtain ⟨ev, first, typed⟩ := version_of_type hrt
  obtain ⟨x', hx', ht⟩ := roots r ev rt first typed
  have sameVer : x' = x := Option.some.inj (hx'.symm.trans hx)
  subst x'
  have type := ht.trans hrt.symm
  have ref := ok.referent r ls hr
  rw [← type] at ref
  have one := incoming
  rw [incoming_eq hx] at one
  obtain ⟨P, al⟩ := alive
  obtain ⟨el, he⟩ := Option.isSome_iff_exists.1 ref
  obtain ⟨ty, hty, refers⟩ := Option.bind_eq_some_iff.1 he
  have ordinary : I.formal? r = none := (formal_known wf wi known r).trans (ok.typed r ls hr).2
  have content := (HeldReferences.ordinary_held cover (mem_of_lookup _ hx) ordinary hp).1.symm.trans hg
  obtain ⟨u, only, settled⟩ := (al.held r x p (mem_of_lookup _ hx) hp live).atTarget content hty refers check.1.1.1
  obtain rfl : u = t := List.singleton_inj.1 (only.symm.trans one)
  by_cases number : ∃ word : EntriesWord, g = word.held ∧ word.count < 2 ^ 64 ∧ u.writable = false ∧
      u.capture.mode? = none ∧
      (I.tyOf x).bind σ.referent = some (σ.int 64 false) ∧
      ∃ b parent, v.place u.root = some b ∧ parentIn (evalAll σ v I) (I.projectionOf u.root) b = some parent ∧
        HeldReferences.Inside I u b parent word.place
  case pos =>
    obtain ⟨word, rfl, bound, unwritten, single, refty, b, parent, place, cap, inside⟩ := number
    obtain ⟨ev, first⟩ := located
    have pe := projection_known A.wf A.shares.wf A.shares.known u.root
    have addr : a.place u.root = some b := by rw [← A.covers.2.1]; exact place
    obtain ⟨par, _, initial, current⟩ := A.parent_at first addr
    have made := Extend.headerBases_made (Extend.wellFormed_iff.mp wf) (Extend.headerOk_of formed)
    have bases := projection_known wf made.wf.wellFormed made.rooted.known u.root
    have at_ : (h.atArrival E I a v (h.indexValues I v)).place u.root = some b :=
      (congrFun A.inputs.2.2.1 u.root).trans addr
    rw [← pe] at initial current
    obtain rfl := Option.some.inj (initial.symm.trans cap)
    right
    right
    rw [bases, ← pe, at_]
    exact ⟨unwritten, single, word, rfl, bound, by rw [← type]; exact refty, version_path_kept current inside⟩
  rcases settled with ⟨settled, _⟩ | ⟨q, ks, rfl, mark, other, hit, info, _⟩ | here
  case inr.inl =>
    obtain ⟨rfl, word, eq, _⟩ := HeldReferences.length_word laws mark other hit
    obtain ⟨rfl, rfl⟩ := Held.ref.inj eq
    have outside := fun {c} (h : I.projectionOf u.root = some c) => info.outside h
    obtain ⟨nil, _, c, _, hc, _⟩ := info
    obtain ⟨k, bty, g, place, hv, _, ht, cap, view, _, apart⟩ := HeldReferences.projected_view
      (w := word) hc nil mark other (outside hc) hit
    obtain ⟨ev, first⟩ := located
    obtain ⟨base, typed⟩ := HeaderInvariants.root_typed (Extend.wellFormed_iff.mp wf) first
    obtain ⟨k', ver', type'⟩ := A.roots _ _ _ first typed
    obtain rfl := Option.some.inj (ver'.symm.trans hv)
    obtain rfl := Option.some.inj (type'.symm.trans ht)
    obtain ⟨bv, base', bt, summed⟩ := A.base_version first typed
    have pe := (projection_known A.wf A.shares.wf A.shares.known u.root).symm.trans hc
    have addr : a.place u.root = some word.map := by rw [← A.covers.2.1]; exact place
    obtain ⟨par, _, initial, current⟩ := A.parent_at first addr
    rw [pe] at initial current
    let w := h.atArrival E I a v (h.indexValues I v)
    have now : contentIn (evalAll σ w (headerSummaries E h)) c = some g :=
      current.trans ((show contentIn (evalAll σ v I) c = some par from initial).symm.trans cap)
    obtain ⟨xs, rfl, size, _, _⟩ := HeldReferences.view_count view
    obtain ⟨z, stored, count⟩ := HeldReferences.projected_overlay A summed pe now
    have made := Extend.headerBases_made (Extend.wellFormed_iff.mp wf) (Extend.headerOk_of formed)
    right
    left
    rw [base']
    exact ⟨mark, nil, by rw [hc]; rfl, c, _, _, word, z,
      (projection_known wf made.wf.wellFormed made.rooted.known _).trans pe,
      (congrFun A.inputs.2.2.1 _).trans addr, now, bt, view, rfl,
      by rw [← type, hty]; exact refers, stored, count.trans size.symm, apart⟩
  case inr.inr =>
    obtain ⟨q, ks, rfl⟩ := here.ref
    obtain ⟨rfl, word, eq, bound, _⟩ := HeldReferences.length_word laws here.mark here.other here.hit
    obtain ⟨rfl, rfl⟩ := Held.ref.inj eq
    exact (number ⟨word, rfl, bound, by simp [RefTarget.writable, here.mark], here.single,
      by rw [hty]; exact refers, here.inside cover⟩).elim
  rcases n r x (mem_of_lookup _ hx) check.1.1.1 ref p hp live u one g hg with named | ⟨unwritten, other, refty, word, rfl, bound⟩
  case inr =>
    exact (number ⟨word, rfl, bound, unwritten, HeldReferences.single_target settled.at_, refty,
      HeldReferences.settled_inside cover settled other⟩).elim
  obtain ⟨⟨ver, found, names⟩, _⟩ := named
  have has := has_of_isVer (wf_rootVer wi (r, x) (mem_of_lookup _ hx))
  have step := transfer x u.root g located
    ⟨ver, found, names.weaken (Locations.target_all wi has u) (fun _ h => h)⟩
  rw [type] at step
  refine .inl ⟨?_, step⟩
  have mem : u ∈ I.targetsOf I.nodes.length x := (List.mem_filter.1 (show u ∈ (I.targetsOf I.nodes.length x).filter
    (RefTarget.selected v (evalAll σ v I)) by rw [only]; exact List.mem_cons_self)).1
  obtain ⟨other, hother, both⟩ := List.any_eq_true.1 (List.all_eq_true.1 check.1.2 u mem)
  have fits := (Bool.and_eq_true_iff.1 both).1
  have root : other.root = u.root := by
    unfold HeaderLoc.describes at fits
    exact beq_iff_eq.1 (Bool.and_eq_true_iff.1 fits).1
  rw [← SavedPaths.one_location ok hr hother hl (root.trans same.symm)]
  exact HeldReferences.describes_noLength fits settled.fixed.noLength

/-- The first arrival needs the assertion on the input only. -/
theorem entering_placed (laws : StateLaws σ) (wf : E.WellFormed = true) (formed : h.formedIn E nexts = true)
    (listed : h.keptByNexts E nexts = true) (empty : NoSuffix h) (describes : h.describesInput E = true) (cover : CoversUnder σ E a v)
    (alive : ∃ A, HeldReferences.AliveNumbers E v a A) (n : PlacesNamed E v a) :
    HeaderPlaced σ E E h v a := by
  let w := h.atArrival E E a v (h.indexValues E v)
  have A : Arrived E E h nexts a a v v w :=
    ⟨laws, wf, formed, listed, .inl rfl, ⟨wf, rfl, fun rv hm => ⟨rv.2, hm, rfl⟩, fun _ _ _ _ => rfl⟩,
      fun _ ev _ first typed => ⟨ev, first, typed⟩, cover, .first h cover, describes, rfl⟩
  exact placed_of_named laws wf wf formed empty describes A.roots rfl cover alive n A
    fun _ _ _ _ => named_entering A

end Kernel.DescribeProof.SavedPlaces
