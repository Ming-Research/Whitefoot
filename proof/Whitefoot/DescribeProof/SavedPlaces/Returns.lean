module

public import Whitefoot.DescribeProof.HeldReferences.Returns
public import Whitefoot.DescribeProof.SavedPlaces.Slots
public import Whitefoot.DescribeProof.SavedPlaces.Sources
public import Whitefoot.StateProof.Header.ReturnedPlaces

/-!
# Saved locations after a call [STATE-6, REF-1]

Only an old binding can have a known target. Its content is unchanged,
but the version at the target root can be new. Use the same location
for the old version, the returned store and the version written by the
row. No intermediate reference is needed at the return. The run a part was
taken of need not be valid then. What the return keeps above the part it
keeps above the run (`SourceUnder`), so both are shown the same way.
-/

@[expose] public section


namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.HeaderArrived StateProof.SavedInput HeldReferences

variable {σ : StateSetting} {S T : State σ} {v w : SValuation} {a b : ArrivalAt σ}

/-- A row may change the version name even when no part of this
particular path was written. What is shown of the version the root has after
the call is said in the caller's names, and read in the continuation's. -/
theorem NamedReference.returned {t : RefTarget} {x root : String} {g : Held}
    (wf : S.WellFormed = true) (wt : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (keeps : KeepsInputs S v w)
    (hx : S.has x = true) (place : w.place = v.place) (formal : T.formal? root = S.formal? root)
    (writes : ∀ ev, S.rootVer root = some ev →
      NamesHeld σ (S.locationsOf t x) root (S.projectionOf root) (v.place root)
        ((S.projectionOf root).bind (contentIn (evalAll σ v S))) (S.tyOf ev) (S.tyOf x) g
        [contentValue (evalAll σ v S) ev, ownedOf (rootContent S a root)] →
      ∃ y, T.rootVer root = some y ∧ T.tyOf y = S.tyOf ev ∧
        NamesHeld σ (S.locationsOf t x) root (S.projectionOf root) (v.place root)
          ((S.projectionOf root).bind (contentIn (evalAll σ v S))) (S.tyOf ev) (S.tyOf x) g
          [contentValue (evalAll σ w T) y, ownedOf (rootContent T b root)])
    (n : NamedReference S v a x root g (S.locationsOf t x)) :
    NamedReference T w b x root g (T.locationsOf t x) := by
  obtain ⟨ev, ver, names⟩ := n
  obtain ⟨y, now, type, held⟩ := writes ev ver names
  have proj : T.projectionOf root = S.projectionOf root := by
    unfold State.projectionOf
    rw [formal]
  have parent : (S.projectionOf root).bind (contentIn (evalAll σ w T)) =
      (S.projectionOf root).bind (contentIn (evalAll σ v S)) := by
    cases hp : S.projectionOf root with
    | none => rfl
    | some c =>
      obtain ⟨d, found, _, rfl⟩ := projection_formal hp
      exact ClauseReads.content_shared wf wf wt (fun _ h => h) sub keeps
        (has_of_isVal (wf_known wf (root, d) (known_of_formal found)).2)
  refine ⟨y, now, ?_⟩
  rw [Locations.locations_in t wf wt sub hx, proj, place, parent, type, tyOf_cases wf wt sub (.inl hx)]
  exact held

open StateProof.Extend

/-- Even a vacant slot is named by the tag and part count of its ancestors. -/
def ReturnedHeads (S : State σ) (v : SValuation) (a b : ArrivalAt σ) : Prop :=
  ∀ r x p g, (r, x) ∈ S.roots → S.formal? r = none → referentBinding r = none →
    a.place r = some p → σ.refValid a.history p.root = true → σ.refValid b.history p.root = true →
    contentIn (evalAll σ v S) x = some g →
    ∀ c ∈ heldPlaces g, ∀ d : Place, d.covers c = true → d ≠ c → SameHead a.store b.store d

theorem PlacesNamed.returned {info : CallInfo σ} {A : Place → σ.Ty → Prop} {P : Prop}
    (laws : StateLaws σ) (wf : S.WellFormed = true) (formed : info.formedIn S = true)
    (cover : CoversUnder σ S a v) (after : CoversUnder σ (callContinuation σ S info) b w)
    (keeps : KeepsInputs S v w) (place : b.place = a.place) (took : b.took = a.took)
    (al : AliveNumbers S v a A) (valid : ValidBefore S a b) (kept : NumberSurvives P S v a b) (hp : P)
    (above : ReturnedHeads S v a b)
    (writes : ∀ r x p t g ty ev, (r, x) ∈ S.roots → S.placesKnown x = true → b.place r = some p →
      σ.refValid b.history p.root = true →
      (S.targetsOf S.nodes.length x).filter (RefTarget.selected v (evalAll σ v S)) = [t] →
      contentIn (evalAll σ v S) x = some g → ReferentThere σ b.store ty g →
      (∀ c ∈ heldPlaces g, ∀ d : Place, d.covers c = true → d ≠ c → SameHead a.store b.store d) →
      S.rootVer t.root = some ev →
      NamesHeld σ (S.locationsOf t x) t.root (S.projectionOf t.root) (v.place t.root)
        ((S.projectionOf t.root).bind (contentIn (evalAll σ v S))) (S.tyOf ev) (S.tyOf x) g
        [contentValue (evalAll σ v S) ev, ownedOf (rootContent S a t.root)] →
      ∀ y h, SourceUnder S v t.root h g → (∀ q ∈ heldPlaces h, ∃ c, c ∈ heldPlaces g) →
      NamesHeld σ (S.locationsOf t y) t.root (S.projectionOf t.root) (v.place t.root)
        ((S.projectionOf t.root).bind (contentIn (evalAll σ v S))) (S.tyOf ev) (S.tyOf y) h
        [contentValue (evalAll σ v S) ev, ownedOf (rootContent S a t.root)] →
      let U := callContinuation σ S info
      ∃ z, U.rootVer t.root = some z ∧ U.tyOf z = S.tyOf ev ∧
        NamesHeld σ (S.locationsOf t y) t.root (S.projectionOf t.root) (v.place t.root)
          ((S.projectionOf t.root).bind (contentIn (evalAll σ v S))) (S.tyOf ev) (S.tyOf y) h
          [contentValue (evalAll σ w U) z, ownedOf (rootContent U b t.root)])
    (n : PlacesNamed S v a) : PlacesNamed (callContinuation σ S info) w b := by
  let U := callContinuation σ S info
  have more := callContinuation_wf laws (wellFormed_iff.1 wf) formed
  have wt : U.WellFormed = true := more.2.wellFormed
  have sub : ∀ n ∈ S.nodes, n ∈ U.nodes := more.1.nodes
  have quiet := (callContinuation_quiet laws (wellFormed_iff.1 wf) formed).1
  have versions := CallReads.callValued_versions wf info (callFormed_of formed).formed.nodes
  have formal : ∀ r, U.formal? r = S.formal? r :=
    JoinCovered.formal_same wf wt (quiet.known.trans versions.known)
  intro r x mem known ref p at_ still t one g held
  have old := (call_root_version laws wf formed mem).resolve_right (by
    rintro ⟨_, unknown, _⟩
    rw [unknown] at known
    cases known)
  have hx := has_of_isVer (wf_rootVer wf _ old)
  rw [known_in wf wt sub hx] at known
  rw [tyOf_cases wf wt sub (.inl hx)] at ref
  obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.1 ref
  obtain ⟨u, typed, refer⟩ := Option.bind_eq_some_iff.1 hty
  have clean := al.clean r x u old
  have plain : S.formal? r = none := by
    cases eq : S.formal? r with
    | none => rfl
    | some => rw [clean (.inl (by rw [eq]; rfl)) typed (by rw [refer]; rfl)] at known; cases known
  have localRoot : referentBinding r = none := by
    cases eq : referentBinding r with
    | none => rfl
    | some => rw [clean (.inr (by rw [eq]; rfl)) typed (by rw [refer]; rfl)] at known; cases known
  have posA : a.place r = some p := by rw [← place]; exact at_
  have content := ((ordinary_held after mem ((formal r).trans plain) at_).1.symm.trans held)
  rw [content_kept wf wt sub keeps hx] at content
  have live := valid.known cover al old localRoot posA content typed refer known still
  rw [selected_shared wf wt sub keeps (after.1.trans (took.trans cover.1.symm)) hx] at one
  refine (
    n r x old known ref p posA live t one g ((ordinary_held cover old plain posA).1.trans content)).map (tyOf_cases wf wt sub (.inl hx)) ?_
  rintro ⟨own, level, source⟩
  have heads := above r x p g old plain localRoot posA live still content
  obtain ⟨_, there, _⟩ := kept r x p g u ty old posA live still content typed refer known
  obtain ⟨ev, ver, names⟩ := id own
  have placeT : w.place = v.place := after.2.1.trans (place.trans cover.2.1.symm)
  have carry : ∀ {y : String} {h : Held}, S.has y = true → SourceUnder S v t.root h g →
      (∀ q ∈ heldPlaces h, ∃ c, c ∈ heldPlaces g) → NamedReference S v a y t.root h (S.locationsOf t y) →
      NamedReference U w b y t.root h (U.locationsOf t y) := by
    intro y h hy under some_ was
    refine was.returned wf wt sub keeps hy placeT (formal t.root) fun ev' ver' names' => ?_
    have same : ev' = ev := Option.some.inj (ver'.symm.trans ver)
    rw [same] at names' ⊢
    exact writes r x p t g ty ev old known at_ still one content (there hp) heads ver names y h under some_ names'
  refine ⟨carry hx level (fun q hq => ⟨q, hq⟩) own,
    level.kept wf wt sub keeps (congrFun placeT t.root) (formal t.root), fun y below cap => ?_⟩
  obtain ⟨h, has, value, some_, under, was⟩ := source y below cap
  exact ⟨h, has_of_sub sub has, (content_kept wf wt sub keeps has).trans value, some_,
    under.kept wf wt sub keeps (congrFun placeT t.root) (formal t.root), carry has under (fun _ _ => some_) was⟩

end Kernel.DescribeProof.SavedPlaces
