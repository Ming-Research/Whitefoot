import Whitefoot.DescribeProof.HeldReferences.Returns
import Whitefoot.DescribeProof.SavedPlaces.Slots
import Whitefoot.StateProof.Header.ReturnedPlaces

/-!
# Saved locations after a call [STATE-6, REF-1]

Only an old binding can have a known target. Its content is unchanged,
but the version at the target root can be new. Use the same location
for the old version, the returned store and the version written by the
row. No intermediate reference is needed at the return.
-/

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.HeaderArrived StateProof.SavedInput HeldReferences

variable {σ : StateSetting} {S T : State σ} {v w : SValuation} {a b : ArrivalAt σ}

/-- A row may change the version name even when no part of this
particular path was written. -/
theorem NamedReference.returned {t : RefTarget} {x root : String} {g : Held} {ty : σ.Ty}
    (wf : S.WellFormed = true) (wt : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (keeps : KeepsInputs S v w)
    (hx : S.has x = true) (place : w.place = v.place) (formal : T.formal? root = S.formal? root)
    (cover : CoversUnder σ S a v) (after : CoversUnder σ T b w)
    (beforeRoots : S.formalsRooted = true) (afterRoots : T.formalsRooted = true)
    (there : ReferentThere σ b.store ty g) (tags : ∀ p ∈ heldPlaces g, Above a.store b.store p)
    (writes : ∀ ev, S.rootVer root = some ev → ∃ y Q, T.rootVer root = some y ∧ T.tyOf y = S.tyOf ev ∧
      CallWrites.Became Q Q (rootContent T b root) (contentIn (evalAll σ w T) y) (contentIn (evalAll σ v S) ev))
    (n : NamedReference S v a x root g (S.locationsOf t x)) :
    NamedReference T w b x root g (T.locationsOf t x) := by
  obtain ⟨ev, ver, names⟩ := n
  obtain ⟨y, Q, now, type, wrote⟩ := writes ev ver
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
  have post := root_storeView after (captured_rooted after afterRoots) now
  rw [proj, place, parent] at post
  rw [Writes.contentValue_eq, root_storeView cover (captured_rooted cover beforeRoots) ver] at names
  refine ⟨y, now, ?_⟩
  rw [Locations.locations_in t wf wt sub hx, proj, place, parent, type, tyOf_cases wf wt sub (.inl hx),
    Writes.contentValue_eq, post]
  exact names.returned there tags post wrote

open StateProof.Extend

theorem PlacesNamed.returned {info : CallInfo σ} {A : Place → σ.Ty → Prop} {P : Prop}
    (laws : StateLaws σ) (wf : S.WellFormed = true) (formed : info.formedIn S = true)
    (cover : CoversUnder σ S a v) (after : CoversUnder σ (callContinuation σ S info) b w)
    (beforeRoots : S.formalsRooted = true) (afterRoots : (callContinuation σ S info).formalsRooted = true)
    (keeps : KeepsInputs S v w) (place : b.place = a.place) (took : b.took = a.took)
    (al : Alive σ S v a A) (valid : ValidBefore S a b) (kept : Survives P S v a b A) (hp : P)
    (writes : ∀ root ev, S.rootVer root = some ev →
      let U := callContinuation σ S info
      ∃ y Q, U.rootVer root = some y ∧ U.tyOf y = S.tyOf ev ∧
        CallWrites.Became Q Q (rootContent U b root) (contentIn (evalAll σ w U) y) (contentIn (evalAll σ v S) ev))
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
  have was := n r x old known ref p posA live t one g ((ordinary_held cover old plain posA).1.trans content)
  obtain ⟨_, there, tags⟩ := kept r x p g u ty old posA live still content typed refer known
  exact was.returned wf wt sub keeps hx (after.2.1.trans (place.trans cover.2.1.symm)) (formal t.root)
    cover after beforeRoots afterRoots (there hp) tags (writes t.root)

end Kernel.DescribeProof.SavedPlaces
