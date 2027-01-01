module

public import Whitefoot.SourceSites
public import Whitefoot.OwnProofs.Overlap

/-!
# Two premises of part L12 for every code with sites from a source

Part L12's statements about overlapped executions take, of a code, that the
judgment's separations hold of the places its views stand for
(`SeparationSound`) and that the implementation's choice takes only sites
the judgment permits (`PermittedChoice`). For a source's code with sites
(`SiteCode`, `SourceSites.lean`) the first holds whatever the sites are: its
separations, a certificate's with them, are the one overlap judgment
(`siteSeparate`), and a view's place stands only for a whole binding of the
root's first activation that a statement of a run accesses itself
(`siteDenotes`), so two places the judgment separates name two bindings,
whatever the derivation answers. The second holds once each site's own view is
permitted under the code's judges: every other key has the view of a site with no
member.
A test reads the views' places by a function, `sitePlace?`, equal to the
denotation (`sitePlace_eq_some_iff`).
-/

@[expose] public section


namespace Kernel

/-- The judgment never separates a binding from itself where two members begin
with their accesses of it, whatever a certificate adds. Two members may write one
binding each under a condition the other's excludes, further in. -/
theorem siteSeparate_binding {src : Source} (R : SoloReader src) (ask : Option (List Stated)) {p q : SitePlace}
    {r : String} (dp : p.direct = true) (dq : q.direct = true) (hp : p.place = ⟨.binding r, []⟩ ∧ p.current = none)
    (hq : q.place = ⟨.binding r, []⟩ ∧ q.current = none) : siteSeparate R ask p q = .unproved := by
  have same : ∀ shared answers, separatedBy shared answers p q = false := by
    intro shared answers
    unfold separatedBy SitePlace.loc
    rw [hp.1, hp.2, hq.1, hq.2]
    show ((judge siteCells answers ⟨.binding r, []⟩ ⟨.binding r, []⟩ == .disjoint) && _) = false
    rw [judge_self]
    rfl
  have never : ∀ states holds, neverBoth src p q states holds = false := by
    intro states holds
    unfold neverBoth
    rw [dp, dq]
    rfl
  unfold siteSeparate
  dsimp only
  rw [same, never]
  rfl

/-- The judgment's separations of a code with sites hold of the bindings its
views' places stand for. -/
theorem siteCode_separationSoundIn (c : SiteCode) (act : ActId) :
    SeparationSound c.judges c.views (siteDenotesIn act) := by
  intro o n k k' p q x y _ hp hq hsep
  obtain ⟨_, dp, r, hp, rfl⟩ := hp
  obtain ⟨_, dq, r', hq, rfl⟩ := hq
  by_cases hr : r = r'
  · subst hr
    exfalso
    rcases hsep with h | ⟨_, _, _, rels, _, _, h⟩
    · have h : siteSeparate (memberReads c.base.params c.base.source) none p q = .proved := h
      rw [siteSeparate_binding _ _ dp dq hp hq] at h
      cases h
    · have h : siteSeparate (memberReads c.base.params c.base.source) (some rels) p q = .proved := h
      rw [siteSeparate_binding _ _ dp dq hp hq] at h
      cases h
  · have hr' : r' ≠ r := fun h => hr h.symm
    simp [Place.clashes, Place.overlaps, Place.covers, Place.binding, hr, hr']

theorem siteCode_separationSound (c : SiteCode) : SeparationSound c.judges c.views siteDenotes :=
  siteCode_separationSoundIn c ([], 0)

/-- The function `sitePlaceIn?` gives exactly the place `siteDenotesIn`
relates a view's place to. -/
theorem sitePlaceIn_eq_some_iff (act : ActId) (o : StrandId) (n k : Nat) (q : SitePlace) (x : Place) :
    sitePlaceIn? act o n k q = some x ↔ siteDenotesIn act o n k q x := by
  show sitePlaceIn? act o n k q = some x ↔
    (o = [] ∧ q.direct = true ∧ ∃ r, (q.place = ⟨.binding r, []⟩ ∧ q.current = none) ∧ x = Place.binding act r)
  unfold sitePlaceIn?
  cases o with
  | cons a o =>
    constructor
    · intro h
      cases h
    · rintro ⟨h, _⟩
      cases h
  | nil =>
    cases direct : q.direct with
    | false =>
      constructor
      · intro h
        cases h
      · rintro ⟨-, h, _⟩
        cases h
    | true =>
      obtain ⟨⟨⟨root, steps⟩, offsets, current⟩, fn, path, depth, here, mayHold, withheld⟩ := q
      constructor
      · intro h
        cases root <;> cases steps <;> cases current <;> cases h
        exact ⟨rfl, rfl, _, ⟨rfl, rfl⟩, rfl⟩
      · rintro ⟨-, -, r, ⟨h, hc⟩, rfl⟩
        cases h
        cases hc
        rfl

theorem sitePlace_eq_some_iff (o : StrandId) (n k : Nat) (q : SitePlace) (x : Place) :
    sitePlace? o n k q = some x ↔ siteDenotes o n k q x :=
  sitePlaceIn_eq_some_iff ([], 0) o n k q x

/-- A code with sites whose every site's view is permitted under its judges
makes every choice of the implementation a permitted one. -/
theorem siteCode_permittedChoice (c : SiteCode)
    (h : ∀ n s, c.sites[n]? = some s → (c.views [] n).permits c.judges = true) (env : Env) :
    PermittedChoice c.judges c.views env := by
  intro o n _
  by_cases ho : o.isEmpty = true
  · have ho' : o = [] := List.isEmpty_iff.mp ho
    subst ho'
    cases hs : c.sites[n]? with
    | some s => exact h n s hs
    | none =>
      unfold SiteCode.views
      simp [hs, SiteView.permits, Judges.runPermits]
  · unfold SiteCode.views
    simp [ho, SiteView.permits, Judges.runPermits]

end Kernel
