import Whitefoot.SourceSites
import Whitefoot.OwnProofs.Overlap

/-!
# Two premises of part L12 for every code with sites from a source

Part L12's statements about overlapped executions take, of a code, that the
judgment's separations hold of the places its views stand for
(`SeparationSound`) and that the implementation's choice takes only sites
the judgment permits (`PermittedChoice`). For a source's code with sites
(`SiteCode`, `SourceSites.lean`) the first holds whatever the sites are, where no
member makes an access under a condition (`Source.narrows`): its separations, a certificate's with them, are the one overlap judgment
(`siteSeparate`), and a view's place stands only for the whole binding of the
root's first activation it names (`siteDenotes`), so two places the judgment
separates name two bindings, whatever the derivation answers. The second holds once each site's own view is permitted under the
code's judges: every other key has the view of a site with no member.
A test reads the views' places by a function, `sitePlace?`, equal to the
denotation (`sitePlace_eq_some_iff`).
-/

namespace Kernel

/-- In a source where no member makes an access under a condition, the judgment
never separates a binding from itself, whatever a certificate adds. In another,
two members may write one binding each under a condition the other's excludes. -/
theorem siteSeparate_binding (prm : RowParams) {src : Source} (plain : src.narrows = false)
    (ask : Option (List Stated)) {p q : SitePlace}
    {r : String} (hp : p.place = ⟨.binding r, []⟩) (hq : q.place = ⟨.binding r, []⟩) :
    siteSeparate prm src ask p q = .unproved := by
  have same : ∀ shared answers, separatedBy shared answers p q = false := by
    intro shared answers
    unfold separatedBy SitePlace.loc
    rw [hp, hq]
    show (judge siteCells answers ⟨.binding r, []⟩ ⟨.binding r, []⟩ == .disjoint) = false
    rw [judge_self]
    rfl
  have never : ∀ states holds, neverBoth src states holds = false := by
    intro states holds
    unfold neverBoth
    rw [plain]
    rfl
  unfold siteSeparate
  dsimp only
  rw [same, never]
  rfl

/-- The judgment's separations of a code with sites, no member of which makes an
access under a condition, hold of the bindings its views' places stand for. -/
theorem siteCode_separationSound (c : SiteCode) (plain : c.base.source.narrows = false) :
    SeparationSound c.judges c.views siteDenotes := by
  intro o n k k' p q x y _ hp hq hsep
  obtain ⟨_, r, hp, rfl⟩ := hp
  obtain ⟨_, r', hq, rfl⟩ := hq
  by_cases hr : r = r'
  · subst hr
    exfalso
    rcases hsep with h | ⟨_, _, _, rels, _, _, h⟩
    · have h : siteSeparate c.base.params c.base.source none p q = .proved := h
      rw [siteSeparate_binding _ plain _ hp hq] at h
      cases h
    · have h : siteSeparate c.base.params c.base.source (some rels) p q = .proved := h
      rw [siteSeparate_binding _ plain _ hp hq] at h
      cases h
  · have hr' : r' ≠ r := fun h => hr h.symm
    simp [Place.overlaps, Place.covers, Place.binding, hr, hr']

/-- The function `sitePlace?` gives exactly the place `siteDenotes` relates
a view's place to. -/
theorem sitePlace_eq_some_iff (o : StrandId) (n k : Nat) (q : SitePlace) (x : Place) :
    sitePlace? o n k q = some x ↔ siteDenotes o n k q x := by
  show sitePlace? o n k q = some x ↔ (o = [] ∧ ∃ r, q.place = ⟨.binding r, []⟩ ∧ x = Place.binding ([], 0) r)
  obtain ⟨⟨root, steps⟩, offsets, fn, path, depth, here, mayHold⟩ := q
  cases o with
  | cons a o =>
    constructor
    · intro h
      cases h
    · rintro ⟨h, _⟩
      cases h
  | nil =>
    constructor
    · intro h
      cases root <;> cases steps <;> cases h
      exact ⟨rfl, _, rfl, rfl⟩
    · rintro ⟨-, r, h, rfl⟩
      cases h
      rfl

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
