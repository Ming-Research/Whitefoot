import Whitefoot.SourceSites
import Whitefoot.OwnProofs.Overlap

/-!
# Two premises of part L12 for every code with sites from a source

Part L12's statements about overlapped executions take, of a code, that the
judgment's separations hold of the places its views stand for
(`SeparationSound`) and that the implementation's choice takes only sites
the judgment permits (`PermittedChoice`). For a source's code with sites
(`SiteCode`, `SourceSites.lean`) the first holds whatever the sites are:
every view is a run of statements, never a loop with a certificate, its
separations are the one overlap judgment (`siteSeparate`), and a view's
place stands only for the whole binding of the root's first activation it
names (`siteDenotes`), so two places the judgment separates name two
bindings. The second holds once each site's own view is permitted under the
code's judges: every other key has the view of a site with no member.
A test reads the views' places by a function, `sitePlace?`, equal to the
denotation (`sitePlace_eq_some_iff`).
-/

namespace Kernel

/-- Every view of a code with sites is a run of statements. -/
theorem SiteCode.views_run (c : SiteCode) (o : StrandId) (n : Nat) : ∃ ms, c.views o n = .run ms := by
  unfold SiteCode.views
  split
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- The judgment never separates a place from itself. -/
theorem siteSeparate_self (p : SitePlace) : siteSeparate p p = .unproved := by
  unfold siteSeparate overlapsR
  rw [judge_self]
  decide

/-- The judgment's separations of a code with sites hold of the bindings
its views' places stand for. -/
theorem siteCode_separationSoundIn (c : SiteCode) (act : ActId) :
    SeparationSound c.judges c.views (siteDenotesIn act) := by
  intro o n k k' p q x y _ hp hq hsep
  obtain ⟨_, r, rfl, rfl⟩ := hp
  obtain ⟨_, r', rfl, rfl⟩ := hq
  have hproved : siteSeparate ⟨.binding r, []⟩ ⟨.binding r', []⟩ = .proved := by
    rcases hsep with h | ⟨_, l, _, _, hv, _, _⟩
    · exact h
    · obtain ⟨ms, hms⟩ := SiteCode.views_run c o n
      rw [hms] at hv
      cases hv
  by_cases hr : r = r'
  · subst hr
    rw [siteSeparate_self] at hproved
    cases hproved
  · have hr' : r' ≠ r := fun h => hr h.symm
    simp [Place.overlaps, Place.covers, Place.binding, hr, hr']

theorem siteCode_separationSound (c : SiteCode) : SeparationSound c.judges c.views siteDenotes :=
  siteCode_separationSoundIn c ([], 0)

/-- The function `sitePlaceIn?` gives exactly the place `siteDenotesIn`
relates a view's place to. -/
theorem sitePlaceIn_eq_some_iff (act : ActId) (o : StrandId) (n k : Nat) (q : SitePlace) (x : Place) :
    sitePlaceIn? act o n k q = some x ↔ siteDenotesIn act o n k q x := by
  show sitePlaceIn? act o n k q = some x ↔ (o = [] ∧ ∃ r, q = ⟨.binding r, []⟩ ∧ x = Place.binding act r)
  by_cases hq : o = [] ∧ ∃ r, q = (⟨.binding r, []⟩ : SitePlace)
  · obtain ⟨rfl, r, rfl⟩ := hq
    have e : sitePlaceIn? act [] n k ⟨.binding r, []⟩ = some (Place.binding act r) := rfl
    rw [e]
    constructor
    · intro h
      cases h
      exact ⟨rfl, r, rfl, rfl⟩
    · rintro ⟨-, r', h, rfl⟩
      cases h
      rfl
  · have e : sitePlaceIn? act o n k q = none := by
      obtain ⟨root, steps⟩ := q
      cases o <;> cases root <;> cases steps <;> first | rfl | exact (hq ⟨rfl, _, rfl⟩).elim
    rw [e]
    constructor
    · intro h
      cases h
    · rintro ⟨ho, r, hr, -⟩
      exact (hq ⟨ho, r, hr⟩).elim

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
