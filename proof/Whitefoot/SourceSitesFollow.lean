import Whitefoot.SourceSites

/-!
# Control goes from one member of a site to the next at once

`sitesOf` extends a run of calls only to a statement that the one before it is
followed by at once, so no join stands between two members of a site it
derives (`sitesFollow_of_sitesOf`). `SitesFollow` states it of any code, since
a code may list any sites and a join a site steps over is never made
(`Fixtures/JoinsDefined.lean`).
-/

namespace Kernel

private theorem foldl_keeps {A B : Type} {K : B → Prop} {f : B → A → B} (step : ∀ b a, K b → K (f b a)) :
    ∀ (l : List A) (b : B), K b → K (l.foldl f b)
  | [], _, h => h
  | a :: l, b, h => foldl_keeps step l (f b a) (step b a h)

/-- Member `k` of a site, by its position. -/
def SourceSite.member (s : SourceSite) (k : Nat) : SPos := s.first.dropLast ++ [s.first.getLast?.getD 0 + k]

/-- Each member of a site is followed at once by the next: control goes from
one to the other with nothing between them, so no join of an earlier start
stands there [WAIT-3, PAR-1]. A site across a join would leave the start
unjoined, since the site goes on past the join's point. -/
def SitesFollow (c : SiteCode) : Prop :=
  ∀ s ∈ c.sites, ∀ f, c.base.source.fn? s.fn = some f →
    ∀ j, j + 1 < s.count → following f.body (s.member j) = some (s.member (j + 1), 0)

private theorem runLength_follows (prm : RowParams) (src : Source) (f : SourceFn) (b : SPos) (i len : Nat) :
    ∀ j, j + 1 < runLength prm src f b i len →
      following f.body (b ++ [i + j]) = some (b ++ [i + (j + 1)], 0) := by
  unfold runLength
  refine foldl_keeps (K := fun k => ∀ j, j + 1 < k →
    following f.body (b ++ [i + j]) = some (b ++ [i + (j + 1)], 0)) ?_ _ _ (fun j h => by omega)
  intro best count before
  dsimp only
  split
  · rename_i longer
    simp only [Bool.and_eq_true, beq_iff_eq] at longer
    obtain ⟨⟨next, goes⟩, _⟩ := longer
    intro j h
    by_cases inner : j + 1 < best
    · exact before j inner
    · by_cases first : best = 0
      · omega
      · have last : j = best - 1 := by omega
        subst last
        rw [show i + (best - 1) = i + best - 1 by omega, show i + (best - 1 + 1) = i + best by omega]
        exact goes
  · exact before

private theorem blockSites_follow (prm : RowParams) (src : Source) (f : SourceFn) (b : SPos) (len : Nat) :
    ∀ (fuel i : Nat), ∀ s ∈ blockSites prm src f b len fuel i,
      s.fn = f.name ∧ ∀ j, j + 1 < s.count → following f.body (s.member j) = some (s.member (j + 1), 0)
  | 0, _, s, h => by simp [blockSites] at h
  | fuel + 1, i, s, h => by
    simp only [blockSites] at h
    split at h
    · simp at h
    · split at h
      · rcases List.mem_cons.mp h with rfl | h
        · refine ⟨rfl, fun j more => ?_⟩
          have goes := runLength_follows prm src f b i len j more
          simpa only [SourceSite.member, List.dropLast_concat, List.getLast?_concat, Option.getD_some] using goes
        · exact blockSites_follow prm src f b len fuel _ s h
      · exact blockSites_follow prm src f b len fuel _ s h

private theorem named_once : ∀ {fs : List SourceFn}, (fs.map (·.name)).Nodup → ∀ {f g : SourceFn},
    f ∈ fs → g ∈ fs → f.name = g.name → f = g
  | [], _, _, _, hf, _, _ => by cases hf
  | x :: xs, once, f, g, hf, hg, same => by
    rw [List.map_cons, List.nodup_cons] at once
    rcases List.mem_cons.mp hf with here | inF <;> rcases List.mem_cons.mp hg with there | inG
    · exact here.trans there.symm
    · exact absurd (List.mem_map.mpr ⟨g, inG, same.symm.trans (congrArg _ here)⟩) once.1
    · exact absurd (List.mem_map.mpr ⟨f, inF, same.trans (congrArg _ there)⟩) once.1
    · exact named_once once.2 inF inG same

/-- The sites a source's code derives hold no join between two members, where
no two functions of the source have one name. -/
theorem sitesFollow_of_sitesOf (base : SourceCodeK) (once : (base.source.fns.map (·.name)).Nodup) :
    SitesFollow (siteCodeOf base) := by
  intro s hs f fn
  have hs : s ∈ sitesOf base.params base.source := hs
  unfold sitesOf at hs
  obtain ⟨g, hg, hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨b, _, hs⟩ := List.mem_flatMap.mp hs
  split at hs
  · obtain ⟨name, goes⟩ := blockSites_follow _ _ _ _ _ _ _ s hs
    have found : f.name = s.fn := by simpa using List.find?_some fn
    obtain rfl : f = g := named_once once (List.mem_of_find?_eq_some fn) hg (found.trans name)
    exact goes
  · simp at hs

end Kernel
