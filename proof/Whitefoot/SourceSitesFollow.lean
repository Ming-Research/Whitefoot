import Whitefoot.ContextParts

/-!
# Control goes from one member of a site to the next at once

A launch refuses a member that the next one does not directly follow
(`siteMember`, `SourceSite.leadsOn`), so no join stands between two members of
a site that is formed (`sitesFollow_of_formed`). Such a site stands in a
function of the source, so a row that a source's code ran does
(`SiteCode.has_of_ran`).
-/

namespace Kernel

/-- Member `k` of a site, by its position. -/
def SourceSite.member (s : SourceSite) (k : Nat) : SPos := s.first.dropLast ++ [s.first.getLast?.getD 0 + k]

/-- Each member of a site is followed at once by the next: control goes from
one to the other with nothing between them, so no join of an earlier start
stands there [WAIT-3, PAR-1]. A site across a join would leave the start
unjoined, since the site goes on past the join's point. -/
def SitesFollow (c : SiteCode) : Prop :=
  ∀ s ∈ c.sites, ∀ f, c.base.source.fn? s.fn = some f →
    ∀ j, j + 1 < s.count → following f.body (s.member j) = some (s.member (j + 1), 0)

/-- The members of a formed site follow each other at once. -/
theorem sitesFollow_of_formed {c : SiteCode} (formed : SitesFormed c) : SitesFollow c := by
  intro s hs f fn j lt
  obtain ⟨_, _, f', fn', entries⟩ := formed s hs
  rw [fn] at fn'
  cases fn'
  obtain ⟨e, ok⟩ := entries ([], 0) (s.member j) (List.mem_map.2 ⟨j, List.mem_range.2 (Nat.lt_of_succ_lt lt), rfl⟩)
  have leads : s.leadsOn f (s.member j) = true := by
    unfold siteMember at ok
    repeat' split at ok
    all_goals first
      | (cases ok; done)
      | assumption
  simp only [SourceSite.leadsOn, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at leads
  rcases leads with last | next
  · exfalso
    obtain ⟨m, count⟩ : ∃ m, s.count = m + 1 := ⟨s.count - 1, by omega⟩
    have final : s.positions.getLast? = some (s.member m) := by
      unfold SourceSite.positions
      rw [count, List.range_succ, List.map_append, List.map_singleton, List.getLast?_concat]
      rfl
    rw [final] at last
    have same := congrArg List.getLast? (Option.some.inj last)
    simp only [SourceSite.member, List.getLast?_concat, Option.some.injEq] at same
    omega
  · have goes : following f.body (s.member j) =
        some ((s.member j).dropLast ++ [(s.member j).getLast?.getD 0 + 1], 0) := by
      unfold following
      rw [next]
      rfl
    rw [goes]
    simp only [SourceSite.member, List.dropLast_concat, List.getLast?_concat, Option.getD_some, Nat.add_assoc]

/-- A row of a source's code that ran to its end stands in a function of the
source: the code has no other row, but the one that says so. -/
theorem SiteCode.has_of_ran {c : SiteCode} (formed : SitesFormed c) {pt : SourcePt} {act : ActId} {r : StrandReach}
    {s store : Store} {acc events : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow r (Code.rowAt c pt act) s acc = .ok store events ctl) : c.base.source.has pt := by
  change execRow r (c.rowAt pt act) s acc = _ at ran
  show (c.base.source.fn? pt.fn).isSome = true
  cases site : c.siteAt pt with
  | some z =>
    have fn : z.fn = pt.fn := by
      have at_ := List.find?_some site
      simp only [Bool.and_eq_true, beq_iff_eq] at at_
      exact at_.1
    obtain ⟨_, _, f, found, _⟩ := formed z (List.mem_of_find?_eq_some site)
    rw [← fn, found]
    rfl
  | none =>
    simp only [SiteCode.rowAt, site] at ran
    cases found : c.base.source.fn? pt.fn with
    | some f => rfl
    | none =>
      cases called : pt.caller <;>
        · simp only [sourceRowOf, sourceRowWith, found, called, execRow] at ran
          cases ran

end Kernel
