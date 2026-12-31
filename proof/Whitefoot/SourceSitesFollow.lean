module

public import Whitefoot.ContextParts

/-!
# Control goes from one member of a run to the next at once

A launch refuses a member that the next one does not directly follow
(`siteMember`, `SourceSite.leadsOn`), so no join stands between two members of
a run that is formed, and no statement of a member of a formed site starts a
context (`sitesFollow_of_formed`). A row run outside a member stands in a
function of the source (`SiteCode.has_of_ran`).
-/

@[expose] public section


namespace Kernel

/-- Member `k` of a site, by its position. -/
def SourceSite.member (s : SourceSite) (k : Nat) : SPos := s.first.dropLast ++ [s.first.getLast?.getD 0 + k]

/-- Each member of a run is followed at once by the next: control goes from
one to the other with nothing between them, so no join of an earlier start
stands there [WAIT-3, PAR-1]. A site across a join would leave the start
unjoined, since the site goes on past the join's point. And no statement of a
member starts a context, which waits [WAIT-1]: the member's own activation
would owe its join. -/
structure SitesFollow (c : SiteCode) : Prop where
  next : ∀ s ∈ c.sites, s.form = .run → ∀ f, c.base.source.fn? s.fn = some f →
    ∀ j, j + 1 < s.count → following f.body (s.member j) = some (s.member (j + 1), 0)
  startless : ∀ w, c.hasMember w = true → ∀ f, c.base.source.fn? w.fn = some f → ∀ p t, w.region <+: p →
    stmtAt f.body p = some t → spawnBinding? t = none ∧ spawnStatement? t = none

/-- The statement at a formed run's position leads to the next one directly. -/
theorem siteMember_leadsOn {prm : RowParams} {src : Source} {s : SourceSite} {f : SourceFn}
    {inside : Option MemberAt} {act : ActId} {refs : List (String × Held)} {p : SPos}
    {e : SourcePt × List (String × Held)} (ok : siteMember prm src s f inside act refs p = .ok e) :
    s.leadsOn f p = true := by
  unfold siteMember at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok
    · split at ok
      · cases ok
      · rename_i leads
        simpa using leads

/-- Recover the source member whose region a live member uses. -/
theorem SiteCode.member_region {c : SiteCode} {w : MemberAt} (hw : c.hasMember w = true) :
    ∃ s ∈ c.sites, s.fn = w.fn ∧ ∃ m ∈ s.solo, m.region = w.region := by
  unfold SiteCode.hasMember at hw
  rcases Bool.or_eq_true_iff.mp hw with run | loop
  · obtain ⟨s, hs, at_⟩ := List.any_eq_true.mp run
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at at_
    obtain ⟨⟨name, form⟩, here⟩ := at_
    refine ⟨s, hs, name, .statement s.first w.region, ?_, rfl⟩
    unfold SourceSite.solo
    rw [form]
    exact List.mem_map.mpr ⟨_, here, rfl⟩
  · obtain ⟨last, loop⟩ := Bool.and_eq_true_iff.mp loop
    have last : w.region.getLast? = some 0 := by simpa using last
    obtain ⟨s, hs, at_⟩ := List.any_eq_true.mp loop
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at at_
    obtain ⟨⟨name, form⟩, first⟩ := at_
    have region : s.first ++ [0] = w.region := by
      obtain ⟨init, eq⟩ := List.getLast?_eq_some_iff.mp last
      rw [first, eq, List.dropLast_concat]
    refine ⟨s, hs, name, .iteration s.first, ?_, region⟩
    unfold SourceSite.solo
    cases kind : s.form with
    | run => exact absurd kind form
    | loop | certified => exact List.mem_singleton.mpr rfl

/-- The members of a formed run follow each other at once, and no member of a
formed site starts a context. -/
theorem sitesFollow_of_formed {c : SiteCode} (formed : SitesFormed c) : SitesFollow c := by
  constructor
  · intro s hs form f fn j lt
    obtain ⟨f', fn', _, shape⟩ := formed s hs
    rw [fn] at fn'
    cases fn'
    simp only [form] at shape
    obtain ⟨_, _, entries, _⟩ := shape
    obtain ⟨e, ok⟩ := entries none ([], 0) [] (s.member j)
      (List.mem_map.2 ⟨j, List.mem_range.2 (Nat.lt_of_succ_lt lt), rfl⟩)
    have leads := siteMember_leadsOn ok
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
  · intro w hw f fn p t inside at'
    obtain ⟨s, hs, name, m, hm, region⟩ := SiteCode.member_region hw
    obtain ⟨f', fn', quiet, _⟩ := formed s hs
    rw [name, fn] at fn'
    cases fn'
    exact (quiet m hm p t (region.symm ▸ inside) at').1

/-- A plain point that ran a row belongs to its source function, including
when it launches a site. -/
theorem SiteCode.has_of_ran {c : SiteCode} (formed : SitesFormed c) {pt : SourcePt} {act : ActId} {r : StrandReach}
    {s store : Store} {acc events : List RowEvent} {ctl : Control SourcePt} (caller : pt.caller = none)
    (ran : execRow r (Code.rowAt c pt act) s acc = .ok store events ctl) : c.base.source.has pt := by
  change execRow r (c.rowAt pt act) s acc = _ at ran
  show (c.base.source.fn? pt.fn).isSome = true
  cases site : c.siteAt pt with
  | some z =>
    have fn : z.fn = pt.fn := by
      have at_ := List.find?_some site
      simp only [Bool.and_eq_true, beq_iff_eq] at at_
      exact at_.1.1
    obtain ⟨f, found, _⟩ := formed z (List.mem_of_find?_eq_some site)
    rw [← fn, found]
    rfl
  | none =>
    cases found : c.base.source.fn? pt.fn with
    | some f => rfl
    | none =>
      simp only [SiteCode.rowAt, site, caller, SiteCode.plainRow, found, sourceRowOf, sourceRowWith, execRow] at ran
      cases ran

end Kernel
