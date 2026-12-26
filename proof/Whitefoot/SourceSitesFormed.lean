import Whitefoot.ContextParts
import Whitefoot.SourceSites

/-!
# The derived sites are of call statements

The sites `sitesOf` derives from a source are of two call statements or more,
and the launch makes an entry of each (`sitesFormed_of_sitesOf`): the judgment
permits no member with an obligation the stand-in does not prove, and it
proves none of a statement that is no call of a function of the source or that
moves a part out of a binding. A run is extended only by a statement the one
before leads to directly (`SourceSite.direct`).
-/

namespace Kernel

private theorem foldl_keeps {A B : Type} {K : B → Prop} {f : B → A → B} (step : ∀ b a, K b → K (f b a)) :
    ∀ (l : List A) (b : B), K b → K (l.foldl f b)
  | [], _, h => h
  | a :: l, b, h => foldl_keeps step l (f b a) (step b a h)

/-- What the scan asks of a run it extends to. -/
private def Taken (prm : RowParams) (src : Source) (s : SourceSite) : Prop :=
  s.direct src = true ∧ runPermitted prm src s = true

private theorem runLength_taken (prm : RowParams) (src : Source) (f : SourceFn) (b : SPos) (i len : Nat) :
    runLength prm src f b i len = 1 ∨ Taken prm src ⟨f.name, b ++ [i], runLength prm src f b i len⟩ := by
  unfold runLength
  refine foldl_keeps (K := fun k => k = 1 ∨ Taken prm src ⟨f.name, b ++ [i], k⟩) ?_ _ _ (.inl rfl)
  intro best count h
  dsimp only
  split
  · rename_i longer
    simp only [Bool.and_eq_true] at longer
    exact .inr ⟨longer.1.2, longer.2⟩
  · exact h

private theorem blockSites_taken (prm : RowParams) (src : Source) (f : SourceFn) (b : SPos) (len : Nat) :
    ∀ (fuel i : Nat), ∀ s ∈ blockSites prm src f b len fuel i, 2 ≤ s.count ∧ s.first ≠ [] ∧ Taken prm src s
  | 0, _, s, h => by simp [blockSites] at h
  | fuel + 1, i, s, h => by
    simp only [blockSites] at h
    split at h
    · simp at h
    · split at h
      · rename_i two
        rcases List.mem_cons.mp h with rfl | h
        · refine ⟨two, by simp, ?_⟩
          rcases runLength_taken prm src f b i len with one | ok
          · rw [one] at two
            exact absurd two (by decide)
          · exact ok
        · exact blockSites_taken prm src f b len fuel _ s h
      · exact blockSites_taken prm src f b len fuel _ s h

/-- A derived site holds two statements or more of a block, each leading to
the next directly, and the judgment permits their run. -/
theorem sitesOf_permitted {prm : RowParams} {src : Source} {s : SourceSite} (h : s ∈ sitesOf prm src) :
    2 ≤ s.count ∧ s.first ≠ [] ∧ s.direct src = true ∧ runPermitted prm src s = true := by
  unfold sitesOf at h
  obtain ⟨f, _, h⟩ := List.mem_flatMap.mp h
  obtain ⟨b, _, h⟩ := List.mem_flatMap.mp h
  split at h
  · exact blockSites_taken _ _ _ _ _ _ _ s h
  · simp at h

private theorem not_barred {Q : Type} {J : Judges Q} {ms : List (Member Q)} (two : 2 ≤ ms.length)
    (h : J.runPermits ms = true) {x : Member Q} (mem : x ∈ ms) : x.barred J = false := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
  have other : ∃ j, j < ms.length ∧ i ≠ j := by
    by_cases first : i = 0
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨0, by omega, first⟩
  obtain ⟨j, hj, ne⟩ := other
  unfold Judges.runPermits at h
  have pair := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
  simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Judges.pairPermits, Bool.or_eq_true,
    beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true'] at pair
  rcases pair with eq | pair
  · exact absurd eq ne
  · exact pair.1.1

private theorem all_proved {ms : List (Member SitePlace × Bool)} (two : 2 ≤ ms.length)
    (h : (SiteView.run (ms.map (·.1))).permits (judgesOf ms) = true) : ∀ x ∈ ms, x.2 = true := by
  intro x hx
  have permits : (judgesOf ms).runPermits (ms.map (·.1)) = true := h
  have free : x.1.barred (judgesOf ms) = false :=
    not_barred (by rw [List.length_map]; exact two) permits (List.mem_map.mpr ⟨x, hx, rfl⟩)
  cases proved : x.2 with
  | true => rfl
  | false =>
    exfalso
    have listed : ((ms.filter fun x => !x.2).map (·.1)).contains x.1 = true :=
      List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simp [proved]⟩, rfl⟩)
    have refused : (judgesOf ms).obligations x.1 = .unproved := ite_eq_left listed
    unfold Member.barred at free
    rw [refused, show (Derived.unproved != Derived.proved) = true by decide, Bool.or_true] at free
    cases free

private theorem mapM_some_each {A B : Type} {f : A → Option B} :
    ∀ {l : List A} {ys : List B}, l.mapM f = some ys →
      ys.length = l.length ∧ ∀ x ∈ l, ∃ y ∈ ys, f x = some y
  | [], ys, h => by
    rw [List.mapM_nil] at h
    have h : some [] = some ys := h
    cases h
    exact ⟨rfl, by simp⟩
  | a :: l, ys, h => by
    rw [List.mapM_cons] at h
    cases first : f a with
    | none =>
      rw [first] at h
      have h : none = some ys := h
      cases h
    | some y =>
      cases more : l.mapM f with
      | none =>
        rw [first, more] at h
        have h : none = some ys := h
        cases h
      | some zs =>
        rw [first, more] at h
        have h : some (y :: zs) = some ys := h
        cases h
        obtain ⟨len, each⟩ := mapM_some_each more
        refine ⟨by rw [List.length_cons, List.length_cons, len], ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨y, List.mem_cons_self, first⟩
        · obtain ⟨z, hz, e⟩ := each x hx
          exact ⟨z, List.mem_cons_of_mem _ hz, e⟩

/-- A statement the permission view takes, with its obligations proved, and
that leads to the next one of its site is one the launch makes an entry of. -/
private theorem member_entry {prm : RowParams} {src : Source} {s : SourceSite} {f : SourceFn} {p : SPos}
    {m : Member SitePlace} (h : memberOf prm src f p = some (m, true)) (leads : s.leadsOn f p = true)
    (caller : ActId) :
    ∃ e, siteMember prm src s f caller p = .ok e := by
  unfold memberOf at h
  split at h
  · cases h
  · rename_i pi info
    dsimp only at h
    split at h
    · cases h
    · rename_i kind
      have kind : pi.stmt.prod = "expr_stmt" := by simpa using kind
      split at h
      · rename_i call more kids
        split at h
        · rename_i g as called
          simp only [Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
          obtain ⟨_, _, whole⟩ := h
          refine ⟨(s.entry caller p, memberBindings caller pi), ?_⟩
          simp [siteMember, info, kids, whole, kind, called, leads]
        · cases h
      · cases h

/-- The sites a source's code derives are of call statements. -/
theorem sitesFormed_of_sitesOf (base : SourceCodeK) : SitesFormed (siteCodeOf base) := by
  intro s hs
  obtain ⟨two, placed, leads, ok⟩ := sitesOf_permitted (show s ∈ sitesOf base.params base.source from hs)
  refine ⟨two, placed, ?_⟩
  unfold runPermitted SourceSite.members at ok
  unfold SourceSite.direct at leads
  cases fn : base.source.fn? s.fn with
  | none =>
    rw [fn] at ok
    exact nomatch (show false = true from ok)
  | some f =>
    rw [fn] at ok leads
    have leads : s.positions.all (s.leadsOn f) = true := leads
    have ok : (match s.positions.mapM (memberOf base.params base.source f) with
        | some ms => (SiteView.run (ms.map (·.1))).permits (judgesOf ms)
        | none => false) = true := ok
    cases views : s.positions.mapM (memberOf base.params base.source f) with
    | none =>
      rw [views] at ok
      exact nomatch (show false = true from ok)
    | some ms =>
      rw [views] at ok
      have ok : (SiteView.run (ms.map (·.1))).permits (judgesOf ms) = true := ok
      obtain ⟨length, each⟩ := mapM_some_each views
      have more : 2 ≤ ms.length := by
        rw [length]
        simpa [SourceSite.positions] using two
      refine ⟨f, fn, fun act p hp => ?_⟩
      obtain ⟨⟨m, proved⟩, mem, view⟩ := each p hp
      have yes : proved = true := all_proved more ok _ mem
      subst yes
      exact member_entry view (List.all_eq_true.mp leads p hp) act

end Kernel
