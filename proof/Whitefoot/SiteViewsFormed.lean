import Whitefoot.PremiseFormsProof
import Whitefoot.SiteLaunches
import Whitefoot.SourceSitesFormed

/-!
# The view of each derived site is one of its form

`ViewsHaveTheirMembers` holds of every source's derived sites and the views
their launches are read by (`siteCode_viewsHaveTheirMembers`): a run's view has
a member for each statement, a counted loop's is of its iteration, with the
certificate where the loop has one, and none accumulates a cell, since no
access this reading gives names one (`NoCells`). Members that accumulate a cell
are #2115's.
-/

namespace Kernel

/-- No access of a list names an accumulated cell. -/
def NoCells (l : List (FootAccess SitePlace)) : Prop := ∀ a ∈ l, a.use.cell? = none

namespace NoCells

theorem nil : NoCells [] := fun _ h => absurd h List.not_mem_nil

theorem one {a : FootAccess SitePlace} (h : a.use.cell? = none) : NoCells [a] := by
  intro b hb
  rw [List.mem_singleton.mp hb]
  exact h

theorem append {l l' : List (FootAccess SitePlace)} (h : NoCells l) (h' : NoCells l') : NoCells (l ++ l') :=
  fun a ha => (List.mem_append.mp ha).elim (h a) (h' a)

theorem flatMap {A : Type} {l : List A} {f : A → List (FootAccess SitePlace)} (h : ∀ x ∈ l, NoCells (f x)) :
    NoCells (l.flatMap f) := by
  intro a ha
  obtain ⟨x, hx, ha⟩ := List.mem_flatMap.mp ha
  exact h x hx a ha

theorem map {A : Type} {l : List A} {f : A → FootAccess SitePlace} (h : ∀ x, (f x).use.cell? = none) :
    NoCells (l.map f) := by
  intro a ha
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
  exact h x

theorem footUse (k : AccessKind) : (Kernel.footUse k).cell? = none := by cases k <;> rfl

theorem unresolved : NoCells [unresolvedWrite] := one rfl

theorem unplaced (k : AccessKind) : NoCells (Kernel.unplaced k) := one (footUse k)

theorem kindsAt {ks : Option (List AccessKind)} {give : AccessKind → List (FootAccess SitePlace)}
    (h : ∀ k, NoCells (give k)) : NoCells (Kernel.kindsAt ks give) := by
  unfold Kernel.kindsAt
  split
  · exact flatMap fun k _ => h k
  · exact unresolved

variable (c : MemberCtx) (p : SPos)

theorem placeAccess (entry : Bool) (k : AccessKind) (t : Tree) : NoCells (c.placeAccess p entry (Kernel.footUse k) t) := by
  unfold MemberCtx.placeAccess
  refine flatMap fun q _ => ?_
  split
  · exact one (footUse k)
  · exact append (one (footUse k)) (one rfl)

theorem throughRead (t : Tree) : NoCells (c.throughRead p t) := by
  unfold MemberCtx.throughRead
  split
  · split
    · split
      · exact one rfl
      · exact one rfl
    · exact nil
  · exact nil

theorem borrowAccess (entry : Bool) (t : Tree) : NoCells (c.borrowAccess p entry t) := by
  unfold MemberCtx.borrowAccess
  refine flatMap fun q _ => ?_
  split
  · exact nil
  · exact one rfl

theorem calleeRow (entry : Bool) (name : String) (args : List (String × Tree)) : NoCells (c.calleeRow p entry name args) := by
  unfold MemberCtx.calleeRow
  split
  · exact unresolved
  · refine flatMap fun e _ => map fun q => ?_
    have use : (if e.writes = true then Use.write else Use.read).cell? = none := by split <;> rfl
    split
    · exact use
    · exact use

theorem dependencyReads (entry : Bool) (g : SourceFn) (args : List (String × Tree)) : NoCells (c.dependencyReads p entry g args) :=
  map fun _ => rfl

theorem declares (k : AccessKind) : NoCells (c.declares p k) := by
  unfold MemberCtx.declares
  split
  · exact unplaced k
  · exact map fun _ => footUse k

theorem treeAccesses : ∀ (fuel : Nat) (entry : Bool) (t : Tree), NoCells (c.treeAccesses p fuel entry t)
  | 0, _, t => by
    unfold MemberCtx.treeAccesses
    exact unresolved
  | _ + 1, _, .leaf _ => by
    unfold MemberCtx.treeAccesses
    exact nil
  | fuel + 1, _, .node prod kids => by
    have visit : ∀ (before : Bool) (ks : List Tree),
        NoCells (ks.flatMap fun k => if isNested prod k then [] else c.treeAccesses p fuel before k) := fun before ks =>
      flatMap fun k _ => by
        split
        · exact nil
        · exact treeAccesses fuel before k
    unfold MemberCtx.treeAccesses
    dsimp only
    repeat' first
      | with_reducible exact nil
      | with_reducible exact unresolved
      | with_reducible exact visit _ _
      | with_reducible exact unplaced _
      | with_reducible exact placeAccess c p _ _ _
      | with_reducible exact throughRead c p _
      | with_reducible exact borrowAccess c p _ _
      | with_reducible exact calleeRow c p _ _ _
      | with_reducible exact dependencyReads c p _ _ _
      | with_reducible exact declares c p _
      | with_reducible refine append ?_ ?_
      | with_reducible refine kindsAt fun k => ?_
      | split

theorem accesses : NoCells c.accesses := by
  unfold MemberCtx.accesses
  refine flatMap fun p _ => ?_
  unfold MemberCtx.accessesAt
  split
  · exact treeAccesses c p _ _ _
  · exact unresolved

end NoCells

/-- No access of a member's view names an accumulated cell. -/
theorem memberOf_noCells {prm : RowParams} {src : Source} {f : SourceFn} {outer : List SoloMember} {m : SoloMember}
    {x : Member SitePlace × Bool} (h : memberOf prm src f outer m = some x) : NoCells x.1.accesses := by
  unfold memberOf at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h
        exact NoCells.accesses _
  · split at h
    · cases h
    · cases h
      exact NoCells.accesses _

/-- The view the judgment reads of a site is one of the site's form, of the
members it is given. -/
theorem SourceSite.view_hasView {src : Source} {s : SourceSite} {ms : List (Member SitePlace)}
    {v : SiteView SitePlace} (h : s.view src ms = some v) (count : s.form = .run → ms.length = s.count) :
    s.HasView v ∧ ∀ x ∈ v.footMembers, x ∈ ms := by
  cases form : s.form with
  | run =>
    simp only [SourceSite.view, form, Option.some.injEq] at h
    subst h
    exact ⟨by rw [SourceSite.HasView, form]; exact ⟨ms, rfl, count form⟩, fun _ hx => hx⟩
  | loop =>
    rcases ms with _ | ⟨m, _ | ⟨m', ms⟩⟩
    · simp [SourceSite.view, form] at h
    · simp only [SourceSite.view, form, Option.some.injEq] at h
      subst h
      exact ⟨by rw [SourceSite.HasView, form]; exact ⟨m, rfl⟩, fun _ hx => hx⟩
    · simp [SourceSite.view, form] at h
  | certified =>
    rcases ms with _ | ⟨m, _ | ⟨m', ms⟩⟩
    · simp [SourceSite.view, form] at h
    · simp only [SourceSite.view, form] at h
      split at h
      · obtain ⟨steps, _, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨by rw [SourceSite.HasView, form]; exact ⟨_, rfl⟩, fun _ hx => hx⟩
      · cases h
    · simp [SourceSite.view, form] at h

/-- The views a source's derived sites are read by at their launches are of the
sites' forms and accumulate no cell. -/
theorem siteCode_viewsHaveTheirMembers (base : SourceCodeK) (J : Judges SitePlace) :
    ViewsHaveTheirMembers (siteCodeOf base) J (siteCodeOf base).launchView := by
  intro pt s here
  have ok := (sitesOf_derived (show s ∈ sitesOf base.params base.source from List.mem_of_find?_eq_some here)).1
  unfold sitePermitted at ok
  cases made : s.members base.params base.source with
  | none =>
    rw [made] at ok
    cases ok
  | some ms =>
    rw [made] at ok
    obtain ⟨v, view, _⟩ := (Option.any_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok).2
    have read : (siteCodeOf base).launchView pt = v := by
      unfold SiteCode.launchView
      rw [here]
      show (s.view base.source (((s.members base.params base.source).getD []).map (·.1))).getD (.run []) = v
      rw [made, Option.getD_some, view, Option.getD_some]
    unfold SourceSite.members at made
    split at made
    · rename_i f _
      obtain ⟨length, _⟩ := mapM_some_each made
      have plain : ∀ x ∈ ms, NoCells x.1.accesses := by
        intro x hx
        obtain ⟨m, _, h⟩ := mapM_some_of made x hx
        exact memberOf_noCells h
      obtain ⟨has, among⟩ := SourceSite.view_hasView view fun run => by
        rw [List.length_map, length]
        simp [SourceSite.solo, run, SourceSite.positions]
      rw [read]
      refine ⟨has, fun i => SiteView.acc_none fun named => ?_⟩
      obtain ⟨x, hx, named⟩ := List.mem_flatMap.mp named
      obtain ⟨a, ha, cell⟩ := List.mem_filterMap.mp named
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (among x hx)
      rw [plain y hy a ha] at cell
      cases cell
    · cases made

#print axioms siteCode_viewsHaveTheirMembers

end Kernel
