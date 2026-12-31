module

public import Whitefoot.LaunchObservations
public import Whitefoot.SiteViewsFormed

/-! # The source of both member keys [PAR-1]

A nested grant can extend the path picked for an access. Its prefix
still belongs to the launching site. Accumulation changes the use of
a place but leaves that path intact. -/

@[expose] public section


namespace Kernel.LaunchFrame

def NamedAccess (c : MemberCtx) (a : FootAccess SitePlace) : Prop :=
  ∀ p, a.place = some p → p.path.take p.depth = c.outer ∧ p.withheld = c.withheld

private theorem best (outer : List SoloMember) (xs : List (List SoloMember))
    (ok : ∀ x ∈ xs, x.take outer.length = outer) (start : List SoloMember)
    (init : start.take outer.length = outer) :
    (xs.foldl (fun b x => if b.length < x.length then x else b) start).take outer.length = outer := by
  induction xs generalizing start with
  | nil => exact init
  | cons x xs ih =>
    apply ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))
    dsimp only
    split
    · exact ok x (by simp)
    · exact init

variable {c : MemberCtx}

private theorem accessNamed (inner : ∀ x ∈ c.within, x.outer.take c.outer.length = c.outer)
    (at_ : SPos) (u : Use) (q : ResolvedPlace) : NamedAccess c (c.access at_ u q) := by
  have path : (c.pathAt at_).take c.outer.length = c.outer := by
    unfold MemberCtx.pathAt
    refine best _ _ (fun x hx => ?_) _ (by simp)
    obtain ⟨site, mem, hx⟩ := List.mem_flatMap.mp (List.mem_filter.mp hx).1
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx
    have same := inner site mem
    have long := congrArg List.length same
    rw [List.length_take] at long
    rw [List.take_append_of_le_length (by omega)]
    exact same
  intro p eq
  unfold MemberCtx.access at eq
  cases h : c.cellOf q <;> rw [h] at eq <;> cases eq <;> exact ⟨path, rfl⟩

private theorem accumulated {xs : List (FootAccess SitePlace)} (h : EachAccess (NamedAccess c) xs) :
    ∀ changes : List MemberCtx.Accumulation,
      EachAccess (NamedAccess c) (changes.foldl (fun l x => l.map x.tell) xs)
  | [] => h
  | x :: rest => by
    apply accumulated (xs := xs.map x.tell) _ rest
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    intro p eq
    rw [(CellsTold.tell_kept x b).2] at eq
    exact h b hb p eq

private theorem viewNamed (inner : ∀ x ∈ c.within, x.outer.take c.outer.length = c.outer) :
    EachAccess (NamedAccess c) c.view.accesses := by
  have holds : EachAccess.Holds c (NamedAccess c) :=
    ⟨(fun _ _ absent _ eq => by rw [absent] at eq; cases eq),
     fun p u q _ _ => accessNamed inner p u q,
     fun p u q _ _ _ _ _ => accessNamed inner p u q⟩
  have other (r : String) : NamedAccess c (c.otherRead r) :=
    accessNamed inner c.member.region .read (c.cellPlace r)
  have joined {p : SPos} : EachAccess (NamedAccess c) (c.joinAccesses p) := by
    intro a ha q eq
    obtain ⟨site, mem, _, _, _, made⟩ := MemberCtx.mem_joinAccesses ha
    rw [(c.joinAccess_told made).1] at eq
    cases eq
    exact ⟨inner site mem, rfl⟩
  refine EachAccess.append ?_ ?_
  · unfold MemberCtx.accesses
    refine EachAccess.flatMap fun p _ => ?_
    unfold MemberCtx.statementAccesses
    split
    · exact EachAccess.append (accumulated (EachAccess.treeAccesses p holds _ true _) _)
        (EachAccess.append (EachAccess.map fun _ => other _) joined)
    · exact EachAccess.unresolved holds
  · unfold MemberCtx.unseen
    split
    · exact EachAccess.nil
    · split <;> exact EachAccess.map fun _ => other _

private theorem listed {v : SiteView SitePlace} {k : Nat} {p : SitePlace} (h : v.Lists k p) :
    v.member k ∈ v.footMembers := by
  cases v with
  | loop | certified => simp [SiteView.member, SiteView.footMembers]
  | run ms =>
    obtain ⟨a, ha, _⟩ := h
    simp only [SiteView.member, List.getD_eq_getElem?_getD, SiteView.footMembers] at ha ⊢
    cases get : ms[k]? with
    | none => simp [get] at ha
    | some m => exact List.mem_of_getElem? get

private theorem sourcePlace {base : SourceCodeK} {pt : SourcePt} {site : SourceSite} {k : Nat}
    {p : SitePlace} (here : (siteCodeOf base).siteAt pt = some site)
    (inner : ∀ x ∈ site.inner, x.outer.take site.outer.length = site.outer)
    (h : ((siteCodeOf base).launchView pt).Lists k p) :
    p.path.take p.depth = site.outer ∧ p.withheld = {} := by
  obtain ⟨ms, v, made, view, read, _⟩ := siteCode_launchView here
  obtain ⟨f, _, built⟩ := SourceSite.members_some made
  obtain ⟨length, _⟩ := mapM_some_each built
  obtain ⟨_, among⟩ := SourceSite.view_hasView view fun run => by
    rw [List.length_map, length]
    simp [SourceSite.solo, run, SourceSite.positions]
  rw [read] at h
  obtain ⟨y, hy, eq⟩ := List.mem_map.mp (among _ (listed h))
  obtain ⟨m, _, given⟩ := mapM_some_of built y hy
  obtain ⟨a, ha, place⟩ := h
  rw [← eq] at ha
  have named := viewNamed (c := MemberCtx.of base.params base.source f site.outer m
    ((site.cells base.params base.source).map (·.root)) site.inner) inner
  unfold memberOf at given
  dsimp only at given
  repeat' split at given
  all_goals cases given
  all_goals exact named a ha p place

theorem sourceKeys {base : SourceCodeK} {pt : SourcePt} {site : SourceSite} {k j : Nat}
    {p q : SitePlace} {s : SitePair} (here : (siteCodeOf base).siteAt pt = some site)
    (inner : ∀ x ∈ site.inner, x.outer.take site.outer.length = site.outer)
    (first : ((siteCodeOf base).launchView pt).Lists k p)
    (second : ((siteCodeOf base).launchView pt).Lists j q)
    (found : sitePairOf base.source p q = some s) :
    s.key false = p.key ∧ s.key true = q.key := by
  obtain ⟨a, b⟩ := sourcePlace here inner first
  obtain ⟨d, e⟩ := sourcePlace here inner second
  exact actualKeys found (a.trans d.symm) (b.trans e.symm)

#print axioms sourceKeys

end Kernel.LaunchFrame
