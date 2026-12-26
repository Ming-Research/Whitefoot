import Whitefoot.PremiseFormsProof
import Whitefoot.SiteLaunches
import Whitefoot.SourceSitesFormed

/-!
# The view of each derived site is one of its form

`ViewsHaveTheirMembers` holds of every source's derived sites and the views
their launches are read by (`siteCode_viewsHaveTheirMembers`): a run's view has
a member for each statement, a counted loop's is of its iteration, with the
certificate where the loop has one, and the judges accumulate in it exactly the
cells the launch lists. Each access the reading tells as one of a cell names
that cell's binding, whole (`CellTold`).
-/

namespace Kernel

/-- An access told as one of cell `i` is of a listed binding, whole. -/
def CellTold (cells : List String) (a : FootAccess SitePlace) : Prop :=
  ∀ i, a.use.cell? = some i →
    ∃ r q, cells[i]? = some r ∧ a.place = some q ∧ q.place = ⟨.binding r, []⟩ ∧ q.offsets = []

/-- Each access of a list told as one of a cell is of the binding listed. -/
def CellsTold (cells : List String) (l : List (FootAccess SitePlace)) : Prop := ∀ a ∈ l, CellTold cells a

namespace CellsTold

variable {cells : List String}

theorem of_none {a : FootAccess SitePlace} (h : a.use.cell? = none) : CellTold cells a := by
  intro i hi
  rw [h] at hi
  cases hi

theorem nil : CellsTold cells [] := fun _ h => absurd h List.not_mem_nil

theorem one {a : FootAccess SitePlace} (h : CellTold cells a) : CellsTold cells [a] := by
  intro b hb
  rw [List.mem_singleton.mp hb]
  exact h

theorem append {l l' : List (FootAccess SitePlace)} (h : CellsTold cells l) (h' : CellsTold cells l') :
    CellsTold cells (l ++ l') :=
  fun a ha => (List.mem_append.mp ha).elim (h a) (h' a)

theorem flatMap {A : Type} {l : List A} {f : A → List (FootAccess SitePlace)} (h : ∀ x ∈ l, CellsTold cells (f x)) :
    CellsTold cells (l.flatMap f) := by
  intro a ha
  obtain ⟨x, hx, ha⟩ := List.mem_flatMap.mp ha
  exact h x hx a ha

theorem map {A : Type} {l : List A} {f : A → FootAccess SitePlace} (h : ∀ x, CellTold cells (f x)) :
    CellsTold cells (l.map f) := by
  intro a ha
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
  exact h x

theorem footUse (k : AccessKind) : (Kernel.footUse k).cell? = none := by cases k <;> rfl

theorem unresolved : CellsTold cells [unresolvedWrite] := one (of_none rfl)

theorem unplaced (k : AccessKind) : CellsTold cells (Kernel.unplaced k) := one (of_none (footUse k))

theorem kindsAt {ks : Option (List AccessKind)} {give : AccessKind → List (FootAccess SitePlace)}
    (h : ∀ k, CellsTold cells (give k)) : CellsTold cells (Kernel.kindsAt ks give) := by
  unfold Kernel.kindsAt
  split
  · exact flatMap fun k _ => h k
  · exact unresolved

variable (c : MemberCtx) (p : SPos)

theorem cellOf_listed {q : ResolvedPlace} {i : Nat} (h : c.cellOf q = some i) :
    ∃ r, c.cells[i]? = some r ∧ q.place.root = .binding r := by
  unfold MemberCtx.cellOf at h
  split at h
  · rename_i r root
    obtain ⟨lt, at', _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    refine ⟨r, ?_, root⟩
    rw [List.getElem?_eq_getElem lt, beq_iff_eq.mp at']
  · cases h

theorem otherUse_cell (i : Nat) (u : Use) : (MemberCtx.otherUse i u).cell? = some i := by
  unfold MemberCtx.otherUse
  split <;> rfl

/-- An access of a place the reading resolves. -/
theorem access {u : Use} (plain : u.cell? = none) (q : ResolvedPlace) : CellTold c.cells (c.access u q) := by
  intro i hi
  unfold MemberCtx.access at hi ⊢
  cases of : c.cellOf q with
  | none =>
    rw [of] at hi
    have hi : u.cell? = some i := hi
    rw [plain] at hi
    cases hi
  | some j =>
    rw [of] at hi
    have hi : (MemberCtx.otherUse j u).cell? = some i := hi
    rw [otherUse_cell] at hi
    cases hi
    obtain ⟨r, listed, root⟩ := cellOf_listed c of
    refine ⟨r, _, listed, rfl, ?_, ?_⟩
    · show (c.name { q with place := ⟨q.place.root, []⟩, offsets := [] }).place = _
      rw [root]
      rfl
    · rfl

theorem placeAccess (k : AccessKind) (t : Tree) : CellsTold c.cells (c.placeAccess p (Kernel.footUse k) t) := by
  unfold MemberCtx.placeAccess
  split
  · exact one (access c (footUse k) _)
  · exact append (one (of_none (footUse k))) (one (of_none rfl))

theorem throughRead (t : Tree) : CellsTold c.cells (c.throughRead p t) := by
  unfold MemberCtx.throughRead
  split
  · split
    · split
      · exact one (access c rfl _)
      · exact one (of_none rfl)
    · exact nil
  · exact nil

theorem borrowAccess (t : Tree) : CellsTold c.cells (c.borrowAccess p t) := by
  unfold MemberCtx.borrowAccess
  split
  · split
    · exact one (access c rfl _)
    · exact nil
  · exact one (of_none rfl)

theorem calleeRow (name : String) (args : List (String × Tree)) : CellsTold c.cells (c.calleeRow p name args) := by
  unfold MemberCtx.calleeRow
  split
  · exact unresolved
  · refine map fun e => ?_
    have use : (if e.writes = true then Use.write else Use.read).cell? = none := by split <;> rfl
    dsimp only
    split
    · exact of_none use
    · split
      · exact access c use _
      · exact of_none use

theorem dependencyReads (g : SourceFn) (args : List (String × Tree)) :
    CellsTold c.cells (c.dependencyReads p g args) :=
  map fun _ => of_none rfl

theorem declares (k : AccessKind) : CellsTold c.cells (c.declares p k) := by
  unfold MemberCtx.declares
  split
  · exact unplaced k
  · refine map fun r => ?_
    exact access c (footUse k) { place := ⟨.binding r, []⟩, ty := c.tys.lookup r }

/-- Telling an access as an accumulation keeps its cell and its place. -/
theorem tell (x : MemberCtx.Accumulation) {a : FootAccess SitePlace} (h : CellTold cells a) :
    CellTold cells (x.tell a) := by
  have kept : (x.tell a).use.cell? = a.use.cell? ∧ (x.tell a).place = a.place := by
    unfold MemberCtx.Accumulation.tell
    split
    · rename_i use
      split
      · rename_i same
        rw [use]
        refine ⟨?_, rfl⟩
        dsimp only
        split <;> rfl
      · exact ⟨rfl, rfl⟩
    · rename_i use
      split
      · rw [use]
        exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  intro i hi
  rw [kept.1] at hi
  rw [kept.2]
  exact h i hi

theorem told (x : MemberCtx.Accumulation) {l : List (FootAccess SitePlace)} (h : CellsTold cells l) :
    CellsTold cells (l.map x.tell) := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact tell x (h b hb)

theorem treeAccesses : ∀ (fuel : Nat) (t : Tree), CellsTold c.cells (c.treeAccesses p fuel t)
  | 0, t => by
    unfold MemberCtx.treeAccesses
    exact unresolved
  | _ + 1, .leaf _ => by
    unfold MemberCtx.treeAccesses
    exact nil
  | fuel + 1, .node prod kids => by
    have visit : ∀ ks : List Tree,
        CellsTold c.cells (ks.flatMap fun k => if isNested prod k then [] else c.treeAccesses p fuel k) := fun ks =>
      flatMap fun k _ => by
        split
        · exact nil
        · exact treeAccesses fuel k
    unfold MemberCtx.treeAccesses
    dsimp only
    repeat' first
      | with_reducible exact nil
      | with_reducible exact unresolved
      | with_reducible exact visit _
      | with_reducible exact unplaced _
      | with_reducible exact placeAccess c p _ _
      | with_reducible exact throughRead c p _
      | with_reducible exact borrowAccess c p _
      | with_reducible exact calleeRow c p _ _
      | with_reducible exact dependencyReads c p _ _
      | with_reducible exact declares c p _
      | with_reducible refine append ?_ ?_
      | with_reducible refine kindsAt fun k => ?_
      | with_reducible refine told _ ?_
      | split

theorem accesses : CellsTold c.cells c.accesses := by
  unfold MemberCtx.accesses
  refine flatMap fun p _ => ?_
  split
  · exact treeAccesses c p _ _
  · exact unresolved

theorem unseen : CellsTold c.cells c.unseen := by
  unfold MemberCtx.unseen
  split
  · exact nil
  · split
    · exact map fun _ => access c rfl _
    · exact nil

end CellsTold

/-- Each access a member's view tells as one of a cell is of the binding given
under that number. -/
theorem memberOf_cellsTold {prm : RowParams} {src : Source} {f : SourceFn} {outer : List SoloMember} {m : SoloMember}
    {cells : List String} {x : Member SitePlace × Bool} (h : memberOf prm src f outer m cells = some x) :
    CellsTold cells x.1.accesses := by
  have view : CellsTold cells (MemberCtx.of prm src f outer m cells).view.accesses :=
    CellsTold.append (CellsTold.accesses (MemberCtx.of prm src f outer m cells))
      (CellsTold.unseen (MemberCtx.of prm src f outer m cells))
  unfold memberOf at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact view)

/-! ## The judges of a source's sites -/

theorem bodyAcc_congr {Q : Type} {J J' : Judges Q} (body : J.body = J'.body) :
    ∀ (fuel : Nat) (seen : List String) (f : String), J.bodyAcc fuel seen f = J'.bodyAcc fuel seen f
  | 0, _, _ => rfl
  | fuel + 1, seen, f => by
    unfold Judges.bodyAcc
    rw [body]
    simp only [bodyAcc_congr body fuel]

theorem cellAcc_congr {Q : Type} {J J' : Judges Q} (identity : J.identity = J'.identity) (body : J.body = J'.body)
    (callees : J.callees = J'.callees) (serves : Serves) (uses : List Use) (i : Nat) :
    J.cellAcc serves uses i = J'.cellAcc serves uses i := by
  unfold Judges.cellAcc
  simp only [identity, callees, bodyAcc_congr body]

/-- The judges of a source's sites accumulate alike, whichever members and
certificates they are given. -/
theorem SiteView.acc_siteJudges {prm : RowParams} {src : Source} {u u' : List (Member SitePlace)}
    {l l' : List CertifiedAt} (v : SiteView SitePlace) (i : Nat) :
    v.acc (siteJudges prm src u l) i = v.acc (siteJudges prm src u' l') i := by
  cases v <;> exact cellAcc_congr rfl rfl rfl _ _ _

/-- How a cell is accumulated is told as it is. -/
theorem CellBy.agrees_told (h : CellBy) : h.Agrees h.told := by cases h <;> exact True.intro

/-- The members of a site are those the reading gives with the site's cells. -/
theorem SourceSite.members_some {prm : RowParams} {src : Source} {s : SourceSite}
    {ms : List (Member SitePlace × Bool)} (h : s.members prm src = some ms) :
    ∃ f, src.fn? s.fn = some f ∧
      s.solo.mapM (fun m => memberOf prm src f s.outer m ((s.cells prm src).map (·.root))) = some ms := by
  unfold SourceSite.members at h
  split at h
  · rename_i f fn
    refine ⟨f, fn, ?_⟩
    unfold SourceSite.cells
    rw [fn]
    exact h
  · cases h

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

/-- What a permitted site's judgment gives of the view read at its launch. -/
theorem siteCode_launchView {base : SourceCodeK} {pt : SourcePt} {s : SourceSite}
    (here : (siteCodeOf base).siteAt pt = some s) :
    ∃ ms v, s.members base.params base.source = some ms ∧ s.view base.source (ms.map (·.1)) = some v ∧
      (siteCodeOf base).launchView pt = v ∧
      ∀ i x, (s.cells base.params base.source)[i]? = some x → v.acc (siteCodeOf base).judges i = some x.how.told := by
  have ok := (sitesOf_derived (show s ∈ sitesOf base.params base.source from List.mem_of_find?_eq_some here)).1
  unfold sitePermitted at ok
  cases made : s.members base.params base.source with
  | none =>
    rw [made] at ok
    cases ok
  | some ms =>
    rw [made] at ok
    obtain ⟨v, view, judged⟩ := (Option.any_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok).2
    refine ⟨ms, v, rfl, view, ?_, fun i x at' => ?_⟩
    · unfold SiteCode.launchView
      rw [here]
      show (s.view base.source (((s.members base.params base.source).getD []).map (·.1))).getD (.run []) = v
      rw [made, Option.getD_some, view, Option.getD_some]
    · have each := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp judged).2 (x, i)
        (List.mem_zipIdx_iff_getElem?.mpr at')
      have told := beq_iff_eq.mp each
      rw [← told]
      exact SiteView.acc_siteJudges v i

/-- Each member of a launched site's view tells its cells as the launch lists
them. -/
theorem siteCode_viewTold {base : SourceCodeK} {pt : SourcePt} {s : SourceSite}
    (here : (siteCodeOf base).siteAt pt = some s) :
    ∀ x ∈ ((siteCodeOf base).launchView pt).footMembers,
      CellsTold ((s.cells base.params base.source).map (·.root)) x.accesses := by
  obtain ⟨ms, v, made, view, read, _⟩ := siteCode_launchView here
  obtain ⟨f, _, made⟩ := SourceSite.members_some made
  obtain ⟨length, _⟩ := mapM_some_each made
  obtain ⟨_, among⟩ := SourceSite.view_hasView view fun run => by
    rw [List.length_map, length]
    simp [SourceSite.solo, run, SourceSite.positions]
  rw [read]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (among x hx)
  obtain ⟨m, _, h⟩ := mapM_some_of made y hy
  exact memberOf_cellsTold h

/-- The views a source's derived sites are read by at their launches are of the
sites' forms, and the judges accumulate in them the cells the launches list. -/
theorem siteCode_viewsHaveTheirMembers (base : SourceCodeK) :
    ViewsHaveTheirMembers (siteCodeOf base) (siteCodeOf base).judges (siteCodeOf base).launchView := by
  intro pt s here
  have told := siteCode_viewTold here
  obtain ⟨ms, v, made, view, read, listed⟩ := siteCode_launchView here
  obtain ⟨f, _, made⟩ := SourceSite.members_some made
  obtain ⟨length, _⟩ := mapM_some_each made
  obtain ⟨has, _⟩ := SourceSite.view_hasView view fun run => by
    rw [List.length_map, length]
    simp [SourceSite.solo, run, SourceSite.positions]
  rw [read] at told ⊢
  refine ⟨has, fun i => ?_, fun i x at' => ⟨_, listed i x at', x.how.agrees_told⟩⟩
  by_cases lt : i < (s.cells base.params base.source).length
  · rw [listed i _ (List.getElem?_eq_getElem lt)]
    exact (decide_eq_true lt).symm
  · refine Eq.trans ?_ (decide_eq_false lt).symm
    rw [SiteView.acc_none fun named => ?_]
    · rfl
    · obtain ⟨x, hx, named⟩ := List.mem_flatMap.mp named
      obtain ⟨a, ha, cell⟩ := List.mem_filterMap.mp named
      obtain ⟨r, _, at', _⟩ := told x hx a ha i cell
      obtain ⟨below, _⟩ := List.getElem?_eq_some_iff.mp at'
      rw [List.length_map] at below
      exact lt below

#print axioms siteCode_viewsHaveTheirMembers

end Kernel
