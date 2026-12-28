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
a place below that cell's root, the root itself where the cell is one
(`CellTold`).
-/

namespace Kernel

/-- An access told as one of cell `i` is of a place below the root of the shape
listed, the root itself where the shape has no step. -/
def CellTold (cells : List CellShape) (a : FootAccess SitePlace) : Prop :=
  ∀ i, a.use.cell? = some i →
    ∃ s q, cells[i]? = some s ∧ a.place = some q ∧ q.place.root = s.root ∧
      (s.steps = [] → q.place = ⟨s.root, []⟩ ∧ q.offsets = [])

/-- Each access of a list told as one of a cell is of the shape listed. -/
def CellsTold (cells : List CellShape) (l : List (FootAccess SitePlace)) : Prop := ∀ a ∈ l, CellTold cells a

/-! ### What holds of each access a tree gives -/

/-- `K` holds of each access of a list. -/
def EachAccess (K : FootAccess SitePlace → Prop) (l : List (FootAccess SitePlace)) : Prop := ∀ a ∈ l, K a

namespace EachAccess

variable {K : FootAccess SitePlace → Prop}

theorem nil : EachAccess K [] := fun _ h => absurd h List.not_mem_nil

theorem one {a : FootAccess SitePlace} (h : K a) : EachAccess K [a] := by
  intro b hb
  rw [List.mem_singleton.mp hb]
  exact h

theorem append {l l' : List (FootAccess SitePlace)} (h : EachAccess K l) (h' : EachAccess K l') :
    EachAccess K (l ++ l') :=
  fun a ha => (List.mem_append.mp ha).elim (h a) (h' a)

theorem flatMap {A : Type} {l : List A} {f : A → List (FootAccess SitePlace)} (h : ∀ x ∈ l, EachAccess K (f x)) :
    EachAccess K (l.flatMap f) := by
  intro a ha
  obtain ⟨x, hx, ha⟩ := List.mem_flatMap.mp ha
  exact h x hx a ha

theorem map {A : Type} {l : List A} {f : A → FootAccess SitePlace} (h : ∀ x, K (f x)) :
    EachAccess K (l.map f) := by
  intro a ha
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
  exact h x

theorem footUse (k : AccessKind) : (Kernel.footUse k).cell? = none := by cases k <;> rfl

variable (c : MemberCtx) (p : SPos)

/-- `K` holds of each access that names no cell, and of each one the reading
gives of a resolved place, a write of a cell that a call makes among them. -/
structure Holds (K : FootAccess SitePlace → Prop) : Prop where
  plain : ∀ a, a.use.cell? = none → K a
  access : ∀ (p : SPos) (u : Use) (q : ResolvedPlace) (d : Bool), u.cell? = none → K { c.access p u q with defines := d }
  call : ∀ (p : SPos) (u : Use) (q : ResolvedPlace) (i : Nat) (g : String) (x : ParamPart), u.cell? = none → c.cellOf q = some i →
    K (c.callAccess p u q i g x)

variable {c}

theorem unresolved (h : Holds c K) : EachAccess K [unresolvedWrite] := one (h.plain _ rfl)

theorem unplaced (h : Holds c K) (k : AccessKind) : EachAccess K (Kernel.unplaced k) := one (h.plain _ (footUse k))

theorem kindsAt (h : Holds c K) {ks : Option (List AccessKind)} {give : AccessKind → List (FootAccess SitePlace)}
    (each : ∀ k, EachAccess K (give k)) : EachAccess K (Kernel.kindsAt ks give) := by
  unfold Kernel.kindsAt
  split
  · exact flatMap fun k _ => each k
  · exact unresolved h

theorem placeAccess (h : Holds c K) (entry : Bool) (k : AccessKind) (t : Tree) :
    EachAccess K (c.placeAccess p entry (Kernel.footUse k) t) := by
  unfold MemberCtx.placeAccess
  refine flatMap fun q _ => ?_
  split
  · exact one (h.access p (Kernel.footUse k) _ false (footUse k))
  · exact append (one (h.plain _ (footUse k))) (one (h.plain _ rfl))

theorem throughRead (h : Holds c K) (t : Tree) : EachAccess K (c.throughRead p t) := by
  unfold MemberCtx.throughRead
  split
  · split
    · split
      · exact one (h.access p .read _ false rfl)
      · exact one (h.plain _ rfl)
    · exact nil
  · exact nil

theorem borrowAccess (h : Holds c K) (entry : Bool) (t : Tree) : EachAccess K (c.borrowAccess p entry t) := by
  unfold MemberCtx.borrowAccess
  refine flatMap fun q _ => ?_
  split
  · split
    · exact one (h.access p .read _ false rfl)
    · exact nil
  · exact one (h.plain _ rfl)

theorem calleeRow (h : Holds c K) (entry : Bool) (name : String) (args : List (String × Tree)) :
    EachAccess K (c.calleeRow p entry name args) := by
  unfold MemberCtx.calleeRow
  split
  · exact unresolved h
  · refine flatMap fun e _ => map fun q => ?_
    have use : (if e.writes = true then Use.write else Use.read).cell? = none := by split <;> rfl
    cases q with
    | none => exact h.plain _ use
    | some q =>
      dsimp only
      split
      · rename_i i of
        split
        · exact h.call p _ q i _ _ use of
        · exact h.access p _ q false use
      · exact h.access p _ q false use

theorem dependencyReads (h : Holds c K) (entry : Bool) (g : SourceFn) (args : List (String × Tree)) :
    EachAccess K (c.dependencyReads p entry g args) :=
  map fun _ => h.plain _ rfl

theorem passedThrough (h : Holds c K) (entry : Bool) (args : List (String × Tree)) : EachAccess K (c.passedThrough p entry args) :=
  flatMap fun x _ => by
    dsimp only
    split
    · split
      · exact throughRead p h _
      · exact nil
    · exact nil

theorem declares (h : Holds c K) (k : AccessKind) : EachAccess K (c.declares p k) := by
  unfold MemberCtx.declares
  split
  · exact unplaced h k
  · refine map fun r => ?_
    exact h.access p (Kernel.footUse k) { place := ⟨.binding r, []⟩, ty := c.tys.lookup r } _ (footUse k)

theorem treeAccesses (h : Holds c K) : ∀ (fuel : Nat) (entry : Bool) (t : Tree), EachAccess K (c.treeAccesses p fuel entry t)
  | 0, _, t => by
    unfold MemberCtx.treeAccesses
    exact unresolved h
  | _ + 1, _, .leaf _ => by
    unfold MemberCtx.treeAccesses
    exact nil
  | fuel + 1, _, .node prod kids => by
    have visit : ∀ (before : Bool) (ks : List Tree),
        EachAccess K (ks.flatMap fun k => if isNested prod k then [] else c.treeAccesses p fuel before k) := fun before ks =>
      flatMap fun k _ => by
        split
        · exact nil
        · exact treeAccesses h fuel before k
    unfold MemberCtx.treeAccesses
    dsimp only
    repeat' first
      | with_reducible exact nil
      | with_reducible exact unresolved h
      | with_reducible exact visit _ _
      | with_reducible exact unplaced h _
      | with_reducible exact placeAccess p h _ _ _
      | with_reducible exact throughRead p h _
      | with_reducible exact borrowAccess p h _ _
      | with_reducible exact calleeRow p h _ _ _
      | with_reducible exact dependencyReads p h _ _ _
      | with_reducible exact passedThrough p h _ _
      | with_reducible exact declares p h _
      | with_reducible refine append ?_ ?_
      | with_reducible refine kindsAt h fun k => ?_
      | split

end EachAccess

namespace CellsTold

variable {cells : List CellShape}

theorem of_none {a : FootAccess SitePlace} (h : a.use.cell? = none) : CellTold cells a := by
  intro i hi
  rw [h] at hi
  cases hi

variable (c : MemberCtx) (p : SPos)

theorem cellOf_listed {q : ResolvedPlace} {i : Nat} (h : c.cellOf q = some i) :
    ∃ s, c.cells[i]? = some s ∧ q.place.root = s.root := by
  unfold MemberCtx.cellOf at h
  obtain ⟨lt, at', _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  refine ⟨c.cells[i], List.getElem?_eq_getElem lt, ?_⟩
  have at' := ((Bool.and_eq_true _ _).mp at').1
  unfold CellShape.meets at at'
  exact (beq_iff_eq.mp ((Bool.and_eq_true _ _).mp at').1).symm

theorem name_place (q : ResolvedPlace) : (c.name p q).place = q.place := rfl

theorem otherUse_cell (i : Nat) (u : Use) : (MemberCtx.otherUse i u).cell? = some i := by
  unfold MemberCtx.otherUse
  split <;> rfl

/-- An access of a cell is of a place below its root, and of the root where the
cell is one. -/
theorem access_place {q : ResolvedPlace} {i : Nat} (of : c.cellOf q = some i) (u : Use) :
    ∃ s w, c.cells[i]? = some s ∧ (c.access p u q).place = some w ∧ w.place.root = s.root ∧
      (s.steps = [] → w.place = ⟨s.root, []⟩ ∧ w.offsets = []) := by
  obtain ⟨s, listed, root⟩ := cellOf_listed c of
  have whole : c.ofWhole q = s.steps.isEmpty := by
    unfold MemberCtx.ofWhole
    rw [of]
    show (c.cells[i]?).any (·.steps.isEmpty) = _
    rw [listed]
    rfl
  refine ⟨s, _, listed, rfl, ?_, fun none_ => ?_⟩
  · split
    · rw [name_place]
      exact root
    · rw [name_place]
      exact root
  · rw [whole, none_]
    refine ⟨?_, rfl⟩
    show (c.name p { q with place := ⟨q.place.root, []⟩, offsets := [], current := none }).place = _
    rw [name_place, root]

/-- An access of a place the reading resolves. -/
theorem access {u : Use} (plain : u.cell? = none) (q : ResolvedPlace) :
    CellTold c.cells (c.access p u q) := by
  intro i hi
  cases of : c.cellOf q with
  | none =>
    unfold MemberCtx.access at hi
    rw [of] at hi
    have hi : u.cell? = some i := hi
    rw [plain] at hi
    cases hi
  | some j =>
    have hi' := hi
    unfold MemberCtx.access at hi'
    rw [of] at hi'
    have hi' : (MemberCtx.otherUse j u).cell? = some i := hi'
    rw [otherUse_cell] at hi'
    cases hi'
    exact access_place c p of u

theorem holds : EachAccess.Holds c (CellTold c.cells) where
  plain := fun _ h => of_none h
  access := fun p _ q _ plain => access c p plain q
  call := fun p u q i g x _ of j hj => by
    change some i = some j at hj
    cases hj
    obtain ⟨s, w, listed, place, root, whole⟩ := access_place c p of u
    unfold MemberCtx.callAccess
    dsimp only
    split
    · exact ⟨s, w, listed, place, root, whole⟩
    · rename_i projected
      refine ⟨s, MemberCtx.projectArgument w x.steps, listed, ?_, root, fun empty => ?_⟩
      · rw [place]; rfl
      · have all : c.ofWhole q = true := by
          unfold MemberCtx.ofWhole
          rw [of]
          show (c.cells[i]?).any (·.steps.isEmpty) = true
          rw [listed, Option.any_some, empty]
          rfl
        simp [all] at projected

/-- A read told of a cell listed is of its root whole. -/
theorem otherRead {i : Nat} {s : CellShape} (listed : c.cells[i]? = some s) : CellTold c.cells (c.otherRead i s) := by
  intro j hj
  cases hj
  refine ⟨s, _, listed, rfl, ?_, fun _ => ⟨?_, rfl⟩⟩
  · rw [name_place]
    rfl
  · rw [name_place]
    rfl

theorem otherReads {l : List (CellShape × Nat)} (among : ∀ x ∈ l, x ∈ c.cells.zipIdx) :
    CellsTold c.cells (l.map fun (s, i) => c.otherRead i s) := by
  intro a ha
  obtain ⟨⟨s, i⟩, hx, rfl⟩ := List.mem_map.mp ha
  exact otherRead c (List.mem_zipIdx_iff_getElem?.mp (among _ hx))

/-- Telling an access as an accumulation keeps its cell and its place. -/
theorem tell_kept (x : MemberCtx.Accumulation) (a : FootAccess SitePlace) :
    (x.tell a).use.cell? = a.use.cell? ∧ (x.tell a).place = a.place := by
  unfold MemberCtx.Accumulation.tell
  split
  · rename_i use
    split
    · exact ⟨rfl, rfl⟩
    · split
      · rw [use]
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

theorem tell (x : MemberCtx.Accumulation) {a : FootAccess SitePlace} (h : CellTold cells a) :
    CellTold cells (x.tell a) := by
  intro i hi
  rw [(tell_kept x a).1] at hi
  rw [(tell_kept x a).2]
  exact h i hi

theorem told (x : MemberCtx.Accumulation) {l : List (FootAccess SitePlace)} (h : CellsTold cells l) :
    CellsTold cells (l.map x.tell) := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact tell x (h b hb)

theorem told_all {l : List (FootAccess SitePlace)} (h : CellsTold cells l) :
    ∀ xs : List MemberCtx.Accumulation, CellsTold cells (xs.foldl (fun l x => l.map x.tell) l)
  | [] => h
  | x :: xs => told_all (told x h) xs

theorem statementAccesses : CellsTold c.cells (c.statementAccesses p) := by
  unfold MemberCtx.statementAccesses
  split
  · exact EachAccess.append (told_all (EachAccess.treeAccesses p (holds c) _ true _) _)
      (otherReads c fun _ hx => (List.mem_filter.mp hx).1)
  · exact EachAccess.unresolved (holds c)

theorem accesses : CellsTold c.cells c.accesses :=
  EachAccess.flatMap (K := CellTold c.cells) (l := c.member.positions c.f) (f := c.statementAccesses)
    fun p _ => statementAccesses c p

theorem unseen : CellsTold c.cells c.unseen := by
  unfold MemberCtx.unseen
  split
  · exact EachAccess.nil
  · split
    · exact otherReads c fun _ hx => hx
    · exact otherReads c fun _ hx => (List.mem_filter.mp hx).1

end CellsTold

/-- Each access a member's view tells as one of a cell is of the shape given
under that number. -/
theorem memberOf_cellsTold {prm : RowParams} {src : Source} {f : SourceFn} {outer : List SoloMember} {m : SoloMember}
    {cells : List CellShape} {within : List (List SoloMember)} {x : Member SitePlace × Bool} (h : memberOf prm src f outer m cells within = some x) :
    CellsTold cells x.1.accesses := by
  have view : CellsTold cells (MemberCtx.of prm src f outer m cells within).view.accesses :=
    EachAccess.append (CellsTold.accesses (MemberCtx.of prm src f outer m cells within))
      (CellsTold.unseen (MemberCtx.of prm src f outer m cells within))
  unfold memberOf at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact view)

/-! ## The judges of a source's sites -/

theorem cellAcc_congr {Q : Type} {J J' : Judges Q} (identity : J.identity = J'.identity) (body : J.body = J'.body)
    (callees : J.callees = J'.callees) (serves : Serves) (uses : List Use) (i : Nat) :
    J.cellAcc serves uses i = J'.cellAcc serves uses i := by
  have same : J.bodyAcc = J'.bodyAcc := by
    funext roots
    unfold Judges.bodyAcc
    rw [body, callees]
  unfold Judges.cellAcc
  simp only [identity, same]

/-- The judges of a source's sites accumulate alike, whichever members and
certificates they are given. -/
theorem SiteView.acc_siteJudges {prm : RowParams} {src : Source} {u u' : List (Member SitePlace)}
    {l l' : List CertifiedAt} (v : SiteView SitePlace) (i : Nat) :
    v.acc (siteJudges prm src u l) i = v.acc (siteJudges prm src u' l') i := by
  cases v <;>
    exact cellAcc_congr (J := siteJudges prm src u l) (J' := siteJudges prm src u' l') rfl rfl rfl _ _ _

/-- How a cell is accumulated is told as it is. -/
theorem CellBy.agrees_told (h : CellBy) : h.Agrees h.told := by cases h <;> exact True.intro

/-- The members of a site are those the reading gives with the site's cells. -/
theorem SourceSite.members_some {prm : RowParams} {src : Source} {s : SourceSite}
    {ms : List (Member SitePlace × Bool)} (h : s.members prm src = some ms) :
    ∃ f, src.fn? s.fn = some f ∧
      s.solo.mapM (fun m => memberOf prm src f s.outer m ((s.cells prm src).map (·.shape)) s.inner) = some ms := by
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
    · have each := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp judged).2).1 (x, i)
        (List.mem_zipIdx_iff_getElem?.mpr at')
      have told := beq_iff_eq.mp each
      rw [← told]
      exact SiteView.acc_siteJudges v i

/-- Each member of a launched site's view tells its cells as the launch lists
them. -/
theorem siteCode_viewTold {base : SourceCodeK} {pt : SourcePt} {s : SourceSite}
    (here : (siteCodeOf base).siteAt pt = some s) :
    ∀ x ∈ ((siteCodeOf base).launchView pt).footMembers,
      CellsTold ((s.cells base.params base.source).map (·.shape)) x.accesses := by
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
