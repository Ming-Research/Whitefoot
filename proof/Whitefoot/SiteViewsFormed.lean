module

public import Whitefoot.PremiseFormsProof
public import Whitefoot.SiteLaunches
public import Whitefoot.SourceSitesFormed

/-!
# The view of each derived site is one of its form

`ViewsHaveTheirMembers` holds of every source's derived sites and the views
their launches are read by (`siteCode_viewsHaveTheirMembers`): a run's view has
a member for each statement, a counted loop's is of its iteration, with the
certificate where the loop has one, and the judges accumulate in it exactly the
cells the launch lists. Each access the reading tells as one of a cell names
that cell's binding, whole (`CellTold`).
-/

@[expose] public section


namespace Kernel

/-- An access told as one of cell `i` is of a listed binding, whole. -/
def CellTold (cells : List String) (a : FootAccess SitePlace) : Prop :=
  ∀ i, a.use.cell? = some i →
    ∃ r q, cells[i]? = some r ∧ a.place = some q ∧ q.place = ⟨.binding r, []⟩ ∧ q.offsets = [] ∧ q.current = none

/-- Each access of a list told as one of a cell is of the binding listed. -/
def CellsTold (cells : List String) (l : List (FootAccess SitePlace)) : Prop := ∀ a ∈ l, CellTold cells a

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
  plain : ∀ a, a.use.cell? = none → a.place = none → K a
  access : ∀ (p : SPos) (u : Use) (q : ResolvedPlace) (d : Bool), u.cell? = none → K { c.access p u q with defines := d }
  call : ∀ (p : SPos) (u : Use) (q : ResolvedPlace) (i : Nat) (g x : String), u.cell? = none → c.cellOf q = some i →
    K { c.access p u q with use := .callWrite i g x }

variable {c}

theorem unresolved (h : Holds c K) : EachAccess K [unresolvedWrite] := one (h.plain _ rfl rfl)

theorem unplaced (h : Holds c K) (k : AccessKind) : EachAccess K (Kernel.unplaced k) := one (h.plain _ (footUse k) rfl)

theorem kindsAt (h : Holds c K) {ks : Option (List AccessKind)} {give : AccessKind → List (FootAccess SitePlace)}
    (each : ∀ k, EachAccess K (give k)) : EachAccess K (Kernel.kindsAt ks give) := by
  unfold Kernel.kindsAt
  split
  · exact flatMap fun k _ => each k
  · exact unresolved h

theorem placeAccess (h : Holds c K) (entry : Bool) (k : AccessKind) (t : Tree) :
    EachAccess K (c.placeAccess p entry (Kernel.footUse k) t) := by
  unfold MemberCtx.placeAccess
  split
  · exact nil
  refine flatMap fun q _ => ?_
  split
  · exact one (h.access p (Kernel.footUse k) _ false (footUse k))
  · exact append (one (h.plain _ (footUse k) rfl)) (one (h.plain _ rfl rfl))

theorem throughRead (h : Holds c K) (t : Tree) : EachAccess K (c.throughRead p t) := by
  unfold MemberCtx.throughRead
  split
  · split
    · split
      · exact one (h.access p .read _ false rfl)
      · exact one (h.plain _ rfl rfl)
    · exact nil
  · exact nil

theorem borrowAccess (h : Holds c K) (entry : Bool) (t : Tree) : EachAccess K (c.borrowAccess p entry t) := by
  unfold MemberCtx.borrowAccess
  refine flatMap fun q _ => ?_
  split
  · split
    · exact one (h.access p .read _ false rfl)
    · exact nil
  · exact one (h.plain _ rfl rfl)

theorem calleeRow (h : Holds c K) (entry : Bool) (name : String) (args : List (String × Tree)) :
    EachAccess K (c.calleeRow p entry name args) := by
  unfold MemberCtx.calleeRow
  split
  · exact unresolved h
  · refine flatMap fun e _ => map fun q => ?_
    have use : (if e.writes = true then Use.write else Use.read).cell? = none := by split <;> rfl
    cases q with
    | none => exact h.plain _ use rfl
    | some q =>
      dsimp only
      split
      · rename_i i of
        split
        · exact h.call p _ q i _ _ use of
        · exact h.access p _ q false use
      · exact h.access p _ q false use

theorem dependencyReads (h : Holds c K) (entry : Bool) (g : List String) (args : List (String × Tree)) :
    EachAccess K (c.dependencyReads p entry g args) :=
  map fun _ => h.plain _ rfl rfl

theorem linkedRow (h : Holds c K) (entry : Bool) (n : Tree) :
    EachAccess K (c.linkedRow p entry n) := by
  unfold MemberCtx.linkedRow
  split
  · exact unresolved h
  · refine append (flatMap fun e _ => map fun q => ?_) (dependencyReads p h _ _ _)
    have use : (if e.1 = true then Use.write else Use.read).cell? = none := by split <;> rfl
    cases q with
    | none => exact h.plain _ use rfl
    | some q => exact h.access p _ q false use

theorem formalRow (h : Holds c K) (entry : Bool) (n : Tree) : EachAccess K (c.formalRow p entry n) := by
  unfold MemberCtx.formalRow
  refine flatMap fun e _ => map fun q => ?_
  have use : (if e.1 = true then Use.write else Use.read).cell? = none := by split <;> rfl
  cases q with
  | none => exact h.plain _ use rfl
  | some q => exact h.access p _ q false use

theorem declares (h : Holds c K) (k : AccessKind) : EachAccess K (c.declares p k) := by
  unfold MemberCtx.declares
  split
  · exact unplaced h k
  · refine map fun r => ?_
    exact h.access p (Kernel.footUse k) { place := ⟨.binding r, []⟩, ty := c.tys.lookup r } _ (footUse k)

theorem dispatchTag (h : Holds c K) (entry : Bool) (kids : List Tree) : EachAccess K (c.dispatchTag p entry kids) := by
  unfold MemberCtx.dispatchTag
  split
  · exact placeAccess p h entry .read _
  · exact nil

theorem armWrites (h : Holds c K) (n : Tree) : EachAccess K (c.armWrites p n) := by
  unfold MemberCtx.armWrites
  refine flatMap fun a _ => map fun b => ?_
  exact h.access p .write _ false rfl

private theorem branches {test : Prop} [Decidable test] {yes no : List (FootAccess SitePlace)}
    (left : EachAccess K yes) (right : EachAccess K no) : EachAccess K (if test then yes else no) := by
  split
  · exact left
  · exact right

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
      | with_reducible exact linkedRow p h _ _
      | with_reducible exact formalRow p h _ _
      | with_reducible exact dependencyReads p h _ _ _
      | with_reducible exact declares p h _
      | with_reducible exact armWrites p h _
      | with_reducible exact dispatchTag p h _ _
      | with_reducible refine branches ?_ ?_
      | with_reducible refine append ?_ ?_
      | with_reducible refine kindsAt h fun k => ?_
      | split

end EachAccess

/-- What a join's access names: the binding whole, and the cell it is of, if any. -/
theorem MemberCtx.joinAccess_told (c : MemberCtx) {s : InnerSite} {r : String} {key : Option String}
    {a : FootAccess SitePlace}
    (h : a ∈ c.joinAccess s r key) :
    a.place = some { c.name s.first { place := ⟨.binding r, []⟩, ty := c.tys.lookup r } with path := s.outer } ∧
      a.use.cell? = c.cellOf { place := ⟨.binding r, []⟩ } := by
  have cell : c.cellOf { place := ⟨.binding r, []⟩, ty := c.tys.lookup r } = c.cellOf { place := ⟨.binding r, []⟩ } := rfl
  cases key with
  | none =>
    simp only [MemberCtx.joinAccess, cell, List.mem_cons, List.not_mem_nil, or_false] at h
    subst h
    refine ⟨rfl, ?_⟩
    cases c.cellOf _ <;> rfl
  | some key =>
    simp only [MemberCtx.joinAccess, cell, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> refine ⟨rfl, ?_⟩ <;> cases c.cellOf _ <;> rfl

theorem MemberCtx.mem_joinAccesses {c : MemberCtx} {p : SPos} {a : FootAccess SitePlace} (h : a ∈ c.joinAccesses p) :
    ∃ s ∈ c.within, s.first = p ∧ ∃ d ∈ s.joins, a ∈ c.joinAccess s d.1 d.2 := by
  obtain ⟨s, hs, h⟩ := List.mem_flatMap.mp h
  obtain ⟨d, hd, h⟩ := List.mem_flatMap.mp h
  obtain ⟨mem, at_⟩ := List.mem_filter.mp hs
  exact ⟨s, mem, beq_iff_eq.mp at_, d, hd, h⟩

namespace CellsTold

variable {cells : List String}

theorem of_none {a : FootAccess SitePlace} (h : a.use.cell? = none) : CellTold cells a := by
  intro i hi
  rw [h] at hi
  cases hi

variable (c : MemberCtx) (p : SPos)

theorem cellOf_listed (bindings : c.through = false) {q : ResolvedPlace} {i : Nat} (h : c.cellOf q = some i) :
    ∃ r, c.cells[i]? = some r ∧ q.place.root = .binding r := by
  unfold MemberCtx.cellOf at h
  rw [bindings] at h
  split at h
  · rename_i r root
    replace h : c.cells.findIdx? (· == r) = some i := h
    obtain ⟨lt, at', _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    refine ⟨r, ?_, root⟩
    rw [List.getElem?_eq_getElem lt, beq_iff_eq.mp at']
  · cases h
  · cases h

theorem otherUse_cell (i : Nat) (u : Use) : (MemberCtx.otherUse i u).cell? = some i := by
  unfold MemberCtx.otherUse
  split <;> rfl

/-- An access of a cell is of it whole. -/
theorem access_place (bindings : c.through = false) {q : ResolvedPlace} {i : Nat} (of : c.cellOf q = some i) (u : Use) :
    ∃ r w, c.cells[i]? = some r ∧ (c.access p u q).place = some w ∧ w.place = ⟨.binding r, []⟩ ∧ w.offsets = [] ∧
      w.current = none := by
  obtain ⟨r, listed, root⟩ := cellOf_listed c bindings of
  unfold MemberCtx.access
  rw [of]
  refine ⟨r, _, listed, rfl, ?_, rfl, rfl⟩
  · show (c.name p { q with place := ⟨q.place.root, []⟩, offsets := [], current := none }).place = _
    rw [root]
    rfl

/-- An access of a place the reading resolves. -/
theorem access (bindings : c.through = false) {u : Use} (plain : u.cell? = none) (q : ResolvedPlace) :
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
    exact access_place c p bindings of u

theorem holds (bindings : c.through = false) : EachAccess.Holds c (CellTold c.cells) where
  plain := fun _ h _ => of_none h
  access := fun p _ q _ plain => access c p bindings plain q
  call := fun p u q i _ _ _ of j hj => by
    cases hj
    exact access_place c p bindings of u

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

theorem joinAccesses (bindings : c.through = false) : CellsTold c.cells (c.joinAccesses p) := by
  intro a ha i hi
  obtain ⟨s, _, _, d, _, ha⟩ := MemberCtx.mem_joinAccesses ha
  obtain ⟨place, cell⟩ := c.joinAccess_told ha
  rw [cell] at hi
  obtain ⟨r, listed, root⟩ := cellOf_listed c bindings hi
  have root : SRoot.binding d.1 = .binding r := root
  cases root
  exact ⟨d.1, _, listed, place, rfl, rfl, rfl⟩

theorem statementAccesses (bindings : c.through = false) : CellsTold c.cells (c.statementAccesses p) := by
  unfold MemberCtx.statementAccesses
  split
  · exact EachAccess.append (told_all (EachAccess.treeAccesses p (holds c bindings) _ true _) _)
      (EachAccess.append (EachAccess.map fun _ => access c c.member.region bindings rfl _) (joinAccesses c p bindings))
  · exact EachAccess.unresolved (holds c bindings)

theorem accesses (bindings : c.through = false) : CellsTold c.cells c.accesses :=
  EachAccess.flatMap (K := CellTold c.cells) (l := c.member.positions c.f) (f := c.statementAccesses)
    fun p _ => statementAccesses c p bindings

theorem unseen (bindings : c.through = false) : CellsTold c.cells c.unseen := by
  unfold MemberCtx.unseen
  split
  · exact EachAccess.nil
  · split
    · exact EachAccess.map fun _ => access c c.member.region bindings rfl _
    · exact EachAccess.map fun _ => access c c.member.region bindings rfl _

end CellsTold

/-- Each access a member's view tells as one of a cell is of the binding given
under that number. -/
theorem memberOf_cellsTold {prm : RowParams} {src : Source} {f : SourceFn} {outer : List SoloMember} {m : SoloMember}
    {cells : List String} {within : List InnerSite} {x : Member SitePlace × Bool} (h : memberOf prm src f outer m cells within = some x) :
    CellsTold cells x.1.accesses := by
  have view : CellsTold cells (MemberCtx.of prm src f outer m cells within).view.accesses :=
    EachAccess.append (CellsTold.accesses (MemberCtx.of prm src f outer m cells within) rfl)
      (CellsTold.unseen (MemberCtx.of prm src f outer m cells within) rfl)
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
      s.solo.mapM (fun m => memberOf prm src f s.outer m ((s.cells prm src).map (·.root)) s.inner) = some ms := by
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

/-- Whether the judgment permits each listed site by the judges of the whole code. -/
def SiteCode.allPermitted (c : SiteCode) : Bool :=
  c.sites.all fun s => (s.members c.base.params c.base.source).any fun ms =>
    (s.view c.base.source (ms.map (·.1))).any (·.permits c.judges)

/-- The check of the listed sites permits every launch an execution can reach,
whichever sites the implementation takes: a launch is of a listed site, and its
view is the one checked. -/
theorem SiteCode.permittedLaunches {c : SiteCode} (ok : c.allPermitted = true) (env : Env)
    (start : Machine SourcePt) : PermittedLaunches c env c.judges c.launchView start := by
  intro m st f members cells next _ site _
  obtain ⟨_, _, _, _, _, _, row⟩ := site
  obtain ⟨s, here, _⟩ := SiteCode.launch_row row
  have one := List.all_eq_true.mp ok s (List.mem_of_find?_eq_some here)
  obtain ⟨ms, made, one⟩ := (Option.any_eq_true _ _).mp one
  obtain ⟨v, view, permits⟩ := (Option.any_eq_true _ _).mp one
  have read : c.launchView f.point = v := by
    simp only [SiteCode.launchView, here, made, Option.getD_some, view]
  rw [read]
  exact permits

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

private theorem memberAtIndex {A B : Type} {g : A → Option B} {x : A} :
    ∀ {xs : List A} {ys : List B} {i : Nat}, xs.mapM g = some ys → xs[i]? = some x →
      ∃ y, ys[i]? = some y ∧ g x = some y
  | [], _, _, _, h => by simp at h
  | a :: xs, ys, i, made, h => by
    rw [List.mapM_cons] at made
    cases one : g a with
    | none => simp [one] at made
    | some b =>
      cases more : xs.mapM g with
      | none => simp [one, more] at made
      | some bs =>
        rw [one, more] at made
        have eq : some (b :: bs) = some ys := made
        cases eq
        cases i with
        | zero =>
          have eq : some a = some x := h
          cases eq
          exact ⟨b, rfl, one⟩
        | succ i => exact memberAtIndex more (i := i) (by simpa using h)

theorem SourceSite.view_index {src : Source} {s : SourceSite} {ms : List (Member SitePlace)}
    {v : SiteView SitePlace} {i : Nat} {x : Member SitePlace} (view : s.view src ms = some v)
    (atIndex : ms[if s.form = .run then i else 0]? = some x) : v.member i = x := by
  cases form : s.form with
  | run =>
    simp only [SourceSite.view, form, Option.some.injEq] at view
    subst v
    simp only [form, ↓reduceIte] at atIndex
    simp [SiteView.member, List.getD_eq_getElem?_getD, atIndex]
  | loop =>
    rcases ms with _ | ⟨m, _ | ⟨m', ms⟩⟩ <;> simp [SourceSite.view, form] at view
    subst v
    simpa [form, SiteView.member] using atIndex
  | certified =>
    rcases ms with _ | ⟨m, _ | ⟨m', ms⟩⟩ <;> simp only [SourceSite.view, form] at view
    · cases view
    · split at view
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp view
        simpa [form, SiteView.member] using atIndex
      · cases view
    · cases view

/-- Keep the particular member produced by the indexed source lookup.
All dynamic iterations use the single iteration view. -/
theorem launchView_memberOf {base : SourceCodeK} {pt : SourcePt} {s : SourceSite}
    {f : SourceFn} {m : SoloMember} {i : Nat}
    (here : (siteCodeOf base).siteAt pt = some s) (fn : base.source.fn? s.fn = some f)
    (atIndex : s.solo[if s.form = .run then i else 0]? = some m) :
    ∃ x, memberOf base.params base.source f s.outer m ((s.cells base.params base.source).map (·.root))
      s.inner = some x ∧ ((siteCodeOf base).launchView pt).member i = x.1 := by
  obtain ⟨ms, v, made, view, read, _⟩ := siteCode_launchView here
  obtain ⟨g, found, mapped⟩ := SourceSite.members_some made
  have eq := Option.some.inj (found.symm.trans fn)
  subst g
  obtain ⟨x, pos, member⟩ := memberAtIndex mapped atIndex
  rw [read]
  exact ⟨x, member, SourceSite.view_index view (by rw [List.getElem?_map, pos]; rfl)⟩

/-- The launch reads the flag of the same source member at each index,
including every iteration represented by a single loop body. -/
theorem launchView_tellsWaits (base : SourceCodeK) :
    ViewsTellWaits (siteCodeOf base) (siteCodeOf base).launchView := by
  intro pt s here f fn i m atIndex waits
  obtain ⟨x, member, same⟩ := launchView_memberOf here fn (i := i) atIndex
  rw [same, ← (memberOf_control member).1]
  exact waits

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
