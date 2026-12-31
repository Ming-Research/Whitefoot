module

public import Whitefoot.TypingStatements
public import Whitefoot.SourceLaunches
public import Whitefoot.SiteViewsFormed
public import Whitefoot.StatementCover
public import Whitefoot.SyntaxProof.Select

/-!
# The statements that touch an accumulated cell (PAR-4)

Where `Judges.cellAcc` accepts a cell of a derived site, the reading of its
members tells every access of the cell as an accumulating one, and gives no
access without a place, which would overlap the cell. The reading tells an
access as an accumulating one only of a statement that accumulates the cell or
keeps its value in a temporary (`MemberCtx.statementAccesses`), and of a call
that passes the cell on. So each access it tells of the cell is of such a
statement (`sitesOf_cellStatement`), and where each step's accesses are told of
its statement (`StatementCovers`), a step that touches the cell, or a member's
copy of it, is of such a statement
(`SiteCode.touchesAccumulate` for the selected sites and
`siteCode_touchesAccumulate` for the complete list).
-/

@[expose] public section


namespace Kernel

/-! ## What the judgment accepts of a cell -/

/-- Whether a use of a cell is one that `Judges.cellAcc` accepts of a body the
reading tells: a write that accumulates it, or a read whose value reaches such
a write alone. -/
def Use.accumulates : Use → Bool
  | .opWrite _ _ fromOld clean => fromOld && clean
  | .markWrite _ _ clean => clean
  | .cellRead _ onlyOld => onlyOld
  | _ => true

/-- A fold that keeps `none` gives `none` from it. -/
theorem foldl_kept_none {A B : Type} {f : Option B → A → Option B} (kept : ∀ a, f none a = none) :
    ∀ l : List A, l.foldl f none = none
  | [] => rfl
  | a :: l => by rw [List.foldl_cons, kept, foldl_kept_none kept l]

/-- Where such a fold gives a value, each step of it does. -/
theorem foldl_each_some {A B : Type} {f : Option B → A → Option B} (kept : ∀ a, f none a = none) :
    ∀ (l : List A) (b : B) (r : B), l.foldl f (some b) = some r → ∀ a ∈ l, ∃ b' r', f (some b') a = some r'
  | [], _, _, _, _, h => absurd h List.not_mem_nil
  | a :: l, b, r, h, x, hx => by
    rw [List.foldl_cons] at h
    cases step : f (some b) a with
    | none =>
      rw [step, foldl_kept_none kept] at h
      cases h
    | some b' =>
      rw [step] at h
      rcases List.mem_cons.mp hx with same | later
      · exact ⟨b, b', by rw [same, step]⟩
      · exact foldl_each_some kept l b' r h x later

/-- Where a cell is accepted, each use of it accumulates it. -/
theorem cellAcc_accumulates {Q : Type} {J : Judges Q} {serves : Serves} {uses : List Use} {i : Nat} {w : AccBy}
    (h : J.cellAcc serves uses i = some w) : ∀ u ∈ uses, u.cell? = some i → u.accumulates = true := by
  intro u hu cell
  unfold Judges.cellAcc at h
  dsimp only at h
  split at h
  · rename_i ways
    obtain ⟨xs, ys, step⟩ := foldl_each_some (fun _ => rfl) uses [] _ ways u hu
    dsimp only at step
    rw [cell] at step
    cases u with
    | opWrite c row fromOld clean =>
      cases fromOld <;> cases clean <;> first
        | rfl
        | simp at step
    | markWrite c value clean =>
      cases clean
      · simp at step
      · rfl
    | cellRead c onlyOld =>
      cases onlyOld
      · simp at step
      · rfl
    | _ => rfl
  · cases h

theorem SiteView.acc_accumulates {Q : Type} {J : Judges Q} {v : SiteView Q} {i : Nat} {w : AccBy}
    (h : v.acc J i = some w) :
    ∀ x ∈ v.footMembers, ∀ a ∈ x.accesses, a.use.cell? = some i → a.use.accumulates = true := by
  intro x hx a ha
  have among : ∀ ms : List (Member Q), x ∈ ms → a.use ∈ ms.flatMap fun m => m.accesses.map (·.use) := fun ms h =>
    List.mem_flatMap.mpr ⟨x, h, List.mem_map.mpr ⟨a, ha, rfl⟩⟩
  cases v with
  | run ms => exact cellAcc_accumulates h _ (among _ hx)
  | loop it => exact cellAcc_accumulates h _ (among _ hx)
  | certified l => exact cellAcc_accumulates h _ (among _ hx)

/-! ## What the reading tells -/

namespace MemberCtx

variable (x : MemberCtx)

/-- A tree's own reading tells no use of a cell as an accumulating one but a
write a call makes. -/
theorem treeAccesses_other (p : SPos) (fuel : Nat) (t : Tree) :
    EachAccess (fun a => a.use.cell? ≠ none → a.use.accumulates = false ∨ ∃ i g y, a.use = .callWrite i g y)
      (x.treeAccesses p fuel true t) := by
  refine EachAccess.treeAccesses p ⟨fun _ plain some_ => absurd plain some_, fun at_ u q d plain some_ => .inl ?_,
    fun _ _ _ i g y _ _ _ => .inr ⟨i, g, y, rfl⟩⟩ fuel true t
  show (x.access at_ u q).use.accumulates = false
  have some_ : (x.access at_ u q).use.cell? ≠ none := some_
  unfold MemberCtx.access at some_ ⊢
  cases of : x.cellOf q with
  | none =>
    rw [of] at some_
    exact absurd plain some_
  | some j =>
    show (otherUse j u).accumulates = false
    unfold otherUse
    split <;> rfl

/-- An accumulation tells no access anew but those of its own cell. -/
theorem Accumulation.tell_cases (y : Accumulation) (a : FootAccess SitePlace) :
    y.tell a = a ∨ a.use.cell? = some y.cell := by
  unfold Accumulation.tell
  split
  · rename_i use
    split
    · exact .inl rfl
    · split
      · rename_i same
        right
        rw [use, ← beq_iff_eq.mp same]
        rfl
      · exact .inl rfl
  · rename_i use
    split
    · rename_i same
      right
      rw [use, ← beq_iff_eq.mp (Bool.and_eq_true_iff.mp same).1]
      rfl
    · exact .inl rfl
  · exact .inl rfl

/-- Telling an access by a list of accumulations leaves it, or one of them is of
its cell; its cell stays. -/
theorem tell_all_cases (b : FootAccess SitePlace) : ∀ (ys : List Accumulation) (l : List (FootAccess SitePlace)),
    b ∈ ys.foldl (fun l y => l.map y.tell) l →
      b ∈ l ∨ ∃ y ∈ ys, b.use.cell? = some y.cell
  | [], _, h => .inl h
  | y :: ys, l, h => by
    rcases tell_all_cases b ys _ h with h | ⟨z, hz, cell⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      rcases y.tell_cases a with same | of
      · rw [same]
        exact .inl ha
      · refine .inr ⟨y, List.mem_cons_self, ?_⟩
        rw [(CellsTold.tell_kept y a).1, of]
    · exact .inr ⟨z, List.mem_cons_of_mem _ hz, cell⟩

/-- An access of a statement that is told as one that accumulates a cell is of a
statement that accumulates that cell or keeps its value in a temporary, or is a
write that a call of the statement makes. -/
theorem statementAccesses_accumulates {p : SPos} {a : FootAccess SitePlace} {i : Nat}
    (told : a ∈ x.statementAccesses p) (cell : a.use.cell? = some i) (acc : a.use.accumulates = true) :
    ∃ s, x.stmt? p = some s ∧ ((∃ y ∈ x.accumulates p s, y.cell = i) ∨ ∃ g z, a.use = .callWrite i g z) := by
  unfold statementAccesses at told
  cases stmt : x.stmt? p with
  | none =>
    rw [stmt] at told
    rw [List.mem_singleton.mp told] at cell
    cases cell
  | some s =>
    rw [stmt] at told
    refine ⟨s, rfl, ?_⟩
    rcases List.mem_append.mp told with told | told
    · rcases tell_all_cases a _ _ told with own | ⟨y, hy, of⟩
      · right
        rcases x.treeAccesses_other p _ s a own (by rw [cell]; exact Option.some_ne_none i) with no | ⟨j, g, z, use⟩
        · rw [no] at acc
          cases acc
        · rw [use] at cell
          cases cell
          exact ⟨g, z, use⟩
      · exact .inl ⟨y, hy, Option.some.inj (of.symm.trans cell)⟩
    · obtain ⟨⟨r, _⟩, _, rfl⟩ := List.mem_map.mp told
      exfalso
      have use : (x.otherRead r).use = ((x.cellOf (x.cellPlace r)).map fun j => otherUse j Use.read).getD Use.read := rfl
      change (x.otherRead r).use.cell? = some i at cell
      change (x.otherRead r).use.accumulates = true at acc
      rw [use] at cell acc
      cases of : x.cellOf (x.cellPlace r) with
      | none =>
        rw [of] at cell
        cases cell
      | some j =>
        rw [of] at acc
        cases acc

/-- Where a cell is accepted, a member whose cells are distinct has no access
without a place: with one, `unseen` tells a read of the cell that accumulates
nothing. -/
theorem view_placed (bindings : x.through = false) {i : Nat} (distinct : x.cells.Nodup) (listed : i < x.cells.length)
    (all : ∀ a ∈ x.view.accesses, a.use.cell? = some i → a.use.accumulates = true) :
    ∀ a ∈ x.accesses, a.place ≠ none := by
  intro a ha none_
  have some_ : x.accesses.any (·.place.isNone) = true := List.any_eq_true.mpr ⟨a, ha, by rw [none_]; rfl⟩
  have least : x.cells.findIdx? (· == x.cells[i]) = some i := by
    refine List.findIdx?_eq_some_iff_getElem.mpr ⟨listed, beq_self_eq_true _, fun j lt => ?_⟩
    intro same
    exact List.pairwise_iff_getElem.mp distinct j i _ listed lt (beq_iff_eq.mp same)
  have of : x.cellOf (x.cellPlace x.cells[i]) = some i := by
    unfold cellOf cellPlace cellRoot
    simp only [bindings, Bool.false_eq_true, ite_false]
    exact least
  have use : (x.otherRead x.cells[i]).use = .cellRead i false := by
    show ((x.cellOf (x.cellPlace x.cells[i])).map fun i => otherUse i Use.read).getD Use.read = _
    rw [of]
    rfl
  have mem : x.otherRead x.cells[i] ∈ x.view.accesses := by
    refine List.mem_append.mpr (.inr ?_)
    unfold unseen
    have some_cell : x.cells.isEmpty = false := by
      cases cells : x.cells with
      | nil => rw [cells] at listed; exact absurd listed (Nat.not_lt_zero _)
      | cons _ _ => rfl
    rw [some_cell, some_]
    exact List.mem_map.mpr ⟨x.cells[i], List.getElem_mem listed, rfl⟩
  have told := all _ mem (by rw [use]; rfl)
  rw [use] at told
  cases told

end MemberCtx

/-! ## The cells of a derived site -/

/-- The cells of a site are distinct bindings. -/
theorem cellsOf_distinct (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember) (serves : Serves)
    (ms : List SoloMember) : ((cellsOf prm src f outer serves ms).map (·.root)).Nodup := by
  have kept : ∀ (g : String → Option SiteCell), (∀ r c, g r = some c → c.root = r) →
      ∀ l : List String, ((l.filterMap g).map (·.root)).Sublist l := by
    intro g named l
    induction l with
    | nil => exact List.Sublist.slnil
    | cons r l ih =>
      rw [List.filterMap_cons]
      split
      · exact ih.cons r
      · rename_i c made
        rw [List.map_cons, named _ _ made]
        exact ih.cons_cons r
  unfold cellsOf
  refine List.Pairwise.sublist (kept _ ?_ _) (SelectProof.nodup_eraseDups _ _ (Nat.le_refl _))
  intro r c made
  obtain ⟨how, _, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨family, _, rfl⟩ := Option.map_eq_some_iff.mp made
  rfl

theorem SourceSite.cells_distinct (prm : RowParams) (src : Source) (s : SourceSite) :
    ((s.cells prm src).map (·.root)).Nodup := by
  unfold SourceSite.cells
  split
  · exact cellsOf_distinct _ _ _ _ _ _
  · exact List.Pairwise.nil

theorem SourceSite.view_footMembers {src : Source} {s : SourceSite} {ms : List (Member SitePlace)}
    {v : SiteView SitePlace} (h : s.view src ms = some v) : v.footMembers = ms := by
  unfold SourceSite.view at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · split at h
    · obtain ⟨steps, _, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
    · cases h
  · cases h

theorem memberOf_view {prm : RowParams} {src : Source} {f : SourceFn} {outer : List SoloMember} {m : SoloMember}
    {cells : List String} {within : List (List SoloMember)} {y : Member SitePlace × Bool} (h : memberOf prm src f outer m cells within = some y) :
    y.1 = (MemberCtx.of prm src f outer m cells within).view := by
  unfold memberOf at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; rfl)

/-- The reading of member `m` of a site, with the cells the site lists. -/
def SourceSite.ctx (prm : RowParams) (src : Source) (s : SourceSite) (f : SourceFn) (m : SoloMember) : MemberCtx :=
  MemberCtx.of prm src f s.outer m ((s.cells prm src).map (·.root)) s.inner

<<<<<<< /var/folders/jw/t2j9q99d4kx1kfd893hdtyk00000gn/T/tmpffbc0_06/this-branch
/-- In a derived site, each access a member's view tells of a listed cell
accumulates it. -/
theorem permitted_accumulates {prm : RowParams} {src : Source} {s : SourceSite} (ok : sitePermitted prm src s = true)
    {f : SourceFn} (fn : src.fn? s.fn = some f) {m : SoloMember} (member : m ∈ s.solo) {i : Nat}
    (listed : i < (s.cells prm src).length) :
    ∀ a ∈ (s.ctx prm src f m).view.accesses, a.use.cell? = some i → a.use.accumulates = true := by
=======
/-- Keep the actual view and index for both direct uses and calls. -/
theorem permitted_view_acc {prm : RowParams} {src : Source} {s : SourceSite} (ok : sitePermitted prm src s = true)
    {f : SourceFn} (fn : src.fn? s.fn = some f) {m : SoloMember} (member : m ∈ s.solo) {i : Nat}
    (listed : i < (s.cells prm src).length) :
    ∃ ms v, SiteView.acc (judgesOf prm src ms (s.loops src)) v i = some (s.cells prm src)[i].how.told ∧
      (s.ctx prm src f m).view ∈ v.footMembers := by
>>>>>>> /var/folders/jw/t2j9q99d4kx1kfd893hdtyk00000gn/T/tmpffbc0_06/main
  unfold sitePermitted at ok
  cases made : s.members prm src with
  | none =>
    rw [made] at ok
    cases ok
  | some ms =>
    rw [made] at ok
    obtain ⟨v, view, judged⟩ := (Option.any_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok).2
    have each := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp judged).2).1 ((s.cells prm src)[i], i)
      (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem listed))
    obtain ⟨g, fn', all⟩ := SourceSite.members_some made
    cases fn.symm.trans fn'
    obtain ⟨y, hy, of⟩ := (mapM_some_each all).2 m member
    refine ⟨ms, v, beq_iff_eq.mp each, ?_⟩
    rw [SourceSite.view_footMembers view]
    exact List.mem_map.mpr ⟨y, hy, memberOf_view of⟩

/-- In a derived site, each access a member's view tells of a listed cell
accumulates it. -/
theorem permitted_accumulates {prm : RowParams} {src : Source} {s : SourceSite} (ok : sitePermitted prm src s = true)
    {f : SourceFn} (fn : src.fn? s.fn = some f) {m : SoloMember} (member : m ∈ s.solo) {i : Nat}
    (listed : i < (s.cells prm src).length) :
    ∀ a ∈ (s.ctx prm src f m).view.accesses, a.use.cell? = some i → a.use.accumulates = true := by
  obtain ⟨_, _, accepted, among⟩ := permitted_view_acc ok fn member listed
  exact SiteView.acc_accumulates accepted _ among

theorem sitesOf_accumulates {prm : RowParams} {src : Source} {s : SourceSite} (site : s ∈ sitesOf prm src)
    {f : SourceFn} (fn : src.fn? s.fn = some f) {m : SoloMember} (member : m ∈ s.solo) {i : Nat}
    (listed : i < (s.cells prm src).length) :
    ∀ a ∈ (s.ctx prm src f m).view.accesses, a.use.cell? = some i → a.use.accumulates = true :=
  permitted_accumulates (sitesOf_derived site).1 fn member listed

theorem sitesOf_accumulates {prm : RowParams} {src : Source} {s : SourceSite} (site : s ∈ sitesOf prm src)
    {f : SourceFn} (fn : src.fn? s.fn = some f) {m : SoloMember} (member : m ∈ s.solo) {i : Nat}
    (listed : i < (s.cells prm src).length) :
    ∀ a ∈ (s.ctx prm src f m).view.accesses, a.use.cell? = some i → a.use.accumulates = true :=
  permitted_accumulates (sitesOf_derived site).1 fn member listed

/-- No access of a member of a derived site that lists a cell lacks a place. -/
theorem permitted_placed {prm : RowParams} {src : Source} {s : SourceSite} (ok : sitePermitted prm src s = true)
    {f : SourceFn} (fn : src.fn? s.fn = some f) {m : SoloMember} (member : m ∈ s.solo)
    (some_ : 0 < (s.cells prm src).length) : ∀ a ∈ (s.ctx prm src f m).accesses, a.place ≠ none :=
  (s.ctx prm src f m).view_placed rfl (i := 0) (s.cells_distinct prm src)
    (by show 0 < ((s.cells prm src).map (·.root)).length; rw [List.length_map]; exact some_)
    (permitted_accumulates ok fn member some_)

theorem sitesOf_placed {prm : RowParams} {src : Source} {s : SourceSite} (site : s ∈ sitesOf prm src)
    {f : SourceFn} (fn : src.fn? s.fn = some f) {m : SoloMember} (member : m ∈ s.solo)
    (some_ : 0 < (s.cells prm src).length) : ∀ a ∈ (s.ctx prm src f m).accesses, a.place ≠ none :=
  permitted_placed (sitesOf_derived site).1 fn member some_

/-- An access told of a statement of a member of a derived site, as one of a
listed cell, is of a statement that accumulates that cell or keeps its value,
or a write that a call of the statement makes. -/
theorem permitted_cellStatement {prm : RowParams} {src : Source} {s : SourceSite} (ok : sitePermitted prm src s = true)
    {f : SourceFn} (fn : src.fn? s.fn = some f) {m : SoloMember} (member : m ∈ s.solo) {i : Nat}
    (listed : i < (s.cells prm src).length) {p : SPos} (at_ : p ∈ m.positions f) {a : FootAccess SitePlace}
    (told : a ∈ (s.ctx prm src f m).statementAccesses p) (cell : a.use.cell? = some i) :
    ∃ t, (s.ctx prm src f m).stmt? p = some t ∧
      ((∃ y ∈ (s.ctx prm src f m).accumulates p t, y.cell = i) ∨ ∃ g z, a.use = .callWrite i g z) :=
  (s.ctx prm src f m).statementAccesses_accumulates told cell
    (permitted_accumulates ok fn member listed a
      (List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨p, at_, told⟩))) cell)

theorem sitesOf_cellStatement {prm : RowParams} {src : Source} {s : SourceSite} (site : s ∈ sitesOf prm src)
    {f : SourceFn} (fn : src.fn? s.fn = some f) {m : SoloMember} (member : m ∈ s.solo) {i : Nat}
    (listed : i < (s.cells prm src).length) {p : SPos} (at_ : p ∈ m.positions f) {a : FootAccess SitePlace}
    (told : a ∈ (s.ctx prm src f m).statementAccesses p) (cell : a.use.cell? = some i) :
    ∃ t, (s.ctx prm src f m).stmt? p = some t ∧
      ((∃ y ∈ (s.ctx prm src f m).accumulates p t, y.cell = i) ∨ ∃ g z, a.use = .callWrite i g z) :=
  permitted_cellStatement (sitesOf_derived site).1 fn member listed at_ told cell

/-! ## The steps that touch a cell -/

/-- What the places of member `k`'s reading stand for, where they are told of
the cells `places` and of nothing else: an access of cell `i` stands for that
cell, and one told of no cell for no place that overlaps one; and no word a
place is found through is of a cell, which holds an integer or a `Bool` and no
`head`, `cap` or boundary. The first is `CellsStandForThemselves`. The others
are owed by #762 for a binding, and by #814 for a reference parameter no
assignment rebinds, whose target lies outside the activation it was passed
to. -/
structure CellsApart (x : MemberCtx) (R : PlaceReading SitePlace) (k : Nat) (places : List Place) : Prop where
  cell : ∀ a ∈ x.accesses, ∀ i, a.use.cell? = some i → ∀ q z, a.place = some q → R k q z → places[i]? = some z
  other : ∀ a ∈ x.accesses, a.own = false → a.use.cell? = none → ∀ q z, a.place = some q → R k q z →
    ∀ c ∈ places, z.overlaps c = false
  words : ∀ a ∈ x.accesses, a.own = false → ∀ q w, a.place = some q → R.words k q w →
    ∀ c ∈ places, w.overlaps c = false

theorem SiteCode.tells_accesses {c : SiteCode} {x : MemberCtx} {pt : SourcePt} {a : FootAccess SitePlace}
    (h : a ∈ c.tells x pt) : ∃ p ∈ x.member.positions x.f, a ∈ x.statementAccesses p ∧
      ((c.launching? pt = none ∧ p = pt.pos) ∨
        ∃ s, c.launching? pt = some s ∧ s.regions.any (·.isPrefixOf p) = true) := by
  unfold SiteCode.tells at h
  split at h
  · rename_i s launching
    obtain ⟨p, hp, ha⟩ := List.mem_flatMap.mp h
    obtain ⟨at_, within⟩ := List.mem_filter.mp hp
    exact ⟨p, at_, ha, .inr ⟨s, launching, within⟩⟩
  · rename_i none_
    split at h
    · rename_i at_
      exact ⟨pt.pos, by simpa using at_, h, .inl ⟨none_, rfl⟩⟩
    · exact absurd h List.not_mem_nil

theorem Place.covers_overlaps {x y z : Place} (cover : x.covers y = true) (touch : y.overlaps z = true) :
    x.overlaps z = true := by
  obtain ⟨xr, xp⟩ := x
  obtain ⟨yr, yp⟩ := y
  obtain ⟨zr, zp⟩ := z
  simp only [Place.overlaps, Place.covers, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.isPrefixOf_iff_prefix] at cover touch ⊢
  obtain ⟨rfl, below⟩ := cover
  rcases touch with ⟨same, down⟩ | ⟨same, up⟩
  · exact .inl ⟨same, below.trans down⟩
  · rcases List.prefix_or_prefix_of_prefix below up with a | b
    · exact .inl ⟨same.symm, a⟩
    · exact .inr ⟨same, b⟩

/-- Where a step's accesses are told of its statement, one that touches a listed
cell of the member's site, or a copy of it, is the first row of a statement that
accumulates the cell or keeps its value in a temporary, or launches a site inside
the member or joins it, one of whose statements does; or it is of a statement that
passes the cell to a call that writes it. -/
theorem SiteCode.touchesAccumulate {code : SiteCode} {s : SourceSite}
    (selected : s ∈ code.sites) (permitted : SitesPermitted code) {f : SourceFn} (fn : code.base.source.fn? s.fn = some f)
    {m : SoloMember} (member : m ∈ s.solo) {den : Denotes SitePlace} {u u' : Machine SourcePt}
    {y v : StrandId} {k : MemberKey} {pt : Option SourcePt}
    (covers : StatementCovers code den u u' y v k pt)
    (reading : code.ctxOf? u y = some (s.ctx code.base.params code.base.source f m)) {places : List Place}
    (length : places.length = (s.cells code.base.params code.base.source).length)
    (apart : CellsApart (s.ctx code.base.params code.base.source f m) (den k.origin k.site) k.index places)
    (outside : ∀ c ∈ places, ¬ OwnRoot y c.root) {i : Nat} {c : Place} (cell : places[i]? = some c)
    (target : code.AccumulationTarget c)
    {j : Nat} {e : Event} {a : Access} (new : u.trace.size ≤ j) (there : u'.trace[j]? = some e)
    (kind : e.kind = .access a) (program : u'.objectReleaseAt j = false) (inside : y <+: e.origin)
    (touch : (u.standsFor a.place).overlaps c = true) :
    ∃ q p t l n, pt = some q ∧ (s.ctx code.base.params code.base.source f m).stmt? p = some t ∧
      ((u.atStatement y v = true ∧ code.touches f q = true ∧
          ∃ w ∈ (s.ctx code.base.params code.base.source f m).accumulates p t, w.cell = n) ∨
        ∃ a ∈ (s.ctx code.base.params code.base.source f m).statementAccesses p, ∃ g z, a.use = .callWrite n g z) ∧
      places[n]? = some l ∧
      l.covers (u.standsFor a.place) = true ∧
      ((code.launching? q = none ∧ p = q.pos) ∨
        ∃ s', code.launching? q = some s' ∧ s'.regions.any (·.isPrefixOf p) = true) := by
  have site := permitted s selected
  have listed : i < places.length := (List.getElem?_eq_some_iff.mp cell).1
  have mem : c ∈ places := List.mem_of_getElem? cell
  have root : (u.standsFor a.place).root = c.root := by
    simp only [Place.overlaps, Place.covers, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at touch
    rcases touch with h | h
    · exact h.1.symm
    · exact h.1
  rcases covers j e a new there kind program inside with own | ⟨_, external⟩
  · rw [root] at own
    exact absurd own (outside c mem)
  · obtain ⟨x, q, ctx, at_, told, htold, when_, notOwn, _, place⟩ :=
      external.listed (root.symm ▸ target.mutable_root)
    cases reading.symm.trans ctx
    obtain ⟨p, position, told', where_⟩ := SiteCode.tells_accesses htold
    have among : told ∈ (s.ctx code.base.params code.base.source f m).accesses := List.mem_flatMap.mpr ⟨p, position, told'⟩
    rcases place with none_ | ⟨r, z, some_, stands, cover⟩ | ⟨_, r, z, some_, word, cover, _⟩
    · exact absurd none_ (permitted_placed site fn member (by omega) told among)
    · cases use : told.use.cell? with
      | none =>
        have no := apart.other told among notOwn use r z some_ stands c mem
        rw [Place.covers_overlaps cover touch] at no
        cases no
      | some n =>
        have here := apart.cell told among n use r z some_ stands
        have below : n < (s.cells code.base.params code.base.source).length := by
          rw [← length]
          exact (List.getElem?_eq_some_iff.mp here).1
        obtain ⟨t, stmt, made⟩ := permitted_cellStatement site fn member below position told' use
        refine ⟨q, p, t, z, n, at_, stmt, ?_, here, cover, where_⟩
        rcases when_ with none_ | call | now
        · rw [use] at none_
          cases none_
        · obtain ⟨g, y, call⟩ := Use.byCall_some call use
          exact .inr ⟨told, told', g, y, call⟩
        · exact made.imp (fun of => ⟨now.1, now.2, of⟩) fun ⟨g, y, call⟩ => ⟨told, told', g, y, call⟩
    · have no := apart.words told among notOwn r z some_ word c mem
      rw [Place.covers_overlaps cover touch] at no
      cases no

/-- Specialization to the complete list of derived sites. -/
theorem siteCode_touchesAccumulate {base : SourceCodeK} {s : SourceSite}
    (site : s ∈ sitesOf base.params base.source) {f : SourceFn} (fn : base.source.fn? s.fn = some f)
    {m : SoloMember} (member : m ∈ s.solo) {den : Denotes SitePlace} {u u' : Machine SourcePt}
    {y v : StrandId} {k : MemberKey} {pt : Option SourcePt}
    (covers : StatementCovers (siteCodeOf base) den u u' y v k pt)
    (reading : (siteCodeOf base).ctxOf? u y = some (s.ctx base.params base.source f m)) {places : List Place}
    (length : places.length = (s.cells base.params base.source).length)
    (apart : CellsApart (s.ctx base.params base.source f m) (den k.origin k.site) k.index places)
    (outside : ∀ c ∈ places, ¬ OwnRoot y c.root) {i : Nat} {c : Place} (cell : places[i]? = some c)
    (target : (siteCodeOf base).AccumulationTarget c)
    {j : Nat} {e : Event} {a : Access} (new : u.trace.size ≤ j) (there : u'.trace[j]? = some e)
    (kind : e.kind = .access a) (program : u'.objectReleaseAt j = false) (inside : y <+: e.origin)
    (touch : (u.standsFor a.place).overlaps c = true) :
    ∃ q p t l n, pt = some q ∧ (s.ctx base.params base.source f m).stmt? p = some t ∧
      ((u.atStatement y v = true ∧ (siteCodeOf base).touches f q = true ∧
          ∃ w ∈ (s.ctx base.params base.source f m).accumulates p t, w.cell = n) ∨
        ∃ a ∈ (s.ctx base.params base.source f m).statementAccesses p, ∃ g z, a.use = .callWrite n g z) ∧
      places[n]? = some l ∧
      l.covers (u.standsFor a.place) = true ∧
      (((siteCodeOf base).launching? q = none ∧ p = q.pos) ∨
        ∃ s', (siteCodeOf base).launching? q = some s' ∧ s'.regions.any (·.isPrefixOf p) = true) :=
  SiteCode.touchesAccumulate (code := siteCodeOf base) site
    (fun _ h => (sitesOf_derived h).1) fn member covers reading length apart outside cell target
    new there kind program inside touch

#print axioms siteCode_touchesAccumulate

end Kernel
