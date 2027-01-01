module

public import Whitefoot.ConcurrencyProof.CellRows
public import Whitefoot.CallProof.CopyOrigins
public import Whitefoot.StateProof.Selections
public import Whitefoot.ConcurrencyProof.OneCell
public import Whitefoot.SourceCellHandles
public import Whitefoot.CalleeStatements

/-! # Locality and permissions for a reduction at a whole binding [WAIT-2]

The starter names the original binding. A hit in its redirect list suffices
for locality even if the activation naming the binding is further out.
A mark needs a live destination but no old value.
-/

@[expose] public section


namespace Kernel.CellTargetAccess

variable {st : Strand SourcePt} {x : CellPart} {before s : Store}
  {act home : ActId} {name : String}

/-- Recover the declaration at the actual part index, including the
binding used by the launch, without rebuilding the list of sites. -/
theorem selected {code : SiteCode} {r : StrandReach} {pt : SourcePt} {t : Store}
    {es : List RowEvent} {ms : List (SourcePt × List (String × Held))}
    {cells : List Cell} {next : SourcePt}
    (row : execRow r (Code.rowAt code pt act) s [] = .ok t es (.overlap ms cells next))
    (part : x.In cells) :
    ∃ site d, code.siteAt pt = some site ∧
      (site.cells code.base.params code.base.source)[x.index]? = some d ∧
      x.cell = .binding (homeIn pt.inside act d.root) d.root ∧ x.sub = [] ∧
      d.family = x.family ∧ d.how.family? = some x.family := by
  obtain ⟨site, found, _, listed, _⟩ := SiteCode.launch_row row
  subst cells
  have one : OnePlaceCells (site.launchCells code.base.params code.base.source pt act) := by
    intro cl mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    rfl
  obtain ⟨i, cl, at_, rfl⟩ := (CellPart.in_one one).mp part
  rw [SourceSite.launchCells, List.getElem?_map] at at_
  obtain ⟨d, decl, rfl⟩ := Option.map_eq_some_iff.mp at_
  exact ⟨site, d, found, decl, rfl, rfl, rfl, SourceSite.cells_family (List.mem_of_getElem? decl)⟩

/-- The statement cover gives a covering cell. At a source launch the
bindings have distinct names, so even a write below a binding can have
only its own declaration index. This does not yet exclude such a write. -/
theorem touchesPart {code : SiteCode} {launch u u' : Machine SourcePt}
    {g : Frame SourcePt} {members : List (SourcePt × List (String × Held))}
    {cells : List Cell} {next : SourcePt} {site : SourceSite} {f : SourceFn}
    {m : SoloMember} {den : Denotes SitePlace} {y v : StrandId}
    {k : MemberKey} {pt : Option SourcePt} {j : Nat} {e : Event} {a : Access}
    (start : AtSite code launch st g members cells next)
    (found : code.siteAt g.point = some site) (part : x.In cells)
    (permitted : SitesPermitted code) (fn : code.base.source.fn? site.fn = some f)
    (member : m ∈ site.solo) (covers : StatementCovers code den u u' y v k pt)
    (reading : code.ctxOf? u y = some (site.ctx code.base.params code.base.source f m))
    (apart : CellsApart (site.ctx code.base.params code.base.source f m)
      (den k.origin k.site) k.index (cells.map Cell.cell))
    (outside : ∀ c ∈ cells.map Cell.cell, ¬ OwnRoot y c.root)
    (new : u.trace.size ≤ j) (there : u'.trace[j]? = some e)
    (kind : e.kind = .access a) (program : u'.objectReleaseAt j = false) (inside : y <+: e.origin)
    (hit : x.cell.covers (u.standsFor a.place) = true) :
    ∃ q p t, pt = some q ∧ (site.ctx code.base.params code.base.source f m).stmt? p = some t ∧
      ((u.atStatement y v = true ∧ code.touches f q = true ∧
        ((∃ w ∈ (site.ctx code.base.params code.base.source f m).accumulates p t, w.cell = x.index) ∨
          (site.ctx code.base.params code.base.source f m).JoinsAt p x.index)) ∨
        ∃ b ∈ (site.ctx code.base.params code.base.source f m).statementAccesses p,
          ∃ fn param, b.use = .callWrite x.index fn param) ∧
      ((code.launching? q = none ∧ p = q.pos) ∨
        ∃ inner, code.launching? q = some inner ∧ inner.regions.any (·.isPrefixOf p) = true) := by
  obtain ⟨_, _, row⟩ := start.2.2.2.2
  obtain ⟨actual, atSite, _, listed, _⟩ := SiteCode.launch_row row
  have same := Option.some.inj (atSite.symm.trans found)
  subst actual
  obtain ⟨other, d, atSite', decl, original, _⟩ := selected row part
  have sameSite := Option.some.inj (atSite'.symm.trans found)
  subst other
  have index : (cells.map Cell.cell)[x.index]? = some x.cell := by
    rw [listed, SourceSite.launchCells, List.getElem?_map, List.getElem?_map, decl, original]
    rfl
  have target : code.AccumulationTarget x.cell :=
    ⟨launch, st, g, members, cells, next, start, x, part, rfl⟩
  have touch : (u.standsFor a.place).overlaps x.cell = true := by simp [Place.overlaps, hit]
  obtain ⟨q, p, t, l, n, point, stmt, use, atN, cover, where_⟩ :=
    SiteCode.touchesAccumulate (code := code) (s := site) (places := cells.map Cell.cell)
      (List.mem_of_find?_eq_some found) permitted fn member covers reading
      (by rw [listed, SourceSite.launchCells, List.length_map, List.length_map]) apart outside
      index target new there kind program inside touch
  rw [listed, SourceSite.launchCells, List.getElem?_map, List.getElem?_map] at atN
  obtain ⟨cl, atCl, rfl⟩ := Option.map_eq_some_iff.mp atN
  obtain ⟨d', atD, rfl⟩ := Option.map_eq_some_iff.mp atCl
  have roots := (ov_covers_iff.mp cover).1.symm.trans (ov_covers_iff.mp hit).1
  rw [original] at roots
  have names : d'.root = d.root := (Root.binding.inj roots).2
  have distinct := SourceSite.cells_distinct code.base.params code.base.source site
  have lt : n < ((site.cells code.base.params code.base.source).map (·.root)).length := by
    rw [List.length_map]
    exact (List.getElem?_eq_some_iff.mp atD).1
  have eq : n = x.index := (List.Nodup.getElem?_inj lt distinct).mp
      (by rw [List.getElem?_map, List.getElem?_map, atD, decl]; exact congrArg some names)
  subst n
  exact ⟨q, p, t, point, stmt, use, where_⟩

private theorem viewCall {J : Judges SitePlace} {v : SiteView SitePlace} {i : Nat} {how : AccBy}
    {g param : String} (accepted : v.acc J i = some how)
    (call : Use.callWrite i g param ∈ v.footMembers.flatMap fun m => m.accesses.map (·.use)) :
    J.Accepts g param := by
  cases v with
  | run ms => exact cellAcc_accepts accepted call
  | loop it => exact cellAcc_accepts accepted call
  | certified l => exact cellAcc_accepts accepted call

/-- Read the call in the full selected view. Its cell number need not be
zero. A call on another formal cannot supply this membership. -/
theorem permittedCall {prm : RowParams} {src : Source} {site : SourceSite}
    {f : SourceFn} {m : SoloMember} {i : Nat} {g param : String}
    {a : FootAccess SitePlace} (ok : sitePermitted prm src site = true)
    (fn : src.fn? site.fn = some f) (member : m ∈ site.solo)
    (listed : i < (site.cells prm src).length)
    (access : a ∈ (site.ctx prm src f m).view.accesses)
    (call : a.use = .callWrite i g param) :
    (siteJudges prm src [] []).Accepts g param := by
  obtain ⟨ms, v, accepted, among⟩ := permitted_view_acc ok fn member listed
  have use : Use.callWrite i g param ∈ v.footMembers.flatMap (fun b => b.accesses.map (·.use)) :=
    List.mem_flatMap.mpr ⟨_, among, List.mem_map.mpr ⟨a, access, call⟩⟩
  exact viewCall accepted use

/-- The reader judges a candidate in isolation, so its use index here
is zero even if the selected declaration has a later launch index. -/
private theorem accepted {prm : RowParams} {src : Source} {serves : Serves}
    {ms : List MemberCtx} {name g param : String} {how : CellBy}
    (chosen : cellHow prm src serves ms name = some how)
    (call : Use.callWrite 0 g param ∈ (ms.map (·.withCells [name])).flatMap
      (fun c => c.view.accesses.map (·.use))) :
    (siteJudges prm src [] []).Accepts g param := by
  unfold cellHow at chosen
  dsimp only at chosen
  split at chosen
  · rename_i _ acc
    exact cellAcc_accepts acc call
  · split at chosen
    · split at chosen
      · rename_i yes
        have only := List.all_eq_true.mp (Bool.and_eq_true_iff.mp yes).1 _ call
        simp [Use.cell?] at only
      · cases chosen
    · cases chosen
  · cases chosen

theorem calledBody {prm : RowParams} {src : Source} {site : SourceSite} {d : SiteCell}
    {f : SourceFn} {m : SoloMember} {a : FootAccess SitePlace} {g param : String}
    (listed : d ∈ site.cells prm src) (found : src.fn? site.fn = some f)
    (member : m ∈ site.solo)
    (access : a ∈ ((MemberCtx.of prm src f site.outer m).withCells [d.root]).view.accesses)
    (call : a.use = .callWrite 0 g param) :
    ∃ callee, src.fn? g = some callee ∧ param ∈ callee.refParams ∧
      ∀ b ∈ (MemberCtx.body prm src callee param).view.accesses, b.place ≠ none ∧
        (b.use.cell? ≠ none → b.use.accumulates = true) ∧
        ∀ i h y, b.use = .callWrite i h y → (siteJudges prm src [] []).Accepts h y := by
  obtain ⟨_, atFn, chosen⟩ := SourceCellHandles.choice listed
  cases atFn.symm.trans found
  apply Judges.Accepts.body (J := siteJudges prm src [] []) rfl
  apply accepted chosen
  exact List.mem_flatMap.mpr ⟨_, List.mem_map.mpr
    ⟨_, List.mem_map.mpr ⟨m, member, rfl⟩, rfl⟩, List.mem_map.mpr ⟨a, access, call⟩⟩

/-- A member can name an outer binding through its saved argument. Only a
miss needs this argument, and a local binding needs none. -/
theorem localBinding
    (saved : home ≠ act → ∃ arg, before.root? (.binding act arg) =
      some (.ref (.binding home name) [])) :
    LocalTo [before] act st.reach.redirect (st.reached (.binding home name)) := by
  unfold Strand.reached Place.redirectBy
  split
  · rename_i cl dest found
    intro _ _ _
    exact .inr (.inl ⟨(cl, dest), List.mem_of_find?_eq_some found, StateProof.covers_append dest _⟩)
  · intro a n eq
    change Root.binding home name = .binding a n at eq
    cases eq
    by_cases own : home = act
    · exact .inl own
    obtain ⟨arg, here⟩ := saved own
    exact .inr (.inr ⟨before, List.mem_singleton_self _, arg, _, here, .binding home name,
      List.mem_cons_self, ov_covers_refl _⟩)

private theorem reachedBinding {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    (reach : Reaches c env (Machine.start c) m) (mem : st ∈ m.strands)
    (whole : (st.reached (.binding home name)).path = []) :
    ∃ a n, st.reached (.binding home name) = .binding a n := by
  unfold Strand.reached at whole ⊢
  rw [Lineage.reachRedirect] at whole ⊢
  unfold Place.redirectBy at whole ⊢
  split
  · rename_i cl dest found
    obtain ⟨y, i, _, copy, _⟩ :=
      (CallProof.copy_origins reach st mem).owner (cl, dest) (List.mem_of_find?_eq_some found)
    refine ⟨(y.id, 0), copyName i, ?_⟩
    rw [found] at whole
    change dest.path ++ (cl.below (.binding home name)).getD [] = [] at whole
    change dest = copyPlace (y.id, 0) i at copy
    rw [whole, copy]
    rfl
  · exact ⟨home, name, rfl⟩

theorem permissions {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    (reach : Reaches c env (Machine.start c) m) (mem : st ∈ m.strands)
    (original : x.cell = .binding home name)
    (whole : (st.reached x.cell).path = [])
    (saved : home ≠ act → ∃ arg, before.root? (.binding act arg) =
      some (.ref (.binding home name) []))
    (absent : ∀ v, x.family = .mark v → m.store.get? (st.reached x.cell) = none →
      m.store.rootExists (st.reached x.cell).root = true)
    (read : ∀ e op, x.family = .op e op → ∃ v, m.store.get? (st.reached x.cell) = some (.owned v)) :
    ∀ a ∈ x.reductionAccesses st.reach,
      LocalTo [before] act st.reach.redirect a.place ∧
      a.defined m.store (if a.writes then st.writes else st.reach.holding) = true := by
  have here : LocalTo [before] act st.reach.redirect (st.reached x.cell) := by
    rw [original]
    exact localBinding saved
  obtain ⟨b, n, eq⟩ := reachedBinding reach mem (original ▸ whole :
    (st.reached (.binding home name)).path = [])
  rw [← original] at eq
  have live : m.store.acts.contains b = true := by
    cases got : m.store.get? (st.reached x.cell) with
    | none =>
      cases fam : x.family with
      | mark v =>
        have exists_ := absent v fam got
        rw [eq] at exists_
        exact exists_
      | op e op =>
        obtain ⟨_, held⟩ := read e op fam
        cases got.symm.trans held
    | some h =>
      rw [eq] at got
      change m.store.root? (.binding b n) = some h at got
      exact List.contains_iff_mem.mpr ((FrameReach.struct_reaches reach).inv.bound b n
        (by rw [got]; rfl))
  intro a ha
  have shape : a.place = st.reached x.cell ∧
      (a.kind = .write ∨ ∃ e op, x.family = .op e op) := by
    unfold CellPart.reductionAccesses at ha
    cases fam : x.family with
    | mark v =>
      simp only [fam, List.mem_singleton] at ha
      subst a
      exact ⟨rfl, .inl rfl⟩
    | op e op =>
      rw [fam] at ha
      rcases List.mem_cons.mp ha with rfl | tail
      · exact ⟨rfl, .inr ⟨e, op, rfl⟩⟩
      · cases List.mem_singleton.mp tail
        exact ⟨rfl, .inl rfl⟩
  refine ⟨shape.1.symm ▸ here, ?_⟩
  rw [Varied.whole_defined _ _ (shape.1.trans eq), live]
  rcases shape.2 with write | ⟨e, op, fam⟩
  · rw [write]
    rfl
  · obtain ⟨v, got⟩ := read e op fam
    rw [eq] at got
    change m.store.root? (.binding b n) = some (.owned v) at got
    simp [got]

private theorem reductionPlace {a : Access} (ha : a ∈ x.reductionAccesses st.reach) :
    a.place = st.reached x.cell := by
  unfold CellPart.reductionAccesses at ha
  cases fam : x.family with
  | mark v =>
    rw [fam] at ha
    cases List.mem_singleton.mp ha
    rfl
  | op e op =>
    rw [fam] at ha
    rcases List.mem_cons.mp ha with rfl | last
    · rfl
    · cases List.mem_singleton.mp last
      rfl

/-- At an actual launch an ordinary local binding needs neither an
outer reference nor a view entry. This includes an absent mark. -/
theorem localLaunch {c : Started SiteCode} {env : Env} {last : Machine SourcePt}
    {b : MemberSite SourcePt} {Q : Type} (V : Views Q) (den : Denotes Q)
    (occ : b.Occurs c env last) (part : x.In b.cells)
    (inside : b.frame.point.inside = none)
    (unmoved : b.starter.reached x.cell = x.cell)
    (read : ∀ e op, x.family = .op e op → ∃ v, b.store.get? x.cell = some (.owned v)) :
    ∀ a ∈ x.reductionAccesses b.starter.reach,
      LocalTo [b.before.store] b.frame.act b.starter.reach.redirect a.place ∧
      a.defined b.store (if a.writes then b.starter.writes else b.starter.reach.holding) = true ∧
      EnclosingCover V den b.before b.frame.origin a := by
  obtain ⟨past, present, _, _, ⟨fs, frames⟩, ⟨es, row⟩, _⟩ := occ
  have mem := List.mem_of_find?_eq_some present
  have actual := FrameReach.struct_reaches past
  have frame : b.frame ∈ b.starter.frames := by rw [frames]; exact List.mem_cons_self
  have origin := actual.org b.starter mem b.frame frame
  have alive := actual.alive b.starter mem b.frame.act (List.mem_append_left _
    (List.mem_map.mpr ⟨FrameReach.key b.frame, List.mem_map.mpr ⟨b.frame, frame, rfl⟩, rfl⟩))
  change execRow b.starter.reach (Code.rowAt c.code b.frame.point b.frame.act) b.before.store [] =
    .ok b.store es (.overlap b.entries b.cells b.next) at row
  obtain ⟨_, d, _, _, original, _⟩ := selected (code := c.code) row part
  rw [inside] at original
  change x.cell = .binding b.frame.act d.root at original
  obtain ⟨_, _, _, _, finish⟩ := SiteCode.launch_row (c := c.code) row
  have same : b.store = b.before.store := by
    rw [finish, execRow] at row
    exact (RowResult.ok.inj row).1.symm
  rw [same] at read ⊢
  have live : b.before.store.rootExists (b.starter.reached x.cell).root = true := by
    rw [unmoved, original]
    exact List.contains_iff_mem.mpr alive
  have whole : (b.starter.reached x.cell).path = [] := by rw [unmoved, original]; rfl
  intro a ha
  obtain ⟨near, defined⟩ := permissions (before := b.before.store) (act := b.frame.act)
    past mem original whole (fun ne => (ne rfl).elim) (fun _ _ _ => live)
    (by rw [unmoved]; exact read) a ha
  refine ⟨near, defined, ?_⟩
  intro z k _ _ prefix_
  left
  rw [reductionPlace (st := b.starter) (x := x) ha, unmoved, original]
  change z.isPrefixOf b.frame.act.1 = true
  rw [origin]
  exact List.isPrefixOf_iff_prefix.mpr prefix_

#print axioms localLaunch
#print axioms calledBody
#print axioms selected
#print axioms permissions

#print axioms touchesPart
#print axioms permittedCall

end Kernel.CellTargetAccess
