module

public import Whitefoot.DescribeProof.MemberDeclared
public import Whitefoot.DescribeProof.KnownReferents.SetTargets

/-!
# No row binds a reference parameter its function does not assign (part L8, #2259)

A source row writes the bindings the construct table names, the target of its
assignment, and what a stored reference leads to (`Puts`). None of them is a
reference parameter that no statement of the function assigns: no binding of
the table has a parameter's name, `rebindsRoot` excludes the target, and no
stored reference names a reference variable (`declaredTargets`). A call that
runs as a member writes nothing itself, and neither does a launch. So no row at
a point outside a statement member records a new reference there
(`row_unbinding`).
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open RowTargets
open RootTypes (root_of stmt_derived lookup_append lookup_names)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {x : String} {act : ActId}

/-- The places of an activation but the bare binding `x`. -/
def Besides (act : ActId) (x : String) (p : Place) : Prop := p.path = [] → p.root ≠ .binding act x

/-- The bindings but `x` of the activation. -/
def Elsewhere (act : ActId) (x : String) (a : ActId) (n : String) : Prop := ¬(a = act ∧ n = x)

section Source

variable (reads : StateReading src prm sp consts) (hf : f ∈ src.fns) (param : x ∈ f.params)
include reads hf param

private theorem made_other {n : String} (made : RowTargets.Made n) : n ≠ x := by
  rintro rfl
  cases made with
  | binder y pos => exact RootTypes.param_binder reads hf param y pos rfl
  | hidden y pos => exact RootTypes.param_binder reads hf param _ pos rfl
  | listed i =>
    refine RootTypes.param_char reads hf param (c := '#') (by decide) ?_
    change '#' ∈ ("#list" ++ toString i).toList
    rw [String.toList_append]
    exact List.mem_append_left _ (by decide)
  | displaced => exact RootTypes.param_char reads hf param (c := '$') (by decide) (by decide)

theorem puts_besides : Puts (Besides act x) act (Elsewhere act x) where
  made _ made _ is := made_other reads hf param made (Root.binding.inj is).2
  reached _ ok _ is := (ok _ _ is).2 ⟨rfl, rfl⟩

omit reads hf param in
private theorem target_besides {q : SPos} {p s0 : Tree} {scope : List (String × String)}
    (hs : stmtAt f.body q = some s0) (is : s0.stmt.prod = "set_stmt")
    (found : s0.stmt.kids.find? (·.prod == "place") = some p) (fixed : rebindsRoot f (fnPositions f) x = false)
    (names : ∀ t, scope.lookup t = some x → (scopeAt f q).lookup t = some x) {k : KeyedPlace}
    (only : Only (fun b n => Elsewhere act x b n ∨ (b = act ∧ Base scope p n)) k.borrowed)
    (below : PlacePaths.Below p k.place) : Besides act x k.place := by
  intro path root
  rcases (Only.place only act x root).2 with out | ⟨_, y, ss, kids, direct, look⟩
  · exact out ⟨rfl, rfl⟩
  cases ss with
  | cons s ss => exact below y _ kids (List.cons_ne_nil _ _) direct path
  | nil =>
    have named := names _ look
    have yes : rebindsRoot f (fnPositions f) x = true := by
      unfold rebindsRoot
      refine List.any_eq_true.2 ⟨q, mem_bodyPositions hs, ?_⟩
      simp [hs, is, found, kids, named]
    exact Bool.noConfusion (yes.symm.trans fixed)

theorem point_besides {pt : SourcePt} {pi : PosInfo} (info : posInfo f pt.pos = some pi)
    (fixed : rebindsRoot f (fnPositions f) x = false) :
    PointPuts prm src (Besides act x) act (Elsewhere act x) pt pi := by
  unfold posInfo at info
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp info
  have R := root_of (stmt_derived reads hf hs)
  refine ⟨fun _ is p found k only below => target_besides hs is found fixed (fun _ h => h) only below,
    fun m moved is p found k only below => ?_⟩
  have moves := statementMove_some moved
  have left := KnownReferents.same_target R moves is
  obtain ⟨_, es, eq, _, _⟩ := RootTypes.partMove_restored moves (fun _ => RootTypes.row_written R)
  have set : s.stmt.prod = "set_stmt" := by
    rw [eq] at is
    exact is
  refine target_besides hs set (left.symm.trans found) fixed (fun t look => ?_) only below
  rw [lookup_append] at look
  unfold PartMove.names at look
  rw [lookup_names] at look
  cases held : m.held.lookup t with
  | none =>
    rw [held] at look
    exact look
  | some b =>
    rw [held] at look
    have look : some (binderName t pt.pos) = some x := look
    exact absurd (Option.some.inj look).symm (RootTypes.param_binder reads hf param t pt.pos)

end Source

variable {b : Started SiteCode} {m : Machine SourcePt} {y : Strand SourcePt} {g : Frame SourcePt}
  {gs : List (Frame SourcePt)} {t : Store} {evs : List RowEvent} {ctl : Control SourcePt}

private theorem site_quiet {c : SiteCode} {S : ActId → String → Prop} {s : SourceSite} {r : StrandReach}
    {store : Store} {pt : SourcePt} (straight : r.redirect = []) (old : StoreOnly S store)
    (ran : execRow r (siteRow c.base.params c.base.source s pt act) store [] = .ok t evs ctl) :
    ∀ q ts u, RowEvent.refBind q ts u ∉ evs := by
  have quiet : ∀ {row : Row SourcePt}, Forms (Foreign c) S (fun _ => False) row →
      execRow r row store [] = .ok t evs ctl → ∀ q ts u, RowEvent.refBind q ts u ∉ evs := by
    intro row forms run q ts u mem
    rcases (forms.run straight _ _ _ _ _ old run).2.2.2.2.1 q ts u mem with none_ | no
    · cases none_
    · exact no
  unfold siteRow at ran
  split at ran
  · cases ran
  split at ran
  · split at ran
    rotate_left
    · refine quiet ?_ ran
      exact reads_forms fun _ => .finish True.intro no_values
    split at ran
    · cases ran
    split at ran
    · cases ran
    simp only [execRow] at ran
    cases ran
    exact fun _ _ _ mem => nomatch mem
  · split at ran
    · simp only [execRow] at ran
      cases ran
      exact fun _ _ _ mem => nomatch mem
    · cases ran

/-- The row of the running frame records no new reference at a reference
parameter that no statement of its function assigns. -/
theorem row_unbinding (texts : ReaderTexts b.code.base.params b.code.base.source)
    (names : ReaderNames b.code.base.params b.code.base.source)
    (store : BorrowsStorage b.code.base.source b.code.base.params)
    (reads : StateReading b.code.base.source b.code.base.params sp consts)
    (here : Located b.code m) (hy : y ∈ m.strands) (mode : y.mode = .run) (fr : y.frames = g :: gs)
    (good : b.code.Good g.point) (old : StoreOnly (Declared b.code m) m.store)
    (outside : g.point.inside = none) (hf : f ∈ b.code.base.source.fns)
    (found : g.point.caller = none → b.code.base.source.fn? g.point.fn = some f)
    (param : x ∈ f.params) (ref : isReference f ((fnPositions f).length + 1) x = true)
    (fixed : rebindsRoot f (fnPositions f) x = false)
    (ran : execRow y.reach (Code.rowAt b g.point g.act) m.store [] = .ok t evs ctl) :
    ∀ ts u, RowEvent.refBind (.binding g.readAct x) ts u ∉ evs := by
  have straight := here.straight y hy
  have lib := supplies_foreign texts
  change execRow y.reach (b.code.rowAt g.point g.act) m.store [] = _ at ran
  cases site : b.code.siteAt g.point with
  | some s =>
    simp only [SiteCode.rowAt, site] at ran
    exact site_quiet straight old ran _
  | none =>
    have whole := good
    unfold SiteCode.Good at good
    cases role : g.point.caller with
    | none =>
      have found := found role
      simp only [SiteCode.rowAt, site, role] at ran
      have act : g.readAct = g.act := by
        simp [Frame.readAct, PointReading.act, SourcePt.callAct?, SourcePt.inside, role]
      have only : StoreOnly (Elsewhere g.act x) m.store := fun r h look free =>
        (old r h look free).mono fun a n declared => by
          rintro ⟨rfl, rfl⟩
          have at_ : (g.act, placeOf b.code g.point) ∈ MemberRoles.rolesBy (placeOf b.code) y.mode y.frames := by
            rw [mode, fr]
            exact List.mem_map.mpr ⟨g, List.mem_cons_self, rfl⟩
          have uncalled : g.point.callAct? = none := by simp only [SourcePt.callAct?, role]
          have known : fnOf b.code g.point = some f :=
            (fnOf_here whole uncalled (SourceJoins.good_steady whole role).2.1).trans found
          exact Bool.noConfusion (ref.symm.trans (declared y hy _ at_ f known).1)
      have forms : Forms (Foreign b.code) (Elsewhere g.act x) (Besides g.act x) (b.code.plainRow g.point g.act) := by
        refine plain_forms lib names.source (puts_besides reads hf param) (fun fn is pi info => ?_)
          fun _ fn is pi info => ?_
        · cases is.symm.trans found
          exact point_besides reads hf param info fixed
        · cases is.symm.trans found
          have name : g.point.fn = f.name := (by simpa using List.find?_some found : f.name = g.point.fn).symm
          refine (point_fits store reads hf name info).mono fun n owner => ?_
          rintro ⟨_, rfl⟩
          exact Bool.noConfusion (ref.symm.trans owner.2)
      intro ts u mem
      rw [act] at mem
      rcases (forms.run straight _ _ _ _ _ only ran).2.2.2.2.1 _ ts u mem with none_ | put
      · cases none_
      · exact put rfl rfl
    | some who =>
      cases who with
      | call a =>
        simp only [role] at good
        have run := (Bool.and_eq_true_iff.mp good.2).1
        simp only [SiteCode.rowAt, site, role, run, ↓reduceIte] at ran
        have all : StoreOnly (fun _ _ => True) m.store := fun r h look free =>
          (old r h look free).mono fun _ _ _ => True.intro
        have quiet : ∀ {row : Row SourcePt}, Forms (Foreign b.code) (fun _ _ => True) (fun _ => False) row →
            execRow y.reach row m.store [] = .ok t evs ctl → ∀ q ts u, RowEvent.refBind q ts u ∉ evs := by
          intro row forms run q ts u mem
          rcases (forms.run straight _ _ _ _ _ all run).2.2.2.2.1 q ts u mem with none_ | no
          · cases none_
          · exact no
        rcases good.1 with entry | returned
        · have on : g.point.returnsMember = false := by
            simp [SourcePt.returnsMember, entry, memberReturnPhase, discardPhase]
          have zero : (g.point.phase == 0) = true := by rw [entry]; decide
          simp only [on, zero, Bool.false_eq_true, ↓reduceIte] at ran
          refine quiet (callee_forms names.source fun fn is pi info => ?_) ran _
          have name : g.point.fn = fn.name := (by simpa using List.find?_some is : fn.name = g.point.fn).symm
          exact (point_fits store reads (List.mem_of_find?_eq_some is) name info).mono fun _ _ => True.intro
        · simp only [returned, ↓reduceIte] at ran
          exact quiet (row := .finish (.ret [])) (.finish True.intro no_values) ran _
      | member w => simp [SourcePt.inside, role] at outside
      | launch _ _ _ =>
        simp only [role] at good
        rw [site] at good
        exact absurd good.1 (by simp)

#print axioms row_unbinding

end Kernel.DescribeProof.MemberStacks
