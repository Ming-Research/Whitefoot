module

public import Whitefoot.RowReachRun
public import Whitefoot.DescribeProof.MemberScope
public import Whitefoot.DescribeProof.Expressions.CallTaken
public import Whitefoot.SourceLaunches

/-!
# The places the rows of a code with sites name

`sourceRow_reach` proves of each row of a source that it names only places that
lead from the names in scope. A code with sites has more rows: the launch of a
site and the step before it, the header and the end of a counted loop that is a
site, the edge out of a run, a member's last step, and the entry of a member
that is a call (`SiteCode.rowAt_cases`). They are treated here.

A launch names a binding in the activation in which the member around it has it
(`homeIn`), so its places are asked for there (`Homed`). The references a launch
passes on were read by the step before it, and are asked for as they are. The
entry of a member that is a call evaluates its operands in the activation that
launched it, and has private references only to the bindings those are written
with (`memberBindings`).
-/

@[expose] public section


namespace Kernel.RowReaches

open _root_.Kernel.DescribeProof
open DeliveryProof (Desc)

variable {T : Place → Prop} {N : String → Prop} {Got : ObjId → Prop} {fresh : Bool} {act : ActId}
  {prm : RowParams} {src : Source}

/-- Each binding in scope under a name of `N` is of `T` in the activation that
the member `inside` has it in. -/
def Homed (T : Place → Prop) (inside : Option MemberAt) (act : ActId) (N : String → Prop) : Prop :=
  ∀ n, N n → T (Place.binding (homeIn inside act n) n)

theorem readRefs_reach {home : String → ActId} {k : List (String × Held) → Row SourcePt}
    (rest : ∀ refs, RowReach T Got fresh (k refs)) : ∀ (names : List String) (read : List (String × Held)),
      (∀ n ∈ names, T (Place.binding (home n) n)) → RowReach T Got fresh (readRefs home names read k)
  | [], _, _ => rest _
  | n :: names, _, at_ => .read (at_ n List.mem_cons_self) fun _ _ _ =>
      readRefs_reach rest names _ fun x hx => at_ x (List.mem_cons_of_mem _ hx)

/-- The references a site's members name are in scope where the site starts. -/
theorem usedRefs_scope {f : SourceFn} {p : SPos} {ps : List SPos} {n : String} (h : n ∈ usedRefs f (p :: ps)) :
    ∃ e ∈ scopeAt f p, e.2 = n := by
  exact usedRefs_in_scope h

/-- The references a statement names are among the names in scope there. -/
theorem used_names {f : SourceFn} {p : SPos} {ps : List SPos} {pi : PosInfo} (names : PointNames N f p)
    (info : posInfo f p = some pi) : ∀ n ∈ usedRefs f (p :: ps), N n := by
  intro n hn
  obtain ⟨e, he, rfl⟩ := usedRefs_scope hn
  have scope := names.scope pi info
  unfold posInfo at info
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp info
  exact scope e he

/-! ## The launch of a site -/

private theorem point_here {f : SourceFn} {p : SPos} {pi : PosInfo} (names : PointNames N f p)
    (info : posInfo f p = some pi) : NamesOf N pi.here := by
  have at_ := names.point 0
  unfold pointScopeBy at at_
  rw [info] at at_
  simpa [leavePhase] using at_

private theorem point_header {f : SourceFn} {p : SPos} {pi : PosInfo} (names : PointNames N f p)
    (info : posInfo f p = some pi) : NamesOf N pi.header := by
  have at_ := names.point 2
  unfold pointScopeBy at at_
  rw [info] at at_
  simpa [leavePhase] using at_

private theorem inputs_within {inside : Option MemberAt} {scope : List String} {w : MemberAt}
    (outer : w.outer = outerNames inside act scope) (homed : Homed T inside act N) (names : ∀ n ∈ scope, N n) :
    ∀ e ∈ w.inputs, Within T e.2 := by
  intro e he
  unfold MemberAt.inputs at he
  rw [outer] at he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
  exact ref_within (homed n (names n hn)) fun _ no => by cases no

/-- The names a member that is a call has private references to. -/
theorem memberBindings_scope {caller : ActId} {pi : PosInfo} {e : String × Held} (h : e ∈ memberBindings caller pi) :
    ∃ x ∈ pi.scope, e.2 = Held.ref (Place.binding caller x.2) := by
  unfold memberBindings at h
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp h
  obtain ⟨m, _, found⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hn)
  split at found
  · obtain ⟨x, hx, rfl⟩ := SourceNames.lookup_mem found
    exact ⟨x, hx, rfl⟩
  · cases found

private theorem member_within {s : SourceSite} {f : SourceFn} {inside : Option MemberAt}
    {refs : List (String × Held)} {p : SPos} {e : SourcePt × List (String × Held)}
    (made : siteMember prm src s f inside act refs p = .ok e) (homed : Homed T inside act N)
    (names : ∀ pi, posInfo f p = some pi → PointNames N f p) (saved : ∀ r ∈ refs, Within T r.2) :
    ∀ x ∈ e.2, Within T x.2 := by
  unfold siteMember at made
  split at made
  · cases made
  rename_i pi info
  have at_ := names pi info
  split at made
  · cases made
  split at made
  · cases made
  split at made
  · rename_i shape
    cases made
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨y, hy, eq⟩ := memberBindings_scope hx
      have none_ : inside = none := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp shape).1
      have here := homed y.2 (at_.scope pi info y hy)
      rw [none_] at here
      rw [eq]
      exact ref_within here fun _ no => by cases no
    · exact saved x hx
  · cases made
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact inputs_within (w := runMember s.fn f inside act p pi (refs.map (·.1))) rfl homed
        (point_here at_ info) x hx
    · exact saved x hx

/-- The cells a site's launch lists are in scope at a statement inside one of
its members. -/
theorem cells_scope {s : SourceSite} {x : SiteCell} (h : x ∈ s.cells prm src) :
    ∃ f m q t, src.fn? s.fn = some f ∧ m ∈ s.solo ∧ m.region <+: q ∧ stmtAt f.body q = some t ∧
      ∃ e ∈ scopeAt f q, e.2 = x.root := by
  unfold SourceSite.cells at h
  split at h
  · rename_i f found
    unfold cellsOf at h
    obtain ⟨r, hr, made⟩ := List.mem_filterMap.mp h
    obtain ⟨c, hc, hr⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hr)
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hc
    have root : x.root = r := by
      obtain ⟨how, _, made⟩ := Option.bind_eq_some_iff.mp made
      obtain ⟨family, _, rfl⟩ := Option.map_eq_some_iff.mp made
      rfl
    unfold MemberCtx.candidates at hr
    obtain ⟨⟨q, n⟩, node, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨y, _, hr⟩ := List.mem_filterMap.mp hr
    obtain ⟨r', look, hr⟩ := Option.bind_eq_some_iff.mp hr
    have same : r' = r := by
      split at hr
      · cases hr
      · exact Option.some.inj hr
    have node : (q, n) ∈ m.statementNodes f := node
    unfold SoloMember.statementNodes at node
    obtain ⟨q', at_, stmts⟩ := List.mem_flatMap.mp node
    unfold SoloMember.positions at at_
    have under := (List.mem_filter.mp at_).2
    cases stands : stmtAt f.body q' with
    | none =>
      rw [stands] at stmts
      exact absurd stmts List.not_mem_nil
    | some t =>
      rw [stands] at stmts
      obtain ⟨_, _, eq⟩ := List.mem_map.mp stmts
      obtain rfl : q' = q := congrArg Prod.fst eq
      obtain ⟨e, he, is⟩ := SourceNames.lookup_mem look
      exact ⟨f, m, q', t, found, hm, List.isPrefixOf_iff_prefix.mp under, stands, e, he, by rw [is, same, root]⟩
  · cases h

/-- **The launch of a site names bindings in scope there, each in the activation
the member around it has it in, and passes on the references read before.** -/
theorem siteRow_reach {s : SourceSite} {pt : SourcePt} (homed : Homed T pt.inside act N)
    (names : ∀ f p pi, src.fn? s.fn = some f → s.form = .run ∧ p ∈ s.positions ∨ p = s.first →
      posInfo f p = some pi → PointNames N f p)
    (used : s.form = .run → ∀ f, src.fn? s.fn = some f → ∀ n ∈ usedRefs f s.positions, N n)
    (cells : ∀ x ∈ s.cells prm src, N x.root) (saved : ∀ e ∈ pt.refs, Within T e.2) :
    RowReach T Got true (siteRow prm src s pt act) := by
  have listed : ∀ p ∈ (s.launchCells prm src pt act).map (·.cell), T p := by
    intro p hp
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    exact homed x.root (cells x hx)
  have launch : ∀ {ms : List (SourcePt × List (String × Held))} {next : SourcePt},
      (∀ e ∈ ms, ∀ x ∈ e.2, Within T x.2) →
      RowReach T Got true (.finish (.overlap ms (s.launchCells prm src pt act) next)) := by
    intro ms next within
    refine .finish ⟨listed, fun v hv => ?_, rfl, trivial, trivial⟩
    obtain ⟨e, he, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    exact within e he x hx
  unfold siteRow
  split
  · exact .outside _
  rename_i f found
  split
  · rename_i form
    split
    · split
      · exact .outside _
      · rename_i ms made
        split
        · exact .outside _
        · refine launch fun e he => ?_
          obtain ⟨p, hp, made⟩ := mapM_ok_from made e he
          exact member_within made homed (fun pi info => names f p pi found (.inl ⟨form, hp⟩) info) saved
    · refine readRefs_reach ?_ _ _ fun n hn => homed n (used form f found n hn)
      intro refs
      exact finishQuiet rfl rfl rfl trivial trivial
  · split
    · rename_i pi first snd lower upper refs inside info enter role
      refine launch fun e he x hx => ?_
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
      have at_ := names f s.first pi found (.inr rfl) info
      rcases List.mem_cons.mp hx with rfl | hx
      · exact owned_within _
      · rcases List.mem_append.mp hx with hx | hx
        · exact inputs_within (w := loopMember s.fn f pt.inside act s.first pi (pt.refs.map (·.1))) rfl homed
            (fun n hn => point_header at_ info n (List.mem_filter.mp hn).1) x hx
        · exact saved x hx
    · exact .outside _

/-! ## The rows of a counted loop that is a site -/

private theorem loop_binder {f : SourceFn} {p : SPos} {pi : PosInfo} (names : PointNames N f p)
    (clean : pi.stmt.Clean) : N (loopBinder pi.stmt p) := names.block _ 0 (SourceNames.binder clean 0)

private theorem loopHeader_reach (S : Names T act N) {f : SourceFn} {pt : SourcePt}
    (names : ∀ pi, posInfo f pt.pos = some pi → PointNames N f pt.pos ∧ pi.stmt.Clean) :
    RowReach T Got true (loopHeaderRow f pt act) := by
  unfold loopHeaderRow
  split
  · exact .outside _
  · rename_i pi info
    obtain ⟨at_, clean⟩ := names pi info
    refine .read (S.own (loop_binder at_ clean)) fun i _ _ => .read (S.own (S.hidden _ _)) fun u _ _ => ?_
    split
    · split
      · refine readRefs_reach ?_ _ _ fun n hn => S.own (used_names at_ info n hn)
        intro refs
        exact finishQuiet rfl rfl rfl trivial trivial
      · exact finishQuiet rfl rfl rfl trivial trivial
    · exact .outside _

private theorem loopEnd_reach (S : Names T act N) {f : SourceFn} {pt : SourcePt}
    (names : ∀ pi, posInfo f pt.pos = some pi → PointNames N f pt.pos ∧ pi.stmt.Clean) :
    RowReach T Got true (loopEndRow f pt act) := by
  unfold loopEndRow
  split
  · exact .outside _
  · rename_i pi info
    obtain ⟨at_, clean⟩ := names pi info
    refine .read (S.own (S.hidden _ _)) fun u _ _ => ?_
    split
    · exact .write (S.own (loop_binder at_ clean)) (owned_within _) (finishQuiet rfl rfl rfl trivial trivial)
    · exact .outside _

/-- Each statement of a run stands in its function. -/
def RunsStand (c : SiteCode) : Prop :=
  ∀ (name : String) (f : SourceFn) (p : SPos), c.base.source.fn? name = some f → c.inRun name p = true →
    ∃ pi, posInfo f p = some pi

theorem run_stands {c : SiteCode} (formed : SitesFormed c) : RunsStand c := by
  intro name f p found run
  obtain ⟨s, hs, ok⟩ := List.any_eq_true.mp run
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at ok
  obtain ⟨⟨fn, form⟩, at_⟩ := ok
  obtain ⟨g, found', _, shape⟩ := formed s hs
  rw [fn, found] at found'
  cases found'
  simp only [form] at shape
  obtain ⟨e, made⟩ := shape.2.2.1 none ([], 0) [] p at_
  obtain ⟨pi, info, _⟩ := RowReasons.siteMember_entry made
  exact ⟨pi, info⟩

/-- **A row at a point outside any member names places that lead from the names
at that point.** -/
theorem plainRow_reach {c : SiteCode} (stands : RunsStand c) (S : Names T act N) (rd : ReleasesNamed c.base.params)
    (fns : SourceNames.Fns c.base.source) (pt : SourcePt)
    (at_ : ∀ f pi, c.base.source.fn? pt.fn = some f → posInfo f pt.pos = some pi → PointNames N f pt.pos) :
    RowReach T Got true (c.plainRow pt act) := by
  have source : RowReach T Got true (sourceRowOf c.base.params c.base.source posInfo pt act) :=
    sourceRow_reach S rd fns pt at_
  unfold SiteCode.plainRow
  split
  · exact source
  · rename_i f found
    have names : ∀ pi, posInfo f pt.pos = some pi → PointNames N f pt.pos ∧ pi.stmt.Clean := fun pi info =>
      ⟨at_ f pi found info, (SourceNames.posInfo_plain (SourceNames.fnOf fns found) info).stmt⟩
    split
    · exact loopHeader_reach S names
    · split
      · exact loopEnd_reach S names
      · split
        · rename_i leave
          obtain ⟨_, run⟩ := Bool.and_eq_true_iff.mp leave
          obtain ⟨pi, info⟩ := stands _ _ _ found run
          exact reach_edge S rd (names pi info).1 (fun _ no => by cases no) fun _ no => by cases no
        · exact source

/-! ## The rows a member has of its own -/

/-- A member's last step reads and writes the bindings it hands back. -/
theorem handBackEach_reach {owner : String → ActId} : ∀ {ns : List String} {fresh : Bool},
    (∀ n ∈ ns, T (Place.binding act n) ∧ T (Place.binding (owner n) n)) →
      RowReach (P := SourcePt) T Got fresh (Row.handBackEach act owner ns)
  | [], _, _ => finishRet (vs := [])
  | n :: ns, _, at_ => by
    have one := at_ n List.mem_cons_self
    have more := fun x hx => at_ x (List.mem_cons_of_mem n hx)
    refine .read one.1 fun h hh _ => ?_
    split
    · exact handBackEach_reach more
    · exact .write one.2 hh (handBackEach_reach more)

private theorem callArgs_desc {ck : List Tree} : ∀ a ∈ (callArgs ck).map (·.2), Desc a (.node "call" ck) := by
  intro a ha
  obtain ⟨⟨x, b⟩, hb, rfl⟩ := List.mem_map.mp ha
  unfold callArgs at hb
  split at hb
  · rename_i as found
    obtain ⟨y, hy, eq⟩ := List.mem_map.mp hb
    cases eq
    exact .kid (List.mem_of_find?_eq_some found) (.kid (List.mem_filter.mp hy).1 (.refl _))
  · rename_i p fs one other
    have found : ck.find? (fun k => k.prod == "atom_list" || k.prod == "fieldinit_list") = some (.node p fs) := by
      first
        | exact one
        | exact other
    obtain ⟨y, hy, eq⟩ := List.mem_filterMap.mp hb
    have mem := (List.mem_filter.mp hy).1
    cases y with
    | leaf t => cases eq
    | node q ks =>
      dsimp only [Tree.kids] at eq
      split at eq
      · cases eq
        exact .kid (List.mem_of_find?_eq_some found)
          (.kid mem (.kid (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (.refl _)))
      · cases eq
  · cases hb

/-- **The entry of a member that is a call names only places that lead from the
bindings its private references are to.** -/
theorem memberCallRow_reach {σ : StateSetting} {sp : SourceStateParams σ} {bound : List (String × Owned)}
    (reads : StateReading src prm sp bound) {pt : SourcePt} {caller : ActId}
    (S : ∀ f pi, src.fn? pt.fn = some f → posInfo f pt.pos = some pi →
      Bindings T caller fun n => ("%arg." ++ n, Held.ref (Place.binding caller n)) ∈ memberBindings caller pi) :
    RowReach T Got true (memberCallRow prm src pt caller) := by
  unfold memberCallRow
  split
  · exact .outside _
  rename_i pi found
  obtain ⟨f, fn, info⟩ := Option.bind_eq_some_iff.mp found
  have B := S f pi fn info
  have derived : RootTypes.Each RootTypes.Derived pi.stmt := by
    unfold posInfo at info
    obtain ⟨s, stands, rfl⟩ := Option.map_eq_some_iff.mp info
    exact RootTypes.stmt_derived reads (List.mem_of_find?_eq_some fn) stands
  split
  · split
    · exact .outside _
    · split
      · rename_i g args called
        obtain ⟨e, first, called⟩ := Option.bind_eq_some_iff.mp called
        obtain ⟨_, ck, kids, among⟩ := CallTaken.callOf_args called
        have whole : e = .node "call" ck := by
          change [e] = [Tree.node "call" ck] at kids
          exact (List.cons.inj kids).1
        have inside : Desc e pi.stmt := by
          cases shape : pi.stmt with
          | leaf t =>
            rw [shape] at first
            cases first
          | node p ks =>
            rw [shape] at first
            exact .kid (List.mem_of_mem_head? first) (.refl _)
        have under : ∀ a ∈ args.map (·.2), ∀ k ∈ a.kids, Desc k pi.stmt := by
          intro a ha k hk
          refine Desc.trans ?_ ((callArgs_desc a (among a ha)).trans (whole ▸ inside))
          cases a with
          | leaf t => cases hk
          | node q ks => exact .kid hk (.refl _)
        refine reach_callAt B (fun a ha k hk => ⟨fun x below b look => ?_, fun w below word => ?_⟩)
          fun _ no => by cases no
        case refine_2 =>
          exact absurd (by rw [word]; decide +kernel) (derived _ (below.trans (under a ha k hk))).fit
        have word : Desc (.node "pbase" [.leaf x]) pi.stmt := below.trans (under a ha k hk)
        unfold memberBindings
        refine List.mem_map.mpr ⟨b, List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨.node "pbase" [.leaf x], ?_, look⟩), rfl⟩
        exact (DeliveryProof.all_mem _ _ _ (RootTypes.root_of derived).small).mpr word
      · exact .outside _
  · exact .outside _

#print axioms siteRow_reach
#print axioms plainRow_reach
#print axioms memberCallRow_reach

end Kernel.RowReaches
