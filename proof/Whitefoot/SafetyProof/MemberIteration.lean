import Whitefoot.SafetyProof.MemberArguments
import Whitefoot.DescribeProof.ClauseReads.RootsToward
import Whitefoot.ConcurrencyProof.OwedEdges

namespace Kernel.MemberEntry
open CallProof DescribeProof.Formed

private theorem erasedBody {ss : List Tree} (empty : firstRunnable ss 0 = none)
    {pos : SPos} {s : Tree} (found : stmtAt ss pos = some s) :
    s.stmt.prod = "invariant_stmt" := by
  have erased : ∀ i t, ss[i]? = some t → t.stmt.prod = "invariant_stmt" := by
    intro i t atIndex
    apply Classical.byContradiction
    intro runs
    obtain ⟨_, first, _⟩ := first_before ss 0 i t atIndex runs
    rw [empty] at first
    cases first
  rcases pos with _ | ⟨i, _ | ⟨k, rest⟩⟩
  · cases found
  · exact erased i s found
  · rw [stmtAt] at found
    cases atIndex : ss[i]? with
    | none => simp [atIndex] at found
    | some t =>
      have noBlocks : blocksOf t = [] := by
        simp [blocksOf, valueForm?, formBlocks, erased i t atIndex]
      simp [atIndex, noBlocks] at found

/-- Even erased annotations under the loop cannot contribute a
reference to the hand-back list. -/
private theorem noBindings {fn : SourceFn} {region : SPos} {ss : List Tree}
    (even : region.length % 2 = 0) (block : blockAt fn.body region = some ss)
    (empty : firstRunnable ss 0 = none) (outside : List String) :
    boundRefs fn region outside = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro name mem
  unfold boundRefs at mem
  obtain ⟨p, _, binding⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp (List.mem_filter.mp mem).1)
  by_cases under : region.isPrefixOf p = true
  · have absent : sourceBindingAt fn p = none := by
      unfold sourceBindingAt
      cases found : stmtAt fn.body p with
      | none => rfl
      | some s =>
        obtain ⟨rest, rfl⟩ := List.isPrefixOf_iff_prefix.mp under
        have nonempty : rest ≠ [] := by
          intro eq
          have odd := stmtAt_length _ _ _ found
          simp [eq, even] at odd
        rw [OwedJoins.stmtAt_append region fn.body rest even nonempty, block, Option.bind_some] at found
        simp [erasedBody empty found]
    simp [guard, under, absent] at binding
  · simp [guard, under] at binding

private theorem loopEntryCases {fn : SourceFn} {q pos : SPos} {s : Tree} {ph : Nat}
    {passed : List Passed} (atLoop : stmtAt fn.body q = some s) (form : s.stmt.prod = "for_stmt")
    (enter : enterWith fn.body q 0 = some ((pos,ph),passed)) :
    ∃ body, blockAt fn.body (q ++ [0]) = some body ∧
      ((∃ i, firstRunnable body 0 = some i ∧ pos = (q ++ [0]) ++ [i] ∧ ph = 0) ∨
       (firstRunnable body 0 = none ∧ pos = q ∧ ph = 3)) := by
  unfold enterWith resumeAtWith at enter
  rw [resumeCore] at enter
  cases block : blockAt fn.body (q ++ [0]) with
  | none => simp [block] at enter
  | some body =>
    refine ⟨body, rfl, ?_⟩
    simp only [block, List.drop_zero, no_first_join] at enter
    cases first : firstRunnable body 0 with
    | none =>
      simp only [first, List.getLast?_concat, List.dropLast_concat, atLoop, Option.map_some, form] at enter
      cases enter
      exact .inr ⟨rfl, rfl, rfl⟩
    | some i =>
      rw [first] at enter
      cases enter
      exact .inl ⟨i, rfl, rfl, rfl⟩

private theorem emptyReturn {c : SiteCode} {site : SourceSite} {pt : SourcePt}
    (atSite : c.siteAt pt = some site) (loop : site.form ≠ .run)
    {w : MemberAt} (fn : w.fn = site.fn) (region : w.region = site.first ++ [0])
    (empty : w.bound = []) (act : ActId) :
    c.rowAt {fn := w.fn, pos := w.region, phase := memberReturnPhase, caller := some (.member w)}
      act = .finish (.ret []) := by
  have isLoop : c.isLoop site.fn site.first = true := by
    refine List.any_eq_true.mpr ⟨site, List.mem_of_find?_eq_some atSite, ?_⟩
    simp [loop]
  have has : c.hasMember w = true := by
    simp [SiteCode.hasMember, region, fn, isLoop]
  have absent : c.siteAt {fn := w.fn, pos := w.region, phase := memberReturnPhase,
      caller := some (.member w)} = none := by
    apply List.find?_eq_none.mpr
    intro other _
    cases other.form <;> simp [memberReturnPhase]
  rw [SiteCode.rowAt, absent]
  simp [has, MemberAt.handBack, empty, MemberAt.handBackEach]

private theorem returnedCut {r : StrandReach} {s t : Store} {row : Row SourcePt} {ev : List RowEvent}
    (path : RowPrefix r (.finish (.ret [])) s row t ev) :
    row = .finish (.ret []) ∧ t = s ∧ ev = [] := by
  induction path with
  | entry => exact ⟨rfl, rfl, rfl⟩
  | step _ advance ih =>
    rw [ih.1] at advance
    cases advance

private theorem cutAtFor {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames = [f])
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site)
    (loop : site.form ≠ .run) {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {s : Tree} (atLoop : stmtAt fn.body site.first = some s) (form : s.stmt.prod = "for_stmt")
    {row : Row SourcePt} {t : Store} {events : List RowEvent}
    (cut : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store row t events) :
    f.point.phase ≠ 5 ∧
      ((∃ body idx, blockAt fn.body (site.first ++ [0]) = some body ∧
        firstRunnable body 0 = some idx ∧ f.point.pos = site.first ++ [0,idx] ∧ f.point.phase = 0) ∨
       (row = .finish (.ret []) ∧ t = (ms (j+1)).store ∧ events = [])) := by
  obtain ⟨actual, _, source, _, _, group | iteration⟩ := indexedEntry L batch lookup top atSite
  · obtain ⟨_, form, _⟩ := group
    exact (loop form).elim
  have same := Option.some.inj (source.symm.trans found)
  subst actual
  obtain ⟨_, _, pi, pos, ph, _, _, _, _, _, _, enter, _, _, entry, _⟩ := iteration
  let w := loopMember site.fn fn g.point.inside g.act site.first pi (g.point.refs.map (·.1))
  change f.point = w.next {fn := site.fn, pos := pos, phase := ph} at entry
  obtain ⟨body, block, start | empty⟩ := loopEntryCases atLoop form enter
  · obtain ⟨i, first, rfl, rfl⟩ := start
    have within : w.region.isPrefixOf ((site.first ++ [0]) ++ [i]) = true :=
      List.isPrefixOf_iff_prefix.mpr (List.prefix_append (site.first ++ [0]) [i])
    rw [entry, MemberAt.next, if_pos within]
    exact ⟨by change (0 : Nat) ≠ 5; decide, .inl ⟨body, i, block, first, List.append_assoc site.first [0] [i], rfl⟩⟩
  · obtain ⟨nothing, rfl, rfl⟩ := empty
    have beyond : ¬ w.region.isPrefixOf site.first = true := by
      intro yes
      obtain ⟨tail, eq⟩ := List.isPrefixOf_iff_prefix.mp yes
      have len := congrArg List.length eq
      change (site.first ++ [0] ++ tail).length = site.first.length at len
      simp only [List.length_append, List.length_cons, List.length_nil] at len
      omega
    have even : (site.first ++ [0]).length % 2 = 0 := by
      have odd := stmtAt_length _ _ _ atLoop
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    have noneBound : w.bound = [] := noBindings even block nothing pi.header
    rw [entry, MemberAt.next, if_neg beyond] at cut ⊢
    have ret := emptyReturn (w := w) atSite loop rfl rfl noneBound f.act
    change RowPrefix child.reach (code.code.rowAt _ f.act) _ _ _ _ at cut
    rw [ret] at cut
    exact ⟨by change memberReturnPhase ≠ 5; decide, .inr (returnedCut cut)⟩

theorem iterationCut {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames = [f])
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site)
    (loop : site.form ≠ .run) {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {h : HeaderInfo} {b : Counted} (counts : DescribeProof.RootTypes.Counts fn site.first h)
    (counter : h.counted = some b)
    {row : Row SourcePt} {t : Store} {events : List RowEvent}
    (cut : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store row t events) :
    f.point.phase ≠ 5 ∧
      ((∃ body idx, blockAt fn.body (site.first ++ [0]) = some body ∧
        firstRunnable body 0 = some idx ∧ f.point.pos = site.first ++ [0,idx] ∧ f.point.phase = 0) ∨
       (row = .finish (.ret []) ∧ t = (ms (j+1)).store ∧ events = [])) := by
  obtain ⟨s, _, atLoop, form, _⟩ := counts b counter
  exact cutAtFor L batch lookup top atSite loop found atLoop form cut

/-- The source site's formation supplies the function and the counted
loop syntax. No typing or valuation of a new frame is used here. -/
theorem formedIterationCut {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames = [f])
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site)
    (loop : site.form ≠ .run) (formed : SitesFormed code.code)
    {row : Row SourcePt} {t : Store} {events : List RowEvent}
    (cut : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store row t events) :
    ∃ fn, code.code.base.source.fn? site.fn = some fn ∧ f.point.phase ≠ 5 ∧
      ((∃ body idx, blockAt fn.body (site.first ++ [0]) = some body ∧
        firstRunnable body 0 = some idx ∧ f.point.pos = site.first ++ [0,idx] ∧ f.point.phase = 0) ∨
       (row = .finish (.ret []) ∧ t = (ms (j+1)).store ∧ events = [])) := by
  obtain ⟨fn, found, _, sound⟩ := formed site (List.mem_of_find?_eq_some atSite)
  have header : ∃ pi, posInfo fn site.first = some pi ∧ pi.stmt.prod = "for_stmt" := by
    cases kind : site.form with
    | run => exact (loop kind).elim
    | loop | certified =>
      simp only [kind] at sound
      obtain ⟨pi, info, prod, _⟩ := sound
      exact ⟨pi, info, prod⟩
  obtain ⟨pi, info, prod⟩ := header
  unfold posInfo at info
  obtain ⟨s, atLoop, rfl⟩ := Option.map_eq_some_iff.mp info
  exact ⟨fn, found, cutAtFor L batch lookup top atSite loop found atLoop prod cut⟩

#print axioms iterationCut
#print axioms formedIterationCut

end Kernel.MemberEntry
