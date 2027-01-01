module

public import Whitefoot.DescribeProof.ClauseReads.RootsSites
public import Whitefoot.SafetyProof.MemberLayers
public import Whitefoot.SafetyProof.MemberArguments
public import Whitefoot.DescribeProof.RootTypes.Placed
public import Whitefoot.ConcurrencyProof.OwedEdges

@[expose] public section


namespace Kernel.MemberEntry
open CallProof DescribeProof.Formed

private theorem erasedBody {ss : List Tree} (empty : firstRunnable ss 0 = none)
    {pos : SPos} {s : Tree} (found : stmtAt ss pos = some s) :
    s.stmt.prod = "invariant_stmt" := by
  have erased : ∀ (i : Nat) (t : Tree), ss[i]? = some t → t.stmt.prod = "invariant_stmt" := by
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
    cases binding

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
  have absent : c.siteAt
      {fn := w.fn, pos := w.region, phase := memberReturnPhase, caller := some (.member w)} = none := by
    apply List.find?_eq_none.mpr
    intro other _
    cases other.form <;> simp [memberReturnPhase]
  rw [SiteCode.rowAt, absent]
  simp [has, MemberAt.handBack, empty, Row.handBackEach]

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
    rw [entry, MemberAt.next, ite_eq_left within]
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
    rw [entry, MemberAt.next, ite_eq_right beyond] at cut ⊢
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

namespace Kernel.MemberEntry
open CallProof StateProof StateProof.HeaderBinder StateProof.Extend StateProof.Growing StateProof.ValueActs

private def UpperNamed (c : Option Counted) : Prop := ∀ n, c = some n → n.upper = "#upper"

private theorem openedUpper {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
    {src : Source} {fn : SourceFn} {q : SPos} {head : SourcePt} {edges : List (SymEdge σ)}
    {o : OpenHeader σ} (opened : Kernel.headerOf prm sp src fn q head edges = some o) :
    UpperNamed o.info.counted := by
  unfold Kernel.headerOf at opened
  split at opened
  · dsimp only at opened
    split at opened
    · cases opened
      intro n counter
      cases counter
    · split at opened
      · split at opened
        · cases opened
          intro n counter
          cases counter
          rfl
        · cases opened
      · cases opened
  · cases opened

open DescribeProof.Formed DescribeProof.RootTypes in
private theorem tableCounts {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
    {src : Source} {fn : SourceFn} {hs : List (SPt × HeaderInfo)} {y e : SPt}
    {acts : List (Act σ)} {h : HeaderInfo} (counts : AllCount fn hs)
    (upper : Heads (fun _ _ => UpperNamed) hs)
    (mem : (y, .header e acts h) ∈ (buildFn prm sp src fn hs).table) :
    DescribeProof.RootTypes.Counts fn y.pos h ∧ UpperNamed h.counted := by
  cases entry : sp.entry fn with
  | none =>
    unfold buildFn at mem
    rw [entry] at mem
    cases mem
  | some sig =>
    obtain ⟨q, part, _, found, rfl, _, _, rfl⟩ := header_part entry mem
    obtain ⟨_, _, _, _, _, shape0, _, _, own⟩ := headerPart_whole found
    obtain ⟨_, _, _, _, _, _, opened, shape, _⟩ := headerPart_shape _ _ _ _ _ found
    have same := (List.cons.inj (shape0.symm.trans shape : (_ :: _ : List _) = _ :: _)).1
    simp only [Prod.mk.injEq, Into.header.injEq] at same
    obtain ⟨_, _, _, is⟩ := same
    rw [own]
    dsimp only
    rw [is]
    refine ⟨headerInfo_counts counts opened, ?_⟩
    unfold headerInfo
    cases found : hs.lookup {fn := fn.name, pos := q, tag := "header"} with
    | none => exact openedUpper opened
    | some info => exact upper _ (lookup_mem found)

open DescribeProof.RootTypes in
/-- The site table uses the site's own signature and settling rounds.
Its counted binding comes from the loop at the selected position. -/
private theorem siteEndpoints {prm : RowParams} {src : Source} {fn : SourceFn} {y e : SPt}
    {acts : List (Act (siteStateSetting src))} {h : HeaderInfo}
    (lookup : (siteSym prm src fn).table.lookup y = some (.header e acts h)) :
    DescribeProof.RootTypes.Counts fn y.pos h ∧ UpperNamed h.counted := by
  have mem := lookup_mem lookup
  have empty : AllCount fn [] := fun _ h => by cases h
  have none_ : Heads (fun _ _ => UpperNamed) [] := fun _ h => by cases h
  change (y, Into.header e acts h) ∈
    (settledFn prm (siteStateParams src prm) src (stepBound fn) fn).table at mem
  unfold settledFn at mem
  dsimp only at mem
  split at mem
  · exact tableCounts empty none_ mem
  · split at mem
    · rename_i hs settled
      refine tableCounts (settle_counts (headers_count _ _ _ fn []) settled) ?_ mem
      refine settle_heads (P := fun _ _ => UpperNamed) ?_ settled
      intro x hx
      obtain ⟨_, opened⟩ := headers_opened prm (siteStateParams src prm) src fn [] x hx
      exact openedUpper opened
    · exact tableCounts (prm := prm) (sp := siteStateParams src prm) (src := src) empty none_ mem

theorem siteCounts {prm : RowParams} {src : Source} {fn : SourceFn} {y e : SPt}
    {acts : List (Act (siteStateSetting src))} {h : HeaderInfo}
    (lookup : (siteSym prm src fn).table.lookup y = some (.header e acts h)) :
    DescribeProof.RootTypes.Counts fn y.pos h :=
  (siteEndpoints lookup).1

theorem siteUpper {prm : RowParams} {src : Source} {fn : SourceFn} {y e : SPt}
    {acts : List (Act (siteStateSetting src))} {h : HeaderInfo} {n : Counted}
    (lookup : (siteSym prm src fn).table.lookup y = some (.header e acts h))
    (counter : h.counted = some n) : n.upper = "#upper" :=
  (siteEndpoints lookup).2 n counter

#print axioms siteUpper
#print axioms siteCounts

/-- The chapter's scalar checker admits the entire unsigned counter range. -/
theorem siteCounterTyped (src : Source) (z : Int) (lo : 0 ≤ z) (hi : z < 2^64) :
    typedHeld (siteStateSetting src) (.owned (.int 64 false z))
      ((siteStateSetting src).int 64 false) = true := by
  refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
  · change (decide (0 ≤ z) && decide (z ≤ (2 : Int)^64 - 1)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  · let I := siteInput src
    have scalar : I.cells.scalar (.int 64 false) (.int 64 false z) = true := by
      change Owned.isInt 64 false (.int 64 false z) = true
      simp [Owned.isInt, inRange] <;> omega
    have prim : I.cells.primitive (.int 64 false) = true := rfl
    change fitsTy I.cells (.int 64 false) (.int 64 false z) = true
    simp [fitsTy, fitsF, prim, scalar]

/-- The independent header has no writes, summaries or invariant batch.
Read both endpoints in the entering model, then supply the indexed argument
at the version made by this header. No sequential iteration is required. -/
theorem iterationHeaderModel {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Entries} {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    {witness : Witness R} {run : RunTo (R.started src start received) env ms p}
    {L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k}
    (values : BirthValues witness src start received run L)
    {site : SourceSite} (atSite : (R.code src).siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : (R.code src).base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting (R.code src).base.source))} {h : HeaderInfo}
    (lookup : (siteSym (R.code src).base.params (R.code src).base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {b : Counted}
    (counter : h.counted = some b) {lower upper : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lower,upper)) refs inside)) :
    let σ := siteStateSetting (R.code src).base.source
    let c := soloCode (R.code src).base.params (R.code src).base.source fn
      (site.outer ++ [.iteration site.first])
    let clean := {h with writes := [], summaries := [], invariants := []}
    StateLaws σ → ∀ (entering : State σ) (a : ArrivalAt σ) (w : SValuation)
      (rl ru : String) (pl pu : Place),
      let T := header σ (siteDerivationFor (R.code src).base.source c) entering clean
      entering.WellFormed = true → clean.formedIn entering [] = true →
      entering.names.lookup b.lower = some rl → entering.names.lookup b.upper = some ru →
      entering.versionType rl [] = some (σ.int 64 false) →
      CoversUnder σ entering a w →
      a.place rl = some pl → a.place ru = some pu →
      a.store.get? pl = some (.owned (.int 64 false lower)) →
      a.store.get? pu = some (.owned (.int 64 false upper)) →
      entering.has (entryVerName b.root) = false →
      (∀ n ∈ T.nodes, b.root ∉ n.placeRoots) →
      (∀ r ∈ entering.roots, ∀ d, a.place r.1 = some d →
        ∃ i ≤ j, (ms i).store.rootExists d.root = true) →
      (es[k.index]'L.index).2.head? = some (b.root, Held.owned (.int 64 false (lower + k.index))) ∧
      c.table.lookup {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts clean) ∧
      c.nexts.lookup {fn := fn.name, pos := site.first, tag := "header"} = none ∧
      ∃ model : ArrivalAt σ,
        (b.root, b.ver) ∈ T.roots ∧
        model.place b.root = some (.binding (y,0) b.root) ∧
        model.store.root? (.binding (y,0) b.root) = some (.owned (.int 64 false (lower + k.index))) ∧
        (ms (j+1)).store.root? (.binding (y,0) b.root) = some (.owned (.int 64 false (lower + k.index))) ∧
        (∀ x, x ≠ b.root → model.place x = a.place x) ∧
        (∀ r, r ≠ Root.binding (y,0) b.root → model.store.root? r = a.store.root? r) ∧
        CoversUnder σ T model (({w with place := model.place} : SValuation).supply
          [(b.value, some (.owned (.int 64 false (lower + k.index))))]) := by
  intro σ c clean hl entering a w rl ru pl pu T hw formed nameL nameU lowerTy prior
    placeL placeU getL getU noEntry free live
  have counts : DescribeProof.RootTypes.Counts fn site.first h := siteCounts lookup
  obtain ⟨pi, info, _, _, table, noEdge⟩ := launchedHeader L atSite loop found lookup
  obtain ⟨actual, here, _, _, row⟩ := sourceLaunchRow L
  obtain rfl := Option.some.inj (here.symm.trans atSite)
  obtain ⟨_, args⟩ := iterationAt found info loop caller row k.index L.index
  refine ⟨?_, table, noEdge, ?_⟩
  · simp only [args, List.head?_cons, countedRoot counts counter info]
  let derives := siteDerivationFor (R.code src).base.source c
  have published : T = headerValues σ derives entering clean := rfl
  rw [published] at free ⊢
  have hc : clean.counted = some b := counter
  obtain ⟨left, right, vl, vu, ty, ends⟩ := countedOk_of hl formed hc
  have sameL := Option.some.inj (ends.nameLower.symm.trans nameL)
  have sameU := Option.some.inj (ends.nameUpper.symm.trans nameU)
  subst left
  subst right
  obtain ⟨v, ver, typed⟩ := HeaderSummary.version_of_type lowerTy
  have sameV := Option.some.inj (ver.symm.trans ends.verLower)
  subst v
  have sameTy := Option.some.inj (ends.tyLower.symm.trans typed)
  subst ty
  have base : headerSummaries entering clean = entering := rfl
  have initial : CoversUnder σ (headerSummaries entering clean) a w := by
    rw [base]
    exact prior
  obtain ⟨s, m, lo, hi, l, u, terms, read, unused, added, low, lv, high, uv, _⟩ :=
    headerValues_counted hl derives hw formed hc ends initial placeL placeU getL getU
  have kept : Kept entering s := by
    have eq : Kept (headerSummaries entering clean) s := read.kept
    rw [base] at eq
    exact eq
  have ok := headerOk_of formed
  have wf := (headerValues_wf hl derives (wellFormed_iff.1 hw) ok).2.wellFormed
  obtain ⟨⟨fv, _⟩, ⟨fr, _⟩, _⟩ := binder_new hl hw formed hc
  have localRoot : ∀ e ∈ s.known, e.1 ≠ b.root := by
    rw [kept.known]
    exact ok.binder b hc
  have absent : s.has (entryVerName b.root) = false := by
    cases test : s.has (entryVerName b.root) with
    | false => rfl
    | true => exact absurd (noEntry.symm.trans (kept.entry _ test)) Bool.false_ne_true
  have unchanged : ∀ n ∈ s.nodes, b.root ∉ n.placeRoots := by
    intro n hn
    apply free n
    rw [added.nodes]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn)
  have issued : FreshPlacement s a (.binding (y,0) b.root) := by
    apply freshFromHistory run L
    rw [kept.roots]
    exact live
  obtain ⟨model, version, home, installed, physical, places, roots, _, covers⟩ :=
    placedBinder values atSite loop found hl read.wf.wellFormed wf added unused.new
      (fresh_ne_entry fv) (fresh_ne_entry fr) localRoot absent low high lv uv read.covers
      unchanged counts counter issued (siteCounterTyped (R.code src).base.source) caller
  exact ⟨model, version, home, installed, physical, places, roots, covers⟩

#print axioms iterationHeaderModel

end Kernel.MemberEntry
