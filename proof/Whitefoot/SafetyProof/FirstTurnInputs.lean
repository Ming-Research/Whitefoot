module

public import Whitefoot.DescribeProof.Expressions.DescriptorCases
public import Whitefoot.DescribeProof.Expressions.Operations
import Whitefoot.DescribeProof.Forms.Taken
public import Whitefoot.SitePoints
import Whitefoot.StateProof.AlikeViews
public import Whitefoot.SafetyProof.EntryPaths
public import Whitefoot.SafetyProof.MemberAttempt
public import Whitefoot.SafetyProof.FirstStop
public import Whitefoot.SafetyProof.SiteSource

@[expose] public section

namespace Kernel.MemberEntry
open CallProof PrefixInduction ReadyArrivalsProof

variable {R : Reader} {w : Witness R} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {permits : HostPermits} {ms : Nat → Machine SourcePt} {p : Nat} {y : StrandId} {k : MemberKey}

/-- The input field of the first turn, on the given indexing of the history. -/
theorem firstTurnInputs (accepted : R.Accepts src) (rows : RowPremises w src env start received)
    (formed : SitesFormed (R.code src)) (reads : R.Reads src)
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (run : RunTo (R.started src start received) env ms p)
    (starter : ∀ i, i < p → StarterPremise w src start received env (ms p) (ms (i+1)) y k)
    (kept : EntryKept w src) :
    ∀ i st g es cs q, ∀ L : MemberLaunch (R.started src start received) env ms p i st g es cs q y k,
      Layers (R.started src start received) env (R.judges src) (R.views src) ms p i y →
      SourceBatch (R.started src start received) (ms i) (ms (i+1)) st g es cs q →
      LaunchInputs w src start received run L := by
  intro i st g es cs q L layers batch
  have history := beforeLaunch accepted rows formed reads names (starter i L.begins.lt) (entryCarries kept)
  exact prepareLaunch history ms p i run rfl rfl st g es cs q L batch layers

#print axioms firstTurnInputs

/-- The values field starts from this launch, even when other strands have since run. -/
theorem firstTurnBirth (accepted : R.Accepts src) (rows : RowPremises w src env start received)
    (formed : SitesFormed (R.code src)) (reads : R.Reads src)
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (run : RunTo (R.started src start received) env ms p)
    (starter : ∀ i, i < p → StarterPremise w src start received env (ms p) (ms (i+1)) y k)
    (kept : EntryKept w src) (base : R.TrustedBase permits src env start)
    (past : PrefixInduction.Before (R.started src start received) env
      (fun v => ¬ Race v.trace ∧ Prior v) (ms p)) :
    ∀ i st g es cs q, ∀ L : MemberLaunch (R.started src start received) env ms p i st g es cs q y k,
      i < p ∧ (ms i).taken < (ms p).taken ∧
      Layers (R.started src start received) env (R.judges src) (R.views src) ms p i y ∧
      SourceBatch (R.started src start received) (ms i) (ms (i+1)) st g es cs q ∧
      LaunchInputs w src start received run L ∧ BirthValues w src start received run L := by
  intro i st g es cs q L
  have lt := L.begins.lt
  have reach := run.started (Nat.le_of_lt lt)
  have step : stepAt (R.started src start received) env (ms i) (.strand st.id) =
      some (ms (i+1)) := L.begins.begins.step
  have rest := run.reaches (i := i+1) (j := p) lt (Nat.le_refl _)
  have strict := Nat.lt_of_lt_of_le (StrandSteps.taken_lt reach step)
    (StrandSteps.taken_le (reach.tail step) rest)
  have batch := sourceBatch L names (past _ _ _ reach step rest).2
  have layers := layersAt (y := y) (permittedLaunches_started (received := received) base.choice)
    run lt past
  have inputs := firstTurnInputs accepted rows formed reads names run starter kept i st g es cs q L layers batch
  exact ⟨lt, strict, layers, batch, inputs, launchValues w accepted base run L inputs⟩

#print axioms firstTurnBirth

open StateProof QuotientProof SiteEdges

private theorem inputPrefix {src : Source} {st here : SiteState src}
    {act : Act (siteStateSetting src)} {acts : List (Act (siteStateSetting src))}
    (mem : (here, act) ∈ siteActInputs st acts) :
    ∃ pre post, acts = pre ++ act :: post ∧ here = siteActs st pre := by
  induction acts generalizing st with
  | nil => cases mem
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases List.mem_singleton.mp mem
      exact ⟨[], [], rfl, rfl⟩
    | cons c cs =>
      change (here, act) ∈ (st, b) :: siteActInputs (siteAct st b) (c :: cs) at mem
      rcases List.mem_cons.mp mem with eq | tail
      · cases eq
        exact ⟨[], c :: cs, rfl, rfl⟩
      obtain ⟨pre, post, split, atCut⟩ := ih tail
      exact ⟨b :: pre, post, congrArg (List.cons b) split, atCut⟩

private theorem rowPrefixAt {ctx : MemberCtx} (d : OperationInput ctx) :
    ∃ pre post, d.acts = pre ++ post ∧ d.here = siteActs d.start pre := by
  obtain ⟨_, _, _, hit⟩ := d.input
  have mem := mem_of_mem_zipIdx hit
  unfold siteInputsFor at mem
  obtain ⟨pre, post, split, atCut⟩ := inputPrefix mem
  have all := congrArg List.reverse (List.takeWhile_append_dropWhile
    (l := d.acts.reverse) (p := fun a => !siteOwes a))
  rw [List.reverse_append, List.reverse_reverse] at all
  rw [split] at all
  exact ⟨pre, _, all.symm.trans (List.append_assoc _ _ _), atCut⟩

private theorem operandRows {σ : StateSetting} (s : State σ) (args : List String) :
    RowsFrom s (s.bindOperands args).1 := by
  unfold State.bindOperands
  generalize args.zipIdx = xs
  induction xs with
  | nil => exact RowsFrom.refl s
  | cons x xs ih =>
    obtain ⟨x, i⟩ := x
    exact ih.trans (RowsFrom.bindOperand _ s!"operand {i}" s!"operand version {i}" x)

private theorem askedRows {σ : StateSetting} {s t : State σ} {act : Act σ}
    (ask : SoloMember.Asked s act t) : RowsFrom s t := by
  cases ask with
  | row _ _ args _ => exact operandRows s args
  | index _ len => exact (RowsFrom.lengthAt len).trans (RowsFrom.bindOperand _ _ _ _)
  | @ends _ lo hi _ _ =>
    exact (RowsFrom.bindOperand s "the lower endpoint" "the lower endpoint's version" lo).trans
      (RowsFrom.bindOperand _ "the upper endpoint" "the upper endpoint's version" hi)
  | upper _ len => exact (RowsFrom.lengthAt len).trans (RowsFrom.bindOperand _ _ _ _)
  | page read => exact (RowsFrom.bindMeasured read).trans (RowsFrom.bindOperand _ _ _ _)
  | segment len => exact (RowsFrom.lengthAt len).trans (RowsFrom.bindOperand _ _ _ _)

variable {ctx : MemberCtx} {bound : List (String × Owned)} {D : SPt → Prop}
  {a : ArrivalAt (siteStateSetting ctx.src)} {prior : SValuation → Prop} {v : SValuation}

theorem OperationInput.modelAtCut (d : OperationInput ctx)
    (reads : SiteReads ctx.src ctx.prm bound) (laws : StateLaws (siteStateSetting ctx.src))
    (hf : ctx.f ∈ ctx.src.fns)
    (starts : ∀ sig, (siteStateParams ctx.src ctx.prm).entry ctx.f = some sig → sig.formed = true)
    (formed : PointsFormed (soloCode ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member]))
      (siteJudge ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member])) D)
    (edge : SiteEdges.SiteEdge ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member]) D d.point d.start
      d.acts)
    (cut : Measured d.here a prior v) : d.LocalModel v := by
  obtain ⟨pre, post, split, atCut⟩ := rowPrefixAt d
  rw [split] at edge
  have pub : Published d.here.facts := by
    rw [atCut]
    exact edge.published reads laws hf starts formed
  exact ⟨laws, SoloMember.Instances.ofPublished (pub.rows (operandRows d.here d.args)),
    cut.wf.wellFormed, a, cut.covered, cut.stores⟩

theorem ActInput.modelAtCut (d : ActInput ctx)
    (reads : SiteReads ctx.src ctx.prm bound) (laws : StateLaws (siteStateSetting ctx.src))
    (hf : ctx.f ∈ ctx.src.fns)
    (starts : ∀ sig, (siteStateParams ctx.src ctx.prm).entry ctx.f = some sig → sig.formed = true)
    (formed : PointsFormed (soloCode ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member]))
      (siteJudge ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member])) D)
    (edge : SiteEdges.SiteEdge ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member]) D d.point d.start
      ((d.pre ++ d.rest) ++ d.act :: d.post))
    (cut : Measured (siteActs d.start d.pre) a prior v) : d.LocalModel v := by
  rw [List.append_assoc] at edge
  have pub := edge.published reads laws hf starts formed
  exact ⟨laws, fun _ ask => SoloMember.Instances.ofPublished (pub.rows (askedRows ask)),
    cut.wf.wellFormed, a, cut.covered, cut.stores⟩

#print axioms OperationInput.modelAtCut
#print axioms ActInput.modelAtCut

open SiteSteps
variable {m b : Machine SourcePt} {row : Row SourcePt}

/-- One valuation for all queries at the state reached by this prefix. The
arrival uses the residual store even when the prefix has written to it. -/
theorem FirstCut.modelsAfter (c : FirstCut w src start received env m b y k row)
    {st : SiteState ctx.src} {pre post : List (Act (siteStateSetting ctx.src))}
    {pt : SPt} {table : List RowEntry} {alive : String → Prop}
    {finish : ArrivalAt (siteStateSetting ctx.src)} {out : SValuation → Prop}
    (reads : SiteReads ctx.src ctx.prm bound) (rules : SiteRules ctx.src)
    (hf : ctx.f ∈ ctx.src.fns)
    (starts : ∀ sig, (siteStateParams ctx.src ctx.prm).entry ctx.f = some sig → sig.formed = true)
    (formed : PointsFormed (soloCode ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member]))
      (siteJudge ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member])) D)
    (edge : SiteEdges.SiteEdge ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member]) D pt st (pre ++ post))
    (initial : SitePoint table alive st a prior v)
    (ran : SiteSteps.SiteEdge table c.f.act st pre a { finish with store := c.t } prior out) :
    ∃ z, SitePoint table alive (siteActs st pre) { finish with store := c.t } out z ∧
      KeepsInputs st v z ∧ (∀ n ∈ st.nodes, n ∈ (siteActs st pre).nodes) ∧
      (∀ d : OperationInput ctx, d.here = siteActs st pre → d.LocalModel z) ∧
      (∀ d : RangeInput ctx, d.here = siteActs st pre → d.toAct.LocalModel z) ∧
      (∀ d : ActInput ctx, siteActs d.start d.pre = siteActs st pre → d.LocalModel z) := by
  obtain ⟨z, point, keep, nodes⟩ := SitePoint.acts rules initial ran
  have pub := edge.published reads rules.laws hf starts formed
  have cut := point.measured
  have actions : ∀ d : ActInput ctx, siteActs d.start d.pre = siteActs st pre → d.LocalModel z := by
    intro d eq
    simp only [ActInput.LocalModel, eq]
    exact ⟨rules.laws, fun _ ask => SoloMember.Instances.ofPublished (pub.rows (askedRows ask)),
      cut.wf.wellFormed, _, cut.covered, cut.stores⟩
  refine ⟨z, point, keep, nodes, ?_, fun d eq => actions d.toAct eq, actions⟩
  intro d eq
  simp only [OperationInput.LocalModel, eq]
  exact ⟨rules.laws, SoloMember.Instances.ofPublished (pub.rows (operandRows _ d.args)),
    cut.wf.wellFormed, _, cut.covered, cut.stores⟩

#print axioms FirstCut.modelsAfter

private theorem sameRunElements {σ : StateSetting} {s t : State σ}
    (diff : FactsDiffer s t) (z : SValuation) (base : PathBase) :
    runElements t (evalAll σ z t) base = runElements s (evalAll σ z s) base := by
  rw [diff.evalAll_eq z]
  obtain ⟨_, rfl⟩ := diff.1
  rfl

/-- Read evaluated operands on the member's edge, including a subscript
whose base and index were fixed before the remaining actions. -/
theorem FirstCut.readingsAfter (c : FirstCut w src start received env m b y k row)
    {st : SiteState ctx.src} {pre post : List (Act (siteStateSetting ctx.src))}
    {pt : SPt} {table : List RowEntry} {alive : String → Prop}
    {finish : ArrivalAt (siteStateSetting ctx.src)} {out : SValuation → Prop}
    (reads : SiteReads ctx.src ctx.prm bound) (rules : SiteRules ctx.src)
    (hf : ctx.f ∈ ctx.src.fns)
    (starts : ∀ sig, (siteStateParams ctx.src ctx.prm).entry ctx.f = some sig → sig.formed = true)
    (formed : PointsFormed (soloCode ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member]))
      (siteJudge ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member])) D)
    (edge : SiteEdges.SiteEdge ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member]) D pt st (pre ++ post))
    (initial : SitePoint table alive st a prior v)
    (ran : SiteSteps.SiteEdge table c.f.act st pre a { finish with store := c.t } prior out)
    {ordinary : SiteState ctx.src} {held : SValuation → Prop}
    (beside : SiteBeside held out ordinary (siteActs st pre) { finish with store := c.t })
    (fn : pt.fn = c.f.point.fn) (pos : pt.pos = c.f.point.pos) :
    ∃ z, held z ∧ CoversUnder _ ordinary { finish with store := c.t } z ∧ KeepsInputs st v z ∧
      ∀ val : CutValuation w src start received env m b y k, val _ c pt = z →
      (∀ (d : OperationInput ctx), d.point = pt → d.here = siteActs st pre →
        d.LocalModel (val _ c d.point) ∧
        ∀ name targs ws, c.operationAt ctx name targs ws → rowKeyParts d.r = (name, targs) → d.ws = ws →
          (∀ u x, (u, x) ∈ d.args.zip d.ws → OperandHolds _ ordinary z u (.owned x)) →
          c.argumentsAt val d) ∧
      (∀ (d : RangeInput ctx), d.point = pt → d.here = siteActs st pre →
        d.toAct.LocalModel (val _ c d.point) ∧
        ∀ form, c.formsRange ctx form d.node d.ws → form.Selects d.selector →
          (∀ u x, (u, x) ∈ d.selector.positions.zip d.ws → OperandHolds _ ordinary z u (.owned x)) →
          c.rangeAt val d form) ∧
      (∀ (d : ActInput ctx), d.point = pt → siteActs d.start d.pre = siteActs st pre →
        d.LocalModel (val _ c d.point) ∧
        ∀ names, PastRun _ ordinary z d.act names →
          (∃ init last, d.pre = init ++ [last] ∧ names.any last.gives = true) →
          (∀ act ∈ d.rest, ∀ n ∈ names, act.gives n = false) →
          UndefinedBefore _ (siteActs d.start d.pre) (val _ c d.point) d.pre d.rest d.act) := by
  obtain ⟨z, point, keep, _, ops, ranges, acts⟩ :=
    c.modelsAfter reads rules hf starts formed edge initial ran
  obtain ⟨input, cover⟩ := beside.beside.left z point.measured.input point.measured.covered
  refine ⟨z, input, cover, keep, ?_⟩
  have diff := beside.beside.differ.facts
  have operand : ∀ u x, OperandHolds _ ordinary z u x → OperandHolds _ (siteActs st pre) z u x := by
    intro u x h
    unfold OperandHolds at h ⊢
    rw [diff.evalAll_eq z, diff.canon, diff.tyOf]
    exact h
  intro val chosen
  refine ⟨?_, ?_, ?_⟩
  · intro d atPoint eq
    refine ⟨by rw [atPoint, chosen]; exact ops d eq, ?_⟩
    intro name targs ws here key values args
    apply FirstCut.operationAt.arguments (val := val) here d key values
       ((congrArg SPt.fn atPoint).trans fn) ((congrArg SPt.pos atPoint).trans pos)
    intro u x mem
    rw [atPoint, chosen, eq]
    exact operand _ _ (args u x mem)
  · intro d atPoint eq
    refine ⟨by rw [atPoint, chosen]; exact ranges d eq, ?_⟩
    intro form here sel args
    refine ⟨?_, (congrArg SPt.fn atPoint).trans fn, (congrArg SPt.pos atPoint).trans pos, sel, here⟩
    intro u x mem
    rw [atPoint, chosen, eq]
    exact operand _ _ (args u x mem)
  · intro d atPoint eq
    rw [atPoint, chosen]
    refine ⟨acts d eq, ?_⟩
    intro names past last stable
    refine Or.inr ⟨names, ?_, last, stable⟩
    rw [eq]
    obtain ⟨path, i, rest, es, index, place, steps, named, run, elems, value, bound⟩ := past
    refine ⟨path, i, rest, es, index, place, steps, named, ?_, ?_, operand _ _ value, bound⟩
    · rw [diff.startsInRun]
      exact run
    · rw [sameRunElements diff]
      exact elems

#print axioms FirstCut.readingsAfter

open DescribeProof

private theorem rangeLocal (d : RangeInput ctx)
    (laws : StateLaws (siteStateSetting ctx.src)) (pub : Published d.here.facts)
    (well : d.here.WellFormed = true) (cover : CoversUnder _ d.here a v)
    (fold : StoresFold a) : d.toAct.LocalModel v :=
  ⟨laws, fun _ ask => SoloMember.Instances.ofPublished (pub.rows (askedRows ask)),
    well, a, cover, fold⟩

/-- The evaluated bounds can be reversed or exceed the length of the
captured run. The site's added facts change neither reading. -/
theorem RangeInput.intervalAtCut (d : RangeInput ctx) {ordinary : SiteState ctx.src} {held : SValuation → Prop}
    (beside : SiteBeside held prior ordinary d.here a)
    (laws : StateLaws (siteStateSetting ctx.src)) (pub : Published d.here.facts)
    (input : prior v) (cover : CoversUnder _ d.here a v)
    {lo hi : String} {parent : Option String} {l h : Int}
    (interval : d.act.interval? = some (lo, hi, parent))
    (lower : OperandHolds _ ordinary v lo (.owned (.int 64 false l)))
    (upper : OperandHolds _ ordinary v hi (.owned (.int 64 false h)))
    (bad : h < l ∨ ∃ ref es, parent = some ref ∧ ordinary.startsInRun (.through ref) = true ∧
      runElements ordinary (evalAll _ v ordinary) (.through ref) = some es ∧ (es.length : Int) < h) :
    d.toAct.LocalModel v ∧ SiteUndefined _ d.here v d.act := by
  have diff := beside.beside.differ.facts
  refine ⟨rangeLocal d laws pub beside.siteFormed cover (beside.folds ⟨v, input, cover⟩),
    Or.inr (Or.inr ⟨lo, hi, parent, l, h, interval, ?_, ?_, ?_⟩)⟩
  · unfold OperandHolds at lower ⊢
    rw [diff.evalAll_eq v, diff.canon, diff.tyOf]
    exact lower
  · unfold OperandHolds at upper ⊢
    rw [diff.evalAll_eq v, diff.canon, diff.tyOf]
    exact upper
  · rcases bad with reversed | ⟨ref, es, eq, run, elements, past⟩
    · exact .inl reversed
    refine .inr ⟨ref, es, eq, ?_, ?_, past⟩
    · rw [diff.startsInRun]
      exact run
    · rw [sameRunElements diff]
      exact elements

/-- At a missing page or segment the extent is named before the
selector fails. Take that act on the site's own incoming state. -/
theorem RangeInput.descriptorAtCut (d : RangeInput ctx) {s : SiteState ctx.src} {desc : DescriptorBorrow}
    {q : KeyedPlace} {name root i : String} {path : SPath} {ty : (siteStateSetting ctx.src).Ty}
    (laws : StateLaws (siteStateSetting ctx.src)) (pub : Published s.facts)
    (cut : Measured s a prior v)
    (formed : (extentAct (siteStateSetting ctx.src) name).formedIn s = true)
    (here : d.here = s.perform (extentAct _ name))
    (act : d.act = captureAct name root path ty desc.selector i)
    (checks : DescriptorChecks desc (q, none) name root path ty i s a prior) :
    ∃ z, KeepsInputs s v z ∧ CoversUnder _ d.here a z ∧
      contentIn (evalAll _ z d.here) (name ++ " extent") = some (.owned (.int 64 false 0)) ∧
      d.toAct.LocalModel z ∧ SiteUndefined _ d.here z d.act := by
  have taken := FormsProof.taken_own (st := s) (name := name ++ " extent")
    (ty := (siteStateSetting ctx.src).int 64 false) formed checks.1 a prior
  have wf := cut.wf.wellFormed
  obtain ⟨z, known, covered, keep⟩ := acts_on laws taken wf
    (Bool.and_eq_true_iff.mpr ⟨formed, rfl⟩) v cut.input cut.covered
  have cov : CoversUnder _ d.here a z := by rw [here]; exact covered
  refine ⟨z, keep, cov, ?_, rangeLocal d laws ?_ ?_ cov cut.stores, ?_⟩
  · rw [here]
    exact known.2
  · rw [here]
    exact pub.rows (RowsFrom.perform s (extentAct _ name) fun _ _ _ _ eq => by cases eq)
  · rw [here]
    exact (Identities.perform_ok laws wf formed).2
  · rw [here, act]
    exact Or.inr (Or.inl (checks.2 z known covered))

#print axioms RangeInput.intervalAtCut
#print axioms RangeInput.descriptorAtCut

/-- A cut may have many proofs of judgment. Its actual site, function and
member are fixed by the three lookups at the launch index. -/
theorem FirstCut.selectValues (P : ∀ row, FirstCut w src start received env m b y k row → MemberCtx → SPt → SValuation → Prop)
    (points : ∀ row (c : FirstCut w src start received env m b y k row) s fn member,
      c.Judged s fn member → ∀ pt, ∃ z, P row c (context (R.code src) s fn member) pt z) :
    ∃ val : CutValuation w src start received env m b y k,
      ∀ row (c : FirstCut w src start received env m b y k row) s fn member,
        c.Judged s fn member → ∀ pt, P row c (context (R.code src) s fn member) pt (val row c pt) := by
  have one : ∀ row (c : FirstCut w src start received env m b y k row) pt,
      ∃ z, ∀ s fn member, c.Judged s fn member → P row c (context (R.code src) s fn member) pt z := by
    intro row c pt
    by_cases found : ∃ s fn member, c.Judged s fn member
    · obtain ⟨s, fn, member, j⟩ := found
      obtain ⟨z, atPoint⟩ := points row c s fn member j pt
      refine ⟨z, ?_⟩
      intro t g other h
      have site : s = t := Option.some.inj (j.index.here.symm.trans h.index.here)
      subst t
      have same : fn = g := Option.some.inj (j.index.fn.symm.trans h.index.fn)
      subst g
      have path : member = other := Option.some.inj (j.index.path.symm.trans h.index.path)
      subst other
      exact atPoint
    · exact ⟨⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩,
        fun s fn member j => (found ⟨s, fn, member, j⟩).elim⟩
  exact ⟨fun row c pt => Classical.choose (one row c pt),
    fun row c s fn member j pt => Classical.choose_spec (one row c pt) s fn member j⟩

#print axioms FirstCut.selectValues

/-- Assemble the values field after matching evaluated operands and
stops to the member's actions. Each measurement uses the residual store.
The relation P specifies the interpretations available at each point. -/
theorem valuesFromCuts (P : ∀ row, FirstCut w src start received env m b y k row → MemberCtx → SPt → SValuation → Prop)
    (points : ∀ row (c : FirstCut w src start received env m b y k row) s fn member,
      c.Judged s fn member → ∀ pt, ∃ z, P row c (context (R.code src) s fn member) pt z)
    (eval : ∀ row (c : FirstCut w src start received env m b y k row) s fn member,
      c.Judged s fn member →
      let ctx := context (R.code src) s fn member
      let atPoint := P row c ctx
      let holds := fun (st : SiteState ctx.src) (z : SValuation) (args : List String) (ws : List Owned) =>
        ∀ u x, (u, x) ∈ args.zip ws → OperandHolds _ st z u (.owned x)
      let measured := fun (st : SiteState ctx.src) (z : SValuation) =>
        Published st.facts ∧ ∃ a : ArrivalAt (siteStateSetting ctx.src),
          ∃ prior, a.store = c.t ∧ Measured st a prior z
      StateLaws (siteStateSetting ctx.src) ∧
      (∀ name targs ws, c.operationAt ctx name targs ws →
        ∃ d : OperationInput ctx, d.point.fn = c.f.point.fn ∧ d.point.pos = c.f.point.pos ∧
          rowKeyParts d.r = (name, targs) ∧ d.ws = ws ∧
          ∀ z, atPoint d.point z → holds d.here z d.args d.ws) ∧
      (∀ form node ws, (c.f.point.pos, node) ∈ ctx.nodes → c.formsRange ctx form node ws →
        ∃ d : RangeInput ctx, d.point.fn = c.f.point.fn ∧ d.point.pos = c.f.point.pos ∧
          form.Selects d.selector ∧ d.node = node ∧ d.ws = ws ∧
          ∀ z, atPoint d.point z → holds d.here z d.selector.positions d.ws) ∧
      (∀ (d : OperationInput ctx) z, atPoint d.point z → c.argumentsAt (fun _ _ _ => z) d →
        ctx.owesNothing = false → measured d.here z) ∧
      (∀ why, row = .outside why → stuckOwner why = some .operations →
        (∃ name targs ws, c.operationAt ctx name targs ws ∧ (R.params src).operation name targs ws = .error why) ∨
        (∃ form node ws, (c.f.point.pos, node) ∈ ctx.nodes ∧ c.formsRange ctx form node ws ∧
          ∀ (d : RangeInput ctx) z, atPoint d.point z → c.rangeAt (fun _ _ _ => z) d form →
            d.node = node → d.ws = ws → measured d.here z ∧ SiteUndefined _ d.here z d.act) ∨
        ∃ d : ActInput ctx, d.point.fn = c.f.point.fn ∧ d.point.pos = c.f.point.pos ∧
          ∀ z, atPoint d.point z → measured (siteActs d.start d.pre) z ∧
            UndefinedBefore _ (siteActs d.start d.pre) z d.pre d.rest d.act)) :
    ∃ val : CutValuation w src start received env m b y k,
      OperationReading w src start received env m b y k val ∧
      RangeReading w src start received env m b y k val ∧
      OutsideStop w src start received env m b y k val ∧
      OperandModels w src start received env m b y k val := by
  obtain ⟨val, selected⟩ := FirstCut.selectValues P points
  refine ⟨val, ?_, ?_, ?_, ?_⟩
  · intro row c s fn member j name targs ws here
    obtain ⟨d, f, pos, key, values, held⟩ := (eval row c s fn member j).2.1 name targs ws here
    exact ⟨d, here.arguments d key values f pos (held _ (selected row c s fn member j d.point)), key, values⟩
  · intro row c s fn member j form node ws listed here
    obtain ⟨d, f, pos, sel, atNode, values, held⟩ :=
      (eval row c s fn member j).2.2.1 form node ws listed here
    subst node
    subst ws
    exact ⟨d, ⟨held _ (selected row c s fn member j d.point), f, pos, sel, here⟩, rfl, rfl⟩
  · intro why c owner s fn member j
    have facts := eval _ c s fn member j
    have chosen := selected _ c s fn member j
    rcases facts.2.2.2.2 why rfl owner with op | ⟨form, node, ws, listed, here, bad⟩ | ⟨d, f, pos, bad⟩
    · exact .inl op
    · refine .inr (.inl ⟨form, node, ws, listed, here, ?_⟩)
      intro d atRange atNode values
      obtain ⟨⟨pub, a, prior, _, cut⟩, failed⟩ := bad d _ (chosen d.point) atRange atNode values
      exact ⟨rangeLocal d facts.1 pub cut.wf.wellFormed cut.covered cut.stores, failed⟩
    · obtain ⟨⟨pub, a, prior, _, cut⟩, failed⟩ := bad _ (chosen d.point)
      exact .inr (.inr ⟨d, f, pos, ⟨facts.1, fun _ ask =>
        SoloMember.Instances.ofPublished (pub.rows (askedRows ask)),
        cut.wf.wellFormed, a, cut.covered, cut.stores⟩, failed⟩)
  · intro row c s fn member j d args owed
    have facts := eval row c s fn member j
    obtain ⟨pub, a, prior, _, cut⟩ :=
      facts.2.2.2.1 d _ (selected row c s fn member j d.point) args owed
    exact ⟨facts.1, SoloMember.Instances.ofPublished (pub.rows (operandRows d.here d.args)),
      cut.wf.wellFormed, a, cut.covered, cut.stores⟩

#print axioms valuesFromCuts

theorem _root_.Kernel.SiteEdges.ResultsTyped.ofRowFree {source : Source} {st : SiteState source} {pre : List (Act (siteStateSetting source))}
    (free : RowFree pre) : ResultsTyped st pre := by
  intro before name r args ty after occ row rt split
  have plain := free (.row name r args ty) (by rw [split]; exact List.mem_append_right _ List.mem_cons_self)
  cases plain

/-- Only the executed prefix needs result types. Its edge already
provides the shape of each action, including those that write. -/
theorem FirstCut.measuredPrefix (c : FirstCut w src start received env m b y k row)
    {st : SiteState ctx.src} {pre post : List (Act (siteStateSetting ctx.src))}
    {pt : SPt} {finish : ArrivalAt (siteStateSetting ctx.src)} {held : SValuation → Prop}
    (reads : SiteReads ctx.src ctx.prm bound) (rules : SiteRules ctx.src)
    (hf : ctx.f ∈ ctx.src.fns)
    (starts : ∀ sig, (siteStateParams ctx.src ctx.prm).entry ctx.f = some sig → sig.formed = true)
    (formed : PointsFormed (soloCode ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member]))
      (siteJudge ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member])) D)
    (edge : SiteEdges.SiteEdge ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member]) D pt st (pre ++ post))
    (initial : Measured st a prior v)
    (typed : ∀ u, prior u → CoversUnder _ st a u → RowsTyped st u)
    (taken : ActsTaken _ st pre a { finish with store := c.t } prior held)
    (ran : ∀ u, held u → CoversUnder _ (st.applyAll pre) { finish with store := c.t } u → RowsRan st pre u)
    (results : ResultsTyped st pre) :
    Published (siteActs st pre).facts ∧
    ∃ out z, Performs st pre a { finish with store := c.t } prior out ∧
      SiteBeside held out (st.applyAll pre) (siteActs st pre) { finish with store := c.t } ∧
      Measured (siteActs st pre) { finish with store := c.t } out z ∧
      RowsTyped (siteActs st pre) z ∧ KeepsInputs st v z ∧ held z ∧
      CoversUnder _ (st.applyAll pre) { finish with store := c.t } z := by
  have wf := initial.wf.wellFormed
  have batch := fun act (mem : act ∈ pre) => edge.batch act (List.mem_append_left _ mem)
  obtain ⟨out, performed, beside⟩ := performs_taken rules.laws taken
    (SiteBeside.start wf edge.free typed (fun _ => initial.stores))
    (SiteEdges.EdgeFormed.first edge.steps) batch ran results
  obtain ⟨z, measured, rows, keep, _⟩ := performs_measured rules.laws rules.cells performed
    (fun act mem => (batch act mem).edge) initial (typed v initial.input initial.covered)
  exact ⟨edge.published reads rules.laws hf starts formed, out, z, performed, beside,
    measured, rows, keep, beside.beside.left z measured.input measured.covered⟩

/-- Recover the prefix from the evaluator's arrival. The transfer
uses the same store for the evaluation and the member's state. -/
theorem FirstCut.measuredAt (c : FirstCut w src start received env m b y k row)
    {ordinary : SiteState ctx.src} {acts : List (Act (siteStateSetting ctx.src))}
    {pt : SPt} {finish : ArrivalAt (siteStateSetting ctx.src)} {held : SValuation → Prop}
    {whereRow : List RowEvent → List (Act (siteStateSetting ctx.src)) → SiteState ctx.src →
      ArrivalAt (siteStateSetting ctx.src) → (SValuation → Prop) → Prop}
    (reads : SiteReads ctx.src ctx.prm bound) (rules : SiteRules ctx.src)
    (hf : ctx.f ∈ ctx.src.fns)
    (starts : ∀ sig, (siteStateParams ctx.src ctx.prm).entry ctx.f = some sig → sig.formed = true)
    (formed : PointsFormed (soloCode ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member]))
      (siteJudge ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member])) D)
    (results : ∀ st xs, SiteEdges.SiteEdge ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member]) D pt st xs →
      ResultsTyped st xs)
    (atCut : (siteSource ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member]) D pt
      (fun st start inputs => ∃ u, Measured st start inputs u) whereRow).At
        acts ordinary { finish with store := c.t } held) :
    ∃ st pre post out z,
      SiteEdges.SiteEdge ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member]) D pt st (pre ++ (acts ++ post)) ∧
      ordinary = st.applyAll pre ∧ Published (siteActs st pre).facts ∧
      SiteBeside held out ordinary (siteActs st pre) { finish with store := c.t } ∧
      Measured (siteActs st pre) { finish with store := c.t } out z ∧ held z ∧
      CoversUnder _ ordinary { finish with store := c.t } z := by
  obtain ⟨st, startAt, pre, post, inputs, edge, rfl, begins, taken, ran⟩ := atCut
  have whole : SiteEdges.SiteEdge ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member]) D pt st
      (pre ++ (acts ++ post)) := by
    rw [← List.append_assoc]
    exact edge
  obtain ⟨_, _, typed, u, initial⟩ := begins
  obtain ⟨pub, out, z, _, beside, measured, _, _, input, cover⟩ :=
    c.measuredPrefix (finish := finish) reads rules hf starts formed whole initial typed taken
      (ran trivial) (ResultsTyped.first (results _ _ whole))
  exact ⟨st, pre, post, out, z, whole, rfl, pub, beside, measured, input, cover⟩

#print axioms SiteEdges.ResultsTyped.ofRowFree
#print axioms FirstCut.measuredPrefix
#print axioms FirstCut.measuredAt

/-- For an integer result the value fixes both width and signedness.
Checked rows can return an error with no payload of the result type. -/
theorem _root_.Kernel.SiteEdges.ResultsTyped.ofRan {u : SValuation} {source : Source} {st : SiteState source} {acts : List (Act (siteStateSetting source))}
    (laws : StateLaws (siteStateSetting source)) (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) (ran : RowsRan st acts u)
    (typed : ∀ xs name r args ty ys, acts = xs ++ .row name r args ty :: ys →
      ValueTyped ((st.applyAll xs).perform (.row name r args ty)) u name)
    (checked : ∀ xs name r args ty ys occ selected rt,
      acts = xs ++ .row name r args ty :: ys →
      readOccurrence (σ := siteStateSetting source) MT.ownedTy? (st.applyAll xs) r args = some occ →
      occ.op.select? (Inventory.of []) [] occ.targs occ.tys = some (selected, rt) →
      occ.op.isChecked = true → ty = MT.owned rt) : ResultsTyped st acts := by
  intro xs name r args ty ys occ selected rt eq read pick loud
  by_cases check : occ.op.isChecked = true
  · exact checked xs name r args ty ys occ selected rt eq read pick check
  have integer : ∃ bits signed, rt = Ty.int bits signed := by
    have plain := Bool.eq_false_iff.mpr check
    cases rt <;> simp [silent, plain] at loud
    exact ⟨_, _, rfl⟩
  obtain ⟨bits, signed, rfl⟩ := integer
  have numeric := (OperationFacts.loud_types pick (.inr (by intro h; cases h))).1
  obtain ⟨ws, z, count, holds, applied, content⟩ :=
    ran xs _ ys eq name r args ty rfl
  have operands := SiteSteps.operands_typed read numeric count holds
  obtain ⟨spelled, targs, _⟩ := readOccurrence_spec read
  have table : (tableOperation (rowKeyParts r).1 (rowKeyParts r).2 ws).toOption = some z := applied
  have result := resultsInResultType [] _ _ _ _ _ _ _ pick operands
    (apply_selected pick (table_family table spelled targs))
  have formed' := formed
  rw [eq, FormsProof.actsFormed_append] at formed'
  simp only [State.actsFormed, Bool.and_eq_true] at formed'
  have before := (Identities.acts_ok laws xs st wf formed'.1).2
  have given := typed xs name r args ty ys eq (.owned z) ty content
    (applyRow_type laws before formed'.2.1)
  cases result with
  | int => exact ChapterInput.int_type (I := siteInput source) (typedHeld_owned given)
  | handle _ _ bad =>
    have release : (rowOf (Inventory.of []) (.int bits signed)).release = .no := by
      unfold rowOf
      split <;> first | contradiction | rfl
    rw [release] at bad
    cases bad

/-- The ordinary execution supplies the witness before any use of
result typing to transfer the prefix to the member's states. -/
theorem _root_.Kernel.SiteEdges.ResultsTyped.ofTaken {source : Source} {prm : RowParams} {fn : SourceFn} {members : List SoloMember} {pt : SPt}
    {st : SiteState source} {acts rest : List (Act (siteStateSetting source))}
    {first last : ArrivalAt (siteStateSetting source)} {out : SValuation → Prop}
    (laws : StateLaws (siteStateSetting source))
    (edge : SiteEdges.SiteEdge prm source fn members D pt st (acts ++ rest))
    (initial : Measured st first prior v)
    (taken : ActsTaken _ st acts first last prior out)
    (ran : ∀ u, out u → CoversUnder _ (st.applyAll acts) last u → RowsRan st acts u)
    (typed : ∀ u, out u → CoversUnder _ (st.applyAll acts) last u →
      ∀ xs name r args ty ys, acts = xs ++ .row name r args ty :: ys →
      ValueTyped ((st.applyAll xs).perform (.row name r args ty)) u name)
    (checked : ∀ xs name r args ty ys occ selected rt,
      acts = xs ++ .row name r args ty :: ys →
      readOccurrence (σ := siteStateSetting source) MT.ownedTy? (st.applyAll xs) r args = some occ →
      occ.op.select? (Inventory.of []) [] occ.targs occ.tys = some (selected, rt) →
      occ.op.isChecked = true → ty = MT.owned rt) : ResultsTyped st acts := by
  have formed := (edge_differ (SiteEdges.EdgeFormed.first edge.steps)
    (fun act mem => edge.batch act (List.mem_append_left _ mem)) (.refl _)).1
  have wf := initial.wf.wellFormed
  obtain ⟨u, input, cover, _⟩ := acts_on laws taken wf formed v initial.input initial.covered
  exact SiteEdges.ResultsTyped.ofRan laws wf formed (ran u input cover) (typed u input cover) checked

#print axioms SiteEdges.ResultsTyped.ofRan
#print axioms SiteEdges.ResultsTyped.ofTaken

/-- Read a newly allocated result at its producing action. Only a reused
row needs evidence about the earlier state's contents. -/
theorem rowValueAt {σ : StateSetting} {st : State σ} {acts xs ys : List (Act σ)}
    {first last : ArrivalAt σ} {prior out : SValuation → Prop} {u : SValuation}
    {name r : String} {args : List String} {ty : σ.Ty}
    (laws : StateLaws σ) (well : st.WellFormed = true) (formed : st.actsFormed acts = true)
    (taken : ActsTaken σ st acts first last prior out) (held : out u)
    (eq : acts = xs ++ .row name r args ty :: ys)
    (old : ∀ n ∈ (st.applyAll xs).nodes, ∀ zs, n.kind = .val (.row r zs) → n.ty = ty →
      ∀ h, contentIn (evalAll σ u (st.applyAll xs)) n.name = some h → typedHeld σ h n.ty = true) :
    ValueTyped ((st.applyAll xs).perform (.row name r args ty)) u name := by
  subst acts
  obtain ⟨_, _, _, right⟩ := FormsProof.taken_split xs taken
  obtain ⟨_, _, fromAct, tail⟩ := FormsProof.taken_cons right
  rw [FormsProof.actsFormed_append, Bool.and_eq_true, State.actsFormed, Bool.and_eq_true] at formed
  have wf := (Identities.acts_ok laws xs st well formed.1).2
  obtain ⟨sub, next⟩ := Identities.perform_ok laws wf formed.2.1
  obtain ⟨w, admitted, past⟩ := Identities.acts_keep laws tail next formed.2.2 u held
  let s := st.applyAll xs
  let t := s.perform (.row name r args ty)
  have parts : (s.fresh name && args.all s.readsVal && s.operandTypes r (args.map s.canon)) = true :=
    formed.2.1
  simp only [Bool.and_eq_true] at parts
  obtain ⟨n, zs, found⟩ := applyRow_found laws wf parts.1.1 r args ty
  have mem : n ∈ t.nodes := found.mem
  have called : n.name = t.canon name := found.called
  have unique := (wf_parts next).1
  intro h T content type
  change contentIn (evalAll σ u t) (t.canon name) = some h at content
  change t.tyOf (t.canon name) = some T at type
  rw [← called] at content type
  rw [tyOf_of_mem unique mem] at type
  cases type
  cases present : s.has n.name with
  | true =>
    obtain ⟨m, earlier, same⟩ := node_of_has present
    have lookup := node?_of_mem unique (sub m earlier)
    rw [same, node?_of_mem unique mem] at lookup
    have reused : n ∈ s.nodes := (Option.some.inj lookup).symm ▸ earlier
    exact old n reused zs found.kind found.type h
      ((content_sub u wf next sub n reused).symm.trans content)
  | false =>
    obtain ⟨v, batch, _, _, _, took, _, output⟩ := fromAct w admitted
    have fresh : NewNodesTaken σ s (v.supply batch) (.row name r args ty) := took.2
    have val := isVal_of_node unique mem found.kind
    exact (fresh n mem present).2 h ((output _ val).trans ((past n mem).trans content))

theorem _root_.Kernel.SiteEdges.ResultsTyped.ofReused {source : Source} {prm : RowParams} {fn : SourceFn} {members : List SoloMember} {pt : SPt}
    {st : SiteState source} {acts rest : List (Act (siteStateSetting source))}
    {first last : ArrivalAt (siteStateSetting source)} {out : SValuation → Prop}
    (laws : StateLaws (siteStateSetting source))
    (edge : SiteEdges.SiteEdge prm source fn members D pt st (acts ++ rest))
    (initial : Measured st first prior v)
    (taken : ActsTaken _ st acts first last prior out)
    (ran : ∀ u, out u → CoversUnder _ (st.applyAll acts) last u → RowsRan st acts u)
    (typed : ∀ u, out u → CoversUnder _ (st.applyAll acts) last u →
      ∀ xs name r args ty ys, acts = xs ++ .row name r args ty :: ys →
      ∀ n ∈ (st.applyAll xs).nodes, ∀ zs, n.kind = .val (.row r zs) → n.ty = ty →
      ∀ h, contentIn (evalAll (siteStateSetting source) u (st.applyAll xs)) n.name = some h → typedHeld (siteStateSetting source) h n.ty = true)
    (checked : ∀ xs name r args ty ys occ selected rt,
      acts = xs ++ .row name r args ty :: ys →
      readOccurrence (σ := siteStateSetting source) MT.ownedTy? (st.applyAll xs) r args = some occ →
      occ.op.select? (Inventory.of []) [] occ.targs occ.tys = some (selected, rt) →
      occ.op.isChecked = true → ty = MT.owned rt) : ResultsTyped st acts := by
  have formed := (edge_differ (SiteEdges.EdgeFormed.first edge.steps)
    (fun act mem => edge.batch act (List.mem_append_left _ mem)) (.refl _)).1
  refine SiteEdges.ResultsTyped.ofTaken laws edge initial taken ran ?_ checked
  intro u held cover xs name r args ty ys eq
  exact rowValueAt laws initial.wf.wellFormed formed taken held eq
    (typed u held cover xs name r args ty ys eq)

#print axioms rowValueAt
#print axioms SiteEdges.ResultsTyped.ofReused

end Kernel.MemberEntry
