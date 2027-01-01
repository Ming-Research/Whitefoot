module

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

end Kernel.MemberEntry
