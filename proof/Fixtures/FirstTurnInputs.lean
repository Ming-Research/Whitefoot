import Whitefoot.DescribeProof.Expressions.DescriptorCases
import Whitefoot.SitePoints
import Whitefoot.SafetyProof.FirstStop
import Whitefoot.SafetyProof.SiteSource
import Whitefoot.SafetyProof.FirstTurnInputs

namespace Kernel.MemberEntry
open CallProof

variable {R : Reader} {w : Witness R} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {permits : HostPermits} {ms : Nat → Machine SourcePt} {p : Nat} {y : StrandId} {k : MemberKey}

/-- The input field of the first turn, on the given indexing of the history. -/
example (accepted : R.Accepts src) (rows : RowPremises w src env start received)
    (formed : SitesFormed (R.code src)) (reads : R.Reads src)
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (run : RunTo (R.started src start received) env ms p)
    (starter : ∀ i, i < p → StarterPremise w src start received env (ms p) (ms (i+1)) y k)
    (kept : EntryKept w src) :
    ∀ i st g es cs q, ∀ L : MemberLaunch (R.started src start received) env ms p i st g es cs q y k,
      Layers (R.started src start received) env (R.judges src) (R.views src) ms p i y →
      SourceBatch (R.started src start received) (ms i) (ms (i+1)) st g es cs q →
      LaunchInputs w src start received run L :=
  firstTurnInputs accepted rows formed reads names run starter kept

/-- The values field starts from this launch, even when other strands have since run. -/
example (accepted : R.Accepts src) (rows : RowPremises w src env start received)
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
      LaunchInputs w src start received run L ∧ BirthValues w src start received run L :=
  firstTurnBirth accepted rows formed reads names run starter kept base past

open StateProof QuotientProof SiteEdges
variable {ctx : MemberCtx} {bound : List (String × Owned)} {D : SPt → Prop}
  {a : ArrivalAt (siteStateSetting ctx.src)} {prior : SValuation → Prop} {v : SValuation}

example (d : OperationInput ctx)
    (reads : SiteReads ctx.src ctx.prm bound) (laws : StateLaws (siteStateSetting ctx.src))
    (hf : ctx.f ∈ ctx.src.fns)
    (starts : ∀ sig, (siteStateParams ctx.src ctx.prm).entry ctx.f = some sig → sig.formed = true)
    (formed : PointsFormed (soloCode ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member]))
      (siteJudge ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member])) D)
    (edge : SiteEdges.SiteEdge ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member]) D d.point d.start
      d.acts)
    (cut : Measured d.here a prior v) : d.LocalModel v :=
  OperationInput.modelAtCut d reads laws hf starts formed edge cut

example (d : ActInput ctx)
    (reads : SiteReads ctx.src ctx.prm bound) (laws : StateLaws (siteStateSetting ctx.src))
    (hf : ctx.f ∈ ctx.src.fns)
    (starts : ∀ sig, (siteStateParams ctx.src ctx.prm).entry ctx.f = some sig → sig.formed = true)
    (formed : PointsFormed (soloCode ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member]))
      (siteJudge ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member])) D)
    (edge : SiteEdges.SiteEdge ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member]) D d.point d.start
      ((d.pre ++ d.rest) ++ d.act :: d.post))
    (cut : Measured (siteActs d.start d.pre) a prior v) : d.LocalModel v :=
  ActInput.modelAtCut d reads laws hf starts formed edge cut

open SiteSteps
variable {m b : Machine SourcePt} {row : Row SourcePt}

example (c : FirstCut w src start received env m b y k row)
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
      (∀ d : ActInput ctx, siteActs d.start d.pre = siteActs st pre → d.LocalModel z) :=
  FirstCut.modelsAfter c reads rules hf starts formed edge initial ran

example (c : FirstCut w src start received env m b y k row)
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
          UndefinedBefore _ (siteActs d.start d.pre) (val _ c d.point) d.pre d.rest d.act) :=
  FirstCut.readingsAfter c reads rules hf starts formed edge initial ran beside fn pos

open DescribeProof

example (d : RangeInput ctx) {ordinary : SiteState ctx.src} {held : SValuation → Prop}
    (beside : SiteBeside held prior ordinary d.here a)
    (laws : StateLaws (siteStateSetting ctx.src)) (pub : Published d.here.facts)
    (input : prior v) (cover : CoversUnder _ d.here a v)
    {lo hi : String} {parent : Option String} {l h : Int}
    (interval : d.act.interval? = some (lo, hi, parent))
    (lower : OperandHolds _ ordinary v lo (.owned (.int 64 false l)))
    (upper : OperandHolds _ ordinary v hi (.owned (.int 64 false h)))
    (bad : h < l ∨ ∃ ref es, parent = some ref ∧ ordinary.startsInRun (.through ref) = true ∧
      runElements ordinary (evalAll _ v ordinary) (.through ref) = some es ∧ (es.length : Int) < h) :
    d.toAct.LocalModel v ∧ SiteUndefined _ d.here v d.act :=
  d.intervalAtCut beside laws pub input cover interval lower upper bad

example (d : RangeInput ctx) {s : SiteState ctx.src} {desc : DescriptorBorrow}
    {q : KeyedPlace} {name root i : String} {path : SPath} {ty : (siteStateSetting ctx.src).Ty}
    (laws : StateLaws (siteStateSetting ctx.src)) (pub : Published s.facts)
    (cut : Measured s a prior v)
    (formed : (extentAct (siteStateSetting ctx.src) name).formedIn s = true)
    (here : d.here = s.perform (extentAct _ name))
    (act : d.act = captureAct name root path ty desc.selector i)
    (checks : DescriptorChecks desc (q, none) name root path ty i s a prior) :
    ∃ z, KeepsInputs s v z ∧ CoversUnder _ d.here a z ∧
      contentIn (evalAll _ z d.here) (name ++ " extent") = some (.owned (.int 64 false 0)) ∧
      d.toAct.LocalModel z ∧ SiteUndefined _ d.here z d.act :=
  d.descriptorAtCut laws pub cut formed here act checks

example (P : ∀ row, FirstCut w src start received env m b y k row → MemberCtx → SPt → SValuation → Prop)
    (points : ∀ row (c : FirstCut w src start received env m b y k row) s fn member,
      c.Judged s fn member → ∀ pt, ∃ z, P row c (context (R.code src) s fn member) pt z) :
    ∃ val : CutValuation w src start received env m b y k,
      ∀ row (c : FirstCut w src start received env m b y k row) s fn member,
        c.Judged s fn member → ∀ pt, P row c (context (R.code src) s fn member) pt (val row c pt) :=
  FirstCut.selectValues P points

example (P : ∀ row, FirstCut w src start received env m b y k row → MemberCtx → SPt → SValuation → Prop)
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
      OperandModels w src start received env m b y k val :=
  valuesFromCuts P points eval

example {st : SiteState ctx.src} {pre : List (Act (siteStateSetting ctx.src))}
    (free : RowFree pre) : ResultsTyped st pre :=
  SiteEdges.ResultsTyped.ofRowFree free

example (c : FirstCut w src start received env m b y k row)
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
      CoversUnder _ (st.applyAll pre) { finish with store := c.t } z :=
  c.measuredPrefix (finish := finish) reads rules hf starts formed edge initial typed taken ran results

example (c : FirstCut w src start received env m b y k row)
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
      CoversUnder _ ordinary { finish with store := c.t } z :=
  c.measuredAt (finish := finish) reads rules hf starts formed results atCut

example {u : SValuation} {source : Source} {st : SiteState source} {acts : List (Act (siteStateSetting source))}
    (laws : StateLaws (siteStateSetting source)) (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) (ran : RowsRan st acts u)
    (typed : ∀ xs name r args ty ys, acts = xs ++ .row name r args ty :: ys →
      ValueTyped ((st.applyAll xs).perform (.row name r args ty)) u name)
    (checked : ∀ xs name r args ty ys occ selected rt,
      acts = xs ++ .row name r args ty :: ys →
      readOccurrence (σ := siteStateSetting source) MT.ownedTy? (st.applyAll xs) r args = some occ →
      occ.op.select? (Inventory.of []) [] occ.targs occ.tys = some (selected, rt) →
      occ.op.isChecked = true → ty = MT.owned rt) : ResultsTyped st acts :=
  SiteEdges.ResultsTyped.ofRan laws wf formed ran typed checked

example {source : Source} {prm : RowParams} {fn : SourceFn} {members : List SoloMember} {pt : SPt}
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
      occ.op.isChecked = true → ty = MT.owned rt) : ResultsTyped st acts :=
  SiteEdges.ResultsTyped.ofTaken laws edge initial taken ran typed checked

example {σ : StateSetting} {st : State σ} {acts xs ys : List (Act σ)}
    {first last : ArrivalAt σ} {prior out : SValuation → Prop} {u : SValuation}
    {name r : String} {args : List String} {ty : σ.Ty}
    (laws : StateLaws σ) (well : st.WellFormed = true) (formed : st.actsFormed acts = true)
    (taken : ActsTaken σ st acts first last prior out) (held : out u)
    (eq : acts = xs ++ .row name r args ty :: ys)
    (old : ∀ n ∈ (st.applyAll xs).nodes, ∀ zs, n.kind = .val (.row r zs) → n.ty = ty →
      ∀ h, contentIn (evalAll σ u (st.applyAll xs)) n.name = some h → typedHeld σ h n.ty = true) :
    ValueTyped ((st.applyAll xs).perform (.row name r args ty)) u name :=
  rowValueAt laws well formed taken held eq old

example {source : Source} {prm : RowParams} {fn : SourceFn} {members : List SoloMember} {pt : SPt}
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
      occ.op.isChecked = true → ty = MT.owned rt) : ResultsTyped st acts :=
  SiteEdges.ResultsTyped.ofReused laws edge initial taken ran typed checked

end Kernel.MemberEntry
