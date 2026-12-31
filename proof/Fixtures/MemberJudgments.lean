import Whitefoot.SafetyProof.MemberJudgments
import Whitefoot.SafetyProof.MemberIntervals
import Whitefoot.SiteJudges

/-! # Clients of the local judgments for one overlapped member -/

namespace Probe.MemberJudgments

open Kernel

variable {src : Source} {prm : RowParams} {f : SourceFn} {m : SoloMember}
  {c : SrcCode (siteStateSetting src)} {p : SPt} {st : State (siteStateSetting src)}
  {before after : List (Act (siteStateSetting src))}

/-- The ordinary query can be used at the row. The transfer still comes
from the code's own derivation, including its earlier products. -/
theorem checkedRow {name r : String} {args : List String} {ty : (siteStateSetting src).Ty}
    (ok : m.owesNothing prm src f c = true) (here : m.holds f.name p = true)
    (edge : (p, some st, before ++ .row name r args ty :: after) ∈ siteEdges c (siteStatesOf c (siteDerivationFor src c))) :
    judgeRowAct (siteStateParams src prm) rowDerives (siteActs st before) r args = [] :=
  SoloMember.rowAt ok here edge

/-- The prefix evaluating the actual arguments belongs to this call. -/
theorem checkedCall {info : CallInfo (siteStateSetting src)}
    (ok : m.owesNothing prm src f c = true) (here : m.holds f.name p = true)
    (call : (p, before, info) ∈ c.owedCalls)
    (lookup : (siteStatesOf c (siteDerivationFor src c)).lookup p = some st) :
    callRejection rowDerives (some (siteActs st before)) [] info = none :=
  SoloMember.callAt ok here call lookup

theorem totalNode {ctx : MemberCtx} {pos : SPos} {n : Tree}
    (ok : ctx.owesNothing = true) (node : (pos, n) ∈ ctx.nodes) :
    n.prod ≠ "psuffix" :=
  MemberCtx.noSuffix ok node

private def product : Occurrence :=
  { op := .mul, tys := [.int 8 false, .int 8 false], consts := [none, none],
    ctx := { tys := [.int 8 false, .int 8 false], itvs := [some ⟨0, 2⟩, some ⟨0, 2⟩] } }

/-- Both operands have proper intervals. The first takes each endpoint
and an interior value, holding the second fixed. -/
theorem productInputs (z : Int) :
    IntervalsRead product [.int 8 false z, .int 8 false 1] ↔ 0 ≤ z ∧ z ≤ 2 := by
  constructor
  · intro h
    obtain ⟨_, _, w, hw, mem⟩ := h 0 ⟨0, 2⟩ rfl
    change some (Owned.int 8 false z) = some (.int _ _ w) at hw
    cases hw
    exact Itv.mem_iff.mp mem
  · intro hz i I h
    match i with
    | 0 =>
      cases h
      exact ⟨8, false, z, rfl, Itv.mem_iff.mpr hz⟩
    | 1 =>
      cases h
      exact ⟨8, false, 1, rfl, by decide⟩
    | _ + 2 => cases h

theorem checkedIndex {a : Act (siteStateSetting src)} {base : PathBase} {x : String} {tl : SPath}
    (ok : m.owesNothing prm src f c = true) (here : m.holds f.name p = true)
    (edge : (p, some st, before ++ a :: after) ∈ siteEdges c (siteStatesOf c (siteDerivationFor src c)))
    (place : a.place? = some ⟨base, .index x :: tl⟩) :
    ∃ r, (siteActs st (evaluating ((⟨base, .index x :: tl⟩ : ActPath).namesTo 1) before)).lengthAt
        ⟨base, []⟩ = some r ∧
      askRel rowDerives (r.1.bindOperand "the offset" "the offset's version" x).1
        (.cmp .lt (r.1.bindOperand "the offset" "the offset's version" x).2 r.2) = [] :=
  SoloMember.indexAt (front := []) (base := base) (i := x) (tl := tl) ok here edge place

theorem checkedSlice {x len ref lo hi : String} {mode : RangeMode}
    {ty : (siteStateSetting src).Ty} {extent : Term}
    (ok : m.owesNothing prm src f c = true) (here : m.holds f.name p = true)
    (edge : (p, some st, before ++ .slice x len ref mode lo hi ty extent :: after) ∈
      siteEdges c (siteStatesOf c (siteDerivationFor src c))) :
    judgeRange rowDerives (siteActs st before) "" [] (.interval mode lo hi (some ref)) = [] :=
  SoloMember.sliceAt ok here edge

/-- The interval proof must start with the value at the canonical node. -/
theorem inferredInterval {σ : StateSetting} {s : State σ} {a : ArrivalAt σ} {v : SValuation}
    (laws : StateLaws σ) (wf : s.WellFormed = true) (cover : CoversUnder σ s a v) (fold : StoresFold a)
    {x : String} {t : IntTy} {z : Int} {I : Itv}
    (held : OperandHolds σ s v x (.owned (t.val z))) (typed : t.mem z = true)
    (read : basisInterval s x t = some I) : I.mem z = true :=
  basisInterval_mem laws wf cover fold held typed read

theorem selectedProduct {r : String} {args : List String} {raw : Occurrence}
    {a : ArrivalAt (siteStateSetting src)} {v : SValuation} {t : IntTy} {x y : Int}
    (laws : StateLaws (siteStateSetting src)) (queries : QueriesRead (siteStateSetting src).toRelSetting MT.ownedTy?)
    (wf : st.WellFormed = true) (cover : CoversUnder _ st a v) (fold : StoresFold a)
    (read : readOccurrence MT.ownedTy? st r args = some raw) (mul : raw.op = .mul)
    (reading : (siteStateParams src prm).rowReading st r args =
      some (.occurrence (Inventory.of []) [] (withIntervals st args raw)))
    (valid : SoloMember.Instances (st.bindOperands args).1)
    (len : args.length = [t.val x, t.val y].length)
    (held : ∀ u w, (u, w) ∈ args.zip [t.val x, t.val y] → OperandHolds _ st v u (.owned w))
    (hx : t.mem x = true) (hy : t.mem y = true)
    (judged : judgeRowAct (siteStateParams src prm) rowDerives st r args = []) :
    Op.apply .mul raw.targs [t.val x, t.val y] = some (t.val (x * y)) := by
  have safe := SoloMember.siteOccurrence_domain laws queries wf cover fold read reading valid len held judged
  rw [mul, Op.domainAt_single rows_mul] at safe
  have prod : t.mem (x * y) = true := by
    cases h : t.mem (x * y) with
    | true => rfl
    | false =>
      apply False.elim
      apply safe
      change (int2? [t.val x, t.val y]).map (fun d => d.1.mem (d.2.1 * d.2.2)) = some false
      rw [int2?_val hx hy, Option.map_some]
      exact congrArg some h
  exact FactsExact.apply_mul _ hx hy prod

theorem runIndex {a : ArrivalAt (siteStateSetting src)} {v : SValuation} {base : PathBase}
    {es : List Place} {i : String} {z : Int} {r : State (siteStateSetting src) × Term}
    (laws : StateLaws (siteStateSetting src))
    (lengths : ∀ (n : Nat) (k : Int) (ty : (siteStateSetting src).Ty),
      (siteStateSetting src).typed (.int 64 false k) ty = true → (n : Int) ≤ k →
        typedHeld (siteStateSetting src) (.owned (.int 64 false n)) ((siteStateSetting src).int 64 false) = true)
    (wf : st.WellFormed = true) (cover : CoversUnder _ st a v) (fold : StoresFold a)
    (starts : st.startsInRun base = true) (elements : runElements st (evalAll _ v st) base = some es)
    (offset : OperandHolds _ st v i (.owned (.int 64 false z))) (len : st.lengthAt ⟨base, []⟩ = some r)
    (valid : SoloMember.Instances (r.1.bindOperand "the offset" "the offset's version" i).1)
    (ask : askRel rowDerives (r.1.bindOperand "the offset" "the offset's version" i).1
      (.cmp .lt (r.1.bindOperand "the offset" "the offset's version" i).2 r.2) = []) :
    z < es.length :=
  SoloMember.runBound laws lengths wf cover fold starts elements offset len valid ask

/-- Use the actual table and the matching judges of the same code. -/
theorem selectedMember {ctx : MemberCtx} {code : SiteCode} {i : Nat}
    (atIndex : (MemberEntry.table code)[i]? = some (ctx.view, ctx.proved))
    (proved : code.judges.obligations ctx.view = .proved) :
    (SiteTypes.read ctx.src).ready ctx.f.name = true ∧
      ((SiteTypes.read ctx.src).signatures.isEmpty = true ∧ ctx.owesNothing = true ∨
       ctx.member.owesNothing ctx.prm ctx.src ctx.f
         (soloCode ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member])) = true) :=
  MemberEntry.listedProved atIndex proved

/-- The phase and the action are both part of the transfer premise. -/
theorem wrongPhase {a : Act (siteStateSetting src)}
    (only : siteEdges c (siteStatesOf c (siteDerivationFor src c)) = [(p, some st, [a])]) :
    ({ p with phase := p.phase + 1 }, some st, [a]) ∉ siteEdges c (siteStatesOf c (siteDerivationFor src c)) := by
  rw [only]
  intro h
  have e := congrArg (fun x => x.1.phase) (List.mem_singleton.mp h)
  exact Nat.succ_ne_self _ e

theorem missingAct {a : Act (siteStateSetting src)}
    (only : siteEdges c (siteStatesOf c (siteDerivationFor src c)) = [(p, some st, [])]) :
    (p, some st, before ++ a :: after) ∉ siteEdges c (siteStatesOf c (siteDerivationFor src c)) := by
  rw [only]
  intro h
  have e := congrArg (fun x => x.2.2) (List.mem_singleton.mp h)
  simp at e

theorem wrongNode {ctx : MemberCtx} {pos : SPos} {n : Tree} (ok : ctx.owesNothing = true)
    (suffix : n.prod = "psuffix") : (pos, n) ∉ ctx.nodes :=
  fun node => totalNode ok node suffix

theorem extentMismatch {v : SValuation} {base : PathBase}
    {es other : List Place} (different : es.length ≠ other.length)
    (actual : runElements st (evalAll _ v st) base = some es) :
    runElements st (evalAll _ v st) base ≠ some other := by
  intro h
  exact different (congrArg List.length (Option.some.inj (actual.symm.trans h)))

/-- A concrete total row reached by spelling and evaluated at typed inputs. -/
theorem totalSum :
    Op.apply .addWrap [] [.int 8 false 255, .int 8 false 1] = some (.int 8 false 0) := by
  have safe := MemberCtx.totalDomain (r := Op.addWrap.spelling) (o := .addWrap)
    (by decide +kernel) (by decide +kernel) [.int 8 false 255, .int 8 false 1]
  have typed : OperandsTyped (Inventory.of []) [.int 8 false, .int 8 false]
      [.int 8 false 255, .int 8 false 1] := by
    refine ⟨rfl, ?_⟩
    intro p hp
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact HasType.int _ _ _ (by decide)
  exact (selectedValue (row := rowAddWrap) (rt := .int 8 false)
    (d := ((IntTy.u8, 255, 1) : IntTy × Int × Int)) rfl typed rfl rfl safe).1

theorem directSlot {σ : StateSetting} (laws : StateLaws σ) {view : State σ}
    {base len : Term} {ty : σ.Ty} {z n : Int} {obj : Owned} {i : String}
    (input : SoloMember.MeasuredInput view base ty obj i z)
    (measure : σ.measure ty "len" obj = some n)
    (kind : fixedLen σ ty base = some len ∨ len = .measure base "len")
    (valid : SoloMember.Instances (view.bindOperand "the offset" "the offset's version" i).1)
    (ask : askRel rowDerives (view.bindOperand "the offset" "the offset's version" i).1
      (.cmp .lt (view.bindOperand "the offset" "the offset's version" i).2 len) = []) : z < n := by
  have h := SoloMember.measuredBound laws (op := .lt) (x := "the offset") (ver := "the offset's version")
    input measure (madeName_of (by decide)) (madeName_of (by decide)) (kind.imp_left fun e => ⟨rfl,e⟩) valid ask
  simpa [Cmp.eval] using h

/-- A declaration with no written requirement can still have ensures.
The signature is used to check carried requirements independently. -/
theorem syntacticCall {ctx : MemberCtx} {pos : SPos} {n : Tree} {g : String}
    {info : CallInfo (siteStateSetting ctx.src)}
    (ok : ctx.owesNothing = true) (node : (pos, n) ∈ ctx.nodes) (call : n.prod = "call")
    (callee : resolveCall ctx.prm ctx.src n = .function g)
    (contract : siteContract (SiteTypes.read ctx.src) ctx.src g = some info.contract)
    (carried : entryInvariants (siteStateSetting ctx.src) info.sig = []) (args : List Term) :
    info.owed args = [] :=
  MemberCtx.noRequirements ok node call callee contract carried args

theorem corners :
    rowMul.route .mul product.ctx = .corners true ∧
    judgeOp17 (Inventory.of []) [] (fun _ => .unproved) false product = .accept :=
  ⟨rfl, rfl⟩

theorem constantProduct :
    let occ := { product with
      consts := [some (.int 8 false 1), some (.int 8 false 2)]
      ctx := { product.ctx with itvs := [some ⟨1, 1⟩, some ⟨2, 2⟩] } }
    constDomain rowMul occ = some true ∧
      judgeOp17 (Inventory.of []) [] (fun _ => .unproved) false occ = .accept :=
  ⟨rfl, rfl⟩

/-- The slice query is made after its own prefix. Its length is taken
from the reference in that interpretation. -/
theorem sliceEndpoints {x len ref lo hi : String} {mode : RangeMode}
    {ty : (siteStateSetting src).Ty} {extent : Term}
    (ok : m.owesNothing prm src f c = true) (here : m.holds f.name p = true)
    (edge : (p, some st, before ++ .slice x len ref mode lo hi ty extent :: after) ∈
      siteEdges c (siteStatesOf c (siteDerivationFor src c)))
    (laws : StateLaws (siteStateSetting src))
    (lengths : ∀ (n : Nat) (k : Int) (t : (siteStateSetting src).Ty),
      (siteStateSetting src).typed (.int 64 false k) t = true → (n : Int) ≤ k →
        typedHeld (siteStateSetting src) (.owned (.int 64 false n)) ((siteStateSetting src).int 64 false) = true)
    {a : ArrivalAt (siteStateSetting src)} {v : SValuation} {l h : Int} {es : List Place}
    (wf : (siteActs st before).WellFormed = true) (cover : CoversUnder _ (siteActs st before) a v)
    (fold : StoresFold a)
    (lower : OperandHolds _ (siteActs st before) v lo (.owned (.int 64 false l)))
    (upper : OperandHolds _ (siteActs st before) v hi (.owned (.int 64 false h)))
    (ends : SoloMember.Instances ((((siteActs st before).bindOperand "the lower endpoint" "the lower endpoint's version" lo).1.bindOperand
      "the upper endpoint" "the upper endpoint's version" hi).1))
    (valid : ∀ r, (siteActs st before).lengthAt ⟨.through ref, []⟩ = some r →
      SoloMember.Instances (r.1.bindOperand "the upper endpoint" "the upper endpoint's version" hi).1)
    (starts : (siteActs st before).startsInRun (.through ref) = true)
    (elements : runElements (siteActs st before) (evalAll _ v (siteActs st before)) (.through ref) = some es) :
    l ≤ h ∧ h ≤ es.length := by
  obtain ⟨_, sound, judged⟩ := SoloMember.sliceJudged laws ends valid (checkedSlice ok here edge)
  obtain ⟨order, bound⟩ := DescribeProof.range_judged laws sound
    lengths wf cover fold judged lower upper
  exact ⟨order, bound ref es rfl starts elements⟩

/-- The obligation can observe a parameter that the effect row omits.
The logical argument frame must still supply its selected source. -/
theorem contractObservation {info : CallInfo (siteStateSetting src)}
    (ok : m.owesNothing prm src f c = true) (here : m.holds f.name p = true)
    (call : (p, before, info) ∈ c.owedCalls)
    (lookup : (siteStatesOf c (siteDerivationFor src c)).lookup p = some st)
    (laws : StateLaws (siteStateSetting src)) {a : ArrivalAt (siteStateSetting src)} {v : SValuation}
    (wf : (siteActs st before).WellFormed = true) (cover : CoversUnder _ (siteActs st before) a v)
    (valid : SoloMember.Instances (callArgView (siteActs st before) info).1)
    (fold : StoresFold a) (passed : ∀ x ∈ info.contract.params, ∀ y, info.passed x = some y →
      ∃ h, OperandHolds _ (siteActs st before) v y h) (root : String → Root) :
    let s := siteActs st before
    let (view, args) := callArgView s info
    ∃ bs, OperandView s view bs ∧ ∀ o ∈ info.owed args,
      let fr := viewFrame (siteStateSetting src) s view v a root bs
      frameReads (siteStateSetting src) fr o.rootReads = true →
      FrameSources _ view (viewValuation s view v) fr o.readUses →
      ObligationHolds (siteStateSetting src).toRelSetting fr o := by
  obtain ⟨bs, view, _, obligations⟩ := SoloMember.requirements ok here call lookup laws valid wf cover fold passed root
  refine ⟨bs, view, ?_⟩
  intro o ho fr reads sources
  exact obligations o ho (List.all_eq_true.mp reads) (fun u hu => (sources.2 u hu).1)
    (fun u hu => (sources.2 u hu).2)

end Probe.MemberJudgments

#print axioms Kernel.MemberEntry.listedProved
#print axioms Kernel.MemberCtx.noRequirements
#print axioms Kernel.MemberCtx.totalDomain
#print axioms Kernel.SoloMember.rowAt
#print axioms Kernel.SoloMember.indexAt
#print axioms Kernel.SoloMember.rangeAt
#print axioms Kernel.SoloMember.sliceAt
#print axioms Kernel.SoloMember.runBound
#print axioms Kernel.SoloMember.measuredBound
#print axioms Kernel.SoloMember.requirements
#print axioms Kernel.SoloMember.siteOccurrence_domain
#print axioms Kernel.selectedValue
