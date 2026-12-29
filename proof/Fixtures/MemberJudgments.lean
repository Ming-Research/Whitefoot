import Whitefoot.SafetyProof.MemberJudgments
import Whitefoot.SafetyProof.MemberIntervals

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
    (edge : (p, some st, before ++ .row name r args ty :: after) ∈ c.transfers (siteDerivationFor src c)) :
    judgeRowAct (siteStateParams src prm) ObligationProblem.derives (st.applyAll before) r args = [] :=
  SoloMember.rowAt ok here edge

/-- The prefix evaluating the actual arguments belongs to this call. -/
theorem checkedCall {info : CallInfo (siteStateSetting src)}
    (ok : m.owesNothing prm src f c = true) (here : m.holds f.name p = true)
    (call : (p, before, info) ∈ c.owedCalls)
    (lookup : (statesOf c (siteDerivationFor src c)).lookup p = some st) :
    callRejection ObligationProblem.derives (some st) before info = none :=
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
    (edge : (p, some st, before ++ a :: after) ∈ c.transfers (siteDerivationFor src c))
    (place : a.place? = some ⟨base, .index x :: tl⟩) :
    ∃ r, (st.applyAll (evaluating ((⟨base, .index x :: tl⟩ : ActPath).namesTo 1) before)).lengthAt
        ⟨base, []⟩ = some r ∧
      askRel ObligationProblem.derives (r.1.bindOperand "the offset" "the offset's version" x).1
        (.cmp .lt (r.1.bindOperand "the offset" "the offset's version" x).2 r.2) = [] :=
  SoloMember.indexAt (front := []) (base := base) (i := x) (tl := tl) ok here edge place

theorem checkedSlice {x len ref lo hi : String} {mode : RangeMode}
    {ty : (siteStateSetting src).Ty} {extent : Term}
    (ok : m.owesNothing prm src f c = true) (here : m.holds f.name p = true)
    (edge : (p, some st, before ++ .slice x len ref mode lo hi ty extent :: after) ∈
      c.transfers (siteDerivationFor src c)) :
    judgeRange ObligationProblem.derives (st.applyAll before) "" [] (.interval mode lo hi (some ref)) = [] :=
  SoloMember.sliceAt ok here edge

/-- The interval proof must start with the value at the canonical node. -/
theorem inferredInterval {σ : StateSetting} {s : State σ} {a : ArrivalAt σ} {v : SValuation}
    (laws : StateLaws σ) (wf : s.WellFormed = true) (cover : CoversUnder σ s a v) (fold : StoresFold a)
    {x : String} {t : IntTy} {z : Int} {I : Itv} (value : s.isVal (s.canon x) = true)
    (held : OperandHolds σ s v x (.owned (t.val z))) (typed : t.mem z = true)
    (read : basisInterval s x t = some I) : I.mem z = true :=
  basisInterval_mem laws wf cover fold value held typed read

end Probe.MemberJudgments
