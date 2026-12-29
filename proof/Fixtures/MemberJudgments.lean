import Whitefoot.SafetyProof.MemberJudgments
import Whitefoot.OpProof.JudgedDomain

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

end Probe.MemberJudgments
