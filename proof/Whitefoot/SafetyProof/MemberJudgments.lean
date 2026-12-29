import Whitefoot.SiteReading
import Whitefoot.DescribeProof.Operations
import Whitefoot.ObligationProblem.DerivesProof

/-! # The obligations at one point of a member [PAR-1, PAR-2]

The code and the states of its transfers retain the member's full derivation.
Only the final queries that carry no proof steps reduce to ordinary entailment.
-/

namespace Kernel

namespace MemberCtx

variable {ctx : MemberCtx} {pos : SPos} {n : Tree}

theorem noSuffix (ok : ctx.owesNothing = true) (node : (pos, n) ∈ ctx.nodes) :
    n.prod ≠ "psuffix" := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ node)).1).1
  intro e
  simp [e] at h

theorem totalCall (ok : ctx.owesNothing = true) (node : (pos, n) ∈ ctx.nodes) (call : n.prod = "call") :
    (match resolveCall ctx.prm ctx.src n with
    | .function g => (ctx.src.fnDecl? g).any fun d =>
        !(d.kids.any fun k => k.prod == "contract_block" && hasNode k.kids "requires_clause")
    | .operation row => (callTargs n.kids).isEmpty && opRowTotal [] row []
    | .construction tag fields => boolConstruction ctx.src n tag fields
    | _ => false) = true
    := by
  have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ node)).2
  cases e : resolveCall ctx.prm ctx.src n <;> simpa only [call, bne_self_eq_false, Bool.false_or, e] using h

theorem totalInfix {op : Tree} {rest : List Tree} (ok : ctx.owesNothing = true)
    (node : (pos, Tree.node "infix_tail" (op :: rest)) ∈ ctx.nodes) :
    opRowTotal [] (String.join (op.tokens.map (·.text))) [] = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ node)).1).2

end MemberCtx

namespace SoloMember

variable {src : Source} {prm : RowParams} {f : SourceFn} {m : SoloMember}
  {c : SrcCode (siteStateSetting src)} {p : SPt} {st : State (siteStateSetting src)}
  {before after : List (Act (siteStateSetting src))}

private theorem noFault (ok : m.owesNothing prm src f c = true) (here : m.holds f.name p = true)
    {fault : SiteFault} (bad : (⟨p, fault⟩ : SiteRejection) ∈
      rowRejections (siteStateParams src prm) c (siteDerivationFor src c) ++
      subscriptRejections c (siteDerivationFor src c) ++ rangeRejections c (siteDerivationFor src c)) : False := by
  have empty : m.unproved prm src f c = [] := List.isEmpty_iff.mp ok
  unfold unproved at empty
  simp only [List.append_eq_nil_iff, List.map_eq_nil_iff] at empty
  apply List.eq_nil_iff_forall_not_mem.mp empty.1.2 p
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, bad, rfl⟩, here⟩

private theorem noAct {σ : StateSetting} {code : SrcCode σ} {d : State σ → Obligation → Bool}
    {owes : Act σ → Bool} {judge : State σ → Act σ → List SiteFault}
    {s : State σ} {pre post : List (Act σ)} {a : Act σ}
    (edge : (p, some s, pre ++ a :: post) ∈ code.transfers d) (ow : owes a = true)
    (clean : ∀ fault, (⟨p, fault⟩ : SiteRejection) ∉ actRejections code d owes judge) :
    judge (s.applyAll pre) a = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro fault hf
  apply clean fault
  refine List.mem_flatMap.mpr ⟨_, edge, ?_⟩
  refine List.mem_flatMap.mpr ⟨_, DescribeProof.walkActs_mem pre s, ?_⟩
  simp only [ow, ↓reduceIte]
  exact List.mem_map.mpr ⟨_, hf, rfl⟩

theorem rowAt {name r : String} {args : List String} {ty : (siteStateSetting src).Ty}
    (ok : m.owesNothing prm src f c = true) (here : m.holds f.name p = true)
    (edge : (p, some st, before ++ .row name r args ty :: after) ∈ c.transfers (siteDerivationFor src c)) :
    judgeRowAct (siteStateParams src prm) ObligationProblem.derives (st.applyAll before) r args = [] := by
  have clean : ∀ fault, (⟨p, fault⟩ : SiteRejection) ∉
      rowRejections (siteStateParams src prm) c (siteDerivationFor src c) :=
    fun _ h => noFault ok here (List.mem_append_left _ (List.mem_append_left _ h))
  unfold rowRejections at clean
  exact noAct edge rfl clean

theorem callAt {info : CallInfo (siteStateSetting src)}
    (ok : m.owesNothing prm src f c = true) (here : m.holds f.name p = true)
    (call : (p, before, info) ∈ c.owedCalls)
    (lookup : (statesOf c (siteDerivationFor src c)).lookup p = some st) :
    callRejection ObligationProblem.derives (some st) before info = none := by
  have empty : m.unproved prm src f c = [] := List.isEmpty_iff.mp ok
  unfold unproved at empty
  simp only [List.append_eq_nil_iff, List.map_eq_nil_iff] at empty
  have localCall : callRejection (siteDerivationFor src c) (some st) before info = none := by
    cases e : callRejection (siteDerivationFor src c) (some st) before info with
    | none => rfl
    | some bad =>
      have impossible := List.eq_nil_iff_forall_not_mem.mp empty.2 (p, before, info)
      apply False.elim
      apply impossible
      refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨call, here⟩, ?_⟩
      simp only [lookup, e, Option.isSome_some]
  unfold callRejection rejectAt firstUnderived at localCall ⊢
  apply Option.map_eq_none_iff.mpr
  apply List.find?_eq_none.mpr
  intro o ho
  have h := List.find?_eq_none.mp (Option.map_eq_none_iff.mp localCall) o ho
  unfold CallInfo.owed owedAtCall invariantsOwedAtCall at ho
  rcases List.mem_append.mp ho with ho | ho <;>
    obtain ⟨⟨s, i⟩, _, rfl⟩ := List.mem_map.mp ho <;> exact h

end SoloMember
end Kernel
