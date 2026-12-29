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

theorem indexAt {act : Act (siteStateSetting src)}
    (ok : m.owesNothing prm src f c = true) (here : m.holds f.name p = true)
    (edge : (p, some st, before ++ act :: after) ∈ c.transfers (siteDerivationFor src c))
    {base : PathBase} {i : String} {front tl : SPath} (place : act.place? = some ⟨base, front ++ .index i :: tl⟩) :
    ∃ r, (st.applyAll (evaluating ((⟨base, front ++ .index i :: tl⟩ : ActPath).namesTo (front.length + 1)) before)).lengthAt
        ⟨base, front⟩ = some r ∧
      askRel ObligationProblem.derives (r.1.bindOperand "the offset" "the offset's version" i).1
        (.cmp .lt (r.1.bindOperand "the offset" "the offset's version" i).2 r.2) = [] := by
  apply DescribeProof.index_judged (front := front) (tl := tl)
  have atAct : (act, before.length) ∈ (before ++ act :: after).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp
  have h : judgeSubscripts (siteDerivationFor src c) st before ⟨base, front ++ .index i :: tl⟩ = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro fault hf
    apply noFault ok here (fault := fault)
    apply List.mem_append_left
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨_, edge, ?_⟩
    refine List.mem_flatMap.mpr ⟨_, atAct, ?_⟩
    dsimp only
    rw [place, List.take_left]
    exact List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨_, List.mem_cons_self, hf⟩, rfl⟩
  exact h

theorem sliceAt {x len ref lo hi : String} {mode : RangeMode}
    {ty : (siteStateSetting src).Ty} {extent : Term}
    (ok : m.owesNothing prm src f c = true) (here : m.holds f.name p = true)
    (edge : (p, some st, before ++ .slice x len ref mode lo hi ty extent :: after) ∈
      c.transfers (siteDerivationFor src c)) :
    judgeRange ObligationProblem.derives (st.applyAll before) "" [] (.interval mode lo hi (some ref)) = [] := by
  have clean : ∀ fault, (⟨p, fault⟩ : SiteRejection) ∉ rangeRejections c (siteDerivationFor src c) :=
    fun _ h => noFault ok here (List.mem_append_right _ h)
  unfold rangeRejections at clean
  exact noAct edge rfl clean

theorem rangeAt {x len root : String} {path : SPath} {selector : Capture}
    {ty : (siteStateSetting src).Ty} {extent : Term}
    (ok : m.owesNothing prm src f c = true) (here : m.holds f.name p = true)
    (edge : (p, some st, before ++ .formRange x len root path ty selector extent :: after) ∈
      c.transfers (siteDerivationFor src c)) :
    judgeRange ObligationProblem.derives (st.applyAll before) root path selector = [] := by
  have clean : ∀ fault, (⟨p, fault⟩ : SiteRejection) ∉ rangeRejections c (siteDerivationFor src c) :=
    fun _ h => noFault ok here (List.mem_append_right _ h)
  unfold rangeRejections at clean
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

theorem runBound {a : ArrivalAt (siteStateSetting src)} {v : SValuation} {base : PathBase}
    {es : List Place} {i : String} {z : Int} {r : State (siteStateSetting src) × Term}
    (laws : StateLaws (siteStateSetting src))
    (lengths : ∀ (n : Nat) (k : Int) (ty : (siteStateSetting src).Ty),
      (siteStateSetting src).typed (.int 64 false k) ty = true → (n : Int) ≤ k →
        typedHeld (siteStateSetting src) (.owned (.int 64 false n)) ((siteStateSetting src).int 64 false) = true)
    (wf : st.WellFormed = true) (cover : CoversUnder _ st a v) (fold : StoresFold a)
    (starts : st.startsInRun base = true) (elements : runElements st (evalAll _ v st) base = some es)
    (offset : OperandHolds _ st v i (.owned (.int 64 false z))) (len : st.lengthAt ⟨base, []⟩ = some r)
    (ask : askRel ObligationProblem.derives (r.1.bindOperand "the offset" "the offset's version" i).1
      (.cmp .lt (r.1.bindOperand "the offset" "the offset's version" i).2 r.2) = []) :
    z < es.length := by
  obtain ⟨ref, captured, e⟩ := lengthAt_run starts len
  obtain ⟨b, ks, content⟩ := runElements_captured wf captured elements
  by_cases past : (es.length : Int) ≤ z
  · have result := asked_length (op := .lt) laws (ObligationProblem.derives_sound laws) lengths wf cover fold
      content offset past (madeName_of (by decide)) (madeName_of (by decide)) e ask
    simpa [Cmp.eval] using result
  · omega

end SoloMember
end Kernel
