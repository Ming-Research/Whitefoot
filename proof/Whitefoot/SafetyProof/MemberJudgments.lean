module

public import Whitefoot.SiteJudges
public import Whitefoot.DescribeProof.Operations
public import Whitefoot.ObligationProblem.DerivesProof

/-! # The obligations at one point of a member [PAR-1, PAR-2]

The code and the states of its transfers retain the member's full derivation.
Only the final queries that carry no proof steps reduce to ordinary entailment.
-/

@[expose] public section


namespace Kernel

namespace MemberCtx

variable {ctx : MemberCtx} {pos : SPos} {n : Tree}

/-- Membership at the chosen index ties the verdict to this source context. -/
theorem branches {ctx : MemberCtx} {table : List (Member SitePlace × Bool)}
    {loops : List CertifiedAt} {i : Nat}
    (atIndex : table[i]? = some (ctx.view, ctx.proved))
    (proved : (judgesOf ctx.prm ctx.src table loops).obligations ctx.view = .proved) :
    (SiteTypes.read ctx.src).ready ctx.f.name = true ∧
      ((SiteTypes.read ctx.src).signatures.isEmpty = true ∧ ctx.owesNothing = true ∨
       ctx.member.owesNothing ctx.prm ctx.src ctx.f
         (soloCode ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member])) = true) := by
  have yes : ctx.proved = true := by
    cases e : ctx.proved with
    | true => rfl
    | false =>
      have bad : ((table.filter fun x => !x.2).map (·.1)).contains ctx.view = true :=
        List.contains_iff_mem.mpr (List.mem_map.mpr ⟨_, List.mem_filter.mpr
          ⟨List.mem_of_getElem? atIndex, by simp [e]⟩, rfl⟩)
      change (if ((table.filter fun x => !x.2).map (·.1)).contains ctx.view then
        Derived.unproved else .proved) = .proved at proved
      rw [ite_eq_left bad] at proved
      cases proved
  simpa only [MemberCtx.proved, Bool.and_eq_true, Bool.or_eq_true] using yes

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

/-- In the syntactic branch the reader passes no type arguments to the
totality check. None of the partial families passes that check. -/
theorem totalDomain {r : String} {o : Op} (op : OpFamily.ofSpelling? r = some (.op o))
    (total : opRowTotal [] r [] = true) (ws : List Owned) : o.domainAt [] ws ≠ some false := by
  unfold opRowTotal at total
  rw [op] at total
  have h : o.totalAt [] [] = true := total
  apply domainAt_total
  cases o <;> first | rfl | exact (Bool.false_ne_true (show false = true from h)).elim

private theorem emptyWritten {d : Tree} {contract : Contract}
    (noneWritten : (d.kids.any fun k => k.prod == "contract_block" && hasNode k.kids "requires_clause") = false)
    (read : writtenContract d = some contract) : contract.requires = [] := by
  unfold writtenContract at read
  dsimp only at read
  split at read
  · split at read
    · rename_i block found
      have no := List.any_eq_false.mp noneWritten block (List.mem_of_find?_eq_some found)
      have key := List.find?_some found
      have empty : block.kids.filter (·.prod == "requires_clause") = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro k hk yes
        exact no (Bool.and_eq_true_iff.mpr ⟨key, List.any_eq_true.mpr ⟨_, hk, yes⟩⟩)
      unfold RelRead.contractBlock at read
      rw [empty] at read
      simp only [List.mapM_nil] at read
      split at read <;> cases read
      rename_i _ req _
      cases req
      rfl
    · cases read
      rfl
  · cases read

/-- Written and carried requirements have separate sources. -/
theorem noRequirements {ctx : MemberCtx} {pos : SPos} {n : Tree} {g : String}
    {info : CallInfo (siteStateSetting ctx.src)}
    (ok : ctx.owesNothing = true) (node : (pos, n) ∈ ctx.nodes) (call : n.prod = "call")
    (callee : resolveCall ctx.prm ctx.src n = .function g)
    (contract : siteContract (SiteTypes.read ctx.src) ctx.src g = some info.contract)
    (carried : entryInvariants (siteStateSetting ctx.src) info.sig = []) (args : List Term) :
    info.owed args = [] := by
  have checked := totalCall ok node call
  rw [callee] at checked
  obtain ⟨d, found, empty⟩ := (Option.any_eq_true _ _).mp checked
  have noneWritten : (d.kids.any fun k => k.prod == "contract_block" &&
      hasNode k.kids "requires_clause") = false := by simpa using empty
  unfold siteContract at contract
  rw [found] at contract
  cases read : writtenContract d with
  | none => simp [read] at contract
  | some written =>
    have hw := emptyWritten noneWritten read
    simp [read] at contract
    unfold CallInfo.owed invariantsOwedAtCall owedAtCall
    rw [carried, ← contract]
    simp [Contract.measures, hw]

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

theorem runBound {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {v : SValuation} {base : PathBase}
    {es : List Place} {i : String} {z : Int} {r : State σ × Term}
    (laws : StateLaws σ)
    (lengths : ∀ (n : Nat) (k : Int) (ty : σ.Ty),
      σ.typed (.int 64 false k) ty = true → (n : Int) ≤ k →
        typedHeld σ (.owned (.int 64 false n)) (σ.int 64 false) = true)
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

/-- A bound on a directly measured object uses the value of the measure
in the very view in which the offset is asked. This covers strict index,
page and segment bounds as well as inclusive upper endpoints. -/
theorem measuredBound {σ : StateSetting} (laws : StateLaws σ) {s : State σ}
    {fr : RelFrame σ.toRelSetting} {v : SValuation} {offset measure : Term}
    {ty lenTy : σ.Ty} {z : Int} {n : Nat} {op : Cmp}
    (model : FrameDescribed σ s fr v)
    (index : TermHolds σ fr offset (.int 64 false z) ty)
    (extent : TermHolds σ fr measure (.int 64 false n) lenTy)
    (ask : askRel ObligationProblem.derives s (.cmp op offset measure) = []) :
    op.eval z n = true :=
  asked_cmp (ObligationProblem.derives_sound laws) model index extent ask

/-- The interpretation of the caller supplies the observations of each
logical argument. The view supplies the places of its formal referents.
No membership in the runtime effect row is required of a contract read. -/
theorem requirements {info : CallInfo (siteStateSetting src)}
    (ok : m.owesNothing prm src f c = true) (here : m.holds f.name p = true)
    (call : (p, before, info) ∈ c.owedCalls)
    (lookup : (statesOf c (siteDerivationFor src c)).lookup p = some st)
    (laws : StateLaws (siteStateSetting src)) {a : ArrivalAt (siteStateSetting src)} {v : SValuation}
    (wf : (st.applyAll before).WellFormed = true) (cover : CoversUnder _ (st.applyAll before) a v)
    (fold : StoresFold a) (passed : ∀ x ∈ info.contract.params, ∀ y, info.passed x = some y →
      ∃ h, OperandHolds _ (st.applyAll before) v y h) (root : String → Root) :
    let s := st.applyAll before
    let (view, args) := callArgView s info
    ∃ bs, OperandView s view bs ∧
      (∀ t x, (t, x) ∈ args.zip info.contract.params → ∀ y, info.passed x = some y →
        ReadsValue view bs t (s.canon y)) ∧
      ∀ o ∈ info.owed args,
        let fr := viewFrame (siteStateSetting src) s view v a root bs
        let u := viewValuation s view v
        (∀ t ∈ o.rootReads, readHolds (siteStateSetting src).toRelSetting fr t = true) →
        (∀ use ∈ o.readUses, use.available (siteStateSetting src) fr) →
        (∀ use ∈ o.readUses, ∀ atEntry, use.selection = some atEntry → ∀ r ver,
          view.names.lookup use.root = some r → view.rootVer r = some ver → view.readsTarget ver = true →
          ∃ e ty, fr.lookup use.root = some e ∧ (siteStateSetting src).referent e.ty = some ty ∧
            SelectedSource _ view u (if atEntry then fr.entry else fr.now) ver e.held ty) →
        ObligationHolds (siteStateSetting src).toRelSetting fr o := by
  obtain ⟨bs, view, reads, owed⟩ := required_holds laws (ObligationProblem.derives_sound laws)
    wf cover fold info passed root (callAt ok here call lookup)
  refine ⟨bs, view, reads, ?_⟩
  intro o ho fr u reached available targets
  exact owed o ho (List.all_eq_true.mpr reached)
    ⟨view.formals cover, fun use hu => ⟨available use hu, targets use hu⟩⟩

end SoloMember
end Kernel
