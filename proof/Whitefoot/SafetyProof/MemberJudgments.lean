module

import all Init.Data.String.Defs
public import Whitefoot.SafetyProof.FirstJudgments
public import Whitefoot.SafetyProof.LaunchValues
public import Whitefoot.LaunchSteps
public import Whitefoot.OpStatements
public import Whitefoot.DescribeProof.Formed.Order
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

private theorem trim {α : Type} (want : α → Bool) (pre post : List α) {x : α} (yes : want x = true) :
    ∃ rest, ((pre ++ x :: post).reverse.dropWhile (fun a => !want a)).reverse = pre ++ x :: rest := by
  suffices ∀ ys : List α, ∃ rest,
      ((ys ++ x :: pre.reverse).dropWhile (fun a => !want a)).reverse = pre ++ x :: rest by
    simpa only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append] using
      this post.reverse
  intro ys
  induction ys with
  | nil => exact ⟨[], by simp [yes]⟩
  | cons y ys ih =>
    cases h : want y with
    | false => simpa [h] using ih
    | true => exact ⟨ys.reverse ++ [y], by simp [h, List.append_assoc]⟩

private theorem inputAt {a : Act (siteStateSetting src)}
    {want : Act (siteStateSetting src) → Bool} (yes : want a = true) :
    ((siteActs st before, a), before.length) ∈
      (siteInputsFor st (before ++ a :: after) want).zipIdx := by
  unfold siteInputsFor
  obtain ⟨rest, eq⟩ := trim want before after yes
  rw [eq, List.mem_zipIdx_iff_getElem?]
  clear eq
  induction before generalizing st with
  | nil => cases rest <;> rfl
  | cons b bs ih =>
    cases bs with
    | nil => exact ih (st := siteAct st b)
    | cons d ds => exact ih (st := siteAct st b)

/-- An edge without a fault has none at any of its operations. -/
theorem rowFaultsAt {sp : SourceStateParams (siteStateSetting src)}
    {derives : SiteState src → Obligation → Bool} {name r : String} {args : List String}
    {ty : (siteStateSetting src).Ty}
    (clean : siteFaults sp derives (some st) (before ++ .row name r args ty :: after) = []) :
    siteRowFaults sp derives (siteActs st before) r args = [] := by
  unfold siteFaults at clean
  have h := List.flatMap_eq_nil_iff.mp clean _
    (inputAt (before := before) (a := .row name r args ty) rfl)
  exact (List.append_eq_nil_iff.mp h).2

theorem rowAt {name r : String} {args : List String} {ty : (siteStateSetting src).Ty}
    (ok : m.owesNothing prm src f c = true) (here : m.holds f.name p = true)
    (edge : (p, some st, before ++ .row name r args ty :: after) ∈ siteEdges c (siteStatesOf c (siteDerivationFor src c))) :
    judgeRowAct (siteStateParams src prm) rowDerives (siteActs st before) r args = [] := by
  have h := MemberEntry.cleanRow ok here edge (here := siteActs st before) (r := r) (args := args)
    ⟨name, ty, before.length, inputAt rfl⟩
  unfold judgeRowAct at h ⊢
  exact h

/-- Nor at a subscript or a payload step of a place its acts use. -/
private theorem stepsAt {act : Act (siteStateSetting src)} {sp : SourceStateParams (siteStateSetting src)}
    {derives : SiteState src → Obligation → Bool} {p : ActPath}
    (clean : siteFaults sp derives (some st) (before ++ act :: after) = []) (place : act.place? = some p)
    (owes : siteOwes act = true) :
    judgeSubscriptsWith derives siteActs st before p = [] ∧ judgePayloadsWith derives siteActs st before p = [] := by
  unfold siteFaults at clean
  have h := List.flatMap_eq_nil_iff.mp clean _ (inputAt (before := before) (a := act) owes)
  have left := (List.append_eq_nil_iff.mp h).1
  rw [place, List.take_left] at left
  exact List.append_eq_nil_iff.mp (by
    simpa only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil] using left)

/-- Nor at any subscript of a place its acts use: the offset is below the length, asked where
the base and the offset have been evaluated. -/
theorem indexFaultsAt {act : Act (siteStateSetting src)} {sp : SourceStateParams (siteStateSetting src)}
    (clean : siteFaults sp (siteDerivationFor src c) (some st) (before ++ act :: after) = [])
    {base : PathBase} {i : String} {front tl : SPath} (place : act.place? = some ⟨base, front ++ .index i :: tl⟩) :
    ∃ r, (siteActs st (evaluating ((⟨base, front ++ .index i :: tl⟩ : ActPath).namesTo (front.length + 1)) before)).lengthAt
        ⟨base, front⟩ = some r ∧
      askRel rowDerives (r.1.bindOperand "the offset" "the offset's version" i).1
        (.cmp .lt (r.1.bindOperand "the offset" "the offset's version" i).2 r.2) = [] := by
  have sub : (SPath.subscripts (front ++ .index i :: tl)).isEmpty = false :=
    List.isEmpty_eq_false_iff.2 (by simp [SPath.subscripts, List.filterMap_append])
  have j := (stepsAt clean place (by
    simp only [siteOwes, place, Option.any_some, sub, Bool.not_false, Bool.true_or, Bool.or_true])).1
  obtain ⟨r, len, ask⟩ := DescribeProof.index_judged (front := front) (tl := tl) j
  exact ⟨r, len, ask⟩

/-- Nor at any payload step: the enum before it holds the variant, asked where the enum has
been evaluated. -/
theorem payloadFaultsAt {act : Act (siteStateSetting src)} {sp : SourceStateParams (siteStateSetting src)}
    (clean : siteFaults sp (siteDerivationFor src c) (some st) (before ++ act :: after) = [])
    {base : PathBase} {variant g : String} {front tl : SPath}
    (place : act.place? = some ⟨base, front ++ .payload variant g :: tl⟩) :
    ∃ view enum ty, (siteActs st
        ((⟨base, front ++ .payload variant g :: tl⟩ : ActPath).settled front.length before)).bindPlace
        ⟨base, front⟩ = some (view, enum, ty) ∧ askRel rowDerives view (.isV enum false variant) = [] := by
  have sub : (front ++ .payload variant g :: tl).any SStep.ofPayload = true := by
    simp [SStep.ofPayload]
  have j := (stepsAt clean place (by simp only [siteOwes, place, Option.any_some, sub, Bool.or_true])).2
  obtain ⟨view, enum, ty, bound, asked⟩ := DescribeProof.payload_judged j
  exact ⟨view, enum, ty, bound, asked⟩

theorem indexAt {act : Act (siteStateSetting src)}
    (ok : m.owesNothing prm src f c = true) (here : m.holds f.name p = true)
    (edge : (p, some st, before ++ act :: after) ∈ siteEdges c (siteStatesOf c (siteDerivationFor src c)))
    {base : PathBase} {i : String} {front tl : SPath} (place : act.place? = some ⟨base, front ++ .index i :: tl⟩) :
    ∃ r, (siteActs st (evaluating ((⟨base, front ++ .index i :: tl⟩ : ActPath).namesTo (front.length + 1)) before)).lengthAt
        ⟨base, front⟩ = some r ∧
      askRel rowDerives (r.1.bindOperand "the offset" "the offset's version" i).1
        (.cmp .lt (r.1.bindOperand "the offset" "the offset's version" i).2 r.2) = [] :=
  indexFaultsAt (MemberEntry.cleanEdge ok here edge) place

theorem sliceAt {x len ref lo hi : String} {mode : RangeMode}
    {ty : (siteStateSetting src).Ty} {extent : Term}
    (ok : m.owesNothing prm src f c = true) (here : m.holds f.name p = true)
    (edge : (p, some st, before ++ .slice x len ref mode lo hi ty extent :: after) ∈
      siteEdges c (siteStatesOf c (siteDerivationFor src c))) :
    judgeRange rowDerives (siteActs st before) "" [] (.interval mode lo hi (some ref)) = [] := by
  have clean := MemberEntry.cleanEdge ok here edge
  unfold siteFaults at clean
  have h := List.flatMap_eq_nil_iff.mp clean _
    (inputAt (before := before) (a := .slice x len ref mode lo hi ty extent) rfl)
  exact (List.append_eq_nil_iff.mp h).2

theorem rangeAt {x len root : String} {path : SPath} {selector : Capture}
    {ty : (siteStateSetting src).Ty} {extent : Term}
    (ok : m.owesNothing prm src f c = true) (here : m.holds f.name p = true)
    (edge : (p, some st, before ++ .formRange x len root path ty selector extent :: after) ∈
      siteEdges c (siteStatesOf c (siteDerivationFor src c))) :
    judgeRange rowDerives (siteActs st before) root path selector = [] := by
  have clean := MemberEntry.cleanEdge ok here edge
  unfold siteFaults at clean
  have h := List.flatMap_eq_nil_iff.mp clean _
    (inputAt (before := before) (a := .formRange x len root path ty selector extent) rfl)
  cases selector <;> exact (List.append_eq_nil_iff.mp h).2

theorem callAt {info : CallInfo (siteStateSetting src)}
    (ok : m.owesNothing prm src f c = true) (here : m.holds f.name p = true)
    (call : (p, before, info) ∈ c.owedCalls)
    (lookup : (siteStatesOf c (siteDerivationFor src c)).lookup p = some st) :
    callRejection rowDerives (some (siteActs st before)) [] info = none := by
  have empty : m.unproved prm src f c = [] := List.isEmpty_iff.mp ok
  unfold unproved at empty
  simp only [List.append_eq_nil_iff, List.map_eq_nil_iff] at empty
  have localCall : callRejection (siteDerivationFor src c) (some (siteActs st before)) [] info = none := by
    cases e : callRejection (siteDerivationFor src c) (some (siteActs st before)) [] info with
    | none => rfl
    | some bad =>
      have impossible := List.eq_nil_iff_forall_not_mem.mp empty.2 (p, before, info)
      apply False.elim
      apply impossible
      refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨call, here⟩, ?_⟩
      simp only [lookup, Option.map_some, e, Option.isSome_some]
  unfold callRejection rejectAt firstUnderived at localCall ⊢
  apply Option.map_eq_none_iff.mpr
  apply List.find?_eq_none.mpr
  intro o ho
  have h := List.find?_eq_none.mp (Option.map_eq_none_iff.mp localCall) o ho
  unfold CallInfo.owed owedAtCall invariantsOwedAtCall at ho
  rcases List.mem_append.mp ho with ho | ho <;>
    obtain ⟨⟨s, i⟩, _, rfl⟩ := List.mem_map.mp ho <;> exact h

/-- The interpretation at a query must cover the quotient instances it
selects. The unchanged state needs no further evidence. -/
def Instances {σ : StateSetting} (s : State σ) : Prop :=
  ∀ o t, rowProblem s o = some t → t ≠ s → ∀ fr v, ModelsUnder σ s fr v →
    FactsHold σ t v fr.entry fr.now fr.history

theorem Instances.ofPlain {σ : StateSetting} {s : State σ}
    (plain : ∀ f ∈ s.facts, rowFamily f = none) : Instances s := by
  have empty : (s.facts.filterMap fun f => (rowFamily f).map (f, ·)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨f,mem,eq⟩ := List.mem_filterMap.mp hx
    simp [plain f mem] at eq
  intro o t selected diff
  simp [rowProblem, empty] at selected
  exact (diff selected.symm).elim

/-- Restrict the callback in the proof to interpreted views. Its value on
those views is exactly the one used by the judgment. -/
theorem atViews {σ : StateSetting} (laws : StateLaws σ) :
    ∃ d, DerivesSound σ d ∧ ∀ s, Instances s → d s = rowDerives s := by
  classical
  refine ⟨fun s => if Instances s then rowDerives s else fun _ => false, ?_, fun _ hs => ite_eq_left hs⟩
  intro s o fr v yes model reads sources constants
  by_cases valid : Instances s
  · simp only [valid, ↓reduceIte] at yes
    unfold rowDerives at yes
    obtain ⟨t, selected, proof⟩ := (Option.any_eq_true _ _).mp yes
    by_cases same : t = s
    · subst t
      exact ObligationProblem.derives_sound laws s o fr v proof model reads sources constants
    have facts := valid o t selected same fr v model
    obtain ⟨fs, rfl⟩ := QuotientProof.selected_facts selected
    obtain ⟨choices, bound, names, typed, roots, agree, _⟩ := model
    exact ObligationProblem.derives_sound laws { s with facts := fs } o fr v proof
      ⟨choices, bound, names, typed, roots, agree, facts⟩ reads
      (QuotientProof.sources_facts fs sources) constants
  · simp [valid] at yes

theorem siteOccurrence_domain {st : SiteState src} {a : ArrivalAt (siteStateSetting src)} {v : SValuation}
    {r : String} {args : List String} {raw : Occurrence} {ws : List Owned}
    (laws : StateLaws (siteStateSetting src)) (queries : QueriesRead (siteStateSetting src).toRelSetting MT.ownedTy?)
    (wf : st.WellFormed = true) (cover : CoversUnder _ st a v) (fold : StoresFold a)
    (read : readOccurrence MT.ownedTy? st r args = some raw)
    (reading : (siteStateParams src prm).rowReading st r args =
      some (.occurrence (Inventory.of []) [] (withIntervals st args raw)))
    (valid : Instances (st.bindOperands args).1)
    (len : args.length = ws.length)
    (held : ∀ u w, (u, w) ∈ args.zip ws → OperandHolds _ st v u (.owned w))
    (judged : judgeRowAct (siteStateParams src prm) rowDerives st r args = []) :
    raw.op.domainAt raw.targs ws ≠ some false := by
  obtain ⟨d, sound, eq⟩ := atViews laws
  refine intervalOccurrence_domain laws ?_ queries wf cover fold read reading len held sound ?_
  · intro t b sign w shape typed
    cases ownedTy_some shape
    exact ChapterInput.typed_integer (I := siteInput src) typed
  · simp only [judgeRowAct, eq _ valid] at judged ⊢
    exact judged

theorem sliceJudged {σ : StateSetting} {s : State σ} {lo hi ref : String} {mode : RangeMode}
    (laws : StateLaws σ)
    (ends : Instances (((s.bindOperand "the lower endpoint" "the lower endpoint's version" lo).1.bindOperand
      "the upper endpoint" "the upper endpoint's version" hi).1))
    (upper : ∀ r, s.lengthAt ⟨.through ref, []⟩ = some r →
      Instances (r.1.bindOperand "the upper endpoint" "the upper endpoint's version" hi).1)
    (ok : judgeRange rowDerives s "" [] (.interval mode lo hi (some ref)) = []) :
    ∃ d, DerivesSound σ d ∧ judgeRange d s "" [] (.interval mode lo hi (some ref)) = [] := by
  obtain ⟨d, sound, same⟩ := atViews laws
  refine ⟨d, sound, ?_⟩
  cases h : s.lengthAt ⟨.through ref, []⟩ with
  | none => simp [judgeRange, h] at ok
  | some r =>
    simp only [judgeRange, h, askRel, same _ ends, same _ (upper r h)]
    simpa only [judgeRange, h, askRel] using ok

theorem runBound {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {v : SValuation} {base : PathBase}
    {es : List Place} {i : String} {z : Int} {r : State σ × Term}
    (laws : StateLaws σ)
    (lengths : ∀ (n : Nat) (k : Int) (ty : σ.Ty),
      σ.typed (.int 64 false k) ty = true → (n : Int) ≤ k →
        typedHeld σ (.owned (.int 64 false n)) (σ.int 64 false) = true)
    (wf : st.WellFormed = true) (cover : CoversUnder _ st a v) (fold : StoresFold a)
    (starts : st.startsInRun base = true) (elements : runElements st (evalAll _ v st) base = some es)
    (offset : OperandHolds _ st v i (.owned (.int 64 false z))) (len : st.lengthAt ⟨base, []⟩ = some r)
    (valid : Instances (r.1.bindOperand "the offset" "the offset's version" i).1)
    (ask : askRel rowDerives (r.1.bindOperand "the offset" "the offset's version" i).1
      (.cmp .lt (r.1.bindOperand "the offset" "the offset's version" i).2 r.2) = []) :
    z < es.length := by
  obtain ⟨ref, captured, e⟩ := lengthAt_run starts len
  obtain ⟨b, ks, content⟩ := runElements_captured wf captured elements
  by_cases past : (es.length : Int) ≤ z
  · obtain ⟨d, sound, same⟩ := atViews laws
    unfold askRel at ask
    rw [← same _ valid] at ask
    have result := asked_length (op := .lt) laws sound lengths wf cover fold
      content offset past (madeName_of (by decide)) (madeName_of (by decide)) e ask
    simpa [Cmp.eval] using result
  · omega

/-- The base read at a selector and its offset have values in the same
arrival. The selector supplies the binding of that base to this view. -/
def MeasuredInput {σ : StateSetting} (view : State σ) (base : Term) (ty : σ.Ty)
    (obj : Owned) (i : String) (z : Int) : Prop :=
  ∃ (s : State σ) (a : ArrivalAt σ) (v : SValuation) (y : String),
    s.bindOperand "the base" "the base's version" y = (view, base) ∧
    s.WellFormed = true ∧ CoversUnder σ s a v ∧ StoresFold a ∧
    contentIn (evalAll σ v s) (s.canon y) = some (.owned obj) ∧
    s.tyOf (s.canon y) = some ty ∧ σ.typed obj ty = true ∧
    (∀ b sign k, obj ≠ .int b sign k) ∧ OperandHolds σ s v i (.owned (.int 64 false z))

variable {σ : StateSetting} {s view : State σ} {root i : String} {path : SPath}
  {z n : Int} {obj : Owned} {ty : σ.Ty} {term base : Term}

theorem measuredBound (laws : StateLaws σ) {x ver m : String} {op : Cmp}
    (input : MeasuredInput view base ty obj i z) (measure : σ.measure ty m obj = some n)
    (made : MadeName x) (made' : MadeName ver)
    (kind : m = "len" ∧ fixedLen σ ty base = some term ∨ term = .measure base m)
    (valid : Instances (view.bindOperand x ver i).1)
    (ask : askRel rowDerives (view.bindOperand x ver i).1
      (.cmp op (view.bindOperand x ver i).2 term) = []) :
    op.eval z n = true := by
  obtain ⟨st,a,v,y,eq,wf,cov,fold,content,type,typed,noInt,offset⟩ := input
  obtain ⟨d, sound, same⟩ := atViews laws
  apply FormsProof.asked_measure_bound laws sound wf cov fold content type typed noInt offset
    measure made made' (len := term)
  · rw [eq]
    exact kind
  · rw [eq]
    unfold askRel at ask ⊢
    rw [same _ valid]
    exact ask

theorem directUpper {lo : String} {mode : RangeMode} (laws : StateLaws σ)
    (ok : judgeRange rowDerives s root path (.interval mode lo i none) = [])
    (len : s.lengthAt ⟨.root root, path⟩ = some (view, term))
    (measure : σ.measure ty "len" obj = some n)
    (input : MeasuredInput view base ty obj i z)
    (kind : fixedLen σ ty base = some term ∨ term = .measure base "len")
    (valid : Instances (view.bindOperand "the upper endpoint" "the upper endpoint's version" i).1) : z ≤ n := by
  simp only [judgeRange, len, List.append_eq_nil_iff] at ok
  have h := measuredBound laws (op := .le) (x := "the upper endpoint") (ver := "the upper endpoint's version")
    input measure (madeName_of (by decide)) (madeName_of (by decide)) (kind.imp_left fun e => ⟨rfl,e⟩) valid ok.2
  simpa [Cmp.eval] using h

theorem pageBelow (laws : StateLaws σ) (ok : judgeRange rowDerives s root path (.page i) = [])
    (read : s.bindMeasured ⟨.root root, path⟩ MeasureCell.pageCount.name = some (view, base, ty))
    (measure : σ.measure ty MeasureCell.pageCount.name obj = some n)
    (input : MeasuredInput view base ty obj i z)
    (valid : Instances (view.bindOperand "the page" "the page's version" i).1) : z < n := by
  rw [judgeRange, read] at ok
  dsimp only at ok
  split at ok
  · have h := measuredBound laws (op := .lt) (x := "the page") (ver := "the page's version")
      input measure (madeName_of (by decide)) (madeName_of (by decide)) (.inr rfl) valid ok
    simpa [Cmp.eval] using h
  · cases ok

theorem segmentBelow (laws : StateLaws σ) (ok : judgeRange rowDerives s root path (.segment i) = [])
    (len : s.lengthAt ⟨.root root, path⟩ = some (view, term))
    (measure : σ.measure ty "len" obj = some n)
    (input : MeasuredInput view base ty obj i z)
    (kind : fixedLen σ ty base = some term ∨ term = .measure base "len")
    (valid : Instances (view.bindOperand "the segment" "the segment's version" i).1) : z < n := by
  rw [judgeRange, len] at ok
  have h := measuredBound laws (op := .lt) (x := "the segment") (ver := "the segment's version")
    input measure (madeName_of (by decide)) (madeName_of (by decide)) (kind.imp_left fun e => ⟨rfl,e⟩) valid ok
  simpa [Cmp.eval] using h

/-- The interpretation of the caller supplies the observations of each
logical argument. The view supplies the places of its formal referents.
No membership in the runtime effect row is required of a contract read. -/
theorem requirements {info : CallInfo (siteStateSetting src)}
    (ok : m.owesNothing prm src f c = true) (here : m.holds f.name p = true)
    (call : (p, before, info) ∈ c.owedCalls)
    (lookup : (siteStatesOf c (siteDerivationFor src c)).lookup p = some st)
    (laws : StateLaws (siteStateSetting src)) {a : ArrivalAt (siteStateSetting src)} {v : SValuation}
    (valid : Instances (callArgView (siteActs st before) info).1)
    (wf : (siteActs st before).WellFormed = true) (cover : CoversUnder _ (siteActs st before) a v)
    (fold : StoresFold a) (passed : ∀ x ∈ info.contract.params, ∀ y, info.passed x = some y →
      ∃ h, OperandHolds _ (siteActs st before) v y h) (root : String → Root) :
    let s := siteActs st before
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
  obtain ⟨d, sound, same⟩ := atViews laws
  have judged : rejectAt (stateDerivation _ d) (callArgView (siteActs st before) info).1 info.site
      (info.owed (callArgView (siteActs st before) info).2) = none := by
    simp only [rejectAt, firstUnderived, stateDerivation, same _ valid]
    exact callAt ok here call lookup
  obtain ⟨bs, view, reads, owed⟩ := required_holds laws sound wf cover fold info passed root judged
  refine ⟨bs, view, reads, ?_⟩
  intro o ho fr u reached available targets
  exact owed o ho (List.all_eq_true.mpr reached)
    ⟨view.formals cover, fun use hu => ⟨available use hu, targets use hu⟩⟩

end SoloMember

/-- The typed selection and the decoder identify the same row. Its domain
then suffices for execution and the result has the selected type. -/
theorem selectedValue {own : List (String × Decl)} {o : Op} {targs tys : List Ty}
    {row : ScalarRow} {rt : Ty} {ws : List Owned} {d : row.In}
    (sel : o.select? (Inventory.of own) [] targs tys = some (row, rt))
    (typed : OperandsTyped (Inventory.of own) tys ws)
    (picked : o.rows.find? (fun r => (r.decode o targs ws).isSome) = some row)
    (decode : row.decode o targs ws = some d)
    (safe : o.domainAt targs ws ≠ some false) :
    o.apply targs ws = some (row.value o d) ∧ HasType (Inventory.of own) rt (row.value o d) := by
  have admitted : row.domain o d = true := by
    unfold Op.domainAt at safe
    rw [picked] at safe
    cases h : row.domain o d with
    | true => rfl
    | false =>
      apply False.elim
      apply safe
      change row.domainAt o targs ws = some false
      rw [ScalarRow.domainAt, decode, Option.map_some, h]
  have eval := ((rowsDefinedOnDomain row (Op.select?_some sel).1 o targs ws).1 d decode).1 admitted
  refine ⟨?_, resultsInResultType own o targs tys row rt ws _ sel typed eval⟩
  unfold Op.apply
  rw [picked]
  exact eval

end Kernel

namespace Kernel.MemberEntry
open CallProof ReadProgram

structure BirthJudgment (r : Parallel) (pt : SourcePt) (k : Nat)
    (s : SourceSite) (f : SourceFn) (m : SoloMember) : Prop where
  indexed : Indexed r.code pt s k f m
  ready : (SiteTypes.read r.code.base.source).ready f.name = true
  judged : (SiteTypes.read r.code.base.source).signatures.isEmpty = true ∧
      (context r.code s f m).owesNothing = true ∨
    m.owesNothing r.code.base.params r.code.base.source f
      (soloCode r.code.base.params r.code.base.source f (s.outer ++ [m])) = true

theorem atBirth {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Entries} {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    {w : Witness R} {run : RunTo (R.started src start received) env ms p}
    {L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k}
    (values : BirthValues w src start received run L)
    {given : ReadProgram.Given} {r : Parallel} (read : readParallel given src = .ok r) (complete : r.unread = [])
    (same : (R.started src start received).code = r.code)
    (agreement : (R.views src g.point).permits (R.judges src) = (r.views g.point).permits r.judges) :
    ∃ s f m, BirthJudgment r g.point k.index s f m := by
  have permission := values.permitted
  rw [agreement] at permission
  obtain ⟨s,f,m,idx,_,ready,branch⟩ := ReadProgram.atLaunch read complete same L permission
  exact ⟨s,f,m,idx,ready,branch⟩

namespace BirthJudgment

variable {given : ReadProgram.Given} {src : SourceProgram} {r : Parallel}
  {pt : SourcePt} {k : Nat} {s : SourceSite} {f : SourceFn} {m : SoloMember}
  {p q : SPt}

abbrev code (r : Parallel) (s : SourceSite) (f : SourceFn) (m : SoloMember) :=
  soloCode r.code.base.params r.code.base.source f (s.outer ++ [m])

abbrev states (r : Parallel) (s : SourceSite) (f : SourceFn) (m : SoloMember) :=
  siteStatesOf (code r s f m) (siteDerivationFor r.code.base.source (code r s f m))

/-- Keep the source point, the incoming edge and the ordinal together.
The action equality includes the selector, or the row's arguments and type. -/
theorem actionAt (h : BirthJudgment r pt k s f m)
    (read : readParallel given src = .ok r) (complete : r.unread = [])
    (inside : m.holds s.fn p = true)
    {i : Into r.input.chapterSetting SPt} {acts : List (Act r.input.chapterSetting)}
    (row : (q,i) ∈ (r.independent s m).table) (edge : (p,acts) ∈ i.edges)
    {n : Nat} {a : Act r.input.chapterSetting} (atIndex : acts[n]? = some a) :
    ∃ (xs : List (Act (siteStateSetting r.code.base.source))) (b : Act (siteStateSetting r.code.base.source)),
      xs[n]? = some b ∧ action id b = action encodedMT a ∧
      xs.map (action id) = acts.map (action encodedMT) ∧
      (p, (states r s f m).lookup p, xs) ∈ siteEdges (code r s f m) (states r s f m) := by
  obtain ⟨j,xs,b,mem,got,pos,eq,all⟩ := indexedAction read complete h.indexed inside row edge atIndex
  refine ⟨xs,b,pos,eq,all,List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨(q,j),mem,List.mem_append_left _ ?_⟩))⟩
  exact List.mem_map.mpr ⟨(p,xs),got,rfl⟩

theorem splitAtIndex {α : Type} {xs : List α} {n : Nat} {x : α} (pos : xs[n]? = some x) :
    ∃ pre post, xs = pre ++ x :: post ∧ pre.length = n := by
  induction xs generalizing n with
  | nil => simp at pos
  | cons a xs ih =>
    cases n with
    | zero => cases pos; exact ⟨[], xs, rfl, rfl⟩
    | succ n =>
      obtain ⟨pre,post,rfl,rfl⟩ := ih (n := n) pos
      exact ⟨a :: pre, post, rfl, rfl⟩

/-- Apply either verdict to the operation at this ordinal. The independent
reading determines the prefix and preserves its operand order and result type. -/
theorem rowAt (h : BirthJudgment r pt k s f m)
    (read : readParallel given src = .ok r) (complete : r.unread = [])
    (inside : m.holds s.fn p = true)
    {i : Into r.input.chapterSetting SPt} {acts : List (Act r.input.chapterSetting)}
    (row : (q,i) ∈ (r.independent s m).table) (edge : (p,acts) ∈ i.edges)
    {n : Nat} {name op : String} {args : List String} {ty : MT}
    (pos : acts[n]? = some (.row name op args ty))
    {st : SiteState r.code.base.source} (lookup : (states r s f m).lookup p = some st)
    (node : CheckedSyntax (context r.code s f m) op) {o : Op}
    (spelling : OpFamily.ofSpelling? (rowKeyParts op).1 = some (.op o)) :
    ∃ (pre post : List (Act (siteStateSetting r.code.base.source))), pre.length = n ∧
      (pre ++ Act.row name op args (encodedMT ty) :: post).map (action (σ := siteStateSetting r.code.base.source) id) =
        acts.map (action encodedMT) ∧
      (o.isPartial = false ∨
        judgeRowAct (siteStateParams r.code.base.source r.code.base.params) rowDerives
          (siteActs st pre) op args = []) := by
  obtain ⟨xs,b,atB,eq,all,mem⟩ := h.actionAt read complete inside row edge pos
  have exactRow : b = .row name op args (encodedMT ty) := by
    cases b <;> simp only [action, id_eq] at eq <;> cases eq
    rfl
  subst b
  obtain ⟨pre,post,rfl,len⟩ := splitAtIndex atB
  refine ⟨pre,post,len,all,?_⟩
  rcases h.judged with shortcut | checked
  · exact .inl (node.total shortcut.2 spelling)
  have nameEq : f.name = s.fn := by
    have found := h.indexed.fn
    unfold Source.fn? at found
    have hit := List.find?_some found
    exact eq_of_beq hit
  rw [← nameEq] at inside
  rw [lookup] at mem
  exact .inr (SoloMember.rowAt checked inside mem)

/-- Ordinary continuations owe the requirements of the locally selected
signature. The argument projection alone makes no claim about its contract. -/
theorem callAt (h : BirthJudgment r pt k s f m)
    (read : readParallel given src = .ok r) (complete : r.unread = [])
    (inside : m.holds s.fn p = true) (ordinary : p.phase ≠ 5)
    {before after : List (Act r.input.chapterSetting)} {info : CallInfo r.input.chapterSetting}
    (row : (q, .continuation p before info after) ∈ (r.independent s m).table)
    (keys : ((code r s f m).table.map (·.1)).Nodup) (ordered : q ∈ (code r s f m).order)
    {st : SiteState r.code.base.source} (lookup : (states r s f m).lookup p = some st) :
    ∃ xs c, (p,xs,c) ∈ (code r s f m).owedCalls ∧
      xs.map (action id) = before.map (action encodedMT) ∧ ReadProgram.arguments id c = ReadProgram.arguments encodedMT info ∧
      ((context r.code s f m).owesNothing = true ∨
        callRejection rowDerives (some (siteActs st xs)) [] c = none) := by
  obtain ⟨xs,c,ys,mem,eq,args,_⟩ := indexedCall read complete h.indexed inside row
  have into := DescribeProof.Formed.into_entry (c := code r s f m) keys mem
  have call : (p,xs,c) ∈ (code r s f m).owedCalls := by
    refine List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨q,ordered,?_⟩, ?_⟩)
    · simp only [into]
    · simpa using ordinary
  refine ⟨xs,c,call,eq,args,?_⟩
  rcases h.judged with shortcut | checked
  · exact .inl shortcut.2
  have name : f.name = s.fn := by
    have found := h.indexed.fn
    unfold Source.fn? at found
    have hit := List.find?_some found
    exact eq_of_beq hit
  rw [← name] at inside
  exact .inr (SoloMember.callAt checked inside call lookup)

end BirthJudgment
end Kernel.MemberEntry
