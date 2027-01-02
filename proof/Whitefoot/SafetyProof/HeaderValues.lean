module

public import Whitefoot.SafetyProof.LaunchHeader
public import Whitefoot.CallProof.ReturnBindings
public import Whitefoot.OwnProofs.RowOperands
public import Whitefoot.OwnProofs.RowPart
public import Whitefoot.MemberTurns

/-! # The additional reads of a nonempty counted loop header -/

@[expose] public section

namespace Kernel.MemberEntry
open DescribeProof.Loop

variable {T : Type} [DecidableEq T] {tc : TypeCells T} {b : Body T}
  {runs : String → Option Bool} {s : Store} {r : StrandReach} {home : String → ActId}

private theorem preparationKinds (kw : ReadWidths) (c : Ctx T) (k : Nat) (a : AState T)
    (names : List String) :
    tapeOf c runs (nodeAccessesFrom kw c k a (names.map Ev.prepareRef)) =
      names.map (bindingKind c.body runs) := by
  induction names generalizing k a with
  | nil => rfl
  | cons x names ih =>
    rw [List.map_cons, nodeAccessesFrom, List.map_cons]
    change bindingKind c.body runs x :: tapeOf c runs
      (nodeAccessesFrom kw c (k + 1) (evStep c a (.prepareRef x)).1 (names.map Ev.prepareRef)) = _
    rw [ih]

/-- Each preparation adds exactly one kind, independent of key widths. -/
theorem preparedTape (kw : KeyWidths) (c : Ctx T) (a : AState T) (node : Node T)
    (names : List String) :
    nodeTape kw c runs a (node.preparing names) =
      nodeTape kw c runs a node ++ names.map (bindingKind c.body runs) := by
  unfold nodeTape Node.preparing nodeAccesses
  rw [nodeAccessesFrom_append]
  simp only [tapeOf, List.filter_append, List.map_append]
  apply congrArg (List.append _)
  exact preparationKinds _ c _ _ names

/-- The static check gives both endpoint kinds and the declarations used
to classify copies. No execution or successful launch is needed. -/
theorem headerKinds {plan : RowWalk T} {tape : Tape T} {f : SourceFn} {pt : SourcePt}
    (checked : plan.sound tc b runs tape = true) (header : plan.header = some (f, pt)) :
    tape = [some (.value tc.word), some (.value tc.word)] ∧
      ∀ x ∈ usedRefs f [pt.pos], ∃ ty, b.decl? x = some (ty, .ref) := by
  simp only [RowWalk.sound, header, Bool.and_eq_true_iff, decide_eq_true_eq] at checked
  exact ⟨checked.2.1.1, fun x mem => RowOperands.isRef_decl (List.all_eq_true.mp checked.2.1.2 x mem)⟩

/-- Both ordinary and marked headers use the same source function and
position. Only the marked row relocates the endpoint and holder reads. -/
theorem headerPlan {code : SiteCode} {pt : SourcePt} {f : SourceFn} {pi : PosInfo}
    (x : SourceTypes T) (tc : TypeCells T) (act : ActId)
    (absent : code.siteAt pt = none)
    (role : pt.caller = none ∨ ∃ w, pt.caller = some (.member w) ∧ code.hasMember w = true)
    (body : code.base.source.fn? pt.fn = some f) (phase : pt.phase = 2)
    (site : code.isLoop pt.fn pt.pos = true) (info : posInfo f pt.pos = some pi) :
    (codePlan x tc code pt act).header = some (f, { pt with caller := none }) := by
  rcases role with plain | ⟨w, member, has⟩
  · have same : { pt with caller := none } = pt := by rw [← plain]
    rw [same]
    simp [codePlan, absent, plain, plainPlan, body, phase, site, info]
  · have markedBody : code.marking.base.source.fn? pt.fn = some f := body
    have markedSite : code.marking.isLoop pt.fn pt.pos = true := site
    simp [codePlan, absent, member, has, phase, memberReturnPhase, plainPlan, markedBody, markedSite, info]

/-- Even when a consumer has only the expansion equation for this
particular valuation, both words survive and no key width is consumed. -/
theorem headerWords {plan : RowWalk T} {tape flat : Tape T} {f : SourceFn} {pt : SourcePt}
    {widths : List Nat} (checked : plan.sound tc b runs tape = true)
    (header : plan.header = some (f, pt)) (expanded : expandBlocks tape widths = some flat) :
    widths = [] ∧ flat = [some (.value tc.word), some (.value tc.word)] := by
  rw [(headerKinds checked header).1] at expanded
  cases widths <;> simp [expandBlocks] at expanded
  exact ⟨rfl, expanded.symm⟩

omit [DecidableEq T] in
private theorem copyAnswers (names : List String) (seen : List (String × Held))
    (next : List (String × Held) → SourcePt)
    (word : ∀ v, fitsTy tc tc.word v = true ↔ v.isInt 64 false = true)
    (counts : ∀ p v, s.get? p = some v → v.counted)
    (values : ∀ x ∈ names, ∀ v,
      s.get? ((Place.binding (home x) x).redirectBy r.redirect) = some v → ReturnValue b runs x v) :
    RowAnswers tc r (readRefs home names seen fun vs => .finish (.goto (next vs)))
      (names.map (bindingKind b runs)) s := by
  induction names generalizing seen with
  | nil => simp [readRefs, RowAnswers]
  | cons x names ih =>
    rw [readRefs, List.map_cons, RowAnswers]
    intro v _ get
    exact ⟨(values x List.mem_cons_self v get).admits word (counts _ _ get),
      ih (seen ++ [(x, v)]) fun y mem => values y (List.mem_cons_of_mem _ mem)⟩

/-- Extend the endpoint answers along the actual row. The selection proof
is only used after both reads succeed and the comparison takes the launch
branch. The homes can be those of an enclosing member. -/
theorem headerAnswers {plan : RowWalk T} {tape : Tape T} {f : SourceFn} {pt : SourcePt}
    {lower upper : Place} {next : Int → Int → List (String × Held) → SourcePt} {leave : SourcePt}
    (checked : plan.sound tc b runs tape = true) (header : plan.header = some (f, pt))
    (word : ∀ v, fitsTy tc tc.word v = true ↔ v.isInt 64 false = true)
    (counts : ∀ p v, s.get? p = some v → v.counted)
    (ends : RowAnswers tc r (headerReads lower upper home (usedRefs f [pt.pos]) next leave) tape s)
    (selected : ∀ lo hi : Int,
      s.get? (lower.redirectBy r.redirect) = some (.owned (.int 64 false lo)) →
      s.get? (upper.redirectBy r.redirect) = some (.owned (.int 64 false hi)) →
      lo < hi → ∀ x ∈ usedRefs f [pt.pos], ∀ v,
      s.get? ((Place.binding (home x) x).redirectBy r.redirect) = some v →
        ∃ z, v.sel? = some z ∧ z.run? = runs x) :
    RowAnswers tc r (headerReads lower upper home (usedRefs f [pt.pos]) next leave)
      (tape ++ (usedRefs f [pt.pos]).map (bindingKind b runs)) s := by
  obtain ⟨rfl, decl⟩ := headerKinds checked header
  simp only [headerReads, List.cons_append, List.nil_append, RowAnswers] at ends ⊢
  intro i validI getI
  obtain ⟨first, more⟩ := ends i validI getI
  refine ⟨first, ?_⟩
  intro u validU getU
  refine ⟨(more u validU getU).1, ?_⟩
  split
  · rename_i lo hi
    split
    · rename_i lt
      exact copyAnswers _ _ _ word counts fun x mem v get =>
        ⟨decl x mem, selected lo hi getI getU lt x mem v get⟩
    · simp [RowAnswers]
  · simp [RowAnswers]

/-- Feed the actual node's endpoint answers into the extended check.
The expansion and the answers refer to the very same key widths. -/
theorem headerNodeAnswers {K : Type} {x : SourceTypes T} {code : SiteCode}
    {pr : Nat → Nat → Query T → Bool} {bodies : OwnProgram T}
    {nodes : SourcePt → Option (Nat × Nat)} {fns : Prog T K} {site : SourcePt → Option (String × Nat)}
    {pt : SourcePt} {act : ActId} {fn j : Nat} {c : Ctx T} {a : AState T} {node : Node T}
    {f : SourceFn} {kw : KeyWidths} {widths : List Nat}
    {lower upper : Place} {next : Int → Int → List (String × Held) → SourcePt} {leave : SourcePt}
    (typed : SourceTyped x code tc pr bodies nodes fns site)
    (point : nodes pt = some (fn, j)) (found : nodeAt? tc bodies pr fn j = some (c, a, node))
    (header : (codePlan x tc code pt act).header = some (f, { pt with caller := none }))
    (expanded : expandBlocks (nodeTape sourceWidths c (x.runs fn) a node) widths =
      some (nodeTape kw c (x.runs fn) a node))
    (row : code.rowAt pt act = headerReads lower upper home (usedRefs f [pt.pos]) next leave)
    (counts : ∀ p v, s.get? p = some v → v.counted)
    (ends : RowAnswers tc r (code.rowAt pt act) (nodeTape kw c (x.runs fn) a node) s)
    (selected : ∀ lo hi : Int,
      s.get? (lower.redirectBy r.redirect) = some (.owned (.int 64 false lo)) →
      s.get? (upper.redirectBy r.redirect) = some (.owned (.int 64 false hi)) →
      lo < hi → ∀ y ∈ usedRefs f [pt.pos], ∀ v,
      s.get? ((Place.binding (home y) y).redirectBy r.redirect) = some v →
        ∃ z, v.sel? = some z ∧ z.run? = x.runs fn y) :
    RowAnswers tc r (code.rowAt pt act)
      (nodeTape kw c (x.runs fn) a (node.preparing (usedRefs f [pt.pos]))) s := by
  have checked := typed.rows pt act fn j c a node point found
  have same := (headerWords checked header expanded).2.trans (headerKinds checked header).1.symm
  rw [preparedTape]
  rw [same, row] at ends ⊢
  exact headerAnswers (pt := { pt with caller := none }) checked header typed.sound.word counts ends selected

#print axioms headerPlan
#print axioms headerWords
#print axioms headerNodeAnswers
#print axioms preparedTape
#print axioms headerKinds
#print axioms headerAnswers

end Kernel.MemberEntry
