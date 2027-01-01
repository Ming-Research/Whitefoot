module

public import Whitefoot.DescribeProof.Expressions.ActParts
public import Whitefoot.DescribeProof.Expressions.PlaceOffsets
public import Whitefoot.DescribeProof.Expressions.PlaceTypes

/-!
# The type of the storage a run is taken of (#2272)

The act that forms a run of storage says which kind of run it is by the type the source
gives the base, and the row picks the slots by the subscript cell of the range step. The
state types the storage by the path below its root's version, which is of the binding the
base starts at or of what that binding refers to (`startTy`). The three agree
(`OnEdge.run_base_types`): the source types the base as the path does, and the place that
the run is written in, which the source types too (`run_whole`), takes the range step from
that type.
-/

@[expose] public section


namespace Kernel

/-! ## The range step -/

namespace FormsProof

open StateProof

variable {σ : StateSetting} {prm : RowParams} {src : Source}

/-- A range step is a subscript of the type it is taken from. -/
theorem range_selects {t : σ.Ty} {last : Bool} {s a : Tree} {o : Tok} {rest : List Tree}
    (kids : s.kids = .leaf o :: a :: rest) (range : hasNode s.kids "range_tail" = true)
    (selects : StepSelects prm src σ t last s) : SubscriptSelects prm src σ t s := by
  unfold StepSelects at selects
  rw [kids] at selects range
  cases a with
  | node p ks => exact (show SubscriptSelects prm src σ t s ∧ KeySelects prm src σ t s from selects).1
  | leaf v =>
    cases rest with
    | nil => exact absurd range (by simp [hasNode, Tree.prod])
    | cons b rest =>
      cases b with
      | node p ks => exact (show SubscriptSelects prm src σ t s ∧ KeySelects prm src σ t s from selects).1
      | leaf w =>
        cases rest with
        | nil => exact (show SubscriptSelects prm src σ t s ∧ KeySelects prm src σ t s from selects).1
        | cons d rest =>
          cases d with
          | node p ks => exact (show SubscriptSelects prm src σ t s ∧ KeySelects prm src σ t s from selects).1
          | leaf u =>
            cases rest with
            | nil => exact absurd range (by simp [hasNode, Tree.prod])
            | cons e rest => exact (show SubscriptSelects prm src σ t s ∧ KeySelects prm src σ t s from selects).1

/-- The setting takes a range step from the type that the steps before it lead to. -/
theorem steps_range {s a : Tree} {o : Tok} {others : List Tree} (kids : s.kids = .leaf o :: a :: others)
    (range : hasNode s.kids "range_tail" = true) {more : List Tree} : ∀ (steps : List Tree) {path : SPath} {ty t : σ.Ty},
      StepsSelect prm src σ ty (steps ++ s :: more) → DescribeProof.RootTypes.StepsAs steps path →
        pathTy σ ty path = some t → SubscriptSelects prm src σ t s
  | [], [], ty, t, selects, _, leads => by
    have same : some ty = some t := leads
    cases same
    have selects : StepsSelect prm src σ ty (s :: more) := selects
    have unpaged : pageStep σ ty s = false := by
      unfold pageStep
      cases wild : wildStep s with
      | none => rfl
      | some step =>
        cases step with
        | index _ => rfl
        | payload _ _ => rfl
        | field _ =>
          have no := (DescribeProof.RootTypes.wild_name wild (fun _ bad => by cases bad)).1
          rw [range] at no
          cases no
    rw [stepsSelect_cons unpaged] at selects
    exact range_selects kids range selects.1
  | [], _ :: _, _, _, _, as_, _ => as_.elim
  | _ :: _, [], _, _, _, as_, _ => as_.elim
  | k :: rest, step :: path, ty, t, selects, ⟨as_, next_⟩, leads => by
    obtain ⟨step', wild, same⟩ : ∃ step', wildStep k = some step' ∧ pathTy σ ty [step] = pathTy σ ty [step'] := by
      cases step with
      | field f => exact ⟨_, as_.2.2, rfl⟩
      | payload v f => exact ⟨_, as_.2.2, rfl⟩
      | index i => exact ⟨_, as_.2.2.1, rfl⟩
    rw [pathTy_cons] at leads
    obtain ⟨u, first, leads⟩ := Option.bind_eq_some_iff.1 leads
    rw [same] at first
    have selects : StepsSelect prm src σ ty (k :: (rest ++ s :: more)) := selects
    cases paged : pageStep σ ty k with
    | true =>
      exfalso
      rw [StepsSelect, ite_eq_left paged] at selects
      unfold pageStep at paged
      rw [wild] at paged
      have paged : selectsPage σ ty step' = true := paged
      cases step' with
      | field f =>
        have is : f = "pages" := by
          have both : (f == "pages" && pagedAt σ ty) = true := paged
          exact eq_of_beq (Bool.and_eq_true_iff.1 both).1
        subst is
        simp only [pathTy, selects.1, Option.bind_none] at first
        cases first
      | payload _ _ => cases paged
      | index _ => cases paged
    | false =>
      rw [stepsSelect_cons paged] at selects
      obtain ⟨u', reach, next⟩ := selects.2.2 as_.1 (by simp) _ wild
      rw [reachTy_of_path first] at reach
      cases reach
      exact steps_range kids range rest next next_ leads

end FormsProof

namespace DescribeProof

/-! ## The place a run is written in -/

section Trees

open RootTypes KnownReferents

/-- The statement has a place of its own that a run typed for it is the start of. -/
theorem run_place {t : Tree} (W : Within t) {o p : Tree}
    (mem : atomExpr (.node "atom" [.node "borrow_expr" [o, p]]) ∈ typedTrees t) :
    ∃ more, placeExpr (.node "place" (p.kids ++ more)) ∈ typedTrees t := by
  have atoms : Own t (.node "atom" [.node "borrow_expr" [o, p]]) →
      ∃ more, placeExpr (.node "place" (p.kids ++ more)) ∈ typedTrees t := fun own => by
    have borrow : Own t (.node "borrow_expr" [o, p]) :=
      W.kid own List.mem_cons_self (show "borrow_expr" ∈ exprNames by decide)
    obtain ⟨_, l, e⟩ := borrow_kids (W.derived _ borrow (show "borrow_expr" ∈ exprNames by decide)).self
    cases e
    have place := W.kid borrow (List.mem_cons_of_mem _ List.mem_cons_self) (show "place" ∈ exprNames by decide)
    refine ⟨[], ?_⟩
    rw [List.append_nil]
    exact Listed.trees_place place rfl
  have within : p ∈ ((ownNodes true ((t.tokens.length + 1) * 128) t).filter (·.prod == "place")).flatMap runsWithin →
      ∃ more, placeExpr (.node "place" (p.kids ++ more)) ∈ typedTrees t := fun inside => by
    obtain ⟨whole, hp, hw⟩ := List.mem_flatMap.1 inside
    obtain ⟨own, is⟩ := List.mem_filter.1 hp
    have is := eq_of_beq is
    obtain ⟨k, _, _, e⟩ := mem_runsWithin.1 hw
    obtain ⟨ks, rfl⟩ := node_of is (by decide)
    refine ⟨ks.drop (k + 1), ?_⟩
    have back : p.kids ++ ks.drop (k + 1) = ks := by
      rw [e]
      exact List.take_append_drop _ _
    rw [back]
    exact Listed.trees_place own rfl
  rcases typedTrees_cases mem with mem | ⟨w, e, is, _, listed⟩
  case inr =>
    have e : Tree.node "expr" [.node "atom" [.node "borrow_expr" [o, p]]] =
        .node "expr" [.node "atom" [.node "borrow_expr" [wordLeaf "&", w]]] := e
    cases e
    obtain ⟨ks, rfl⟩ := node_of is (by decide)
    refine ⟨[], ?_⟩
    rw [List.append_nil]
    exact source_typed listed
  unfold sourceTrees statementParts at mem
  dsimp only at mem
  simp only [List.mem_append] at mem
  rcases mem with (((mem | mem) | mem) | mem) | mem
  · exact atoms (W.kid (List.mem_filter.1 mem).1 (y := .node "atom" [.node "borrow_expr" [o, p]]) List.mem_cons_self
      (show "atom" ∈ exprNames by decide))
  · obtain ⟨n, hn, e⟩ := List.mem_map.1 mem
    have e : Tree.node "expr" [n] = .node "expr" [.node "atom" [.node "borrow_expr" [o, p]]] := e
    cases e
    exact atoms (List.mem_filter.1 hn).1
  · obtain ⟨n, hn, e⟩ := List.mem_map.1 mem
    have e : Tree.node "expr" [.node "atom" [n]] = .node "expr" [.node "atom" [.node "borrow_expr" [o, p]]] := e
    cases e
    exact absurd (List.mem_filter.1 hn).2 (by simp [Tree.prod])
  · obtain ⟨w, hw, e⟩ := List.mem_map.1 mem
    have e : Tree.node "expr" [.node "atom" [.node "borrow_expr" [wordLeaf "&", w]]] =
        .node "expr" [.node "atom" [.node "borrow_expr" [o, p]]] := e
    cases e
    exact within hw
  · obtain ⟨a, ha, h⟩ := List.mem_filterMap.1 mem
    obtain ⟨run', found', e⟩ := Option.map_eq_some_iff.1 h
    have e : Tree.node "expr" [.node "atom" [run'.base]] =
        .node "expr" [.node "atom" [.node "borrow_expr" [o, p]]] := e
    have e : run'.base = .node "borrow_expr" [o, p] := by simpa using e
    obtain ⟨_, p', kids, found'⟩ := borrowed_shape found'
    obtain ⟨is, _⟩ := borrowed_own W (List.mem_append.1 ha) kids
    have base := run_base found'
    rw [e, is] at base
    injection base with base _
    exact absurd base (by decide)

/-- So the source types a place that goes on from the run a typed borrow forms. -/
theorem run_whole {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} {f : SourceFn} {q : SPos} {m : PartMove} (reads : StateReading src prm sp bound)
    (hf : f ∈ src.fns) (atoms : HeldAtoms m.held) {e : Tree} {run : RunBorrow} (is : e.prod = "expr")
    (borrowed : borrowedRun e = some run) (mem : (q, m.written e) ∈ typedExprs f) :
    ∃ more, (q, placeExpr (.node "place" ((m.written run.base).kids ++ m.written run.step :: more))) ∈ typedExprs f := by
  obtain ⟨o, p, kids, found⟩ := borrowed_shape borrowed
  clear borrowed
  obtain ⟨ks, rfl⟩ := node_of is (by decide)
  have kids : ks = _ := kids
  subst kids
  have place : p.prod = "place" := (borrow_back reads hf atoms (o := o) mem).1
  have inner : m.written (.node "borrow_expr" [o, p]) = .node "borrow_expr" [m.written o, m.written p] :=
    written_node (by decide) (by decide)
  have mem : (q, m.written (atomExpr (.node "atom" [.node "borrow_expr" [o, p]]))) ∈ typedExprs f := mem
  rw [written_expr, written_single, inner] at mem
  obtain ⟨t, W, he, all⟩ := typed_within reads hf mem
  obtain ⟨more, typed⟩ := run_place W he
  obtain ⟨ks, rfl⟩ := node_of place (by decide)
  obtain ⟨last, _, base, _⟩ := run_borrow_parts found
  obtain ⟨init, cut⟩ := List.getLast?_eq_some_iff.1 (show ks.getLast? = some run.step from last)
  subst cut
  have split_ : (m.written (.node "place" (init ++ [run.step]))).kids =
      (m.written run.base).kids ++ [m.written run.step] := by
    have base : run.base = .node "place" (init ++ [run.step]).dropLast := base
    rw [base, List.dropLast_concat, written_node (by decide) (by decide), written_node (by decide) (by decide)]
    show (init ++ [run.step]).map m.written = init.map m.written ++ [m.written run.step]
    rw [List.map_append] <;> rfl
  refine ⟨more, all _ ?_⟩
  rw [split_, List.append_assoc] at typed
  exact typed

end Trees

/-! ## The types on an edge -/

section Edge

open RootTypes StateProof StateProof.Extend FormsProof

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
  {f : Frame SourcePt} {fn : SourceFn} {acts : List (Act (R.setting src))} {st : State (R.setting src)}
  {a : ArrivalAt (R.setting src)} {held : SValuation → Prop}

/-- What a name in scope starts a place at is what the source starts it at. -/
theorem start_bound {σ : StateSetting} {rootTy : String → Option σ.Ty} {o : Option String} {into : Bool} {base : σ.Ty}
    (bound : startTy (o.bind rootTy) into = some base) :
    ∃ b, o = some b ∧ baseTy σ rootTy b into = some base := by
  cases o with
  | none => cases into <;> cases bound
  | some b => exact ⟨b, rfl, bound⟩

/-- The source gives the base of a run the type that its steps lead to from the type its
name starts it at, which `into` says is the one the name refers to, and it takes the range
step from that type. -/
theorem _root_.Kernel.OnEdge.run_base_types (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (found : (R.source src).fn? f.point.fn = some fn)
    (edge : OnEdge R src m prior s f acts st a held) {tree : Tree} {rd : ActReads (R.setting src)} {fuel : Nat}
    {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    {e : Tree} {run : RunBorrow} (is : e.prod = "expr") (borrowed : borrowedRun e = some run)
    (mem : (q, written e) ∈ typedExprs fn) (origin : RowOrigin R src f fn rd q written e) {x : Tok} {steps : List Tree}
    (kids : run.base.kids = .node "pbase" [.leaf x] :: steps) {into : Bool} {path : SPath} (as_ : RootTypes.Below steps into path)
    {base t baseTy : (R.setting src).Ty}
    (starts : ∀ B : String → Option (R.setting src).Ty, RootTypes.Rooted rd B st → startTy (B x.text) into = some base)
    (leads : pathTy (R.setting src) base path = some t) (given : rd.exprTy (placeExpr run.base) = some baseTy)
    {tc : TypeCells (R.setting src).Ty} {mode : RangeMode} (cells : (R.setting src).rangeCells = some tc)
    (kind : tc.rangeKind baseTy = some mode) :
    baseTy = t ∧ ∀ sub, (R.params src).subscript (R.source src) run.step = some sub → tc.subscript t = sub := by
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some found
  obtain ⟨st0, _, before, after, _, transfer, rfl, _⟩ := edge
  have named : (SPt.of f.point).fn = fn.name := (eq_of_beq (by have is := List.find?_some found; exact is)).symm
  obtain ⟨wf, wanted⟩ := (coded R src accepts reads laws hf).along _ st0 _ before (acts ++ after) transfer named
    (List.append_assoc _ _ _)
  obtain ⟨rootTy, pageTy, map⟩ := RootTypes.map_read reads hf
  obtain ⟨mv, B, rfl, walk, rooted⟩ := row_walks reads hf listed (fun _ mem => held_at reads hf map wf wanted mem)
    (roots_typed reads hf map.toMapGiven wf wanted)
  have fromName := starts B rooted
  obtain ⟨_, based, prod, _⟩ := run_seen reads hf walk.atoms is borrowed mem
  have based : (q, atomExpr (mv.written (.node "atom" [run.base]))) ∈ typedExprs fn := by
    rw [← written_expr]
    exact based
  refine ⟨?_, ?_⟩
  · -- The source reads the base as a place, for no run is taken of a measure.
    have atom := atom_typed reads laws hf map walk (ak := [run.base]) based
    cases measure : rd.measure run.base with
    | some _ =>
      have word := atom.measured run.base rfl (by rw [measure]; rfl)
      have same : some baseTy = some ((R.setting src).int 64 false) := given.symm.trans word
      cases same
      rw [laws.int_no_range tc 64 false cells] at kind
      cases kind
    | none =>
      have below := (atom.place run.base rfl measure).below x steps into path base t kids as_ fromName leads
      exact Option.some.inj (given.symm.trans below)
  · intro sub cell
    obtain ⟨o, p, shape, run_⟩ := borrowed_shape borrowed
    obtain ⟨inside, o', rest, d, stepKids, tail⟩ := run_step run_
    have range : hasNode run.step.kids "range_tail" = true := by
      unfold hasNode
      rw [stepKids]
      exact List.any_eq_true.2
        ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some tail)), rfl⟩
    have rangeW := (range_written walk.atoms prod).trans range
    have kidsW : (mv.written run.step).kids = .leaf o' :: mv.written run.lo :: rest.map mv.written := by
      rw [suffix_kids prod, stepKids, List.map_cons, List.map_cons, written_leaf]
    have cellW : (R.params src).subscript (R.source src) (mv.written run.step) = some sub := by
      have placed := ((origin.kid (u := .node "atom" [.node "borrow_expr" [o, p]])
        (by rw [shape]; exact List.mem_cons_self)).kid (u := .node "borrow_expr" [o, p]) List.mem_cons_self).kid
          (u := p) (List.mem_cons_of_mem _ List.mem_cons_self)
      exact (placed.cell reads hf inside prod).trans cell
    obtain ⟨more, whole⟩ := run_whole reads hf walk.atoms is borrowed mem
    have typed : (q, placeExpr (mv.written run.base)) ∈ typedExprs fn := by
      rw [written_single] at based
      exact based
    have fit : Each Fit (mv.written run.base) :=
      ((typed_fit reads hf _ typed).kid (k := .node "atom" [mv.written run.base]) List.mem_cons_self).kid
        List.mem_cons_self
    obtain ⟨_, suffix, baseW, word⟩ := place_shape walk.atoms fit kids
    have rooted_ := walk.free x.text (not_held walk.atoms word)
    rw [rooted_] at fromName
    obtain ⟨b, bound, typeB⟩ := start_bound fromName
    have wholeKids : (Tree.node "place" ((mv.written run.base).kids ++ mv.written run.step :: more)).kids =
        .node "pbase" [.leaf x] :: (steps.map mv.written ++ mv.written run.step :: more) := by
      rw [baseW] <;> rfl
    have asW := RootTypes.Below.written walk.atoms suffix as_
    have firstW : ((steps.map mv.written ++ mv.written run.step :: more).take 1).any isReferentStep = into := by
      cases steps with
      | nil =>
        rw [show into = false from as_.1.symm]
        show (isReferentStep (mv.written run.step) || false) = false
        unfold isReferentStep
        rw [kidsW] <;> rfl
      | cons k rest => exact asW.1
    have selects := map.selects _ whole _ rfl _ _ _ (base_steps (f := fn) (q := q) wholeKids bound)
    rw [firstW] at selects
    obtain ⟨t0, fromB, selects⟩ := selects
    obtain rfl := Option.some.inj (typeB.symm.trans fromB)
    have cut : SubscriptSelects (R.params src) (R.source src) (R.setting src) t (mv.written run.step) := by
      cases into with
      | false =>
        have selects : StepsSelect (R.params src) (R.source src) (R.setting src) base
          (steps.map mv.written ++ mv.written run.step :: more) := selects
        exact steps_range kidsW rangeW (steps.map mv.written) selects asW.2 leads
      | true =>
        cases steps with
        | nil => exact nomatch (show false = true from as_.1)
        | cons k rest =>
          have selects : StepsSelect (R.params src) (R.source src) (R.setting src) base
            (rest.map mv.written ++ mv.written run.step :: more) := selects
          exact steps_range kidsW rangeW (rest.map mv.written) selects asW.2 leads
    have cut := cut sub cellW
    rw [ite_eq_left rangeW] at cut
    obtain ⟨tc', cells', same⟩ := cut
    rw [cells] at cells'
    cases cells'
    exact same

end Edge

end DescribeProof
end Kernel
