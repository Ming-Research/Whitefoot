module

public import Whitefoot.DescribeProof.Expressions.AtomShapes
public import Whitefoot.DescribeProof.Expressions.OperandTrees
public import Whitefoot.DescribeProof.KnownReferents.Operands

/-!
# The offsets and endpoints of a typed place (part L8, #2200)

The induction over places walks the atoms inside a place, so the reading has to type
them. It types a place of the source, the part of one up to its first range step, and
the base of a run (`typedTrees`), and in each the steps are nodes of the statement's own
(`steps_own`). So it types each offset (`offset_typed`) and both endpoints of a range
step (`ends_typed`), of the trees over held values too.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open RootTypes KnownReferents

/-- The tree an expression borrows a run of. -/
theorem borrowed_shape {e : Tree} {run : RunBorrow} (h : borrowedRun e = some run) :
    ∃ o p, e.kids = [.node "atom" [.node "borrow_expr" [o, p]]] ∧ runBorrow? p = some run := by
  unfold borrowedRun at h
  split at h
  · next o p kids => exact ⟨o, p, kids, h⟩
  · cases h

/-- The range step a run ends in, with its endpoints. -/
theorem run_step {p : Tree} {run : RunBorrow} (h : runBorrow? p = some run) :
    run.step ∈ p.kids ∧ ∃ o rest d, run.step.kids = .leaf o :: run.lo :: rest ∧
      rest.find? (fun k => k.prod == "range_tail") = some (.node "range_tail" [d, run.hi]) := by
  unfold runBorrow? at h
  obtain ⟨last, hl, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · next o lo rest hk =>
    obtain ⟨tail, hf, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · next d hi =>
      cases h
      exact ⟨List.mem_of_getLast? hl, o, rest, d, hk, hf⟩
    · cases h
  · cases h

/-- The steps of a tree are the statement's own nodes. -/
def StepsOwn (t p : Tree) : Prop := ∀ k ∈ p.kids, k.prod = "psuffix" → Own t k

section Own

variable {t : Tree} (W : Within t)
include W

theorem StepsOwn.of_own {p : Tree} (own : Own t p) : StepsOwn t p := fun _ hk step =>
  W.kid own hk (by rw [step]; decide)

omit W in
theorem StepsOwn.sub {p p' : Tree} (own : StepsOwn t p) (sub : ∀ k ∈ p'.kids, k ∈ p.kids) : StepsOwn t p' :=
  fun k hk step => own k (sub k hk) step

omit W in
/-- The part of a place up to a range step has its steps. -/
theorem within_sub {p w : Tree} (h : w ∈ runsWithin p) : w.prod = p.prod ∧ ∀ k ∈ w.kids, k ∈ p.kids := by
  obtain ⟨n, _, _, rfl⟩ := RootTypes.mem_runsWithin.1 h
  exact ⟨rfl, fun k hk => List.mem_of_mem_take hk⟩

/-- What a run typed for the statement is taken of: its place has the steps of a place
of the statement's own. -/
theorem borrowed_own {a : Tree}
    (ha : a ∈ ((ownNodes true ((t.tokens.length + 1) * 128) t).filter fun n => n.prod == "atom" || n.prod == "call").map
        atomExpr ∨
      a ∈ (((ownNodes true ((t.tokens.length + 1) * 128) t).filter (·.prod == "place")).flatMap runsWithin).map borrowOf)
    {o p : Tree} (kids : a.kids = [.node "atom" [.node "borrow_expr" [o, p]]]) :
    p.prod = "place" ∧ StepsOwn t p := by
  rcases ha with ha | ha
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 ha
    have kids : [n] = [Tree.node "atom" [.node "borrow_expr" [o, p]]] := kids
    cases kids
    have borrow : Own t (.node "borrow_expr" [o, p]) :=
      W.kid (List.mem_filter.1 hn).1 List.mem_cons_self (show "borrow_expr" ∈ exprNames by decide)
    obtain ⟨_, l, e⟩ := borrow_kids (W.derived _ borrow (show "borrow_expr" ∈ exprNames by decide)).self
    cases e
    exact ⟨rfl, .of_own W (W.kid borrow (List.mem_cons_of_mem _ List.mem_cons_self) (show "place" ∈ exprNames by decide))⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ha
    obtain ⟨p', hp, hw⟩ := List.mem_flatMap.1 hw
    have kids : [Tree.node "atom" [.node "borrow_expr" [wordLeaf "&", w]]] =
        [Tree.node "atom" [.node "borrow_expr" [o, p]]] := kids
    cases kids
    obtain ⟨own, is⟩ := List.mem_filter.1 hp
    obtain ⟨prod, sub⟩ := within_sub hw
    exact ⟨prod.trans (eq_of_beq is), (StepsOwn.of_own W own).sub sub⟩

/-- A place typed for the statement has steps of the statement's own. -/
theorem steps_own {p : Tree} (is : p.prod = "place") (mem : placeExpr p ∈ typedTrees t) : StepsOwn t p := by
  rcases typedTrees_cases mem with mem | extra
  case inr =>
    obtain ⟨base, eq, _, _, _⟩ := extra
    have h : p = .node "borrow_expr" [wordLeaf "&", base] := by simpa [placeExpr, borrowOf] using eq
    rw [h] at is
    exact absurd (show "borrow_expr" = "place" from is) (by decide)
  unfold sourceTrees statementParts at mem
  dsimp only at mem
  simp only [List.mem_append] at mem
  rcases mem with (((mem | mem) | mem) | mem) | mem
  · have atom : Own t (.node "atom" [p]) :=
      W.kid (List.mem_filter.1 mem).1 (y := .node "atom" [p]) List.mem_cons_self (show "atom" ∈ exprNames by decide)
    exact .of_own W (W.kid atom List.mem_cons_self (by rw [is]; decide))
  · obtain ⟨n, hn, e⟩ := List.mem_map.1 mem
    have e : Tree.node "expr" [n] = .node "expr" [.node "atom" [p]] := e
    cases e
    exact .of_own W (W.kid (List.mem_filter.1 hn).1 List.mem_cons_self (by rw [is]; decide))
  · obtain ⟨n, hn, e⟩ := List.mem_map.1 mem
    have e : Tree.node "expr" [.node "atom" [n]] = .node "expr" [.node "atom" [p]] := e
    cases e
    exact .of_own W (List.mem_filter.1 hn).1
  · obtain ⟨w, _, e⟩ := List.mem_map.1 mem
    have e : Tree.node "expr" [.node "atom" [.node "borrow_expr" [wordLeaf "&", w]]] =
        .node "expr" [.node "atom" [p]] := e
    cases e
    exact absurd (show "borrow_expr" = "place" from is) (by decide)
  · obtain ⟨a, ha, h⟩ := List.mem_filterMap.1 mem
    obtain ⟨run, found, e⟩ := Option.map_eq_some_iff.1 h
    have e : Tree.node "expr" [.node "atom" [run.base]] = .node "expr" [.node "atom" [p]] := e
    have e : run.base = p := by simpa using e
    obtain ⟨o, p', kids, found⟩ := borrowed_shape found
    obtain ⟨_, own⟩ := borrowed_own W (List.mem_append.1 ha) kids
    rw [← e, run_base found]
    exact own.sub fun k hk => List.dropLast_subset _ hk

/-- A run typed for the statement: its place has steps of the statement's own, and its
base is typed. -/
theorem run_own {o p : Tree} {run : RunBorrow} (found : runBorrow? p = some run)
    (mem : atomExpr (.node "atom" [.node "borrow_expr" [o, p]]) ∈ typedTrees t) :
    p.prod = "place" ∧ StepsOwn t p ∧ placeExpr run.base ∈ typedTrees t := by
  rcases typedTrees_cases mem with mem | extra
  case inr =>
    obtain ⟨base, eq, _, noRun, _⟩ := extra
    have h : p = base := (show o = wordLeaf "&" ∧ p = base by simpa [atomExpr, borrowOf] using eq).2
    rw [h, noRun] at found
    cases found
  unfold sourceTrees statementParts at mem
  dsimp only at mem
  simp only [List.mem_append] at mem
  have done : ∀ {a : Tree}, a.kids = [.node "atom" [.node "borrow_expr" [o, p]]] →
      (a ∈ ((ownNodes true ((t.tokens.length + 1) * 128) t).filter fun n => n.prod == "atom" || n.prod == "call").map
          atomExpr ∨
        a ∈ (((ownNodes true ((t.tokens.length + 1) * 128) t).filter (·.prod == "place")).flatMap runsWithin).map
          borrowOf) → p.prod = "place" ∧ StepsOwn t p ∧ placeExpr run.base ∈ typedTrees t := by
    intro a kids ha
    obtain ⟨is, own⟩ := borrowed_own W ha kids
    refine ⟨is, own, ?_⟩
    apply source_typed
    unfold sourceTrees statementParts
    dsimp only
    refine List.mem_append_right _ (List.mem_filterMap.2 ⟨a, List.mem_append.2 ha, ?_⟩)
    have borrowed : borrowedRun a = some run := by
      unfold borrowedRun
      rw [kids]
      exact found
    rw [borrowed] <;> rfl
  have atoms : Own t (.node "atom" [.node "borrow_expr" [o, p]]) → p.prod = "place" ∧ StepsOwn t p ∧
      placeExpr run.base ∈ typedTrees t := fun own =>
    done (a := atomExpr (.node "atom" [.node "borrow_expr" [o, p]])) rfl
      (.inl (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨own, rfl⟩, rfl⟩))
  rcases mem with (((mem | mem) | mem) | mem) | mem
  · exact atoms (W.kid (List.mem_filter.1 mem).1 (y := .node "atom" [.node "borrow_expr" [o, p]]) List.mem_cons_self
      (show "atom" ∈ exprNames by decide))
  · exact done rfl (.inl mem)
  · obtain ⟨n, hn, e⟩ := List.mem_map.1 mem
    have e : Tree.node "expr" [.node "atom" [n]] = .node "expr" [.node "atom" [.node "borrow_expr" [o, p]]] := e
    cases e
    exact absurd (List.mem_filter.1 hn).2 (by simp [Tree.prod])
  · exact done rfl (.inr mem)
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

end Own

/-- What a run's fields are, by the last step of its place. -/
theorem run_fields {p s : Tree} {o : Tok} {lo : Tree} {rest : List Tree} (last : p.kids.getLast? = some s)
    (kids : s.kids = .leaf o :: lo :: rest) {d hi : Tree}
    (tail : rest.find? (fun k => k.prod == "range_tail") = some (.node "range_tail" [d, hi])) {run : RunBorrow}
    (h : runBorrow? p = some run) : run.step = s ∧ run.lo = lo ∧ run.hi = hi := by
  unfold runBorrow? at h
  rw [last] at h
  simp only [Option.bind_eq_bind, Option.bind_some, kids, tail] at h
  cases h
  exact ⟨rfl, rfl, rfl⟩

/-- The operands of a borrow of a run are its endpoints. -/
theorem run_operands {prm : RowParams} {src : Source} {o p : Tree} {run : RunBorrow} (h : runBorrow? p = some run) :
    valueOperands prm src (atomExpr (.node "atom" [.node "borrow_expr" [o, p]])) = [run.lo, run.hi] := by
  have borrowed : borrowedRun (atomExpr (.node "atom" [.node "borrow_expr" [o, p]])) = some run := h
  show ((borrowedRun (atomExpr (.node "atom" [.node "borrow_expr" [o, p]]))).map fun run => [run.lo, run.hi]).getD [] = _
  rw [borrowed] <;> rfl

section Reading

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn} {q : SPos} {m : PartMove}

theorem seen_of_own {t k : Tree} (W : Within t) (all : ∀ e ∈ typedTrees t, (q, e) ∈ typedExprs f) (own : Own t k)
    (is : k.prod = "psuffix") : Seen f q k :=
  ⟨W.derived _ own (by rw [is]; decide), t, W.small, own, all⟩

variable (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) (atoms : HeldAtoms m.held)
include reads hf atoms

theorem steps_seen {p : Tree} (is : p.prod = "place") (mem : (q, m.written (placeExpr p)) ∈ typedExprs f) :
    ∀ s ∈ p.kids, s.prod = "psuffix" → Seen f q (m.written s) := by
  intro s hs step
  have source : m.written (placeExpr p) = placeExpr (m.written p) := by
    show m.written (atomExpr (.node "atom" [p])) = _
    rw [written_expr, written_single p fun t e => by
      subst e
      rw [List.mem_singleton.1 hs] at step
      exact absurd step (show ("pbase" : String) ≠ "psuffix" by decide)] <;> rfl
  rw [source] at mem
  obtain ⟨t, W, he, all⟩ := typed_within reads hf mem
  obtain ⟨ks, rfl⟩ := node_of is (by decide)
  have own := steps_own W ((written_prod atoms _).trans rfl) he
  rw [written_node (p := "place") (by decide) (by decide)] at own
  have prod := (written_prod atoms s).trans step
  exact seen_of_own W all (own _ (List.mem_map_of_mem hs) prod) prod

omit reads hf in
/-- The written tree of a place that ends in a run does too, in the written trees of its
parts. -/
theorem run_written {p : Tree} {run : RunBorrow} (is : p.prod = "place") (found : runBorrow? p = some run)
    (prod : run.step.prod = "psuffix") : ∃ run', runBorrow? (m.written p) = some run' ∧
      run'.base = m.written run.base ∧ run'.lo = m.written run.lo ∧ run'.hi = m.written run.hi := by
  obtain ⟨ks, rfl⟩ := node_of is (by decide)
  have shape : m.written (.node "place" ks) = .node "place" (ks.map m.written) := written_node (by decide) (by decide)
  have mapped : (m.written (.node "place" ks)).kids = ks.map m.written := by rw [shape] <;> rfl
  obtain ⟨s, o, lo, rest, d, hi, last, step, tail⟩ := run_parts found
  obtain ⟨stepIs, loIs, hiIs⟩ := run_fields last step tail found
  have last' : (m.written (.node "place" ks)).kids.getLast? = some (m.written s) := by
    have last : ks.getLast? = some s := last
    rw [mapped, List.getLast?_map, last] <;> rfl
  have step' : (m.written s).kids = .leaf o :: m.written lo :: rest.map m.written := by
    rw [suffix_kids (by rw [← stepIs]; exact prod), step, List.map_cons, List.map_cons, written_leaf]
  have tail' : (rest.map m.written).find? (fun k => k.prod == "range_tail") =
      some (.node "range_tail" [m.written d, m.written hi]) := by
    have whole : m.written (.node "range_tail" [d, hi]) = .node "range_tail" [m.written d, m.written hi] :=
      written_node (by decide) (by decide)
    rw [← whole, List.find?_map]
    have same : ((fun k : Tree => k.prod == "range_tail") ∘ m.written) = fun k => k.prod == "range_tail" := by
      funext k
      exact congrArg (· == "range_tail") (written_prod atoms k)
    rw [same, tail] <;> rfl
  obtain ⟨run', is'⟩ := Option.isSome_iff_exists.1 (run_of_range last' step' tail')
  obtain ⟨_, lo', hi'⟩ := run_fields last' step' tail' is'
  refine ⟨run', is', ?_, by rw [lo', loIs], by rw [hi', hiIs]⟩
  rw [run_base is', run_base found, mapped, shape]
  show Tree.node "place" (ks.map m.written).dropLast = m.written (.node "place" ks.dropLast)
  rw [written_node (by decide) (by decide), List.map_dropLast]

/-- The range step of a run the reading types is seen, and the place it is taken of is
typed, both as the row writes the expression of it and as that of the place the row writes. -/
theorem run_placed {e : Tree} {run : RunBorrow} (is : e.prod = "expr") (borrowed : borrowedRun e = some run)
    (mem : (q, m.written e) ∈ typedExprs f) :
    run.base.prod = "place" ∧ (q, m.written (placeExpr run.base)) ∈ typedExprs f ∧ run.step.prod = "psuffix" ∧
      Seen f q (m.written run.step) ∧ (q, placeExpr (m.written run.base)) ∈ typedExprs f := by
  obtain ⟨o, p, kids, found⟩ := borrowed_shape borrowed
  clear borrowed
  obtain ⟨ks, rfl⟩ := node_of is (by decide)
  have kids : ks = _ := kids
  subst kids
  have place : p.prod = "place" := (borrow_back reads hf atoms (o := o) mem).1
  have inner : m.written (.node "borrow_expr" [o, p]) = .node "borrow_expr" [m.written o, m.written p] :=
    written_node (by decide) (by decide)
  have mem : (q, m.written (atomExpr (.node "atom" [.node "borrow_expr" [o, p]]))) ∈ typedExprs f := mem
  rw [written_expr, written_single _ (fun _ => node_apart (by decide)), inner] at mem
  obtain ⟨t, W, he, all⟩ := typed_within reads hf mem
  obtain ⟨ks, rfl⟩ := node_of place (by decide)
  have shape : m.written (.node "place" ks) = .node "place" (ks.map m.written) := written_node (by decide) (by decide)
  obtain ⟨last, o', rest, d, step, tail⟩ := run_step found
  have fit : Each Fit (m.written (.node "place" ks)) :=
    (((typed_fit reads hf _ mem).kid (k := .node "atom" [.node "borrow_expr" [m.written o, m.written (.node "place" ks)]])
      List.mem_cons_self).kid (k := .node "borrow_expr" [m.written o, m.written (.node "place" ks)]) List.mem_cons_self).kid
        (List.mem_cons_of_mem _ List.mem_cons_self)
  have ranged : hasNode run.step.kids "range_tail" = true := by
    unfold hasNode
    rw [step]
    exact List.any_eq_true.2 ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some tail)), rfl⟩
  have prod : run.step.prod = "psuffix" := by
    cases hs : run.step with
    | leaf w => rw [hs] at step; cases step
    | node pr l =>
      rw [hs] at last ranged step
      have own : Each Fit (m.written (.node pr l)) := by
        rw [shape] at fit
        exact fit.kid (List.mem_map_of_mem last)
      have kept := (written_prod atoms (.node pr l))
      have tailed : hasNode (m.written (.node pr l)).kids "range_tail" = true := by
        have atom : pr ≠ "atom" := by
          rintro rfl
          have inside := fit
          rw [shape] at inside
          have here := (inside.kid (k := m.written (.node "atom" l)) (List.mem_map_of_mem last)).self
          have whole : movedWhole? "atom" l = none := by
            cases h : movedWhole? "atom" l with
            | none => rfl
            | some x =>
              obtain ⟨_, _, ⟨_, e⟩ | e, _⟩ := moved_whole h <;>
              · subst e
                exact absurd ranged (by simp [hasNode, Tree.kids, Tree.prod])
          rw [written_kept whole (by decide)] at here
          have both : hasNode (l.map m.written) "range_tail" = true := (has_written atoms _ _).trans ranged
          exact absurd (here.1 both).1 (by decide)
        have callee : pr ≠ "callee" := by
          rintro rfl
          rw [written_callee] at own
          exact absurd (own.self.1 ranged).1 (by decide)
        rw [written_node atom callee]
        exact (has_written atoms _ _).trans ranged
      exact kept.symm.trans (fit_range own.self tailed)
  have mapped : (m.written (.node "place" ks)).kids = ks.map m.written := by rw [shape] <;> rfl
  obtain ⟨run', found', based, _, _⟩ := run_written atoms place found prod
  obtain ⟨_, own, base⟩ := run_own W found' he
  rw [based] at base
  refine ⟨by rw [run_base found] <;> rfl, ?_, prod, ?_, all _ base⟩
  · show (q, m.written (atomExpr (.node "atom" [run.base]))) ∈ _
    have fitBase : Each Fit (m.written run.base) :=
      ((typed_fit reads hf _ (all _ base)).kid (k := .node "atom" [m.written run.base]) List.mem_cons_self).kid
        List.mem_cons_self
    rw [written_expr, written_bare _ fun t e => not_held atoms
      (place_shape (x := t) (steps := []) atoms fitBase (by rw [e]; rfl)).2.2.2]
    exact all _ base
  · have prod' := (written_prod atoms run.step).trans prod
    exact seen_of_own W all (own _ (by rw [mapped]; exact List.mem_map_of_mem last) prod') prod'

theorem run_seen {e : Tree} {run : RunBorrow} (is : e.prod = "expr") (borrowed : borrowedRun e = some run)
    (mem : (q, m.written e) ∈ typedExprs f) :
    run.base.prod = "place" ∧ (q, m.written (placeExpr run.base)) ∈ typedExprs f ∧ run.step.prod = "psuffix" ∧
      Seen f q (m.written run.step) :=
  let ⟨base, typed, step, seen, _⟩ := run_placed reads hf atoms is borrowed mem
  ⟨base, typed, step, seen⟩

omit reads hf in
/-- The atoms of a step that is seen are typed. -/
theorem offset_typed {s a : Tree} (seen : Seen f q (m.written s)) (step : s.prod = "psuffix") (ha : a ∈ s.kids)
    (atom : a.prod = "atom") : (q, m.written (atomExpr a)) ∈ typedExprs f := by
  have prod := (written_prod atoms a).trans atom
  rw [written_expr]
  exact (seen.kid (a := m.written a) (by rw [suffix_kids step]; exact List.mem_map_of_mem ha)
    (by rw [prod]; decide)).atom prod

omit reads hf in
/-- So are both endpoints of a range step. -/
theorem ends_typed {s a d hi : Tree} {o : Tok} {rest : List Tree} (seen : Seen f q (m.written s))
    (step : s.prod = "psuffix") (kids : s.kids = .leaf o :: a :: rest)
    (tail : rest.find? (fun k => k.prod == "range_tail") = some (.node "range_tail" [d, hi])) :
    (a.prod = "atom" ∧ (q, m.written (atomExpr a)) ∈ typedExprs f) ∧
      hi.prod = "atom" ∧ (q, m.written (atomExpr hi)) ∈ typedExprs f := by
  have mapped : (m.written s).kids = .leaf o :: m.written a :: rest.map m.written := by
    rw [suffix_kids step, kids, List.map_cons, List.map_cons, written_leaf]
  have member : Tree.node "range_tail" [m.written d, m.written hi] ∈ (m.written s).kids := by
    have whole : m.written (.node "range_tail" [d, hi]) = .node "range_tail" [m.written d, m.written hi] :=
      written_node (by decide) (by decide)
    rw [mapped, ← whole]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_of_find?_eq_some tail)))
  have lo : a.prod = "atom" := (written_prod atoms a).symm.trans
    (lower_atom (seen.derived.imp fun _ h => h.fit) mapped (RootTypes.has_kid member rfl))
  have below := seen.kid member (show "range_tail" ∈ exprNames by decide)
  have upper := RootTypes.tail_atom below.derived.self
  refine ⟨⟨lo, offset_typed atoms seen step (by rw [kids]; exact List.mem_cons_of_mem _ List.mem_cons_self) lo⟩,
    (written_prod atoms hi).symm.trans upper, ?_⟩
  rw [written_expr]
  exact (below.kid (a := m.written hi) (List.mem_cons_of_mem _ List.mem_cons_self) (by rw [upper]; decide)).atom upper

/-- The endpoints of a run the reading types are atoms it types, and borrow no place. -/
theorem run_ends {e : Tree} {run : RunBorrow} (is : e.prod = "expr") (borrowed : borrowedRun e = some run)
    (mem : (q, m.written e) ∈ typedExprs f) :
    (run.lo.prod = "atom" ∧ (q, m.written (atomExpr run.lo)) ∈ typedExprs f ∧ borrowedOutright (atomExpr run.lo) = none) ∧
      run.hi.prod = "atom" ∧ (q, m.written (atomExpr run.hi)) ∈ typedExprs f ∧
        borrowedOutright (atomExpr run.hi) = none := by
  obtain ⟨_, _, prod, seen⟩ := run_seen reads hf atoms is borrowed mem
  obtain ⟨o, p, kids, found⟩ := borrowed_shape borrowed
  clear borrowed
  obtain ⟨ks, rfl⟩ := node_of is (by decide)
  have kids : ks = _ := kids
  subst kids
  obtain ⟨_, _, _, _, step, tail⟩ := run_step found
  obtain ⟨⟨lo, loTyped⟩, hi, hiTyped⟩ := ends_typed atoms seen prod step tail
  have place : p.prod = "place" := (borrow_back reads hf atoms (o := o) mem).1
  obtain ⟨run', found', _, lo', hi'⟩ := run_written atoms place found prod
  have inner : m.written (.node "borrow_expr" [o, p]) = .node "borrow_expr" [m.written o, m.written p] :=
    written_node (by decide) (by decide)
  have mem : (q, m.written (atomExpr (.node "atom" [.node "borrow_expr" [o, p]]))) ∈ typedExprs f := mem
  rw [written_expr, written_single _ (fun _ => node_apart (by decide)), inner] at mem
  have plain := reads.borrows f hf _ mem
  rw [run_operands found'] at plain
  refine ⟨⟨lo, loTyped, outright_back reads hf atoms loTyped ?_⟩, hi, hiTyped, outright_back reads hf atoms hiTyped ?_⟩
  · rw [written_expr, ← lo']
    exact plain _ List.mem_cons_self
  · rw [written_expr, ← hi']
    exact plain _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- The type the reading gives a run's borrow is a reference's, to elements that are no
selection of a map's entries. -/
theorem run_referent {e : Tree} {run : RunBorrow} {ty : σ.Ty} (is : e.prod = "expr") (borrowed : borrowedRun e = some run)
    (mem : (q, m.written e) ∈ typedExprs f) (type : sp.exprTy f q (m.written e) = some ty) :
    ∃ target el, σ.referent ty = some target ∧ σ.element target = some el ∧ σ.entryElement target = none := by
  obtain ⟨_, _, prod, _⟩ := run_seen reads hf atoms is borrowed mem
  obtain ⟨o, p, kids, found⟩ := borrowed_shape borrowed
  clear borrowed
  obtain ⟨ks, rfl⟩ := node_of is (by decide)
  have kids : ks = _ := kids
  subst kids
  have place : p.prod = "place" := (borrow_back reads hf atoms (o := o) mem).1
  obtain ⟨run', found', _⟩ := run_written atoms place found prod
  have inner : m.written (.node "borrow_expr" [o, p]) = .node "borrow_expr" [m.written o, m.written p] :=
    written_node (by decide) (by decide)
  have mem : (q, m.written (atomExpr (.node "atom" [.node "borrow_expr" [o, p]]))) ∈ typedExprs f := mem
  have type : sp.exprTy f q (m.written (atomExpr (.node "atom" [.node "borrow_expr" [o, p]]))) = some ty := type
  rw [written_expr, written_single _ (fun _ => node_apart (by decide)), inner] at mem type
  obtain ⟨target, _, refers, _, some_, _, ordinary⟩ := reads.types.runs f hf _ mem run' ty found' type
  obtain ⟨el, elements⟩ := Option.isSome_iff_exists.1 some_
  exact ⟨target, el, refers, elements, ordinary⟩

end Reading

end DescribeProof
end Kernel
