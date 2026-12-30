import Whitefoot.SourceRowsRealize
import Whitefoot.DescribeProof.EntryRows
import Whitefoot.DescribeProof.Expressions.OperandTrees
import Whitefoot.DescribeProof.Expressions.CallShape
import Whitefoot.DescribeProof.Expressions.CallCloses

/-!
# The row of an edge's call (part L8, #2154)

The symbolic code gives a call at a continuation or among its starts, and the
edge it is of evaluates the arguments by one of the point's readings
(`rowReads`). The row at the point is that of the same statement, over the same
names (`At`): the statement at the position, or the one the second row of a
part's move carries out. So the edge and the row have one call (`call_at`,
`start_at`), and the reading types it (`call_inside`).
-/

namespace Kernel.DescribeProof.CallPoints

open CallEdges EntryCalls
open _root_.Kernel.DescribeProof.Formed (liveEdges exitEdges edge_from found_fn)
open RootTypes (Own Each HeldAtoms letParts among found_prod node_of stmt_derived written_prod written_none
  written_node written_expr kids_back)

/-! ## The call is one the reading types -/

section Trees

variable {σ : StateSetting} {source : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {fn : SourceFn} {pt : SourcePt} {s0 s e : Tree} {rd : ActReads σ}
  {written : Tree → Tree}

/-- A join can separate the statement's rewrite from the row that evaluates
its operands. The rewrite still uses the original part move. -/
def Rewritten (fn : SourceFn) (pt : SourcePt) (s0 s : Tree) : Prop :=
  partMove? (scopeAt fn pt.pos) s0.stmt = none ∧ s = s0.stmt ∨
    ∃ m, partMove? (scopeAt fn pt.pos) s0.stmt = some m ∧ s = m.stmt

private theorem rewritten_of_row (h : Rowed fn pt s0 s) : Rewritten fn pt s0 s :=
  Or.imp And.right And.right h

/-- The statement a row carries out is the source's, once the held values' moves
are written back. -/
theorem rewritten_back (reads : StateReading source prm sp bound) (hf : fn ∈ source.fns)
    (stands : stmtAt fn.body pt.pos = some s0) (stage : listStage? prm source fn.name s0.stmt pt.phase = none)
    (rowed : Rewritten fn pt s0 s) (named : NamedAt fn pt s0 rd written) (at_ : RowCall s e) :
    ∃ m : PartMove, HeldAtoms m.held ∧ (∀ t, written t = m.written t) ∧ s.prod = s0.stmt.prod ∧
      s0.stmt.kids = s.kids.map m.written := by
  rcases rowed with ⟨none_, rfl⟩ | ⟨m, moved, rfl⟩
  · have own : ∀ t, (PartMove.mk [] [] s0).written t = t := written_none rfl
    rcases named with ⟨_, _, rfl⟩ | ⟨m, some_, _⟩
    · exact ⟨⟨[], [], s0⟩, .nil, fun t => (own t).symm, rfl, (List.map_id'' own _).symm⟩
    · rw [none_] at some_
      cases some_
  · rcases named with ⟨none_, _⟩ | ⟨m', some_, _, rfl⟩
    · rw [none_] at moved
      cases moved
    · obtain rfl := Option.some.inj (some_.symm.trans moved)
      have derived := stmt_derived reads hf stands
      have R : RootTypes.Root s0.stmt := RootTypes.root_of derived
      have carries : SourceStarts.Carries (scopeAt fn pt.pos) s0.stmt m'.stmt := .inr ⟨m', moved, rfl⟩
      have held : m' ∈ heldMoves prm source fn pt.pos pt.phase := by
        unfold heldMoves
        rw [stands]
        simp only [stage, moved]
        exact List.mem_singleton.2 rfl
      have all := RootTypes.held_reads (RootTypes.body_derived reads hf) stands held
      have prod := carries.prod
      obtain ⟨_, _, whole⟩ := RootTypes.restored moved (fun e he => RootTypes.row_written R he)
        (derived.imp fun _ h => h.fit) derived.self (fun kind k hk place => by
          have prods := carries.sides kind
          have mem : "place" ∈ m'.stmt.kids.map Tree.prod := by
            rw [prods]
            exact List.mem_map.2 ⟨k, hk, place⟩
          obtain ⟨k', hk', is⟩ := List.mem_map.1 mem
          cases found : m'.stmt.kids.find? (·.prod == "place") with
          | none => exact List.find?_eq_none.1 found k' hk' (beq_iff_eq.2 is)
          | some p =>
            exact CallShape.no_place (prod.trans kind)
              (rowed_side (p := { pt with phase := afterPartMove }) derived (.inr ⟨rfl, m', moved, rfl⟩)) found at_)
      refine ⟨m', fun x hx => ⟨(all x hx).1, (all x hx).2.1⟩, fun _ => rfl, prod, ?_⟩
      have other : m'.stmt.prod ≠ "atom" ∧ m'.stmt.prod ≠ "callee" := by
        cases at_ with
        | tested kind => rcases kind with is | is | is | is <;> rw [is] <;> decide
        | tuple is | value is | bound is | passed is | assigned is | given is | alone is | returned is =>
          rw [is]
          decide
      rw [← kids_back other.1 other.2, whole]

theorem rowed_back (reads : StateReading source prm sp bound) (hf : fn ∈ source.fns)
    (stands : stmtAt fn.body pt.pos = some s0) (stage : listStage? prm source fn.name s0.stmt pt.phase = none)
    (rowed : Rowed fn pt s0 s) (named : NamedAt fn pt s0 rd written) (at_ : RowCall s e) :
    ∃ m : PartMove, HeldAtoms m.held ∧ (∀ t, written t = m.written t) ∧ s.prod = s0.stmt.prod ∧
      s0.stmt.kids = s.kids.map m.written :=
  rewritten_back reads hf stands stage (rewritten_of_row rowed) named at_

/-- The call an expression of a row is, is a node of the statement's own. -/
theorem call_own {m : PartMove} (R : RootTypes.Root s0.stmt) (atoms : HeldAtoms m.held) (prod : s.prod = s0.stmt.prod)
    (kids : s0.stmt.kids = s.kids.map m.written) (at_ : RowCall s e) {ck : List Tree}
    (call : e.kids = [.node "call" ck]) :
    s0.stmt.prod ∉ RootTypes.guardNames ∧ s0.stmt.prod ≠ "" ∧ e.prod = "expr" ∧
      Own s0.stmt (m.written (.node "call" ck)) := by
  have live : Listed.erased true s0.stmt.prod = false ∧ s0.stmt.prod ∉ RootTypes.guardNames ∧ s0.stmt.prod ≠ "" := by
    rw [← prod]
    cases at_ with
    | tested kind => rcases kind with is | is | is | is <;> rw [is] <;> decide
    | tuple is | value is | bound is | passed is | assigned is | given is | alone is | returned is =>
      rw [is]
      decide
  have top : ∀ k ∈ s.kids, Listed.erased true k.prod = false → Listed.nestedIn s0.stmt.prod k = false →
      Own s0.stmt (m.written k) := by
    intro k hk erased apart
    refine RootTypes.own_child R.small (Own.self live.1) (by rw [kids]; exact List.mem_map.2 ⟨k, hk, rfl⟩)
      (by rw [written_prod atoms]; exact erased) ?_
    unfold Listed.nestedIn at apart ⊢
    rw [written_prod atoms]
    exact apart
  have down : ∀ {x y : Tree}, Own s0.stmt (m.written x) → x.prod ≠ "atom" → x.prod ≠ "callee" → y ∈ x.kids →
      y.prod ∈ RootTypes.exprNames → Own s0.stmt (m.written y) := by
    intro x y own atom callee hy is
    refine own.kid R ?_ (by rw [written_prod atoms]; exact is)
    rw [kids_back atom callee]
    exact List.mem_map.2 ⟨y, hy, rfl⟩
  have inner : ∀ {x : Tree}, Own s0.stmt (m.written x) → x.prod = "expr" → x.kids = [.node "call" ck] →
      Own s0.stmt (m.written (.node "call" ck)) := fun own is hk =>
    down own (by rw [is]; decide) (by rw [is]; decide) (by rw [hk]; exact List.mem_singleton.2 rfl)
      (show "call" ∈ RootTypes.exprNames by decide)
  have direct : ∀ k ∈ s.kids, k.prod = "expr" ∨ k.prod = "call" → Own s0.stmt (m.written k) := by
    intro k hk is
    refine top k hk ?_ ?_
    · rcases is with is | is <;> rw [is] <;> decide
    · rcases is with is | is <;> simp [Listed.nestedIn, is]
  have side : ∀ k ∈ s.kids, s.prod = "let_stmt" →
      k.prod = "ordinary_let_rhs" ∨ k.prod = "propagate_let_rhs" ∨ k.prod = "value_if" ∨ k.prod = "value_match" →
      ∀ y ∈ k.kids, y.prod = "expr" → Own s0.stmt (m.written y) := by
    intro k hk kind is y hy expr
    refine down (x := k) (top k hk ?_ ?_) ?_ ?_ hy (by rw [expr]; decide)
    · rcases is with is | is | is | is <;> rw [is] <;> decide
    · rcases is with is | is | is | is <;> simp [Listed.nestedIn, is, ← prod, kind]
    · rcases is with is | is | is | is <;> rw [is] <;> decide
    · rcases is with is | is | is | is <;> rw [is] <;> decide
  refine ⟨live.2.1, live.2.2, ?_⟩
  cases at_ with
  | tuple _ _ found =>
    obtain rfl := List.singleton_inj.1 call
    exact ⟨rfl, direct _ (List.mem_of_find?_eq_some found) (.inr rfl)⟩
  | value kind form expr =>
    obtain ⟨mem, is⟩ := value_side form
    have isExpr := found_prod expr
    exact ⟨isExpr, inner (side _ mem kind (.inr (.inr is)) _ (List.mem_of_find?_eq_some expr) isExpr) isExpr call⟩
  | bound kind _ right expr =>
    have isExpr := found_prod expr
    exact ⟨isExpr, inner (side _ (List.mem_of_find?_eq_some right) kind (.inl (found_prod right)) _
      (List.mem_of_find?_eq_some expr) isExpr) isExpr call⟩
  | passed kind _ right expr =>
    have isExpr := found_prod expr
    exact ⟨isExpr, inner (side _ (List.mem_of_find?_eq_some right) kind (.inr (.inl (found_prod right))) _
      (List.mem_of_find?_eq_some expr) isExpr) isExpr call⟩
  | tested _ expr | assigned _ expr | given _ expr =>
    have isExpr := found_prod expr
    exact ⟨isExpr, inner (direct _ (List.mem_of_find?_eq_some expr) (.inl isExpr)) isExpr call⟩
  | alone _ kids' =>
    obtain rfl := List.singleton_inj.1 call
    exact ⟨rfl, direct _ (by rw [kids']; exact List.mem_cons_self) (.inr rfl)⟩
  | returned _ exprs =>
    obtain ⟨mem, isExpr⟩ := List.mem_filter.1 (show e ∈ s.kids.filter (·.prod == "expr") by
      rw [exprs]
      exact List.mem_singleton.2 rfl)
    have isExpr := eq_of_beq isExpr
    exact ⟨isExpr, inner (direct _ mem (.inl isExpr)) isExpr call⟩

/-- The reading types the call the row of a statement makes. -/
theorem rewritten_inside (reads : StateReading source prm sp bound) (hf : fn ∈ source.fns)
    (stands : stmtAt fn.body pt.pos = some s0) (stage : listStage? prm source fn.name s0.stmt pt.phase = none)
    (rowed : Rewritten fn pt s0 s) (named : NamedAt fn pt s0 rd written) (at_ : RowCall s e) {ck : List Tree}
    (call : e.kids = [.node "call" ck]) : (pt.pos, written e) ∈ typedExprs fn := by
  obtain ⟨m, atoms, back, prod, kids⟩ := rewritten_back reads hf stands stage rowed named at_
  have derived := stmt_derived reads hf stands
  obtain ⟨other, node, is, own⟩ := call_own (RootTypes.root_of derived) atoms prod kids at_ call
  obtain ⟨ks, rfl⟩ := node_of is (by decide)
  have call : ks = [.node "call" ck] := call
  subst call
  rw [back, show Tree.node "expr" [.node "call" ck] = atomExpr (.node "call" ck) from rfl, written_expr]
  refine Listed.typed_at (mem_bodyPositions stands) stands ?_
  rw [Listed.no_guard node (RootTypes.no_when derived other)]
  exact Listed.trees_atom own (.inr (written_prod atoms _))

theorem call_inside (reads : StateReading source prm sp bound) (hf : fn ∈ source.fns)
    (stands : stmtAt fn.body pt.pos = some s0) (stage : listStage? prm source fn.name s0.stmt pt.phase = none)
    (rowed : Rowed fn pt s0 s) (named : NamedAt fn pt s0 rd written) (at_ : RowCall s e) {ck : List Tree}
    (call : e.kids = [.node "call" ck]) : (pt.pos, written e) ∈ typedExprs fn :=
  rewritten_inside reads hf stands stage (rewritten_of_row rowed) named at_ call

end Trees

/-! ## The row of the point -/

section Row

variable {prm : RowParams} {src : Source} {fn : SourceFn} {p : SourcePt} {s0 s : Tree} {σ : StateSetting}
  {rd : ActReads σ} {written : Tree → Tree}

/-- Reading an unstaged statement chooses exactly its original tree
or its part-move rewrite, including at the successor of a join. -/
theorem read_rewritten {pi : PosInfo} {names : List (String × String)} {fuel : Nat}
    (stands : stmtAt fn.body p.pos = some s0) (info : posInfo fn p.pos = some pi)
    (stage : listStage? prm src p.fn pi.stmt p.phase = none)
    (reading : statementRead prm src fn p = some (s, names, fuel)) :
    listStage? prm src p.fn s0.stmt p.phase = none ∧ Rewritten fn p s0 s := by
  unfold statementRead at reading
  simp only [info, Option.bind_eq_bind, Option.bind_some, stage] at reading
  unfold posInfo at info
  rw [stands] at info
  have stmt : pi.stmt = s0.stmt := congrArg PosInfo.stmt (Option.some.inj info).symm
  have scope : pi.scope = scopeAt fn p.pos := congrArg PosInfo.scope (Option.some.inj info).symm
  rw [stmt] at stage reading
  rw [scope] at reading
  refine ⟨stage, ?_⟩
  cases move : partMove? (scopeAt fn p.pos) s0.stmt with
  | none =>
    simp only [move, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at reading
    exact .inl ⟨move, reading.1.symm⟩
  | some m =>
    simp only [move, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at reading
    exact .inr ⟨m, move, reading.1.symm⟩

/-- The row at the point of a statement is the first row of the tree the edges
read, over the names they read by. -/
theorem row_at (caller : p.caller = none) (found : src.fn? p.fn = some fn) (name : p.fn = fn.name)
    (stands : stmtAt fn.body p.pos = some s0) (stage : listStage? prm src fn.name s0.stmt p.phase = none)
    (rowed : Rowed fn p s0 s) (named : NamedAt fn p s0 rd written) :
    ∃ pi : PosInfo, pi.stmt = s ∧ pi.scope = rd.names ∧
      statementRead prm src fn p = some (s, rd.names, pi.fuel) ∧ ∀ act, sourceRowOf prm src posInfo p act =
      stmtRow (fun q _ => q) prm src posInfo ⟨fn.name, p.pos, 0, none⟩ act fn pi := by
  obtain ⟨n, pos, phase, c⟩ := p
  cases (show c = none from caller)
  cases (show n = fn.name from name)
  obtain ⟨pi, info, st, sc⟩ : ∃ pi, posInfo fn pos = some pi ∧ pi.stmt = s0.stmt ∧ pi.scope = scopeAt fn pos := by
    unfold posInfo
    rw [show stmtAt fn.body pos = some s0 from stands]
    exact ⟨_, rfl, rfl, rfl⟩
  have stage : listStage? prm src fn.name pi.stmt phase = none := by rw [st]; exact stage
  have found : src.fn? fn.name = some fn := found
  rcases rowed with ⟨zero, none_, rfl⟩ | ⟨eleven, m, moved, rfl⟩
  · rcases named with ⟨_, names, _⟩ | ⟨m, some_, _⟩
    · have noMove : partMove? pi.scope pi.stmt = none := by rw [sc, st]; exact none_
      refine ⟨pi, st, sc.trans names.symm, ?_, fun act => ?_⟩
      · unfold statementRead
        simp only [info, Option.bind_eq_bind, Option.bind_some, stage, Option.pure_def, noMove]
        rw [st, sc, names]
      have zero : phase = 0 := zero
      subst zero
      unfold sourceRowOf sourceRowWith
      simp only [found, info, stage, noMove]
    · rw [none_] at some_
      cases some_
  · rcases named with ⟨none_, _⟩ | ⟨m', some_, names, _⟩
    · rw [none_] at moved
      cases moved
    · obtain rfl := Option.some.inj (some_.symm.trans moved)
      have hasMove : partMove? pi.scope pi.stmt = some m' := by rw [sc, st]; exact moved
      refine ⟨{ pi with stmt := m'.stmt, scope := m'.names pos ++ pi.scope }, rfl, by rw [names, sc], ?_, fun act => ?_⟩
      · unfold statementRead
        simp only [info, Option.bind_eq_bind, Option.bind_some, stage, Option.pure_def, hasMove]
        rw [sc, names]
      have eleven : phase = afterPartMove := eleven
      subst eleven
      unfold sourceRowOf sourceRowWith
      simp only [found, info, stage, hasMove]
      rfl

/-- After a whole-statement join, the row evaluates the same statement
and names as the argument reading. A part move has already put its values
in the hidden bindings. The transfer still uses phase 16 for releases. -/
theorem row_after_join {pi : PosInfo} {names : List (String × String)} {fuel : Nat}
    (caller : p.caller = none) (found : src.fn? p.fn = some fn)
    (info : posInfo fn p.pos = some pi) (phase : p.phase = 16)
    (stage : listStage? prm src p.fn pi.stmt p.phase = none)
    (reading : statementRead prm src fn p = some (s, names, fuel)) :
    ∃ actual : PosInfo, actual.stmt = s ∧ actual.scope = names ∧ actual.fuel = fuel ∧
      ∀ act, sourceRowOf prm src posInfo p act = stmtRow (fun q _ => q) prm src posInfo p act fn actual := by
  unfold statementRead at reading
  simp only [info, Option.bind_eq_bind, Option.bind_some, stage] at reading
  cases move : partMove? pi.scope pi.stmt with
  | none =>
    simp only [move, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at reading
    refine ⟨pi, reading.1, reading.2.1, reading.2.2, fun act => ?_⟩
    unfold sourceRowOf sourceRowWith
    simp only [caller, found, info, stage, move]
  | some m =>
    simp only [move, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at reading
    refine ⟨{ pi with stmt := m.stmt, scope := m.names p.pos ++ pi.scope },
      reading.1, reading.2.1, reading.2.2, fun act => ?_⟩
    have nz : p.phase ≠ 0 := by rw [phase]; decide
    have moved : p.phase ≠ afterPartMove := by rw [phase]; decide
    unfold sourceRowOf sourceRowWith
    simp only [caller, found, info, stage, move, ite_eq_right nz, ite_eq_right moved]
    obtain ⟨n, pos, ph, c⟩ := p
    cases (show c = none from caller)
    rfl

/-- A resolved self call at the join successor takes its arguments
from the statement reading, including any held names. -/
theorem tail_after_join {pi : PosInfo} {names : List (String × String)} {fuel : Nat}
    {e : Tree} {args : List Tree} (caller : p.caller = none) (found : src.fn? p.fn = some fn)
    (info : posInfo fn p.pos = some pi) (phase : p.phase = 16)
    (stage : listStage? prm src p.fn pi.stmt p.phase = none)
    (reading : statementRead prm src fn p = some (s, names, fuel))
    (kind : s.prod = "return_stmt") (sole : s.kids.filter (·.prod == "expr") = [e])
    (resolved : tailArgs prm src fn e = some args) (outside : atomicAround fn.body p.pos = none)
    (act : ActId) :
    sourceRowOf prm src posInfo p act = tailRow (fun q _ => q) prm src posInfo p act names fuel fn args := by
  obtain ⟨actual, rfl, rfl, rfl, atRow⟩ := row_after_join caller found info phase stage reading
  rw [atRow]
  exact stmtRow_tail_after (pi := actual) kind sole resolved outside phase

end Row

/-! ## The edge and the row of one point -/

section Source

variable {R : Reader} {src : SourceProgram}

/-- The statement `s` whose first row the row at the point `p` is, over the names
of the reading `rd` by which the point's edges read it. -/
structure At (R : Reader) (src : SourceProgram) (p : SourcePt) (fn : SourceFn) (s : Tree)
    (rd : ActReads (R.setting src)) (fuel : Nat) (written : Tree → Tree) : Prop where
  mem : fn ∈ (R.source src).fns
  found : (R.source src).fn? p.fn = some fn
  name : p.fn = fn.name
  arity : ∀ {marked e t as}, (marked = none ∧ RowCall s e ∨ marked = some "spawn" ∧ RowStart s e) →
    instanceOf? (R.params src) (R.source src) fn.name marked e = some (t, as) → as.length = t.params.length
  listed : (s, rd, fuel, p.pos, written) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn p
  phase : p.phase = 0 ∨ p.phase = afterPartMove
  unlisted : ∃ pi, posInfo fn p.pos = some pi ∧
    listStage? (R.params src) (R.source src) p.fn pi.stmt p.phase = none
  one : s.prod = "let_stmt" → (among letParts s.kids).length ≤ 1
  row : ∃ pi : PosInfo, pi.stmt = s ∧ pi.scope = rd.names ∧
    statementRead (R.params src) (R.source src) fn p = some (s, rd.names, pi.fuel) ∧ ∀ act,
    sourceRowOf (R.params src) (R.source src) posInfo p act =
      stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo ⟨fn.name, p.pos, 0, none⟩ act fn pi
  inside : ∀ e ck, RowCall s e → e.kids = [.node "call" ck] → (p.pos, written e) ∈ typedExprs fn
  sourceKids : ∀ e, RowCall s e → ∃ m : PartMove, HeldAtoms m.held ∧ (∀ t, written t = m.written t) ∧
    ∀ k ∈ s.kids, Each RootTypes.Derived (m.written k)
  opens : (∀ (pt : SourcePt) (rd' : ActReads (R.setting src)) (fuel' : Nat), pt.phase = 0 →
    CallCloses.Shut (stmtEdges (R.params src) (R.stateParams src) (R.source src) fn pt s rd' fuel')) →
      (R.symbolic src).opens p = []

/-- A stage carries its own expression, even when an earlier stage held
part of the result. Keep the exact edge, so its argument acts can be
read from the current item. -/
def Stage (R : Reader) (src : SourceProgram) (p : SourcePt) (f : SourceFn) (e : SymEdge (R.setting src)) : Prop :=
  p.fn = f.name ∧ e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) f p ∧
    ∃ s0 es i second, stmtAt f.body p.pos = some s0 ∧
      listStage? (R.params src) (R.source src) f.name s0.stmt p.phase = some (es, i, second)

/-- What an edge of the point `p` with a call or a start says of its row. -/
theorem edge_at (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none) {f : SourceFn}
    (hf : f ∈ (R.source src).fns) {e : SymEdge (R.setting src)}
    (he : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f ∨
      e ∈ exitEdges (R.params src) (R.stateParams src) (R.source src) f) (lies : SPt.of p = SPt.of e.src)
    (has : e.call ≠ none ∨ e.start ≠ none) :
    ((p.phase = 5 ∨ Stage R src p f e) ∧ e.start = none) ∨ ∃ s rd fuel written, At R src p f s rd fuel written ∧
      ∃ x : SymEdge (R.setting src), Sited (R.params src) (R.stateParams src) (R.source src) f.name rd fuel s 0 x ∧
        x.start = e.start ∧ x.call.map (·.info) = e.call.map (·.info) ∧ (e.call ≠ none → x.acts = e.acts) := by
  obtain ⟨here, edgeFn, edgeCaller⟩ := edge_from he
  have same : e.src = p := by
    rw [SPt.of_plain caller, SPt.of_plain edgeCaller] at lies
    exact point_ext (congrArg SPt.fn lies).symm (congrArg SPt.pos lies).symm (congrArg SPt.phase lies).symm
      (edgeCaller.trans caller.symm)
  rw [same] at here edgeFn
  obtain ⟨s0, stands⟩ : ∃ s0, stmtAt f.body p.pos = some s0 := by
    cases h : stmtAt f.body p.pos with
    | some s0 => exact ⟨s0, rfl⟩
    | none =>
      unfold symEdgesOf at here
      rw [h] at here
      cases here
  rcases symEdges_sited stands here has with five | ⟨stage, s, rd, fuel, rowed, _, ⟨written, named, listed⟩, x, sited⟩ |
      ⟨es, i, second, stage⟩
  · exact .inl ⟨.inl five.1, five.2⟩
  · have found : (R.source src).fn? p.fn = some f := by
      rw [edgeFn]
      exact found_fn reads hf
    have count : ∀ {marked e t as}, (marked = none ∧ RowCall s e ∨ marked = some "spawn" ∧ RowStart s e) →
        instanceOf? (R.params src) (R.source src) f.name marked e = some (t, as) → as.length = t.params.length := by
      intro marked e t as form inst
      obtain ⟨pi, pos, st, sc⟩ : ∃ pi, posInfo f p.pos = some pi ∧ pi.stmt = s0.stmt ∧ pi.scope = scopeAt f p.pos := by
        unfold posInfo
        rw [stands]
        exact ⟨_, rfl, rfl, rfl⟩
      refine reads.instanceArguments (pt := p) (marked := marked) (e := e) found pos ?_ (by rw [edgeFn]; exact inst)
      unfold InstanceExpression
      rw [edgeFn, st, sc, stage]
      exact ⟨s, rowed, form⟩
    exact .inr ⟨s, rd, fuel, written, ⟨hf, found, edgeFn, count, listed (by rw [SPt.of_plain caller]),
      Or.imp (fun h => h.1) (fun h => h.1) rowed,
      (by
        obtain ⟨pi, pos, st⟩ : ∃ pi, posInfo f p.pos = some pi ∧ pi.stmt = s0.stmt := by
          unfold posInfo
          rw [stands]
          exact ⟨_, rfl, rfl⟩
        exact ⟨pi, pos, by rw [edgeFn, st]; exact stage⟩), rowed_side (stmt_derived reads hf stands) rowed,
      row_at caller found edgeFn stands stage rowed named,
      fun e ck at_ call => call_inside reads hf stands stage rowed named at_ call,
      (fun _ at_ => by
        obtain ⟨m, atoms, back, _, kids⟩ := rowed_back reads hf stands stage rowed named at_
        exact ⟨m, atoms, back, fun k hk => (stmt_derived reads hf stands).kid
          (by rw [kids]; exact List.mem_map.2 ⟨k, hk, rfl⟩)⟩),
      fun shut => SiteEdges.opens_none reads found (CallCloses.symEdges_shut stands stage rowed shut)⟩, x, sited⟩
  · exact .inl ⟨.inr ⟨edgeFn, here, s0, es, i, second, stands, stage⟩,
      (symEdges_stage stands stage here).1⟩

/-- The call of a continuation is the one the row at its point evaluates the
arguments of, but at a point that joins a started call. -/
theorem call_at (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none) {q : SPt}
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of p) before info after) :
    p.phase = 5 ∨ (∃ f ∈ (R.source src).fns, ∃ e, Stage R src p f e ∧
      before = e.acts ∧ ∃ c, e.call = some c ∧ info = c.info) ∨
      ∃ fn s rd fuel written, At R src p fn s rd fuel written ∧
      ∃ e dc, RowCall s e ∧ declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc ∧
        ReadBy (R.params src) (R.source src) fn.name rd fuel s dc before info := by
  obtain ⟨f, hf, e, he, lies, acts, c, called, given⟩ := continuation_edge reads into
  have some_ : e.call ≠ none := by rw [called]; exact Option.some_ne_none _
  rcases edge_at reads caller hf he lies (.inl some_) with ⟨five, _⟩ |
    ⟨s, rd, fuel, written, at_, x, sited, _, callEq, actsEq⟩
  · rcases five with five | stage
    · exact .inl five
    · exact .inr (.inl ⟨f, hf, e, stage, acts, c, called, given⟩)
  · rw [called] at callEq
    obtain ⟨c', called', infoEq⟩ := Option.map_eq_some_iff.1 callEq
    rcases sited.1 c' called' with five | ⟨_, dc, ⟨y, aty, made⟩, read⟩
    · cases five
    · have infoEq : c'.info = info := infoEq.trans given.symm
      rw [actsEq some_, infoEq, ← acts] at read
      exact .inr (.inr ⟨f, s, rd, fuel, written, at_, y, dc, aty, made, read⟩)

/-- A start the code lists is the one the row at its point evaluates the
arguments of. -/
theorem start_at (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none) {before : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} (listed : (SPt.of p, before, info) ∈ (R.symbolic src).starts) :
    ∃ fn s rd fuel written, At R src p fn s rd fuel written ∧
      (s.prod = "let_stmt" → (formOf s).any (·.2 == "tuple") = false) ∧
      ∃ e launch result site, RowStart s e ∧ startCall (R.params src) (R.stateParams src) (R.source src) fn.name rd fuel e launch
        result site = some (before, info) := by
  obtain ⟨f, hf, e, he, lies, started⟩ := start_edge listed
  rcases edge_at reads caller hf (.inl he) lies (.inr (by rw [started]; exact Option.some_ne_none _)) with
    ⟨_, none_⟩ | ⟨s, rd, fuel, written, at_, x, sited, startEq, _⟩
  · rw [started] at none_
    cases none_
  · obtain ⟨_, _, read, form, _⟩ := sited.2 before info (startEq.trans started)
    exact ⟨f, s, rd, fuel, written, at_, fun kind => (form kind).2.2, read⟩

end Source

end Kernel.DescribeProof.CallPoints
