module

public import Whitefoot.SourceRowsRealize
public import Whitefoot.DescribeProof.EntryRows
public import Whitefoot.DescribeProof.CallPoints
public import Whitefoot.DescribeProof.TransferRows
public import Whitefoot.DescribeProof.Expressions.HeldOrigins
public import Whitefoot.DescribeProof.Expressions.OperandTrees
public import Whitefoot.DescribeProof.Expressions.CallShape
public import Whitefoot.DescribeProof.Expressions.CallCloses

/-!
# The row of an edge's call (part L8, #2154)

The symbolic code gives a call at a continuation or among its starts, and the
edge it is of evaluates the arguments by one of the point's readings
(`rowReads`). The row at the point is that of the same statement, over the same
names (`At`): the statement at the position, or the one the second row of a
part's move carries out. So the edge and the row have one call (`call_at`,
`start_at`), and the reading types it (`call_inside`).
-/

@[expose] public section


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
    (rowed : Rowed fn pt s0 s) (other : pt.phase ≠ guardCallPhase) (named : NamedAt fn pt s0 rd written) (at_ : RowCall s e) :
    ∃ m : PartMove, HeldAtoms m.held ∧ (∀ t, written t = m.written t) ∧ s.prod = s0.stmt.prod ∧
      s0.stmt.kids = s.kids.map m.written :=
  rewritten_back reads hf stands stage (rewritten_of_row rowed other) named at_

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
    (rowed : Rowed fn pt s0 s) (named : CallNamed fn pt s0 rd written) (at_ : RowCall s e) {ck : List Tree}
    (call : e.kids = [.node "call" ck]) : (evalPos pt, written e) ∈ typedExprs fn := by
  rcases named with ⟨off, named⟩ | ⟨⟨phase, kind⟩, _, rfl⟩
  · have plain := rowed_plain rowed off
    rw [evalPos_plain plain]
    exact rewritten_inside reads hf stands stage (rewritten_of_row rowed plain) named at_ call
  · rcases rowed with ⟨first, _⟩ | ⟨second, _⟩ | ⟨_, _, g, found, expr, rfl⟩
    · exact absurd (phase.symm.trans first) (by decide)
    · exact absurd (phase.symm.trans second) (by decide)
    · obtain ⟨rfl, _⟩ := guardTest_only at_
      rw [evalPos_guard phase]
      have found : atomicGuard? s0 = some e := by
        unfold atomicGuard? at found ⊢
        rw [RootTypes.stmt_same (s := s0.stmt) (by rw [kind]; decide)] at found
        exact found
      exact Listed.guard_typed (mem_bodyPositions stands) stands found expr

end Trees

/-! ## The row of the point -/

section Row

variable {prm : RowParams} {src : Source} {fn : SourceFn} {p : SourcePt} {s0 s : Tree} {σ : StateSetting}
  {rd : ActReads σ} {written : Tree → Tree}

/-- Reading an unstaged statement chooses exactly its original tree
or its part-move rewrite, including at the successor of a join. -/
theorem read_rewritten {pi : PosInfo} {names : List (String × String)} {fuel : Nat}
    (stands : stmtAt fn.body p.pos = some s0) (info : posInfo fn p.pos = some pi)
    (stage : listStage? prm src p.fn pi.stmt p.phase = none) (other : p.phase = guardCallPhase → pi.stmt.prod ≠ "atomic_stmt")
    (reading : statementRead prm src fn p = some (s, names, fuel)) :
    listStage? prm src p.fn s0.stmt p.phase = none ∧ Rewritten fn p s0 s := by
  rw [statementRead_plain info other] at reading
  simp only [Option.bind_eq_bind, Option.bind_some, stage] at reading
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

/-- The row that calls the guard `g` at the point `p`: the call, whose result
waits in the slot of the statement until the next point tests it. -/
def guardRow (prm : RowParams) (src : Source) (caller : String) (p : SourcePt) (act : ActId)
    (scope : List (String × String)) (fuel : Nat) (g : Tree) : Row SourcePt :=
  let slot := Place.binding act (hiddenName "result" p.pos)
  let resume : SourcePt := { fn := caller, pos := p.pos, phase := guardTestPhase }
  match callOf prm src g, instanceOf? prm src caller none g with
  | some (fn, args), _ => callRow (fun q _ => q) prm src act scope fuel fn args [slot] (some resume)
  | none, some (t, args) => targetRow (fun q _ => q) prm src act scope fuel t args slot (some resume)
  | none, none => .outside "no row at this point"

/-- At the call of a guard the row is that call, over the names of the block. -/
theorem guard_row_at (caller : p.caller = none) (found : src.fn? p.fn = some fn) (name : p.fn = fn.name)
    (stands : stmtAt fn.body p.pos = some s0) (guard : AtGuard p s0.stmt) {g : Tree}
    (call : guardCall? prm src fn.name s0.stmt = some g)
    (names : rd.names = boundIn s0.stmt 0 (p.pos ++ [0]) ++ scopeAt fn p.pos) :
    ∃ n, statementRead prm src fn p = some (guardTest g, rd.names, n) ∧ ∀ act, sourceRowOf prm src posInfo p act =
      guardRow prm src fn.name p act rd.names n g := by
  obtain ⟨phase, kind⟩ := guard
  obtain ⟨n, pos, ph, c⟩ := p
  have phase : ph = 2 := phase
  cases (show c = none from caller)
  cases (show n = fn.name from name)
  subst phase
  obtain ⟨pi, info, st, sc⟩ : ∃ pi, posInfo fn pos = some pi ∧ pi.stmt = s0.stmt ∧ pi.scope = scopeAt fn pos := by
    unfold posInfo
    rw [show stmtAt fn.body pos = some s0 from stands]
    exact ⟨_, rfl, rfl, rfl⟩
  have kind' : pi.stmt.prod = "atomic_stmt" := by rw [st]; exact kind
  have call' : guardCall? prm src fn.name pi.stmt = some g := by rw [st]; exact call
  have stage : listStage? prm src fn.name pi.stmt 2 = none := by simp [listStage?, kind']
  have whole : partMove? pi.scope pi.stmt = none := by
    cases moved : partMove? pi.scope pi.stmt with
    | none => rfl
    | some m => exact (partMove_not_atomic moved ((Formed.partMove_prod moved).trans kind')).elim
  have scope : guardScope pi ⟨fn.name, pos, 2, none⟩ = rd.names := by
    unfold guardScope
    rw [st, sc]
    exact names.symm
  have found : src.fn? fn.name = some fn := found
  refine ⟨pi.fuel, ?_, fun act => ?_⟩
  · rw [statementRead_guard (pt := ⟨fn.name, pos, 2, none⟩) info rfl kind' call', scope]
  · unfold sourceRowOf sourceRowWith
    simp only [found, info, stage, whole]
    simp only [stmtRow, kind', early2, call', ↓reduceIte, scope]
    rfl

/-- The row at the point of a statement is the first row of the tree the edges
read, over the names they read by. -/
theorem row_at (caller : p.caller = none) (found : src.fn? p.fn = some fn) (name : p.fn = fn.name)
    (stands : stmtAt fn.body p.pos = some s0) (stage : listStage? prm src fn.name s0.stmt p.phase = none)
    (rowed : Rowed fn p s0 s) (other : p.phase ≠ guardCallPhase) (named : NamedAt fn p s0 rd written) :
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
  have off : (⟨fn.name, pos, phase, none⟩ : SourcePt).phase = guardCallPhase → pi.stmt.prod ≠ "atomic_stmt" :=
    fun two => absurd two other
  rcases rowed with ⟨zero, none_, rfl⟩ | ⟨eleven, m, moved, rfl⟩ | ⟨two, _⟩
  rotate_right
  · exact absurd two other
  · rcases named with ⟨_, names, _⟩ | ⟨m, some_, _⟩
    · have noMove : partMove? pi.scope pi.stmt = none := by rw [sc, st]; exact none_
      refine ⟨pi, st, sc.trans names.symm, ?_, fun act => ?_⟩
      · rw [statementRead_plain info off]
        simp only [Option.bind_eq_bind, Option.bind_some, stage, Option.pure_def, noMove]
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
      · rw [statementRead_plain info off]
        simp only [Option.bind_eq_bind, Option.bind_some, stage, Option.pure_def, hasMove]
        rw [sc, names]
      have eleven : phase = afterPartMove := eleven
      subst eleven
      unfold sourceRowOf sourceRowWith
      simp only [found, info, stage, hasMove]
      rfl

end Row

/-! ## The edge and the row of one point -/

section Source

variable {R : Reader} {src : SourceProgram}

/-- The statement `s` whose first row the row at the point `p` is, over the names
of the reading `rd` by which the point's edges read it. At the call of an atomic
statement's guard, `s` is the test of the guard and the row is the call (`guardRow`). -/
structure At (R : Reader) (src : SourceProgram) (p : SourcePt) (fn : SourceFn) (s : Tree)
    (rd : ActReads (R.setting src)) (fuel : Nat) (written : Tree → Tree) : Prop where
  mem : fn ∈ (R.source src).fns
  found : (R.source src).fn? p.fn = some fn
  name : p.fn = fn.name
  arity : ∀ {marked e t as}, (marked = none ∧ RowCall s e ∨ marked = some "spawn" ∧ RowStart s e) →
    instanceOf? (R.params src) (R.source src) fn.name marked e = some (t, as) → as.length = t.params.length
  listed : (s, rd, fuel, evalPos p, written) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn p
  phase : p.phase = 0 ∨ p.phase = afterPartMove ∨ p.phase = guardCallPhase
  unlisted : ∃ pi, posInfo fn p.pos = some pi ∧
    listStage? (R.params src) (R.source src) p.fn pi.stmt p.phase = none
  one : s.prod = "let_stmt" → (among letParts s.kids).length ≤ 1
  guard : p.phase = guardCallPhase → written = id ∧ (∃ s0, stmtAt fn.body p.pos = some s0 ∧ s0.stmt.prod = "atomic_stmt") ∧ ∃ g n, s = guardTest g ∧ g.prod = "expr" ∧
    callsFunction (R.params src) (R.source src) fn.name g = true ∧
    statementRead (R.params src) (R.source src) fn p = some (s, rd.names, n) ∧ ∀ act,
    sourceRowOf (R.params src) (R.source src) posInfo p act =
      guardRow (R.params src) (R.source src) fn.name p act rd.names n g
  row : p.phase ≠ guardCallPhase → ∃ pi : PosInfo, pi.stmt = s ∧ pi.scope = rd.names ∧
    statementRead (R.params src) (R.source src) fn p = some (s, rd.names, pi.fuel) ∧ ∀ act,
    sourceRowOf (R.params src) (R.source src) posInfo p act =
      stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo ⟨fn.name, p.pos, 0, none⟩ act fn pi
  origin : ∀ e ck, RowCall s e → e.kids = [.node "call" ck] →
    HeldOrigin.FromRow (R.params src) (R.source src) fn p s written e
  inside : ∀ e ck, RowCall s e → e.kids = [.node "call" ck] → (evalPos p, written e) ∈ typedExprs fn
  sourceKids : p.phase ≠ guardCallPhase → ∀ e, RowCall s e → ∃ m : PartMove, HeldAtoms m.held ∧ (∀ t, written t = m.written t) ∧
    ∀ k ∈ s.kids, Each RootTypes.Derived (m.written k)
  opens : (∀ (pt : SourcePt) (rd' : ActReads (R.setting src)) (fuel' : Nat), pt.phase = 0 →
    CallCloses.Shut (stmtEdges (R.params src) (R.stateParams src) (R.source src) fn pt s rd' fuel')) →
      (R.symbolic src).opens p = []

namespace At

variable {p : SourcePt} {fn : SourceFn} {s : Tree} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}

/-- The row of a guard's call is that of an `if`. -/
theorem unguarded (at_ : At R src p fn s rd fuel written) (kind : s.prod ≠ "if_stmt") : p.phase ≠ guardCallPhase := by
  intro phase
  obtain ⟨_, _, _, _, rfl, _⟩ := at_.guard phase
  exact kind rfl

/-- A guard at its own point calls a function, which no row applies in place. -/
theorem unguarded_call (at_ : At R src p fn s rd fuel written) {e : Tree} (call : RowCall s e)
    {dc : DeclaredCall (R.setting src)}
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc)
    (stays : dc.endsRow = false) : p.phase ≠ guardCallPhase := by
  intro phase
  obtain ⟨_, _, g, _, rfl, _, calls, _⟩ := at_.guard phase
  obtain ⟨rfl, _⟩ := guardTest_only call
  rw [declared_ends calls declared] at stays
  cases stays

/-- What the point's row evaluates is the statement the reading is of. -/
theorem read (at_ : At R src p fn s rd fuel written) :
    ∃ n, statementRead (R.params src) (R.source src) fn p = some (s, rd.names, n) := by
  by_cases phase : p.phase = guardCallPhase
  · obtain ⟨_, _, _, n, _, _, _, read, _⟩ := at_.guard phase
    exact ⟨n, read⟩
  · obtain ⟨_, _, _, read, _⟩ := at_.row phase
    exact ⟨_, read⟩

/-- Where the call of a point's row comes from. -/
theorem rowOrigin {f : Frame SourcePt} (at_ : At R src f.point fn s rd fuel written) (e : Tree) (ck : List Tree)
    (call : RowCall s e) (kids : e.kids = [.node "call" ck]) :
    RowOrigin R src f fn rd (evalPos f.point) written e := by
  by_cases phase : f.point.phase = guardCallPhase
  · obtain ⟨rfl, _⟩ := at_.guard phase
    exact .plain
  · have listed := at_.listed
    rw [evalPos_plain phase] at listed ⊢
    exact (at_.origin e ck call kids).origin listed

end At

/-- A stage carries its own expression, even when an earlier stage held
part of the result. Keep the exact edge, so its argument acts can be
read from the current item. -/
def Stage (R : Reader) (src : SourceProgram) (p : SourcePt) (f : SourceFn) (e : SymEdge (R.setting src)) : Prop :=
  p.fn = f.name ∧ e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) f p ∧
    ∃ s0 es i second, stmtAt f.body p.pos = some s0 ∧
      listStage? (R.params src) (R.source src) f.name s0.stmt p.phase = some (es, i, second)

/-- The row that carries out a self-tail transfer, over the names its edge
reads the operands by: the return's first row where the function starts no call
as a whole statement, or the row past the join of those it starts. -/
structure Transfer (R : Reader) (src : SourceProgram) (p : SourcePt) (fn : SourceFn) (s : Tree)
    (rd : ActReads (R.setting src)) (fuel : Nat) (written : Tree → Tree) (e : Tree) (dc : DeclaredCall (R.setting src))
    (before : List (Act (R.setting src))) (info : CallInfo (R.setting src)) : Prop where
  mem : fn ∈ (R.source src).fns
  found : (R.source src).fn? p.fn = some fn
  kind : s.prod = "return_stmt"
  sole : s.kids.filter (·.prod == "expr") = [e]
  made : declaredTail? (R.params src) (R.stateParams src) (R.source src) fn e = some dc
  outside : atomicAround fn.body p.pos = none
  listed : (s, rd, fuel, p.pos, written) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn p
  phase : (At R src p fn s rd fuel written ∧ startsWhole fn.body = false) ∨
    (p.phase = 16 ∧ ∃ pi fuel', posInfo fn p.pos = some pi ∧
      listStage? (R.params src) (R.source src) p.fn pi.stmt p.phase = none ∧
      statementRead (R.params src) (R.source src) fn p = some (s, rd.names, fuel'))
  stands : ∃ s0, stmtAt fn.body p.pos = some s0 ∧ NamedAt fn p s0 rd written
  origin : ∀ ck, e.kids = [.node "call" ck] → HeldOrigin.FromRow (R.params src) (R.source src) fn p s written e
  args : ∃ nm result site, callInfoOf rd fuel dc nm result site = some (before, info)
  opens : (R.symbolic src).opens p = []

/-- The expression of a transfer is no operation that its own row runs. -/
theorem Transfer.no_operation {p : SourcePt} {fn : SourceFn} {s tree e x : Tree} {rd : ActReads (R.setting src)}
    {fuel n : Nat} {written : Tree → Tree} {dc made : DeclaredCall (R.setting src)}
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {scope : List (String × String)}
    (call : Transfer R src p fn s rd fuel written e dc before info)
    (read : statementRead (R.params src) (R.source src) fn p = some (tree, scope, n))
    (first : (rowExprs tree).head? = some x)
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name x = some made) : False := by
  have same : tree = s := by
    rcases call.phase with ⟨at_, _⟩ | ⟨_, _, _, _, _, actual⟩
    · obtain ⟨_, actual⟩ := at_.read
      exact congrArg Prod.fst (Option.some.inj (read.symm.trans actual))
    · exact congrArg Prod.fst (Option.some.inj (read.symm.trans actual))
  subst tree
  obtain rfl : e = x := by simpa [rowExprs, call.kind, call.sole] using first
  cases decl.symm.trans (tail_plain (CallEdges.declared_tail call.made).2.2.2 fn.name).2

/-- The row at a point, where a reading of its first row is of its statement. -/
theorem at_rowed (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none) {f : SourceFn}
    (hf : f ∈ (R.source src).fns) (edgeFn : p.fn = f.name) {s0 s : Tree} {rd : ActReads (R.setting src)} {fuel : Nat}
    {written : Tree → Tree} (stands : stmtAt f.body p.pos = some s0)
    (stage : listStage? (R.params src) (R.source src) f.name s0.stmt p.phase = none) (rowed : Rowed f p s0 s)
    (named : CallNamed f p s0 rd written)
    (guarded : AtGuard p s0.stmt → ∃ g, guardCall? (R.params src) (R.source src) f.name s0.stmt = some g)
    (listed : (SPt.of p).phase = p.phase →
      (s, rd, fuel, evalPos p, written) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) f p) :
    At R src p f s rd fuel written := by
  have found : (R.source src).fn? p.fn = some f := by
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
  exact ⟨hf, found, edgeFn, count, listed (by rw [SPt.of_plain caller]),
    Or.imp (fun h => h.1) (Or.imp (fun h => h.1) fun h => h.1) rowed,
    (by
      obtain ⟨pi, pos, st⟩ : ∃ pi, posInfo f p.pos = some pi ∧ pi.stmt = s0.stmt := by
        unfold posInfo
        rw [stands]
        exact ⟨_, rfl, rfl⟩
      exact ⟨pi, pos, by rw [edgeFn, st]; exact stage⟩), rowed_side (stmt_derived reads hf stands) rowed,
    (fun phase => by
      rcases rowed with ⟨first, _⟩ | ⟨second, _⟩ | ⟨_, kind, g, guard, expr, rfl⟩
      · exact absurd (phase.symm.trans first) (by decide)
      · exact absurd (phase.symm.trans second) (by decide)
      obtain ⟨g', call⟩ := guarded ⟨phase, kind⟩
      obtain ⟨guard', _, calls⟩ := guardCall_facts call
      obtain rfl := Option.some.inj (guard'.symm.trans guard)
      obtain ⟨names, back⟩ : rd.names = boundIn s0.stmt 0 (p.pos ++ [0]) ++ scopeAt f p.pos ∧ written = id := by
        rcases named with ⟨off, _⟩ | ⟨_, both⟩
        · exact absurd ⟨phase, kind⟩ off
        · exact both
      obtain ⟨n, read, row⟩ := guard_row_at (prm := R.params src) (src := R.source src) caller found edgeFn stands
        ⟨phase, kind⟩ call names
      exact ⟨back, ⟨s0, stands, kind⟩, g', n, rfl, expr, calls, read, row⟩),
    (fun other => by
      rcases named with ⟨_, named⟩ | ⟨at_, _⟩
      · exact row_at caller found edgeFn stands stage rowed other named
      · exact absurd at_.1 other),
    fun _ _ at_ call => HeldOrigin.call stands rowed named at_ call,
    fun e ck at_ call => call_inside reads hf stands stage rowed named at_ call,
    (fun other _ at_ => by
      have named : NamedAt f p s0 rd written := by
        rcases named with ⟨_, named⟩ | ⟨at_, _⟩
        · exact named
        · exact absurd at_.1 other
      obtain ⟨m, atoms, back, _, kids⟩ := rowed_back reads hf stands stage rowed other named at_
      exact ⟨m, atoms, back, fun k hk => (stmt_derived reads hf stands).kid
        (by rw [kids]; exact List.mem_map.2 ⟨k, hk, rfl⟩)⟩),
    fun shut => SiteEdges.opens_none reads found (CallCloses.symEdges_shut stands stage rowed shut)⟩

/-- Past the join, each edge is a transfer's, which opens no state. -/
theorem joined_shut {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {source : Source} {f : SourceFn}
    {p : SourcePt} {s0 : Tree} (stands : stmtAt f.body p.pos = some s0) (joined : p.phase = 16) :
    CallCloses.Shut (symEdgesOf prm sp source f p) := by
  intro x hx
  have has := (symEdges_ended stands joined x hx).1
  rcases symEdges_sited stands hx (.inl has) with tail | ⟨five, _⟩ | ⟨_, _, _, _, rowed, _⟩ | ⟨es, i, second, stage⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, read, _⟩ := tail
    exact SiteEdges.closed_rootless (SiteEdges.call_rootless read)
  · rw [joined] at five
    exact absurd five (by decide)
  · rcases rowed with ⟨zero, _⟩ | ⟨eleven, _⟩ | ⟨guard, _⟩
    · rw [joined] at zero
      exact absurd zero (by decide)
    · rw [joined] at eleven
      exact absurd eleven (by decide)
    · rw [joined] at guard
      exact absurd guard (by decide)
  · rw [stage_joined joined] at stage
    cases stage

/-- A transfer's edge is of the row that evaluates its operands. -/
theorem transfer_at (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none) {f : SourceFn}
    (hf : f ∈ (R.source src).fns) (edgeFn : p.fn = f.name) {s0 : Tree} (stands : stmtAt f.body p.pos = some s0)
    {x : SymEdge (R.setting src)} (tail : TailEdge (R.params src) (R.stateParams src) (R.source src) f p s0 x) :
    x.start = none ∧ ∃ s rd fuel written e dc c, Transfer R src p f s rd fuel written e dc x.acts c.info ∧
      x.call = some c := by
  obtain ⟨stage, s, rd, fuel, written, rowed, _, _, named, listed, kind, outside, iff, quiet,
    e, dc, c, nm, result, site, sole, made, called, read, _⟩ := tail
  have found : (R.source src).fn? p.fn = some f := by
    rw [edgeFn]
    exact found_fn reads hf
  have plain : (SPt.of p).phase = p.phase := by rw [SPt.of_plain caller]
  have origin : ∀ ck, e.kids = [.node "call" ck] →
      HeldOrigin.FromRow (R.params src) (R.source src) f p s written e := fun _ kids =>
    HeldOrigin.rewritten_call stands rowed.rewritten named (.returned kind sole) kids
  refine ⟨quiet, s, rd, fuel, written, e, dc, c, ⟨hf, found, kind, sole, made, outside, listed plain, ?_,
    ⟨s0, stands, named⟩, origin, ⟨nm, result, site, read⟩, ?_⟩, called⟩
  · by_cases joined : p.phase = 16
    · obtain ⟨pi, info, unlisted, reading⟩ := rewritten_read (prm := R.params src) (src := R.source src)
        rowed.rewritten stands joined
      rw [← named.names] at reading
      exact .inr ⟨joined, pi, pi.fuel, info, unlisted, reading⟩
    · obtain ⟨first, other⟩ := rowed.resolve_right fun h => joined h.1
      exact .inl ⟨at_rowed reads caller hf edgeFn stands stage first (.inl ⟨fun at_ => other at_.1, named⟩)
          (fun at_ => absurd at_.1 other) (by rw [evalPos_plain other]; exact listed),
        Bool.eq_false_iff.2 fun h => joined (iff.2 h)⟩
  · by_cases joined : p.phase = 16
    · exact SiteEdges.opens_none reads found (joined_shut stands joined)
    · obtain ⟨first, other⟩ := rowed.resolve_right fun h => joined h.1
      exact (at_rowed reads caller hf edgeFn stands stage first (.inl ⟨fun at_ => other at_.1, named⟩)
          (fun at_ => absurd at_.1 other) (by rw [evalPos_plain other]; exact listed)).opens
        fun _ _ _ zero => CallCloses.return_shut kind zero

/-- What an edge of the point `p` with a call or a start says of its row. -/
theorem edge_at (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none) {f : SourceFn}
    (hf : f ∈ (R.source src).fns) {e : SymEdge (R.setting src)}
    (he : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f ∨
      e ∈ exitEdges (R.params src) (R.stateParams src) (R.source src) f) (lies : SPt.of p = SPt.of e.src)
    (has : e.call ≠ none ∨ e.start ≠ none) :
    (e.start = none ∧ ∃ s rd fuel written x dc c, Transfer R src p f s rd fuel written x dc e.acts c.info ∧
      e.call = some c) ∨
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
  rcases symEdges_sited stands here has with tail | five |
      ⟨stage, s, rd, fuel, rowed, _, ⟨written, named, listed⟩, x, sited⟩ | ⟨es, i, second, stage⟩
  · exact .inl (transfer_at reads caller hf edgeFn stands tail)
  · exact .inr (.inl ⟨.inl five.1, five.2.1⟩)
  · exact .inr (.inr ⟨s, rd, fuel, written, at_rowed reads caller hf edgeFn stands stage rowed named
      (fun guard => symEdges_guard stands guard here) listed, x, sited⟩)
  · exact .inr (.inl ⟨.inr ⟨edgeFn, here, s0, es, i, second, stands, stage⟩,
      (symEdges_stage stands stage here).1⟩)

/-- The call of a continuation is the one the row at its point evaluates the
arguments of, but at a point that joins a started call. -/
theorem call_at (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none) {q : SPt}
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of p) before info after) :
    p.phase = 5 ∨ (∃ f ∈ (R.source src).fns, ∃ e, Stage R src p f e ∧
      before = e.acts ∧ ∃ c, e.call = some c ∧ info = c.info) ∨
      (∃ fn s rd fuel written e dc, Transfer R src p fn s rd fuel written e dc before info) ∨
      ∃ fn s rd fuel written, At R src p fn s rd fuel written ∧
      ∃ e dc, RowCall s e ∧ declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc ∧
        ReadBy (R.params src) (R.source src) fn.name rd fuel s dc before info := by
  obtain ⟨f, hf, e, he, lies, acts, c, called, given⟩ := continuation_edge reads into
  have some_ : e.call ≠ none := by rw [called]; exact Option.some_ne_none _
  rcases edge_at reads caller hf he lies (.inl some_) with ⟨_, s, rd, fuel, written, x, dc, c', transfer, called'⟩ |
    ⟨five, _⟩ | ⟨s, rd, fuel, written, at_, x, sited, _, callEq, actsEq⟩
  · rw [called] at called'
    cases called'
    rw [← acts, ← given] at transfer
    exact .inr (.inr (.inl ⟨f, s, rd, fuel, written, x, dc, transfer⟩))
  · rcases five with five | stage
    · exact .inl five
    · exact .inr (.inl ⟨f, hf, e, stage, acts, c, called, given⟩)
  · rw [called] at callEq
    obtain ⟨c', called', infoEq⟩ := Option.map_eq_some_iff.1 callEq
    rcases sited.1 c' called' with ⟨five, _⟩ | ⟨_, dc, ⟨y, aty, made⟩, read⟩
    · cases five
    · have infoEq : c'.info = info := infoEq.trans given.symm
      rw [actsEq some_, infoEq, ← acts] at read
      exact .inr (.inr (.inr ⟨f, s, rd, fuel, written, at_, y, dc, aty, made, read⟩))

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
    ⟨none_, _⟩ | ⟨_, none_⟩ | ⟨s, rd, fuel, written, at_, x, sited, startEq, _⟩
  · rw [started] at none_
    cases none_
  · rw [started] at none_
    cases none_
  · obtain ⟨_, _, read, form, _⟩ := sited.2 before info (startEq.trans started)
    exact ⟨f, s, rd, fuel, written, at_, fun kind => (form kind).2.2, read⟩

end Source

end Kernel.DescribeProof.CallPoints
