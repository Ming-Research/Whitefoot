module

public import Whitefoot.DescribeProof.Forms.Start
public import Whitefoot.DescribeProof.Forms.Grown
public import Whitefoot.DescribeProof.Forms.Scopes
public import Whitefoot.RowActsStatements.Forms

/-!
# The rows of the plain group (part L8, #2025)

At a point of the plain group (`pointGroup`) the row is `stmtRow`'s and the
edges are `stmtEdges`' of one statement, read by one of `rowReads`
(`statement_row`, `moved_row`, `plain_row`). That statement is at a leaving phase, at the phase after an
atomic statement, a loop that repeats, or at phase 0 with expressions that
enter no function and make no object (`plain_phase`, `plain_opening`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {fn : SourceFn}
  {pt : SourcePt} {s0 : Tree}

/-- One statement read for the row and the edges of a point: `pi` is what the
row reads of it and `rd`, `fuel` what the edges do, and `written` gives the
tree the source wrote for one of its trees. -/
structure ReadAt (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (fn : SourceFn) (pt : SourcePt)
    (s0 : Tree) (pi : PosInfo) (rd : ActReads σ) (fuel : Nat) (written : Tree → Tree) : Prop where
  row : ∀ act, sourceRowOf prm src posInfo pt act = stmtRow (fun q _ => q) prm src posInfo pt act fn pi
  edges : symEdgesOf prm sp src fn pt = stmtEdges prm sp src fn pt pi.stmt rd fuel
  scope : pi.scope = rd.names
  fuels : pi.fuel = fuel
  next : pi.next = followingWith fn.body pt.pos
  reads : (pi.stmt, rd, fuel, pt.pos, written) ∈ rowReads prm sp src fn pt
  kind : pi.stmt.prod = s0.stmt.prod
  group : stmtGroup prm sp src pt.fn pi.stmt pt.phase = pointGroup prm sp src pt
  whole : pt.phase = 0 → pi.stmt = s0.stmt ∧ written = id

/-- What the acts of a point read, as `symEdgesOf` gives it. -/
def actReads (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (fn : SourceFn) (pt : SourcePt) :
    ActReads σ :=
  { names := scopeAt fn pt.pos, referent := referentAt fn pt.pos, place := selectedReferent (prm.storage src) fn pt.pos,
    litTy := sp.litTy, exprTy := sp.exprTy fn pt.pos, measure := measured? prm src, key := prm.key src, storage := prm.storage src,
    fixed := knownReference fn }

/-- A point whose row is its own statement's: no stage of a returned list, and
no part moved. -/
theorem unrewritten_row_exact (caller : pt.caller = none) (fn_ : src.fn? pt.fn = some fn)
    (stands : stmtAt fn.body pt.pos = some s0) (listed : listStage? prm src pt.fn s0.stmt pt.phase = none)
    (moved : statementMove? prm src pt.fn (scopeAt fn pt.pos) s0.stmt = none) :
    ∃ pi : PosInfo, pi.stmt = s0.stmt ∧
      ReadAt prm sp src fn pt s0 pi (actReads prm sp src fn pt) (s0.stmt.tokens.length * 4 + 8) id := by
  obtain ⟨pi, info, stmt, scope, fuels, next⟩ := position_info stands
  have named : pt.fn = fn.name := (by simpa using List.find?_some fn_ : fn.name = pt.fn).symm
  refine ⟨pi, stmt, {
    row := fun act => ?_
    edges := ?_
    scope := scope
    fuels := fuels
    next := next
    reads := ?_
    kind := by rw [stmt]
    group := ?_
    whole := fun _ => ⟨stmt, rfl⟩ }⟩
  · unfold sourceRowOf sourceRowWith
    simp only [caller, fn_, info, stmt, scope, listed, moved]
  · unfold symEdgesOf
    simp only [stands, ← named, listed, moved, stmt]
    rfl
  · unfold rowReads
    rw [stands, stmt]
    exact List.mem_append_left _ List.mem_cons_self
  · unfold pointGroup
    simp only [fn_, Option.bind_some, info, stmt, scope, listed, moved]

theorem statement_row_exact (caller : pt.caller = none) (fn_ : src.fn? pt.fn = some fn)
    (stands : stmtAt fn.body pt.pos = some s0) (listed : listStage? prm src pt.fn s0.stmt pt.phase = none)
    (moved : partMove? (scopeAt fn pt.pos) s0.stmt = none) :
    ∃ pi : PosInfo, pi.stmt = s0.stmt ∧
      ReadAt prm sp src fn pt s0 pi (actReads prm sp src fn pt) (s0.stmt.tokens.length * 4 + 8) id :=
  unrewritten_row_exact caller fn_ stands listed (statementMove_none moved _ _ _)

theorem statement_row (caller : pt.caller = none) (fn_ : src.fn? pt.fn = some fn)
    (stands : stmtAt fn.body pt.pos = some s0) (listed : listStage? prm src pt.fn s0.stmt pt.phase = none)
    (moved : partMove? (scopeAt fn pt.pos) s0.stmt = none) :
    ∃ pi, ReadAt prm sp src fn pt s0 pi (actReads prm sp src fn pt) (s0.stmt.tokens.length * 4 + 8) id := by
  obtain ⟨pi, _, read⟩ := statement_row_exact (sp := sp) caller fn_ stands listed moved
  exact ⟨pi, read⟩

/-- A point past the rows by which its statement moves a part: the row and the
edges are the statement's with the part's name in place of the part. -/
theorem moved_row_exact {pm : PartMove} (caller : pt.caller = none) (fn_ : src.fn? pt.fn = some fn)
    (stands : stmtAt fn.body pt.pos = some s0) (listed : listStage? prm src pt.fn s0.stmt pt.phase = none)
    (moved : statementMove? prm src pt.fn (scopeAt fn pt.pos) s0.stmt = some pm) (first : pt.phase ≠ 0)
    (second : pt.phase ≠ afterPartMove) :
    ∃ pi : PosInfo, ∃ rd fuel written, pi.stmt = pm.stmt ∧
      ReadAt prm sp src fn pt s0 pi rd fuel written := by
  obtain ⟨pi, info, stmt, scope, fuels, next⟩ := position_info stands
  have named : pt.fn = fn.name := (by simpa using List.find?_some fn_ : fn.name = pt.fn).symm
  have zero : (pt.phase == 0) = false := beq_eq_false_iff_ne.2 first
  have after : (pt.phase == afterPartMove) = false := beq_eq_false_iff_ne.2 second
  refine ⟨{ pi with stmt := pm.stmt, scope := pm.names pt.pos ++ pi.scope },
    { actReads prm sp src fn pt with
      names := pm.names pt.pos ++ scopeAt fn pt.pos
      exprTy := fun e => sp.exprTy fn pt.pos (pm.written e) },
    s0.stmt.tokens.length * 4 + 8,
    pm.written, rfl, {
    row := fun act => ?_
    edges := ?_
    scope := by rw [scope]
    fuels := fuels
    next := next
    reads := ?_
    kind := Formed.partMove_prod (statementMove_some moved)
    group := ?_
    whole := fun e => absurd e first }⟩
  · unfold sourceRowOf sourceRowWith
    simp only [caller, fn_, info, stmt, scope, listed, moved, first, second, ↓reduceIte]
    have plain : ({ fn := pt.fn, pos := pt.pos, phase := pt.phase } : SourcePt) = pt := by
      cases pt with
      | mk name pos phase from_ =>
        obtain rfl : from_ = none := caller
        rfl
    rw [plain]
  · unfold symEdgesOf
    simp only [stands, ← named, listed, moved, zero, after, Bool.false_eq_true, ↓reduceIte]
    rfl
  · unfold rowReads
    rw [stands]
    have index : saveIndex prm src fn pt.pos (SPt.of pt).phase = none := by
      simp [saveIndex, stands, SPt.of_plain caller, ← named, listed]
    rw [index]
    refine List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨pm, ?_, rfl⟩))
    unfold heldMoves
    rw [stands]
    simp [SPt.of_plain caller, ← named, listed, moved]
  · unfold pointGroup
    simp only [fn_, Option.bind_some, info, stmt, scope, listed, moved, first, second, ↓reduceIte]

theorem moved_row {pm : PartMove} (caller : pt.caller = none) (fn_ : src.fn? pt.fn = some fn)
    (stands : stmtAt fn.body pt.pos = some s0) (listed : listStage? prm src pt.fn s0.stmt pt.phase = none)
    (moved : statementMove? prm src pt.fn (scopeAt fn pt.pos) s0.stmt = some pm) (first : pt.phase ≠ 0)
    (second : pt.phase ≠ afterPartMove) :
    ∃ pi rd fuel written, ReadAt prm sp src fn pt s0 pi rd fuel written := by
  obtain ⟨pi, rd, fuel, written, _, read⟩ := moved_row_exact (sp := sp) caller fn_ stands listed moved first second
  exact ⟨pi, rd, fuel, written, read⟩

/-- At a phase after the first that is neither the second row of a statement that
moves a part nor a stage of a returned list, the row is that of one statement:
the point's own or, where that moves a part, the one over what its first row
holds. -/
theorem later_row (caller : pt.caller = none) (fn_ : src.fn? pt.fn = some fn) (stands : stmtAt fn.body pt.pos = some s0)
    (listed : listStage? prm src pt.fn s0.stmt pt.phase = none) (first : pt.phase ≠ 0)
    (second : pt.phase ≠ afterPartMove) : ∃ pi rd fuel written, ReadAt prm sp src fn pt s0 pi rd fuel written := by
  cases moved : statementMove? prm src pt.fn (scopeAt fn pt.pos) s0.stmt with
  | none =>
    obtain ⟨pi, _, read⟩ := unrewritten_row_exact (sp := sp) caller fn_ stands listed moved
    exact ⟨pi, _, _, _, read⟩
  | some pm => exact moved_row caller fn_ stands listed moved first second

theorem plain_row (caller : pt.caller = none) (fn_ : src.fn? pt.fn = some fn) (stands : stmtAt fn.body pt.pos = some s0)
    (group : pointGroup prm sp src pt = .plain) :
    ∃ pi rd fuel written, ReadAt prm sp src fn pt s0 pi rd fuel written := by
  obtain ⟨pi, info, stmt, scope, _⟩ := position_info stands
  unfold pointGroup at group
  simp only [fn_, Option.bind_some, info, stmt, scope] at group
  cases listed : listStage? prm src pt.fn s0.stmt pt.phase with
  | some x =>
    exfalso
    obtain ⟨es, i, second⟩ := x
    simp only [listed] at group
    repeat' split at group
    all_goals cases group
  | none =>
    simp only [listed] at group
    cases moved : statementMove? prm src pt.fn (scopeAt fn pt.pos) s0.stmt with
    | none =>
      obtain ⟨pi, _, read⟩ := unrewritten_row_exact (sp := sp) caller fn_ stands listed moved
      exact ⟨pi, _, _, _, read⟩
    | some pm =>
      simp only [moved] at group
      by_cases first : pt.phase = 0
      · rw [ite_eq_left first] at group
        cases group
      · rw [ite_eq_right first] at group
        by_cases second : pt.phase = afterPartMove
        · rw [ite_eq_left second] at group
          cases opening : openingGroup prm sp src pt.fn pm.stmt <;> simp [opening] at group
        · exact moved_row caller fn_ stands listed moved first second

section Begins

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop} {pi : PosInfo} {rd : ActReads (R.setting src)}
  {fuel : Nat} {written : Tree → Tree}

/-- A strand that stands at a statement's row stands as a form is read by. -/
theorem Here.atPoint (h : Here R src m prior s f strand fn s0 st0 inputs) {w : Witness R} {permits : HostPermits}
    (premises : StaticPremises w permits src env entryStart received)
    (read : ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written) :
    AtPoint R src m s f st0 strand fn f.point pi rd fuel := by
  obtain ⟨some_, listed, _⟩ := h.listed premises.accepts premises.reads
  rw [read.edges] at some_ listed
  exact {
    ready := h.ready
    at_ := h.at_
    fn_ := h.fn_
    plain := h.reach_plain
    named := h.named
    pos := rfl
    released := fun pt gone _ mem => premises.reads.places.releases.leaving pt f.readAct gone mem
    bindings := fun q ph => leaving_own (params_own premises.reads h.mem) _ _ q ph
    scope := read.scope
    fuels := read.fuels
    next := read.next
    laws := premises.laws
    wellFormed := h.wellFormed
    formed := fun acts after mem => by
      have all := h.formed _ mem
      rw [actsFormed_append, Bool.and_eq_true] at all
      exact all.1
    listed, some_ }

/-- No act is taken yet, and the row that comes to be executed is the
statement's. -/
theorem Here.begun (h : Here R src m prior s f strand fn s0 st0 inputs)
    (validity : ReadsTrace (R.setting src) (R.history src))
    (row : Code.rowAt (R.code src) f.point f.act = sourceRowOf (R.params src) (R.source src) posInfo f.point f.act)
    (read : ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written) :
    Begun R src m prior s f st0 inputs strand fn f.point pi [] (R.reading src m prior s f) inputs := by
  refine ⟨h.along, ?_⟩
  have stood := Stood.start (m := m) (prior := prior) (s := s) (f := f) (st0 := st0) (strand := strand) validity
  rw [row, read.row f.act, ← h.own] at stood
  exact stood

/-- What a form of the plain group is read by. -/
theorem Here.atRow (h : Here R src m prior s f strand fn s0 st0 inputs) (ordinary : (R.code src).preparationNames f.point = none) {w : Witness R} {permits : HostPermits}
    (premises : StaticPremises w permits src env entryStart received)
    (expressions : ExpressionsTake R src env entryStart m prior)
    (writes : WritesTake R src env entryStart m prior)
    (read : ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written) :
    AtRow R src env entryStart m prior s f st0 strand fn f.point pi rd fuel written :=
  { h.atPoint premises.static read with ordinary, opening := fun first => .inl (read.whole first).2, expressions, writes, reads := read.reads }

end Begins

/-- The phases of the plain group. -/
theorem plain_phase {caller : String} {s : Tree} {phase : Nat} (group : stmtGroup prm sp src caller s phase = .plain) :
    leavePhase 0 ≤ phase ∨ phase = 8 ∨ (phase = 1 ∧ s.prod = "loop_stmt") ∨
      (phase = 0 ∧ openingGroup prm sp src caller s = .plain) := by
  unfold stmtGroup at group
  split at group
  · next le => exact .inl le
  · refine .inr ?_
    split at group
    all_goals first
      | exact .inr (.inr ⟨rfl, group⟩)
      | exact .inl rfl
      | (cases group; done)
      | (split at group <;> cases group; done)
      | skip
    split at group
    · next loop => exact .inr (.inl ⟨rfl, beq_iff_eq.1 loop⟩)
    · split at group <;> cases group

/-- What phase 0 of the plain group evaluates enters no function, starts none
and makes no object, and the statement is one of these. -/
theorem plain_opening {caller : String} {s : Tree} (group : openingGroup prm sp src caller s = .plain) :
    (∀ e ∈ rowExprs s, callOf prm src e = none ∧ declaredCall? prm sp src caller e = none ∧
      spawnOf prm src e = none ∧ objectOf prm src e = none ∧ instanceOf? prm src caller none e = none ∧
      instanceOf? prm src caller (some "spawn") e = none) ∧ propagated? s = none ∧
      (s.prod ∈ ["loop_stmt", "invariant_stmt", "break_stmt", "continue_stmt", "expr_stmt", "give_stmt", "if_stmt",
          "set_stmt"] ∨
        (s.prod = "let_stmt" ∧ formOf s = none ∧ ∀ v, valueForm? s = some v → v.prod = "value_if")) := by
  unfold openingGroup at group
  dsimp only at group
  split at group
  · cases group
  · next made =>
    split at group
    · cases group
    · next returns =>
      split at group
      · cases group
      · next calls =>
        refine ⟨fun e mem => ?_, ?_, ?_⟩
        · have one := List.any_eq_false.1 (Bool.eq_false_iff.2 made) e mem
          have two := List.any_eq_false.1 (Bool.eq_false_iff.2 calls) e mem
          simp only [callsFunction, Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
            at one two
          have start := one.2
          unfold startedCall? at start
          cases spawn : spawnOf prm src e with
          | some pair => obtain ⟨_, _⟩ := pair; simp [spawn] at start
          | none =>
            simp only [spawn, Option.map_eq_none_iff] at start
            exact ⟨two.1.1, two.2, rfl, one.1, two.1.2, start⟩
        · have := (Bool.or_eq_false_iff.1 (Bool.eq_false_iff.2 returns)).2
          simpa using this
        · split at group
          all_goals first
            | (cases group; done)
            | (rename_i kind; exact .inl (by rw [kind]; decide))
            | skip
          next kind =>
          refine .inr ⟨kind, ?_⟩
          split at group
          · cases group
          · next form =>
            refine ⟨by simpa using form, fun v eq => ?_⟩
            rw [eq] at group
            dsimp only at group
            split at group
            · next is => exact beq_iff_eq.1 is
            · cases group

end FormsProof

end Kernel
