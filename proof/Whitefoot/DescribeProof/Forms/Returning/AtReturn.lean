module

public import Whitefoot.DescribeProof.ClauseReads.Invariants
public import Whitefoot.DescribeProof.Forms.Hidden
public import Whitefoot.DescribeProof.Forms.Returning.ScopeHas
public import Whitefoot.DescribeProof.Forms.Returning.Single
public import Whitefoot.DescribeProof.Forms.RootsApart
public import Whitefoot.DescribeProof.Forms.Slots
public import Whitefoot.DescribeProof.HeaderCounters

/-!
# The roots at a return (part L8, #2124)

The parameters are in scope through the row that returns, including one
that propagates a failure. The state has the bindings the return leaves in
scope, but no slots in which the machine keeps results. Neither a reference
passed at entry nor one formed on the way selects a place in those slots.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof
open DescribeProof.RootTypes (part_placed param_binder binding_root binder_chars binder_name binder_no_referent
  Slot Kinds held_chars captureWords machine_first param_char)

private theorem scope_keeps (keeps : Tree → SPos → List (String × String)) {x : String × String} :
    ∀ (pos : SPos) (ss : List Tree) (b : SPos) (env : List (String × String)),
      x ∈ env → x ∈ scopeIn keeps ss b pos env
  | [], _, _, _, mem => by rw [scopeIn]; exact mem
  | [i], ss, b, env, mem => (Scope.mem_lets ss b 0 i env x).2 (.inl mem)
  | i :: k :: rest, ss, b, env, mem => by
    have prior := (Scope.mem_lets ss b 0 i env x).2 (.inl mem)
    simp only [scopeIn]
    split
    · split
      · exact scope_keeps keeps rest _ _ _ (List.mem_append_right _ (List.mem_append_right _ prior))
      · exact List.mem_append_right _ (List.mem_append_right _ prior)
    · exact prior

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
  {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree} {st0 : State (R.setting src)} {inputs : SValuation → Prop}
  {w : Witness R} {permits : HostPermits} {pos : SPos} {phase : Nat}

/-- A function's entry in the code has exactly its parameter names. -/
private theorem entry_names (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env entryStart received)
    {start : SPt} {sig : EntrySig (R.setting src)} (begins : SymCode.into (R.symbolic src) start = .entry sig)
    (same : start.fn = f.point.fn) : sig.params.map (·.1) = fn.params := by
  have mem := HeaderCounters.into_mem begins nofun
  rw [Formed.symbolic_table] at mem
  obtain ⟨g, hg, mem⟩ := List.mem_flatMap.1 mem
  have named : start.fn = g.name := Formed.part_named R src premises.reads hg _ mem
  have eq := Formed.same_of_nodup_map premises.reads.functionKeys g hg fn h.mem
    (named.symm.trans (same.trans h.named))
  subst g
  obtain ⟨settled, sig', entry, counts, _, table, _⟩ :=
    part_placed R src premises.accepts premises.reads premises.laws h.mem
  rw [table] at mem
  have own : ∀ x ∈ settled, HeaderCounters.OwnCounter x.2 := by
    intro x hx b counted
    obtain ⟨_, _, _, _, _, root, _⟩ := counts x hx b counted
    rw [root]
    exact (own_binder _ _).1
  rcases HeaderCounters.table_own own entry mem with plain | eq | ⟨_, _, _, eq, _⟩
  · exact plain.elim
  · cases eq
    obtain ⟨_, found, _, names, _⟩ := premises.reads.entry fn h.mem
    cases entry.symm.trans found
    exact names
  · cases eq

/-- Parameters belong to the initial environment of every statement and
cannot be waiting for a start to bind them. -/
theorem Here.return_params (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env entryStart received)
    (point : f.point = ⟨fn.name, pos, phase, none⟩) (five : phase ≠ 5) (six : phase ≠ 6)
    (around : [4, 9, 12, 13, 14].contains phase = false ∨ atomicAround fn.body pos = none) :
    ∀ start sig, SymCode.into (R.symbolic src) start = .entry sig → start.fn = f.point.fn →
      ∀ x ∈ sig.params.map (·.1), HasRoot st0 x := by
  intro start sig begins same x mem
  rw [entry_names h premises begins same] at mem
  have state := h.state
  have stands := h.stands
  rw [point] at state stands
  refine Scope.due_has premises.accepts premises.reads premises.laws h.mem (z := x) (List.mem_append_left _ mem)
    (Scope.due_based premises.reads h.mem stands five six around ⟨?_, ?_⟩) state
  · unfold rootsBefore
    exact List.mem_map.2 ⟨(x, x), scope_keeps _ _ _ _ _ (List.mem_map.2 ⟨x, List.mem_reverse.2 mem, rfl⟩), rfl⟩
  · intro q _ bound
    unfold Scope.own at bound
    split at bound
    · obtain ⟨y, _, eq⟩ := List.mem_map.1 bound
      exact param_binder premises.reads h.mem mem y q eq.symm
    · cases bound

/-- The entry store comes from a machine of this execution. Its references
can only name places open to the source, even after a parameter is rebound. -/
theorem Here.given_apart (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (ex : Execution (R.started src entryStart received) env (m :: prior))
    {aside : List String} (kept : ∀ y ∈ aside, Kept pos y) : GivenApart R src m prior s f aside := by
  obtain ⟨v, holds, _⟩ := h.admits
  obtain ⟨n, mem, entry⟩ := traced_entry h.walked.traced ⟨v, holds⟩
  obtain ⟨later, earlier, eq⟩ := List.append_of_mem mem
  have plain := reached_plain premises free (newest_reached (execution_suffix _ n earlier ex ⟨later, eq.symm⟩))
  intro _ _ _ _ _ _ p held _ got _ q sel y hy
  rw [entry] at got
  have target : q ∈ held.targets.getD [] := by cases held <;> exact sel
  exact open_root (kept y hy).reserved (plain.store.get got q (List.mem_append_left _ target))

/-- A slot kept for the row has no reference into it in the trace or in
the records of any prefix of that row. -/
theorem return_slot_free (premises : DescribePremises w permits src env entryStart received) (plain : m.Plain)
    {x : String} (reserved : ¬ OpenName x) : SlotFree R src m f strand x :=
  ⟨reserved, reserved_unreferred plain reserved, fun _ _ _ path =>
    open_apart (prefix_plain (SiteCode.rowAt_plain premises.contexts.names f.point f.act) plain.store path).2.2 reserved⟩

theorem return_unselected (premises : DescribePremises w permits src env entryStart received) (plain : m.Plain)
    {names : List String} (kept : ∀ x ∈ names, Kept pos x) :
    ReturnSlotsUnselected m strand.reach (Code.rowAt (R.code src) f.point f.act) f.readAct names := by
  have each : ∀ x ∈ names, SlotFree R src m f strand x := fun x mem =>
    return_slot_free premises plain (kept x mem).reserved
  exact ⟨fun x mem => (each x mem).trace, fun x mem => (each x mem).records⟩

theorem Here.root_kind (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env entryStart received) {x : String} (has : HasRoot st0 x) :
    Slot x ∨ Kinds fn x := by
  by_cases slot : Slot x
  · exact .inl slot
  obtain ⟨ver, found⟩ := Option.isSome_iff_exists.1 (Scope.root_version has)
  obtain ⟨wf, typed⟩ := (RootTypes.coded R src premises.accepts premises.reads premises.laws h.mem).rows
    f.point h.named st0 h.state h.caller
  obtain ⟨ty, there⟩ := StateProof.Writes.version_typed wf found
  exact .inr ((typed x ty (RootTypes.rootTyOf_some found there)).kind slot)

/-- List elements have unkeyed names. Every binder of the body has an
`@`, a referent ends in `^`, and a parameter cannot contain `#`. -/
theorem Here.list_off (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env entryStart received) (i : Nat) :
    ¬ HasRoot st0 s!"#list{i}" := by
  intro has
  have chars : (s!"#list{i}").toList = "#list".toList ++ (toString i).toList := by
    show ("#list" ++ toString i).toList = _
    rw [String.toList_append]
  have free : ∀ c, c ∉ "#list".toList → c.isDigit = false → c ∉ (s!"#list{i}").toList := by
    intro c no digit mem
    rw [chars] at mem
    exact Bool.false_ne_true (digit.symm.trans (L3.digits_toList i c ((List.mem_append.1 mem).resolve_left no)))
  have apart : ∀ x q, s!"#list{i}" ≠ binderName x q := by
    intro x q eq
    refine free '@' (by decide +kernel) (by decide) ?_
    rw [eq, binder_chars]
    exact List.mem_append_right _ List.mem_cons_self
  rcases h.root_kind premises has with ⟨_, _, eq⟩ | bind | ⟨y, _, eq⟩ | ⟨_, _, _, eq⟩ | ⟨k, eq⟩
  · exact apart _ _ eq
  · rcases binding_root premises.reads h.mem bind with param | ⟨_, _, eq, _⟩
    · refine param_char premises.reads h.mem param (c := '#') (by decide) ?_
      rw [chars]
      exact List.mem_append_left _ (by decide +kernel)
    · exact apart _ _ eq
  · refine free '^' (by decide +kernel) (by decide) ?_
    rw [eq, referentName, String.toList_append]
    exact List.mem_append_right _ (by decide +kernel)
  · exact apart _ _ eq
  · have head := congrArg (fun x => x.toList.head?) eq
    rw [show (s!"#list{i}").toList.head? = some '#' by
      rw [chars, show "#list".toList = ['#', 'l', 'i', 's', 't'] by decide +kernel]
      rfl, RootTypes.constant_head] at head
    cases head

/-- Neither a result slot nor the slot from which the row takes a single
value is a state root. Both kinds of slots start with `#r`. -/
theorem Here.return_off (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env entryStart received) {name : String} {stmt : Tree} :
    ∀ x ∈ slotNames fn pos ++ takenNames (R.params src) (R.source src) name stmt pos, ¬ HasRoot st0 x := by
  intro x mem has
  obtain ⟨word, key, rest, chars⟩ : ∃ word, x = binderName word pos ∧
      ∃ rest, word.toList = '#' :: 'r' :: rest := by
    rcases List.mem_append.1 mem with mem | mem
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 mem
      refine ⟨"#" ++ ("ret" ++ toString i), rfl, ['e', 't'] ++ (toString i).toList, ?_⟩
      rw [String.toList_append, String.toList_append, show "#".toList = ['#'] by decide,
        show "ret".toList = ['r', 'e', 't'] by decide]
      rfl
    · unfold takenNames at mem
      split at mem
      · split at mem
        · exact ⟨"#" ++ "result", List.mem_singleton.1 mem, ['e', 's', 'u', 'l', 't'], by decide +kernel⟩
        · cases mem
      · cases mem
  subst x
  have second : ∀ y : String, word = y → y.toList[1]? = some 'r' := fun y eq => by rw [← eq, chars] <;> rfl
  rcases h.root_kind premises has with ⟨n, _, eq⟩ | bind | ⟨y, _, eq⟩ | ⟨w', hw, _, eq⟩ | ⟨k, eq⟩
  · have bad := second _ (binder_name eq)
    rw [held_chars] at bad
    exact absurd bad (by simp)
  · rcases binding_root premises.reads h.mem bind with param | ⟨y, _, eq, kind⟩
    · exact param_binder premises.reads h.mem param _ _ rfl
    · have same := binder_name eq
      subst y
      rcases kind with ordinary | capture
      · exact ordinary.1 (by rw [chars] <;> rfl)
      · exact (show ∀ w ∈ captureWords, w.toList[1]? ≠ some 'r' by decide +kernel) _ capture (second _ rfl)
  · exact binder_no_referent _ _ _ eq
  · have first := machine_first w' hw
    rw [← binder_name eq, chars] at first
    cases first
  · have head := congrArg (fun x => x.toList.head?) eq
    rw [show (binderName word pos).toList.head? = some '#' by rw [RootTypes.binder_chars, chars] <;> rfl,
      RootTypes.constant_head] at head
    cases head

/-- Collect the facts about the machine and the state used after the row
has evaluated its return value or selected the failure arm. The row and the
edges are those of the statement at `phase`, and the frame stands at `q`, which
has the same scope: a statement that moved a part evaluates its values there. -/
theorem Here.returns_at (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (ex : Execution (R.started src entryStart received) env (m :: prior))
    {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel q : Nat}
    (point : f.point = ⟨fn.name, pos, q, none⟩) (early : [4, 9, 12, 13, 14].contains q = false) (lt : q < 20)
    (five : q ≠ 5) (six : q ≠ 6) (scope : pointScopeBy posInfo fn pos phase = pointScopeBy posInfo fn pos q)
    (kind : s0.stmt.prod = "return_stmt" ∨ s0.stmt.prod = "let_stmt" ∧ hasNode s0.stmt.kids "propagate_let_rhs" = true)
    (statement : RootTypes.rowStmt fn pos s0 = pi.stmt) (after : bindsAfter pi.stmt = bindsAfter s0)
    (ends : EndsBy R src m prior s f st0 inputs strand
      (stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨fn.name, pos, phase, none⟩ pi.stmt rd fuel)) :
    Returns R src m prior s f st0 inputs strand fn pi rd fuel fn.name pos phase s0 := by
  have reach := newest_reached ex
  have stands : stmtAt fn.body pos = some s0 := by simpa only [point] using h.stands
  have state := h.state
  rw [point] at state
  have same : returnScope posInfo fn pi.stmt pos phase [] = returnScope posInfo fn pi.stmt pos q [] := by
    unfold returnScope
    rw [scope]
  refine {
    here := h
    accepts := premises.accepts
    reads := premises.reads
    history := premises.validity
    stands := stands
    statement
    kind := kind.imp_right And.left
    each := premises.reads.places.releases
    ends
    apart := return_unselected premises (reached_plain premises free reach) (pos := pos) (fun _ mem => kept_own mem)
    off := h.return_off premises
    names := fun x mem => (pointScope_own (params_own premises.reads h.mem) pos phase x
      (Scope.return_scope stands after mem).1).1
    before := fun _ mem => by
      rw [same] at mem
      obtain ⟨pointScope, notOwn⟩ := Scope.return_scope stands after mem
      exact (Scope.scope_due premises.reads h.mem stands kind lt five six pointScope notOwn).1
    paramNames := fun _ _ begins same => entry_names h premises begins same
    inScope := by
      rw [same]
      exact Scope.scope_has premises.accepts premises.reads premises.laws h.mem stands kind after lt five six state
    stays := fun outside _ _ _ x mem _ _ found => by
      rw [same] at mem
      exact Scope.scope_stays premises.accepts premises.reads premises.laws h.mem stands outside kind after lt five six
        found x mem
    params := h.return_params premises point five six (.inl early)
    outer := fun _ kept => h.given_apart premises free ex kept }

/-- The same where the frame stands at the phase of the row. -/
theorem Here.returns (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (ex : Execution (R.started src entryStart received) env (m :: prior))
    {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat}
    (point : f.point = ⟨fn.name, pos, phase, none⟩) (low : phase = 0 ∨ phase = 1 ∨ phase = 17)
    (kind : s0.stmt.prod = "return_stmt" ∨ s0.stmt.prod = "let_stmt" ∧ hasNode s0.stmt.kids "propagate_let_rhs" = true)
    (statement : RootTypes.rowStmt fn pos s0 = pi.stmt) (after : bindsAfter pi.stmt = bindsAfter s0)
    (listed : symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point =
      stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨fn.name, pos, phase, none⟩ pi.stmt rd fuel) :
    Returns R src m prior s f st0 inputs strand fn pi rd fuel fn.name pos phase s0 :=
  h.returns_at premises free ex point (by rcases low with rfl | rfl | rfl <;> decide) (by omega) (by omega) (by omega) rfl
    kind statement after (ends_listed h premises.laws premises.accepts premises.reads premises.validity fun e mem => by
      rw [listed]
      exact mem)

end Kernel.FormsProof
