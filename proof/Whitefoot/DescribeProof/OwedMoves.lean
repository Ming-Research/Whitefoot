module

public import Whitefoot.DescribeProof.EntryCalls

/-!
# A calling row consumes what its call's arguments move (part L8, #2162)

The symbolic code lists what evaluates a call's arguments at the call's point
(`SymCode.owedCalls`). Where those acts move a whole binding, the row at that point
consumes the binding before it ends in a call (`owed_moves`), so the row's record has
an access that consumes it (`owed_consumes`). The row and the list agree on the one
expression the row evaluates (`EntryCalls.placed_listed`, `CallEdges.symEdges_stage`),
and `MovedRows` relates the two walks over that expression's arguments.
-/

@[expose] public section


namespace Kernel.DescribeProof.OwedMoves

open CallEdges EntryCalls MovedRows
open _root_.Kernel.DescribeProof.Formed (edge_from)

/-- An expression that starts a call has no row that enters a call by it. -/
theorem started_moves {prm : RowParams} {src : Source} {names : List (String × String)} {root caller : String}
    {e : Tree} {callee : String} {as : List (String × Tree)}
    (h : startedCall? prm src caller e = some (callee, as)) : CallMoves prm src names root caller e := by
  obtain ⟨ck, kids, mark⟩ : ∃ ck, e.kids = [.node "call" ck] ∧ hasLeaf ck "spawn" = true := by
    rcases started_cases h with ⟨g, spawned, _⟩ | ⟨t, ts, _, inst, _⟩
    · obtain ⟨ck, call⟩ := SourceStarts.spawnOf_marked spawned
      exact ⟨ck, SourceStarts.spawnCall_shape call⟩
    · obtain ⟨ck, _, kids, mark, _⟩ := startInstance_shape inst
      exact ⟨ck, kids, mark⟩
  refine ⟨fun g as call => ?_, fun t ts inst => ?_⟩
  · simp [callOf, kids, mark] at call
  · simp [instanceOf?, kids, mark] at inst

section Source

variable {R : Reader} {src : SourceProgram} {p : SourcePt} {f : SourceFn} {s0 : Tree} {root : String}
  {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}

/-- The expression a statement's row evaluates holds, in an argument, what the
listed acts move. -/
theorem placed_moves (reads : R.Reads src) (caller : p.caller = none) (hf : f ∈ (R.source src).fns)
    (named : p.fn = f.name) (stands : stmtAt f.body p.pos = some s0)
    (listed : (SPt.of p, before, info) ∈ (R.symbolic src).owedCalls) (moved : MovedAmong root before) {s e : Tree}
    (rowed : Rowed f p s0 s) (at_ : RowCall s e) :
    CallMoves (R.params src) (R.source src) (callNames f p s0) root f.name e := by
  by_cases transfers : Transfers (R.params src) (R.source src) f.name e
  · obtain ⟨ck, kids, marked, _⟩ := transfers
    refine ⟨fun g as call => ?_, fun t ts inst => ?_⟩
    · simp [callOf, kids, marked] at call
    · rw [instance_unmarked inst kids] at marked
      cases marked
  obtain ⟨_, _, _, ⟨dc, _, _, _, made, given⟩ | ⟨_, _, _, _, started⟩⟩ :=
    placed_listed reads caller hf named stands ⟨s, rowed, at_⟩ (fun _ _ _ => transfers) listed (by rw [SPt.of_plain caller]; exact named)
      (by rw [SPt.of_plain caller])
  · exact declared_moves made (given.2.2.1 root moved)
  · exact started_moves started

/-- So does an operand of the transfer the row carries out. -/
theorem transfer_moves (reads : R.Reads src) (caller : p.caller = none) (hf : f ∈ (R.source src).fns)
    (named : p.fn = f.name) (stands : stmtAt f.body p.pos = some s0)
    (listed : (SPt.of p, before, info) ∈ (R.symbolic src).owedCalls) (moved : MovedAmong root before) {s : Tree}
    (rowed : TransferRow f p s0 s) (e : Tree) (as : List Tree) (kind : s.prod = "return_stmt") (at_ : RowCall s e)
    (args : tailArgs (R.params src) (R.source src) f e = some as) :
    ∃ a ∈ as, ArgMoves (R.params src) (R.source src) (rowNames f p.pos s0) root a := by
  obtain ⟨_, _, dc, made, given⟩ := transfer_listed reads caller hf named stands rowed kind at_ (tail_transfers args) listed
  obtain ⟨x, mem, moves⟩ := given.2.2.1 root moved
  obtain rfl := Option.some.inj (args.symm.trans (declared_tail made).2.2.2)
  exact ⟨x.2, List.mem_map_of_mem mem, moves⟩

/-- So does the expression a stage of a result list evaluates. -/
theorem stage_moves (reads : R.Reads src) (caller : p.caller = none) (hf : f ∈ (R.source src).fns)
    (named : p.fn = f.name) (stands : stmtAt f.body p.pos = some s0)
    (listed : (SPt.of p, before, info) ∈ (R.symbolic src).owedCalls) (moved : MovedAmong root before)
    {es : List Tree} {i : Nat} {second : Bool}
    (stage : listStage? (R.params src) (R.source src) f.name s0.stmt p.phase = some (es, i, second)) {e : Tree}
    (expr : listedExpr (scopeAt f p.pos) es i second = some e) :
    CallMoves (R.params src) (R.source src) (stageNames (scopeAt f p.pos) p.pos es i) root f.name e := by
  obtain ⟨g, hg, ed, mem, lies, kind⟩ := owed_edge reads listed
  obtain ⟨here, edgeFn, edgeCaller⟩ := edge_from mem
  rw [SPt.of_plain caller, SPt.of_plain edgeCaller] at lies
  have point : p = ed.src := point_ext (congrArg SPt.fn lies) (congrArg SPt.pos lies)
    (congrArg SPt.phase lies) (caller.trans edgeCaller.symm)
  subst p
  obtain rfl : g = f := Formed.same_of_nodup_map reads.functionKeys g hg f hf (edgeFn.symm.trans named)
  obtain ⟨none_, call, _⟩ := symEdges_stage stands stage here
  rcases kind with ⟨_, _, acts, c, called, eq⟩ | ⟨_, started⟩
  · obtain ⟨e', dc, expr', made, given⟩ := call c called
    obtain rfl := Option.some.inj (expr.symm.trans expr')
    rw [← acts, ← eq] at given
    exact declared_moves made (given.2.2.1 root moved)
  · rw [none_] at started
    cases started

/-- Where the acts listed for a call at `p` move the binding `root`, the row at `p`
consumes it before it ends in a call. -/
theorem owed_moves (reads : R.Reads src) (caller : p.caller = none)
    (listed : (SPt.of p, before, info) ∈ (R.symbolic src).owedCalls) (moved : MovedAmong root before) (act : ActId) :
    MovedRows.Taken (Place.binding act root) (sourceRowOf (R.params src) (R.source src) posInfo p act) := by
  obtain ⟨f, hf, ed, mem, lies, _⟩ := owed_edge reads listed
  obtain ⟨here, edgeFn, edgeCaller⟩ := edge_from mem
  rw [SPt.of_plain caller, SPt.of_plain edgeCaller] at lies
  have point : p = ed.src := point_ext (congrArg SPt.fn lies) (congrArg SPt.pos lies)
    (congrArg SPt.phase lies) (caller.trans edgeCaller.symm)
  have named : p.fn = f.name := point ▸ edgeFn
  rw [← point] at here
  obtain ⟨s0, stands⟩ : ∃ s0, stmtAt f.body p.pos = some s0 := by
    cases stands : stmtAt f.body p.pos with
    | none =>
      unfold symEdgesOf at here
      simp only [stands] at here
      cases here
    | some s0 => exact ⟨s0, rfl⟩
  have phase := symEdges_later stands (List.ne_nil_of_mem here)
  obtain ⟨pi, at_, st, sc⟩ : ∃ pi, posInfo f p.pos = some pi ∧ pi.stmt = s0.stmt ∧ pi.scope = scopeAt f p.pos := by
    unfold posInfo
    rw [stands]
    exact ⟨_, rfl, rfl, rfl⟩
  have fn_ : (R.source src).fn? p.fn = some f := by
    rw [named]
    exact Formed.found_fn reads hf
  have quiet : ∀ {ph : Nat} {row : Row SourcePt}, RowFinishes (BeginsNone ph) row → MovedRows.Taken (Place.binding act root) row :=
    fun h => .of_quiet (h.mono fun c h => by cases c <;> first | exact True.intro | exact h.elim)
  by_cases joined : TransferAt (R.params src) (R.source src) f p s0
  · obtain ⟨fuel, s, e, as, rewritten, kind, sole, args, row⟩ := joined.row caller fn_ stands act
    rw [row]
    exact taken_tailRow (transfer_moves reads caller hf named stands listed moved (.inr ⟨joined.1, rewritten⟩) e as kind
      (.returned kind sole) args)
  unfold sourceRowOf sourceRowWith
  simp only [caller, fn_, at_]
  cases stage : listStage? (R.params src) (R.source src) p.fn pi.stmt p.phase with
  | some x =>
    obtain ⟨es, i, second⟩ := x
    dsimp only
    rw [st, named] at stage
    refine listRow_taken fun e expr => ?_
    rw [sc] at expr ⊢
    rw [named]
    exact stage_moves reads caller hf named stands listed moved stage expr
  | none =>
    dsimp only
    rw [st, named] at stage
    have phase := (phase stage).imp_left fun first => first.resolve_right joined
    cases parts : partMove? pi.scope pi.stmt with
    | none =>
      dsimp only
      have parts' := parts
      rw [sc, st] at parts'
      rcases phase with zero | later | ⟨_, moves⟩ | at_guard
      · refine stmtRow_taken (fun e at_ => ?_) ?_ fun _ guard => absurd (zero.symm.trans guard.1) (by decide)
        · rw [st] at at_
          rw [sc, named, ← rowNames_whole parts', ← callNames_plain (pt := p) fun guard => absurd (zero.symm.trans guard.1) (by decide)]
          exact placed_moves reads caller hf named stands listed moved (.inl ⟨zero, parts', rfl⟩) at_
        rw [st, sc, ← rowNames_whole parts']
        exact transfer_moves reads caller hf named stands listed moved
          (.inl ⟨.inl ⟨zero, parts', rfl⟩, by rw [zero]; decide⟩)
      · exact quiet (stmtRow_quiet (by rw [st]; exact later))
      · rw [parts'] at moves
        cases moves
      · refine stmtRow_taken (fun e at_ => (rowCall_plain at_ (by rw [st]; exact at_guard.2)).elim)
          (fun e as kind => absurd (at_guard.2.symm.trans ((congrArg Tree.prod st).symm.trans kind)) (by decide))
          fun e guard => ?_
        obtain ⟨phase, kind, found, expr⟩ := guard
        rw [st] at kind found
        have there := placed_moves reads caller hf named stands listed moved
          (.inr (.inr ⟨phase, kind, e, found, expr, rfl⟩)) (guardTest_call expr)
        rw [callNames_guard at_guard] at there
        unfold guardScope
        rw [st, sc, named]
        exact there
    | some m =>
      dsimp only
      have parts' := parts
      rw [sc, st] at parts'
      refine MovedRows.Taken.of_ite (fun _ => quiet (holdRow_quiet (ph := 0))) fun notZero => ?_
      rcases phase with zero | later | ⟨eleven, _⟩ | guard
      · exact absurd zero notZero
      · have other : p.phase ≠ afterPartMove := fun h => later_eleven (h ▸ later)
        refine quiet (stmtRow_quiet ?_)
        show laterAt m.stmt.prod (if p.phase = afterPartMove then 0 else p.phase) = true
        rw [ite_eq_right other, Formed.partMove_prod parts']
        exact later
      · refine stmtRow_taken (fun e at_ => ?_) ?_ fun _ guard =>
          absurd ((ite_eq_left eleven).symm.trans guard.1) (by decide)
        · have there := placed_moves reads caller hf named stands listed moved (.inr (.inl ⟨eleven, m, parts', rfl⟩)) at_
          rw [callNames_plain fun guard => absurd (eleven.symm.trans guard.1) (by decide), rowNames_moved parts', ← sc, ← named] at there
          exact there
        have there := transfer_moves reads caller hf named stands listed moved (s := m.stmt)
          (.inl ⟨.inr (.inl ⟨eleven, m, parts', rfl⟩), by rw [eleven]; decide⟩)
        rw [rowNames_moved parts', ← sc] at there
        exact there
      · exact (Kernel.partMove_not_atomic parts' ((Formed.partMove_prod parts').trans guard.2)).elim

/-- A run of that row that ends in a call has an access that consumes the
binding. -/
theorem owed_consumes (reads : R.Reads src) (caller : p.caller = none)
    (listed : (SPt.of p, before, info) ∈ (R.symbolic src).owedCalls) (moved : MovedAmong root before) {act : ActId}
    {reach : StrandReach} {store store' : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (calls : ¬ NoCall ctl) (ran : execRow reach (sourceRowOf (R.params src) (R.source src) posInfo p act) store [] =
      .ok store' events ctl) :
    ∃ a ∈ RowEvent.accesses events, a.kind = .consume ∧ a.place = (Place.binding act root).redirectBy reach.redirect :=
  taken_event reach (owed_moves reads caller listed moved act) calls ran

end Source

end Kernel.DescribeProof.OwedMoves
