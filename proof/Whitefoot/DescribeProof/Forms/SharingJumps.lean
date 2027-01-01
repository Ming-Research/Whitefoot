module

public import Whitefoot.DescribeProof.Forms.ObjectGoes
public import Whitefoot.DescribeProof.Forms.PlainGroup
public import Whitefoot.DescribeProof.Forms.Shared

/-!
# The later points of the sharing group (part L8, #2123)

After its first row a statement of the sharing group stands at a join, past it, at
the completion of an atomic statement, past one that a jump or a delivery leaves,
or at the release of a value no binding takes (`sharing_phase`). A join is a call's
edge, which the group does not speak of (`joining_passes`). Past the join, past the
completion and at the release the row only goes on (`jumping_takes`), to a point
that lists no hidden slot (`jumping_landed`), so the step took the edge's acts
(`jumping_goes`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed DescribeProof.SiteTargets

/-! ## The phases -/

section Phases

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {fn : SourceFn}
  {pt : SourcePt} {s0 s : Tree} {rd : ActReads σ} {fuel : Nat}

/-- The phases of the sharing group after the first. -/
theorem sharing_phase {caller : String} {phase : Nat} (group : stmtGroup prm sp src caller s phase = .sharing) (later : phase ≠ 0) :
    phase = 5 ∨ phase = 7 ∨ phase = 12 ∨ phase = 6 ∨ phase = 15 ∨
      (phase = 13 ∧ s.prod ≠ "return_stmt" ∧ s.prod ≠ "let_stmt") := by
  unfold stmtGroup at group
  split at group
  · cases group
  · split at group
    all_goals first
      | exact absurd rfl later
      | exact .inl rfl
      | exact .inr (.inl rfl)
      | exact .inr (.inr (.inl rfl))
      | exact .inr (.inr (.inr (.inl rfl)))
      | exact .inr (.inr (.inr (.inr (.inl rfl))))
      | (cases group; done)
      | skip
    · split at group
      · cases group
      · next other =>
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at other
        exact .inr (.inr (.inr (.inr (.inr ⟨rfl, other⟩))))
    · split at group
      · cases group
      · split at group <;> cases group

/-- The edge of a join is a call's, and none ends the activation. -/
theorem joining_edges {name : String} {pos : SPos} {caller : Option SiteCaller} {e : SymEdge σ}
    (mem : e ∈ stmtEdges prm sp src fn ⟨name, pos, 5, caller⟩ s rd fuel) : (∃ c, e.call = some c) ∧ e.exit = none := by
  have early5 : (leavePhase 0 ≤ 5) = False := eq_false (by decide)
  have made : ∀ {established : List String} {k : Nat} {q : Option Arrival} {acts : List (Act σ)} {c : SymCall σ}
      {owns : List (String × String)}, e ∈ mkEdge fn ⟨name, pos, 5, caller⟩ established k q acts (some c) owns →
      (∃ c, e.call = some c) ∧ e.exit = none := by
    intro established k q acts c owns mem
    unfold mkEdge at mem
    obtain ⟨t, _, eq⟩ := List.mem_map.1 mem
    subst eq
    exact ⟨⟨_, rfl⟩, rfl⟩
  simp only [stmtEdges, early5, ↓reduceIte] at mem
  split at mem
  · split at mem
    · exact made mem
    · cases mem
  · cases mem

/-- A point with an edge at phase 7 ends an atomic block. -/
theorem ending_kind {name : String} {pos : SPos} {caller : Option SiteCaller}
    (some_ : stmtEdges prm sp src fn ⟨name, pos, 7, caller⟩ s rd fuel ≠ []) : s.prod = "atomic_stmt" := by
  simp only [stmtEdges, early7, ↓reduceIte] at some_
  split at some_ <;> first
    | (exact absurd rfl some_)
    | (exact tested_kind (by decide) (by decide) (by assumption))
    | (exfalso; omega)

/-- An edge past a join, or past a completion a jump or a delivery makes, goes
where control comes to from another statement. -/
theorem jumping_lands (stands : stmtAt fn.body pt.pos = some s0)
    (at_ : pt.phase = 6 ∨ (pt.phase = 13 ∧ s.prod ≠ "return_stmt" ∧ s.prod ≠ "let_stmt")) :
    ∀ e ∈ stmtEdges prm sp src fn pt s rd fuel, Landed fn pt e := by
  intro e mem
  rcases at_ with six | ⟨late, ret, lets⟩
  · obtain ⟨name, pos, phase, caller⟩ := pt
    obtain rfl : phase = 6 := six
    simp only [stmtEdges, early6, ↓reduceIte] at mem
    split at mem
    · refine mk_landed (fun a eq => ?_) e mem
      have eq : joinTarget fn.body pos.dropLast _ _ = some a := eq
      unfold joinTarget at eq
      rw [resumed_stays stands eq]
      exact .inl (resume_came _ _ _ _ _ eq)
    · cases mem
  · have resumes := resumes_of_edge late (List.ne_nil_of_mem mem)
    obtain ⟨name, pos, phase, caller⟩ := pt
    obtain rfl : phase = 13 := late
    have goes : ∀ (a : Arrival), throughCompletion fn.body pos 13 a = a := fun a => by simp [throughCompletion]
    rcases resumes with kind | kind | kind | kind | kind
    · exact absurd kind ret
    · exact absurd kind lets
    all_goals have test : testKind? s = none := by simp [testKind?, valueForm?, kind]
    · simp only [stmtEdges, early13, test, kind, Option.getD_none, ↓reduceIte] at mem
      refine mk_landed (fun a eq => ?_) e mem
      obtain ⟨⟨q, _⟩, _, next⟩ := Option.bind_eq_some_iff.1 eq
      rw [goes]
      exact .inl (following_came next)
    · simp only [stmtEdges, early13, test, kind, Option.getD_none, ↓reduceIte] at mem
      split at mem
      · refine mk_landed (fun a eq => ?_) e mem
        rw [goes]
        exact .inl (following_came eq)
      · cases mem
    · simp only [stmtEdges, early13, test, kind, Option.getD_none, ↓reduceIte] at mem
      split at mem
      · split at mem
        · next counted =>
          refine mk_landed (fun a eq => ?_) e mem
          rw [goes]
          cases eq
          exact .inl (.inr (.inr (.inr (.inr ⟨rfl, beq_iff_eq.1 counted⟩))))
        · refine mk_landed (fun a eq => ?_) e mem
          rw [goes]
          exact .inl (enter_came eq)
      · cases mem

/-- Only a call's or an object's statement releases a value at its own phase, and
its edge there goes to its last phase. -/
theorem release_edge {name : String} {pos : SPos} {caller : Option SiteCaller}
    (stands : stmtAt fn.body pos = some s0) {e : SymEdge σ}
    (mem : e ∈ stmtEdges prm sp src fn ⟨name, pos, 15, caller⟩ s rd fuel) :
    s.prod = "expr_stmt" ∧ e.dst = { fn := name, pos, phase := 1 } := by
  have kind : s.prod = "expr_stmt" := by
    have some_ := List.ne_nil_of_mem mem
    simp only [stmtEdges, early15, ↓reduceIte] at some_
    split at some_ <;> first
      | (exact absurd rfl some_)
      | (exact tested_kind (by decide) (by decide) (by assumption))
      | (exfalso; omega)
  refine ⟨kind, ?_⟩
  have test : testKind? s = none := by simp [testKind?, valueForm?, kind]
  simp only [stmtEdges, early15, test, kind, Option.getD_none, ↓reduceIte] at mem
  unfold mkEdge at mem
  rw [Option.map_some, show throughCompletion fn.body pos 15 ((pos, 1), []) = ((pos, 1), []) from stays_here stands]
    at mem
  rw [List.mem_singleton.1 mem]

end Phases

/-! ## A join -/

section Joins

variable {R : Reader} {src : SourceProgram} {fn : SourceFn}

/-- The code goes on from the source of a call's edge once the call returns. -/
theorem called_passes (accepts : R.Accepts src) (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none)
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of p) = some st)
    (found : (R.source src).fn? p.fn = some fn) {e : SymEdge (R.setting src)}
    (edge : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn p) (goes : e.exit = none)
    {c : SymCall (R.setting src)} (called : e.call = some c) : PassesCall (R.symbolic src) (SPt.of p) := by
  obtain ⟨hf, source, live⟩ := edge_live accepts reads caller state found edge goes
  obtain ⟨settled, table, _, _⟩ := part_nexts R src fn
  obtain ⟨sig, entry, _⟩ := reads.entry fn hf
  obtain ⟨leaves, after, shape⟩ : ∃ leaves after, chainOf fn ((R.stateParams src).localInvariant fn) e =
      (e, passChain fn ((R.stateParams src).localInvariant fn) (SPt.of e.src) s!"edge {e.k}" (e.callPoint, leaves)
        e.passed 0 [(e.callPoint, .continuation (SPt.of e.src) e.acts c.info after)]) :=
    ⟨_, _, by unfold chainOf; rw [called]⟩
  have there : (e.callPoint, (.continuation (SPt.of e.src) e.acts c.info after : Into (R.setting src) SPt)) ∈
      (R.symbolic src).table := by
    rw [symbolic_table]
    refine List.mem_flatMap.2 ⟨fn, hf, ?_⟩
    show _ ∈ (partOf R src fn).table
    rw [table, buildFn_table (R.params src) (R.stateParams src) (R.source src) fn settled entry]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
    unfold fnPointsOnEdges EdgeLayout.chainPoints fnChains
    refine List.mem_filterMap.mpr ⟨(e.callPoint, Into.continuation (SPt.of e.src) e.acts c.info after),
      List.mem_flatMap.mpr ⟨chainOf fn ((R.stateParams src).localInvariant fn) e,
        List.mem_map.mpr ⟨e, live, rfl⟩, ?_⟩, rfl⟩
    obtain ⟨new, list, _⟩ :=
      passChain_facts fn ((R.stateParams src).localInvariant fn) (SPt.of e.src) s!"edge {e.k}" e.passed
        (e.callPoint, leaves) 0 [(e.callPoint, .continuation (SPt.of e.src) e.acts c.info after)]
    rw [shape]
    show _ ∈ (passChain fn ((R.stateParams src).localInvariant fn) (SPt.of e.src) s!"edge {e.k}" (e.callPoint, leaves)
      e.passed 0 [(e.callPoint, .continuation (SPt.of e.src) e.acts c.info after)]).1
    rw [list]
    simp
  refine ⟨e.callPoint, e.acts, c.info, after, ?_⟩
  rw [← source]
  exact into_entry (table_nodup R src reads) there

end Joins

/-! ## The rows that only go on -/

section Rows

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m m1 : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f g : Frame SourcePt} {strand st1 : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

/-- At a later phase the statement read for the point, and which phase it is. -/
theorem later_sharing (H : Here R src m prior s f strand fn s0 st0 inputs) (later : f.point.phase ≠ 0)
    (second : f.point.phase ≠ afterPartMove) (group : R.rowGroup src f.point = .sharing) :
    ∃ pi rd fuel written,
      ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written ∧
      (f.point.phase = 5 ∨ f.point.phase = 7 ∨ f.point.phase = 12 ∨ f.point.phase = 6 ∨ f.point.phase = 15 ∨
        (f.point.phase = 13 ∧ pi.stmt.prod ≠ "return_stmt" ∧ pi.stmt.prod ≠ "let_stmt")) := by
  have listed : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none := by
    cases listed : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase with
    | none => rfl
    | some x =>
      exfalso
      obtain ⟨es, i, other⟩ := x
      obtain ⟨pi, info, stmt, _, _, _⟩ := position_info H.stands
      have group : pointGroup (R.params src) (R.stateParams src) (R.source src) f.point = .sharing := group
      unfold pointGroup at group
      simp only [H.fn_, Option.bind_some, info, stmt, listed, later, ↓reduceIte] at group
      cases group
  obtain ⟨pi, rd, fuel, written, read⟩ := later_row (sp := R.stateParams src) H.caller H.fn_ H.stands listed later
    second
  exact ⟨pi, rd, fuel, written, read, sharing_phase (read.group.trans group) later⟩

/-- A join passes a call. -/
theorem joining_passes (accepts : R.Accepts src) (reads : R.Reads src)
    (H : Here R src m prior s f strand fn s0 st0 inputs)
    (group : R.rowGroup src f.point = .sharing) (join : f.point.phase = 5) :
    PassesCall (R.symbolic src) (SPt.of f.point) := by
  obtain ⟨pi, rd, fuel, _, read, _⟩ := later_sharing H (by rw [join]; decide) (by rw [join]; decide) group
  have some_ := (H.listed accepts reads).1
  obtain ⟨e, mem⟩ := List.exists_mem_of_ne_nil _ some_
  have mem' := mem
  rw [read.edges, show f.point = ⟨f.point.fn, f.point.pos, 5, f.point.caller⟩ by rw [← join]] at mem'
  obtain ⟨⟨c, called⟩, noExit⟩ := joining_edges mem'
  exact called_passes accepts reads H.caller H.state H.fn_ mem noExit called

/-- The row past a join or a completion, or of a release, as one statement gives
it. -/
theorem jumping_form {pt : SourcePt} {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat}
    {written : Tree → Tree} {acc : List RowEvent} {a : ArrivalAt (R.setting src)} {held : SValuation → Prop}
    (row : AtRow R src env entryStart m prior s f st0 strand fn pt pi rd fuel written) (caller : pt.caller = none)
    (stands : stmtAt fn.body pt.pos = some s0) (kind : pi.stmt.prod = s0.stmt.prod)
    (at_ : pt.phase = 6 ∨ pt.phase = 15 ∨
      (pt.phase = 13 ∧ pi.stmt.prod ≠ "return_stmt" ∧ pi.stmt.prod ≠ "let_stmt"))
    (unnamed : SlotsApart st0) (begun : Begun R src m prior s f st0 inputs strand fn pt pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn pt pi rd fuel a.store acc := by
  obtain ⟨name, pos, phase, from_⟩ := pt
  obtain rfl : from_ = none := caller
  rcases at_ with six | release | ⟨late, ret, lets⟩
  · obtain rfl : phase = 6 := six
    exact joined_takes row.toAtPoint begun
  · obtain rfl : phase = 15 := release
    obtain ⟨e, mem⟩ := List.exists_mem_of_ne_nil _ row.some_
    have is := (release_edge stands mem).1
    exact released_takes stands (kind.symm.trans is) is (fun y there => (unnamed y there).2 pos) begun
  · obtain rfl : phase = 13 := late
    rcases resumes_of_edge rfl row.some_ with is | is | is | is | is
    · exact absurd is ret
    · exact absurd is lets
    · cases init : enclosingInit fn.body pos with
      | none =>
        have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, is]
        refine absurd ?_ row.some_
        simp only [stmtEdges, early13, test, is, init, Option.getD_none, Option.bind_none, ↓reduceIte] <;> rfl
      | some q =>
        cases expr : pi.stmt.kids.find? (·.prod == "expr") with
        | some e => exact give_after_takes row is (.inr rfl) init expr begun
        | none =>
          unfold Takes
          simp only [stmtRow, early13, is, init, expr, ↓reduceIte]
          exact does_outside fun owner => absurd owner (by decide +kernel)
    · exact break_takes row is (.inr rfl) begun
    · exact continue_takes row is (.inr rfl) begun

/-- So the row at such a point goes on by an edge of the point. -/
theorem jumping_takes {w : Witness R} {permits : HostPermits}
    (premises : DescribePremises w permits src env entryStart received)
    (expressions : ExpressionsTake R src env entryStart m prior) (writes : WritesTake R src env entryStart m prior)
    (H : Here R src m prior s f strand fn s0 st0 inputs) (group : R.rowGroup src f.point = .sharing)
    (at_ : f.point.phase = 6 ∨ f.point.phase = 15 ∨ f.point.phase = 13) :
    Does strand.reach
      (Went R src m prior s f st0 inputs strand.reach
        (symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point))
      (R.SiteReached src) (Code.rowAt (R.code src) f.point f.act) m.store [] := by
  have source := H.later (by omega) (by omega)
  obtain ⟨pi, rd, fuel, written, read, which⟩ := later_sharing H (by omega)
    (by show f.point.phase ≠ 11; omega) group
  have takes := jumping_form (H.atRow (H.after_start (by omega)) premises.static expressions writes read) H.caller H.stands read.kind (by
      rcases which with h | h | h | h | h | h
      · omega
      · omega
      · omega
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h))
    (slots_apart H premises.accepts premises.reads premises.laws) (H.begun premises.validity source read)
  rw [source, read.row, read.edges, ← H.own]
  exact takes

/-- Its edge goes to a point of the function that lists no hidden slot. -/
theorem jumping_landed (reads : R.Reads src) (H : Here R src m prior s f strand fn s0 st0 inputs)
    (group : R.rowGroup src f.point = .sharing)
    (at_ : f.point.phase = 6 ∨ f.point.phase = 15 ∨ f.point.phase = 13) {e : SymEdge (R.setting src)}
    (edge_ : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point) :
    e.dst.caller = none ∧ hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) e.dst f.act) e.dst f.act = [] := by
  obtain ⟨pi, rd, fuel, written, read, which⟩ := later_sharing H (by omega)
    (by show f.point.phase ≠ 11; omega) group
  rw [read.edges] at edge_
  by_cases release : f.point.phase = 15
  · have here : f.point = ⟨f.point.fn, f.point.pos, 15, f.point.caller⟩ := by rw [← release]
    rw [here] at edge_
    obtain ⟨kind, dst⟩ := release_edge H.stands edge_
    have own : s0.stmt.prod = "expr_stmt" := read.kind.symm.trans kind
    rw [dst]
    refine ⟨rfl, slots_unread ?_ H.fn_ H.stands (by rw [own]; decide)⟩
    refine unread_coded rfl (by simp [runLeavePhase, loopLaunchPhase]) ?_
    obtain ⟨pi', _, _, _, next⟩ := later_row (prm := R.params src) (sp := R.stateParams src) (src := R.source src)
      (pt := { fn := f.point.fn, pos := f.point.pos, phase := 1 }) rfl H.fn_ H.stands (by simp [listStage?])
      Nat.one_ne_zero (by show 1 ≠ 11; decide)
    have kind' : pi'.stmt.prod = "expr_stmt" := next.kind.trans own
    rw [next.row]
    simp only [stmtRow, early1, kind', ↓reduceIte]
    exact unread_edge
  · have landed := jumping_lands H.stands (by
      rcases which with h | h | h | h | h | h
      · omega
      · omega
      · omega
      · exact .inl h
      · exact absurd h release
      · exact .inr h) e edge_
    exact ⟨landed.2.1, plain_slots reads H.mem H.fn_ H.stands (fun zero => absurd zero (by omega)) landed f.act⟩

/-- The step of such a row took an edge of its point. -/
theorem jumping_goes {w : Witness R} {permits : HostPermits}
    (premises : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    (others : OthersKeep R src env m prior) (expressions : ExpressionsTake R src env entryStart m prior)
    (writes : WritesTake R src env entryStart m prior) (H : Here R src m prior s f strand fn s0 st0 inputs)
    (group : R.rowGroup src f.point = .sharing)
    (at_ : f.point.phase = 6 ∨ f.point.phase = 15 ∨ f.point.phase = 13) {t : Store} {events : List RowEvent}
    {c : Control SourcePt}
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c)
    (step : stepBy (R.started src entryStart received) env m s = some m1) (found : m1.strand? s = some st1)
    (on : st1.goesOn = some g) :
    match (generalizing := false) c with
    | .scopeExit names rel _ =>
      let gone := names.map (Root.binding f.act)
      R.EdgeTaken src m prior s f g m1 st1 (R.leftView src m s g strand.reach t events gone rel) gone
    | _ => R.EdgeTaken src m prior s f g m1 st1 m1.view [] := by
  obtain ⟨e, edge_, noCall, noExit, noState, made, own, extra, roots, aside, a, out, going⟩ :=
    (jumping_takes premises expressions writes H group at_).1 _ _ _ ran
  obtain ⟨caller, slots⟩ := jumping_landed premises.reads H group at_ edge_
  have took := went_taken premises.validity (ExitHistory.recording (premises.runsAt free reach).source)
    (reached_bare reach) H.ready
    H.at_ H.reach_plain H.own ran step H.fn_ edge_ noCall noExit noState H.started going
    (edge_closes H (premises.runsAt free reach)
      (machine_plain premises.static
        (fun u source before step => premises.contexts.places u m source before (free u before) step) reach) others writes ran edge_ noCall noExit (fun _ => by omega) slots going)
    (((SourcePt.reading_plain caller).1 _).trans H.own.symm) found on
  cases c <;> exact took

end Rows

/-! ## From the later rows to the group's three claims about ready strands -/

section Later

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
  {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree} {st0 : State (R.setting src)} {inputs : SValuation → Prop}

/-- Only starting the join and completing an atomic statement remain beside the
jumps. Neither evaluates an operand. -/
theorem later_sharing_row {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env entryStart received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (so : DescribedSoFar (R := R) src env entryStart received m prior)
    (described : R.Described src env entryStart (m :: prior)) (others : OthersKeep R src env m prior)
    (expressions : ExpressionsTake R src env entryStart m prior) (writes : WritesTake R src env entryStart m prior)
    (H : Here R src m prior s f strand fn s0 st0 inputs) (group : R.rowGroup src f.point = .sharing)
    (later : f.point.phase ≠ 0) (second : f.point.phase ≠ afterPartMove) :
    SharingRow R src env m prior s f strand := by
  obtain ⟨pi, rd, fuel, written, read, which⟩ := later_sharing H later second group
  by_cases jump : f.point.phase = 6 ∨ f.point.phase = 15 ∨ f.point.phase = 13
  · have takes := jumping_takes h expressions writes H group jump
    refine ⟨fun t events c ran _ => ⟨?_, ?_⟩, takes.2⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, going⟩ := takes.1 _ _ _ ran
      intro rs eq
      subst c
      rcases going.leads with ⟨eq | eq, _⟩ | ⟨_, eq⟩ <;> cases eq
    · intro m1 st1 g step found on
      exact jumping_goes h free (newest_reached so.execution) others expressions writes H group jump ran
        ((stepBy_started (R.started src entryStart received) env m s).trans step) found on
  have source := H.later later (by omega)
  have row := source.trans (read.row f.act)
  by_cases join : f.point.phase = 5
  · have passes := joining_passes h.accepts h.reads H group join
    have early5 : (leavePhase 0 ≤ 5) = False := eq_false (by decide)
    have at5 : f.point = ⟨f.point.fn, f.point.pos, 5, f.point.caller⟩ := by rw [← join]
    rw [at5] at row
    simp only [stmtRow, early5, ↓reduceIte] at row
    rw [← at5] at row
    unfold SharingRow
    split at row
    · rw [row]
      exact does_finish fun no => absurd passes no
    · rw [row]
      exact does_outside fun owner => absurd owner (by decide +kernel)
  have phase : (f.point.phase = 7 ∧ s0.stmt.prod = "atomic_stmt") ∨ f.point.phase = 12 := by
    by_cases end_ : f.point.phase = 7
    · have some_ := (H.listed h.accepts h.reads).1
      rw [read.edges, show f.point = ⟨f.point.fn, f.point.pos, 7, f.point.caller⟩ by rw [← end_]] at some_
      exact .inl ⟨end_, read.kind.symm.trans (ending_kind some_)⟩
    · exact .inr (by omega)
  have finish : ∃ n, Code.rowAt (R.code src) f.point f.act = .finish (.atomicEnd n) := by
    rw [row]
    rcases phase with ⟨at7, _⟩ | at12
    · rw [show f.point = ⟨f.point.fn, f.point.pos, 7, f.point.caller⟩ by rw [← at7]]
      simp only [stmtRow, early7, ↓reduceIte]
      exact ⟨_, rfl⟩
    · rw [show f.point = ⟨f.point.fn, f.point.pos, 12, f.point.caller⟩ by rw [← at12]]
      simp only [stmtRow, early12, ↓reduceIte]
      exact ⟨_, rfl⟩
  obtain ⟨n, finish⟩ := finish
  have ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
      .ok m.store [] (.atomicEnd n) := by rw [finish]; rfl
  unfold SharingRow
  rw [finish]
  refine does_finish fun _ => ⟨?_, ?_⟩
  · intro rs eq
    cases eq
  intro m1 st1 g step found on
  exact (completion_goes h covered free h.validity so described others H phase ran
    ((stepBy_started (R.started src entryStart received) env m s).trans step) found on).2

end Later

end FormsProof

end Kernel
