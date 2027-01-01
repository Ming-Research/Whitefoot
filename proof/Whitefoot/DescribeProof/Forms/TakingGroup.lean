module

public import Whitefoot.DescribeProof.ArrivalReads
public import Whitefoot.DescribeProof.CallEdges
public import Whitefoot.DescribeProof.Forms.CallStops
public import Whitefoot.DescribeProof.Forms.CountedHeader
public import Whitefoot.DescribeProof.Forms.FirstForms
public import Whitefoot.DescribeProof.Forms.HeldStages
public import Whitefoot.DescribeProof.Forms.ReleasedResults
public import Whitefoot.DescribeProof.Forms.RootsApart

/-!
# The taking group takes the acts of its edges (part L8, #2122)

A point of this group is a stage of a returned list, the first row of a
statement, the second row of one that moves a part, or a later row
(`taking_later`). At each but the second rows a row that goes on took an edge of
the point, and one that stops for an operation reached a site (`taking_step`).
Where the row passes a call the code goes on from the call's continuation, so
only the stop is owed (`call_stops`). The second rows are proved apart
(`SecondRowsReachEdges`, #2124), as are the other statements the theorem takes:
`ArgumentBorrowsPresent` (#2231), `PlacesStep` (#2200), `ReferencesForm`
(#2226), and `EntriesForm`, `FoundPlacesRead`, `FoundPlacesForm` and
`InPlaceTargetsReachSites` (#2259). From these, `taking_forms_reach_edges` gives
`TakingFormsReachEdges`.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof
open DescribeProof.Formed (prodAt early0)

/-! ## The points -/

section Phases

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {fn : SourceFn}
  {pt : SourcePt} {s0 : Tree}

set_option maxHeartbeats 2000000 in
/-- The later rows of this group are the one after a call or an object, the test
and the count of a counted loop, and the release of a call statement's
results. -/
theorem taking_later {caller k : String} {s : Tree} {phase : Nat}
    (group : stmtGroup prm sp src caller s phase = .taking) (later : laterAt k phase = true) :
    phase = 1 ∨ (phase = 2 ∧ k = "for_stmt") ∨ (phase = 3 ∧ (k = "expr_stmt" ∨ k = "for_stmt")) := by
  by_cases high : leavePhase 0 ≤ phase
  · unfold stmtGroup at group
    rw [ite_eq_left high] at group
    cases group
  · have low : phase < 20 := by
      unfold leavePhase at high
      omega
    have each : phase = 0 ∨ phase = 1 ∨ phase = 2 ∨ phase = 3 ∨ phase = 4 ∨ phase = 5 ∨ phase = 6 ∨ phase = 7 ∨
        phase = 8 ∨ phase = 9 ∨ phase = 10 ∨ phase = 11 ∨ phase = 12 ∨ phase = 13 ∨ phase = 14 ∨ phase = 15 ∨
        phase = 16 ∨ phase = 17 ∨ phase = 18 ∨ phase = 19 := by omega
    clear low
    unfold stmtGroup at group
    rw [ite_eq_right high] at group
    clear high
    rcases each with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · exact absurd later (by simp [laterAt])
    · exact .inl rfl
    · exact .inr (.inl ⟨rfl, by simpa [laterAt] using later⟩)
    · exact .inr (.inr ⟨rfl, by simpa [laterAt] using later⟩)
    all_goals first
      | (cases group; done)
      | (change (if (s.prod == "return_stmt" || s.prod == "let_stmt") = true then RowGroup.returning
            else RowGroup.sharing) = RowGroup.taking at group
         split at group <;> cases group
         done)
      | (exfalso; simp [laterAt] at later; done)

/-- The first row of a part move has one edge, to the second row. -/
theorem part_leads (named : pt.fn = fn.name) (stands : stmtAt fn.body pt.pos = some s0)
    (listed : listStage? prm src pt.fn s0.stmt pt.phase = none) {move : PartMove}
    (moves : partMove? (scopeAt fn pt.pos) s0.stmt = some move) (first : pt.phase = 0) {e : SymEdge σ}
    (mem : e ∈ symEdgesOf prm sp src fn pt) : e.dst = { pt with phase := afterPartMove } := by
  obtain ⟨name, pos, phase, caller⟩ := pt
  obtain rfl : phase = 0 := first
  obtain rfl : name = fn.name := named
  dsimp only at stands listed moves
  have ordinary : stagedList? prm src fn.name s0.stmt = none := by
    cases hs : stagedList? prm src fn.name s0.stmt with
    | none => rfl
    | some es => simp [listStage?, hs] at listed
  unfold symEdgesOf at mem
  simp only [stands, listed, statementMove?, ordinary, Option.isSome_none, moves, beq_self_eq_true, ↓reduceIte] at mem
  split at mem
  · obtain rfl := List.mem_singleton.1 mem
    rfl
  · cases mem

end Phases

section Step

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {w : Witness R} {permits : HostPermits} {m m1 : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f g : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop} {t : Store} {events : List RowEvent}
  {c : Control SourcePt}

/-- What a later row of a statement reads, where no part of the group is a stage
of a list. -/
theorem Here.past_read (h : Here R src m prior s f strand fn s0 st0 inputs)
    (listed : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (notReturn : s0.stmt.prod ≠ "return_stmt") (past : f.point.phase ≠ 0) (other : f.point.phase ≠ afterPartMove) :
    ∃ pi rd fuel written, pi.stmt = RootTypes.rowStmt fn f.point.pos s0 ∧
      ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written := by
  cases moved : partMove? (scopeAt fn f.point.pos) s0.stmt with
  | none =>
    obtain ⟨pi, is, read⟩ := statement_row_exact (sp := R.stateParams src) h.caller h.fn_ h.stands listed moved
    exact ⟨pi, _, _, _, is.trans (RootTypes.rowStmt_none moved).symm, read⟩
  | some pm =>
    obtain ⟨pi, rd, fuel, written, is, read⟩ := moved_row_exact (sp := R.stateParams src) h.caller h.fn_ h.stands
      listed (by simp [statementMove?, stagedList?, notReturn, moved]) past other
    exact ⟨pi, rd, fuel, written, is.trans (RootTypes.rowStmt_some moved).symm, read⟩

/-! ## A step by an edge -/

variable (R src env m prior s f strand fn st0 inputs) in
/-- The row goes on by an edge of its point, at whose end a later row finds the
slots it takes. -/
def EdgeStep : Prop :=
  (prodAt fn.body f.point.pos = some "atomic_stmt" → f.point.phase ≠ 0) ∧
  Does strand.reach
    (Went R src m prior s f st0 inputs strand.reach
      (symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point))
    (R.SiteReached src) (Code.rowAt (R.code src) f.point f.act) m.store [] ∧
  ∀ m1 t events c, stepBy (R.code src) env m s = some m1 →
    execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c →
    ∀ e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point, e.call = none → e.exit = none →
      ∀ made own extra roots aside a out,
        Going R src m prior s f st0 inputs strand.reach e t events c made own extra roots aside a out →
        e.dst.caller = none ∧ EdgeSlots R src s f st0 out e made a m1

theorem EdgeStep.of_slotless (own_ : f.readAct = f.act)
    (away : prodAt fn.body f.point.pos = some "atomic_stmt" → f.point.phase ≠ 0)
    (does : Does strand.reach
      (Went R src m prior s f st0 inputs strand.reach
        (symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point))
      (R.SiteReached src) (Code.rowAt (R.code src) f.point f.act) m.store [])
    (slotless : ∀ e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point, e.call = none →
      e.dst.caller = none ∧ hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
        (Code.rowAt (R.code src) e.dst f.act) e.dst f.act = []) :
    EdgeStep R src env m prior s f strand fn st0 inputs := by
  refine ⟨away, does, fun m1 t events c _ _ e edge_ noCall _ made own extra roots aside a out _ => ?_⟩
  obtain ⟨caller, slots⟩ := slotless e edge_ noCall
  refine ⟨caller, ?_⟩
  intro _ _ _ _ _
  rw [own_, slots]
  rfl

theorem EdgeStep.takes (took : EdgeStep R src env m prior s f strand fn st0 inputs)
    (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    (others : OthersKeep R src env m prior) (writes : WritesTake R src env entryStart m prior)
    (step : stepBy (R.code src) env m s = some m1)
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c)
    {st1 : Strand SourcePt} (found : m1.strand? s = some st1) (on : st1.goesOn = some g) :
    match (generalizing := false) c with
    | .scopeExit names rel _ =>
      let gone := names.map (Root.binding f.act)
      R.EdgeTaken src m prior s f g m1 st1 (R.leftView src m s g strand.reach t events gone rel) gone
    | _ => R.EdgeTaken src m prior s f g m1 st1 m1.view [] := by
  obtain ⟨away, does, kept⟩ := took
  obtain ⟨e, edge_, noCall, noExit, noState, made, own, extra, roots, aside, a, out, going⟩ := does.1 _ _ _ row
  obtain ⟨caller, slots⟩ := kept m1 _ _ _ step row e edge_ noCall noExit _ _ _ _ _ _ _ going
  have taken := went_taken premises.validity (ExitHistory.recording (premises.runsAt free reach).owned.1)
    (reached_bare reach) h.ready h.at_
    h.reach_plain h.own row ((stepBy_started (R.started src entryStart received) env m s).trans step) h.fn_ edge_
    noCall noExit noState h.started going
    (edge_closes_with_slots h (premises.runsAt free reach)
      (machine_plain premises.static
        (fun u source before step => premises.contexts.places u m source before (free u before) step) reach)
      others writes row edge_ noCall noExit away slots going)
    (((SourcePt.reading_plain caller).1 _).trans h.own.symm) found on
  cases c <;> exact taken

/-- A row that goes on by an edge returns nothing. -/
theorem EdgeStep.stays (took : EdgeStep R src env m prior s f strand fn st0 inputs) {rs : List Owned}
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events (.ret rs)) : False := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, going⟩ := took.2.1.1 _ _ _ row
  rcases going.leads with ⟨eq | eq, _⟩ | ⟨_, eq⟩ <;> cases eq

/-! ## Every point but the second rows -/

/-- At a point of the group that is no second row of a part move, the row passes
a call and stops for an operation only at a site, or goes on by an edge, or
fills a slot of the returned list. -/
theorem taking_step (H : CallTaken.Known w permits src env entryStart received m prior)
    (expressions : ExpressionsTake R src env entryStart m prior) (others : OthersKeep R src env m prior)
    (borrows : ArgumentBorrowsPresent) (targets : InPlaceTargetsReach R src env entryStart m prior)
    (placeReads : ReadsAtFoundPlaces R src env entryStart m prior)
    (placeForms : FormsAtFoundPlaces R src env entryStart m prior)
    (described : R.Described src env entryStart (m :: prior)) (h : Here R src m prior s f strand fn s0 st0 inputs)
    (inSource : R.InSource src f.point)
    (group : pointGroup (R.params src) (R.stateParams src) (R.source src) f.point = .taking)
    (other : f.point.phase ≠ afterPartMove) (jumps : PlainJump R src m f strand) :
    (PassesCall (R.symbolic src) (SPt.of f.point) ∧
      ∀ why, execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why →
        stuckOwner why = some .operations → R.SiteReached src) ∨
    EdgeStep R src env m prior s f strand fn st0 inputs ∨ ListStage.Continues R src env m prior s f strand := by
  have premises := H.base
  have free := H.free
  have so := H.so
  have reach := H.reach
  have writes := H.writes
  have reads := premises.reads
  have accepts := premises.accepts
  have names := premises.contexts.names.source
  have plain := machine_plain premises.static
      (fun u source before step => premises.contexts.places u m source before (free u before) step) reach
  have standing : R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs :=
    h.walked.stands
  have prod : prodAt fn.body f.point.pos = some s0.stmt.prod := by simp [prodAt, h.stands]
  have apart : ∀ {k : String}, s0.stmt.prod = k → k ≠ "atomic_stmt" →
      prodAt fn.body f.point.pos = some "atomic_stmt" → f.point.phase ≠ 0 := fun is ne atomic =>
    absurd (is.symm.trans (Option.some.inj (prod.symm.trans atomic))) ne
  have same : ∀ {g tree rd fuel written}, CallPoints.At R src f.point g tree rd fuel written → fn = g :=
    fun at_ => Option.some.inj (h.fn_.symm.trans at_.found)
  cases listed : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase with
  | some found =>
    obtain ⟨es, i, second⟩ := found
    have ret := (stage_phase listed).1
    have phase := (stage_phase listed).2
    by_cases passes : PassesCall (R.symbolic src) (SPt.of f.point)
    · refine .inl ⟨passes, fun why ran owner => ?_⟩
      refine CallTaken.call_stops borrows targets H described h.ready inSource h.at_ passes ?_ h.state standing ?_ ran
        owner
      · unfold leavePhase at phase
        omega
      · intro g tree rd fuel written at_
        exfalso
        obtain ⟨pi, info, none_⟩ := at_.unlisted
        rw [← same at_] at info
        obtain ⟨pi', info', stmt, _⟩ := position_info h.stands
        obtain rfl := Option.some.inj (info.symm.trans info')
        rw [stmt, listed] at none_
        cases none_
    · rcases ListStage.stage_continues premises free reach (Arrivals.stores_within (premises.lands free so.execution) so.execution) others h
        expressions writes jumps listed passes with ⟨rfl, e, move, at_, moves⟩ | continues
      · have does := h.stage_takes premises expressions writes free so borrows described others listed at_ moves jumps
        exact .inr (.inl ⟨apart ret (by decide), does,
          fun m1 t events c step ran e edge_ noCall noExit made own extra roots aside a out going =>
            ListStage.hold_slots premises free reach h listed at_ moves ran step edge_ noCall noExit going⟩)
      · exact .inr (.inr continues)
  | none =>
    by_cases first : f.point.phase = 0
    · cases moved : partMove? (scopeAt fn f.point.pos) s0.stmt with
      | some move =>
        have does := h.part_takes premises expressions writes free so borrows described others first listed moved jumps
        refine .inr (.inl (.of_slotless h.own ?_ does fun e edge_ _ => ?_))
        · intro atomic
          exfalso
          have kind : s0.stmt.prod = "atomic_stmt" := Option.some.inj (prod.symm.trans atomic)
          obtain ⟨e, mem, _⟩ := RootTypes.partMove_moves moved
          simp [rowExprs, kind] at mem
        · rw [part_leads h.named h.stands listed moved first edge_]
          exact ⟨h.caller, second_slots (pt := { f.point with phase := afterPartMove }) names reads h.fn_ h.stands
            h.caller (by rw [first] at listed; exact listed) moved rfl f.act⟩
      | none =>
        by_cases passes : PassesCall (R.symbolic src) (SPt.of f.point)
        · refine .inl ⟨passes, fun why ran owner => ?_⟩
          refine CallTaken.call_stops borrows targets H described h.ready inSource h.at_ passes (by rw [first]; decide)
            h.state standing ?_ ran owner
          obtain ⟨pi, stmt, read⟩ := statement_row_exact (sp := R.stateParams src) h.caller h.fn_ h.stands listed moved
          have opening : openingGroup (R.params src) (R.stateParams src) (R.source src) f.point.fn s0.stmt = .taking := by
            have taken := read.group.trans group
            rw [first, stmt] at taken
            simpa only [stmtGroup, early0, ↓reduceIte] using taken
          obtain ⟨_, ret, passed, _⟩ := taking_opening opening
          intro g tree rd fuel written at_
          have mem := at_.listed
          rw [← same at_] at mem
          have tree_ : tree = s0.stmt := by
            have none_ : heldMoves (R.params src) (R.source src) fn f.point.pos (SPt.of f.point).phase = [] := by
              have listed := listed
              rw [h.named] at listed
              rw [SPt.of_plain h.caller]
              unfold heldMoves
              rw [h.stands]
              dsimp only
              rw [listed]
              dsimp only
              rw [moved]
              rfl
            unfold rowReads at mem
            rw [h.stands] at mem
            dsimp only at mem
            rw [none_] at mem
            rcases List.mem_append.1 mem with mem | mem
            · rcases List.mem_cons.1 mem with eq | mem
              · exact (Prod.mk.inj eq).1
              · cases mem
            · split at mem
              · exact (Prod.mk.inj (List.mem_singleton.1 mem)).1
              · cases mem
          rw [tree_]
          exact ⟨ret, passed⟩
        · obtain ⟨ret, passed, kinds⟩ := h.first_kinds accepts reads first listed moved group passes
          have does : Does strand.reach
              (Went R src m prior s f st0 inputs strand.reach
                (symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point))
              (R.SiteReached src) (Code.rowAt (R.code src) f.point f.act) m.store [] := by
            rcases h.source_or_blocked (by unfold runLeavePhase; omega) jumps with ⟨ordinary, source⟩ | blocked
            · exact h.first_takes ordinary premises plain others expressions writes placeReads placeForms described source first
                listed moved kinds
            · exact blocked _ _
          refine .inr (.inl (.of_slotless h.own ?_ does fun e edge_ noCall => ?_))
          · rcases kinds with ⟨k | ⟨k, _⟩, _⟩ | k | ⟨k, _⟩ | ⟨k, _⟩ | k <;> exact apart k (by decide)
          · have landed := h.first_landed reads first listed moved kinds edge_ noCall
            exact ⟨landed.2.1, taking_slots names reads h.mem h.fn_ h.stands ret
              (by rw [RootTypes.rowStmt_none moved]; exact passed) landed f.act⟩
    · by_cases joined : f.point.phase = 16
      · refine .inl ⟨EntryCalls.transfer_passes accepts reads h.caller h.state joined, fun why ran owner => ?_⟩
        refine CallTaken.call_stops borrows targets H described h.ready inSource h.at_
          (EntryCalls.transfer_passes accepts reads h.caller h.state joined) (by rw [joined]; decide) h.state standing
          (fun g tree rd fuel written at_ => ?_) ran owner
        rcases at_.phase with zero | eleven
        · exact absurd zero first
        · exact absurd eleven other
      have later : laterAt s0.stmt.prod f.point.phase = true := by
        rcases CallEdges.symEdges_later h.stands (h.listed accepts reads).1 (by rw [← h.named]; exact listed) with
          (zero | past) | later | ⟨second, _⟩
        · exact absurd zero first
        · exact absurd past.1 joined
        · exact later
        · exact absurd second other
      have notReturn : s0.stmt.prod ≠ "return_stmt" := by
        obtain ⟨pi, _, _, _, read⟩ := later_row (sp := R.stateParams src) h.caller h.fn_ h.stands listed first other
        have taken := read.group.trans group
        rcases taking_later taken later with one | ⟨_, kind⟩ | ⟨_, kind | kind⟩
        · rw [one] at taken
          exact fun k => (taking_one taken).2.1 (read.kind.trans k)
        all_goals rw [kind]; decide
      obtain ⟨pi, rd, fuel, written, is, read⟩ := h.past_read listed notReturn first other
      have taken := read.group.trans group
      have finish : s0.stmt.prod ≠ "return_stmt" → propagated? (RootTypes.rowStmt fn f.point.pos s0) = none →
          Resuming f.point.phase →
          Does strand.reach
            (Went R src m prior s f st0 inputs strand.reach
              (symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point))
            (R.SiteReached src) (Code.rowAt (R.code src) f.point f.act) m.store [] →
          EdgeStep R src env m prior s f strand fn st0 inputs := by
        intro ret passed late does
        refine .of_slotless h.own (fun _ => first) does fun e edge_ _ => ?_
        rw [read.edges] at edge_
        have landed := later_lands (by rw [read.kind]; exact prod) (by rw [read.kind]; exact ret)
          (by rw [is]; exact passed) late e edge_
        exact ⟨landed.2.1, taking_slots names reads h.mem h.fn_ h.stands ret passed landed f.act⟩
      have unpropagated : s0.stmt.prod ≠ "let_stmt" → propagated? (RootTypes.rowStmt fn f.point.pos s0) = none :=
        row_unpropagated reads h.mem h.stands
      rcases taking_later taken later with one | ⟨two, loops⟩ | ⟨three, kind⟩
      · rw [one] at taken
        obtain ⟨_, returns, passed⟩ := taking_one taken
        refine .inr (.inl (finish (fun k => returns (read.kind.trans k)) (by rw [← is]; exact passed) (.inl one) ?_))
        rcases h.source_or_blocked (by unfold runLeavePhase; omega) jumps with ⟨_, source⟩ | blocked
        · exact h.resumed_takes premises H.covered free so plain others expressions writes source one group
        · exact blocked _ _
      · exact .inr (.inl (finish (by rw [loops]; decide) (unpropagated (by rw [loops]; decide)) (.inr (.inl two))
          (h.loop_tests premises expressions writes jumps two loops)))
      · have ret : s0.stmt.prod ≠ "return_stmt" ∧ s0.stmt.prod ≠ "let_stmt" := by
          rcases kind with kind | kind <;> rw [kind] <;> decide
        refine .inr (.inl (finish ret.1 (unpropagated ret.2) (.inr (.inr (.inl three))) ?_))
        rcases h.source_or_blocked (by unfold runLeavePhase; omega) jumps with ⟨_, source⟩ | blocked
        · rcases kind with kind | kind
          · exact h.results_released premises expressions writes source three kind
          · exact h.loop_updates premises H.covered plain expressions writes source three kind
        · exact blocked _ _

end Step

end FormsProof

open DescribeProof FormsProof

/-- `TakingFormsReachEdges` holds where the ten statements it is proved from
do. -/
theorem taking_forms_reach_edges (borrows : ArgumentBorrowsPresent) (second : SecondRowsReachEdges)
    (places : PlacesStep) (forms : ReferencesForm) (entries : EntriesForm)
    (selections : SelectionForm) (whole : SelectingSetsWhole) (placeReads : FoundPlacesRead)
    (placeForms : FoundPlacesForm) (targets : InPlaceTargetsReachSites) : TakingFormsReachEdges := by
  intro covered formed typed ways references referents known alike keys writes expressions others R w permits
    src env entryStart received premises free m prior so
  have rows := second borrows covered formed typed ways references referents known alike keys writes expressions others R w
    permits src env entryStart received premises free m prior so
  have placeReads := placeReads covered formed typed ways references referents known alike keys writes expressions others R w
    permits src env entryStart received premises free m prior so
  have placeForms := placeForms covered formed typed ways references referents known alike keys writes expressions others R w
    permits src env entryStart received premises free m prior so
  have targets := targets covered formed typed ways references referents known alike keys writes expressions others R w
    permits src env entryStart received premises free m prior so
  have H := CallTaken.Known.of_walks places forms entries selections whole covered formed typed ways
    references referents known alike keys writes others premises free so
  have expressions := expressions covered formed typed ways references referents known alike keys writes others R w permits
    src env entryStart received premises free m prior so
  have others := others covered formed R w permits src env entryStart received premises free m prior so
  have reach := newest_reached so.execution
  have steps : R.Described src env entryStart (m :: prior) → ∀ s f, Ready m s f → R.InSource src f.point →
      R.rowGroup src f.point = .taking → f.point.phase ≠ afterPartMove → ∀ strand, m.strand? s = some strand →
      PlainJump R src m f strand → ∃ fn s0 st0 inputs, Here R src m prior s f strand fn s0 st0 inputs ∧
        ((PassesCall (R.symbolic src) (SPt.of f.point) ∧
          ∀ why, execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why →
            stuckOwner why = some .operations → R.SiteReached src) ∨
        EdgeStep R src env m prior s f strand fn st0 inputs ∨ ListStage.Continues R src env m prior s f strand) := by
    intro described s f ready inSource group other strand at_ jumps
    obtain ⟨strand', fn, s0, st0, inputs, h⟩ := here_of (premises.runsAt free reach) covered described ready inSource
    obtain rfl := Option.some.inj (at_.symm.trans h.at_)
    exact ⟨fn, s0, st0, inputs, h,
      taking_step H expressions others borrows targets placeReads placeForms described h inSource group other jumps⟩
  exact {
    goes := fun described s f ready inSource group noCall m1 st1 g step live noneTaken found on act strand store events c
        at_ row => by
      by_cases eleven : f.point.phase = afterPartMove
      · exact rows.goes described s f ready inSource group eleven noCall m1 st1 g step live noneTaken found on act strand
          store events c at_ row
      · obtain ⟨fn, s0, st0, inputs, h, passes | took | took⟩ := steps described s f ready inSource group eleven strand at_
          (plainJump_step premises free reach ready at_ step)
        · exact absurd passes.1 noCall
        · have taken := took.takes h premises free reach others H.writes step row found on
          cases c <;> exact taken
        · obtain ⟨_, exits, taken⟩ := took.1 _ _ _ row
          have taken := taken m1 st1 g step found on
          cases c <;> first | exact taken | exact absurd rfl (exits _ _ _)
    ends := fun described s f st ready inSource group at_ returns noCall store events rs row => by
      by_cases eleven : f.point.phase = afterPartMove
      · exact rows.ends described s f st ready inSource group eleven at_ returns noCall store events rs row
      · obtain ⟨_, _, _, _, _, passes | took | took⟩ := steps described s f ready inSource group eleven st at_ (by
          intro store events next ran
          rw [row] at ran
          cases ran)
        · exact absurd passes.1 noCall
        · exact (took.stays row).elim
        · exact absurd rfl ((took.1 _ _ _ row).1 rs)
    stops := fun described s f st why ready inSource group at_ row owner => by
      by_cases eleven : f.point.phase = afterPartMove
      · exact rows.stops described s f st why ready inSource group eleven at_ row owner
      · obtain ⟨_, _, _, _, _, passes | took | took⟩ := steps described s f ready inSource group eleven st at_ (by
          intro store events next ran
          rw [row] at ran
          cases ran)
        · exact passes.2 why row owner
        · exact took.2.1.2 why row owner
        · exact took.2 why row owner
    enters := fun is => by cases is
    guards := fun is => by cases is }

end Kernel
