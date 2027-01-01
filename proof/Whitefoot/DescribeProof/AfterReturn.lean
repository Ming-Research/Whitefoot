module

public import Whitefoot.OwnProofs.RecordlessRows
public import Whitefoot.DescribeProof.ClauseReads.RootsLeft
public import Whitefoot.DescribeProof.Others.Parameters
public import Whitefoot.OwnProofs.CallBegins
public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.DescribeProof.Formed.Keys
public import Whitefoot.DescribeProof.Continued
public import Whitefoot.DescribeProof.Moments
public import Whitefoot.EntryReturnStatements
public import Whitefoot.OwnProofs.StepSharesReturns

/-!
# The machine a call returns to (part L8, #2187)

A callee runs above its caller's frame, which stands at the point the call goes
on at (`Above`). Each step of the strand keeps that frame and the destinations
the call saved until the callee returns (`called_since`): a tail transfer gives
them to the activation it begins. The callee's last row and its return are one
step, which ends the callee's bindings and writes the results to those
destinations (`return_leaves`).

The caller owes nothing then and runs, so it is about to execute its next row
at once. So its next arrival is in the machine right after the callee's last
(`returned_at`), and that machine is the arrival's moment
(`Reader.Moment`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over the machine's steps.
-/

@[expose] public section


namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof

open CallProof Others

/-! ## The frame below a callee -/

section Stack

variable {C P : Type} {new : ActId → Prop} {below f f' : Frame P} {callers fs gs : List (Frame P)}
  {dests : List Place} {md md' : Mode P} {ctl : Control P}

/-- A strand runs a callee of the frame `below`: a frame directly above it
returns to it, writing its results to `dests`, and that frame may have callees
of its own. -/
def Above (below : Frame P) (callers : List (Frame P)) (dests : List Place) (fs : List (Frame P)) : Prop :=
  ∃ over k, fs = over ++ k :: below :: callers ∧ k.dests = dests

theorem Above.cons (on : Above below callers dests fs) (f : Frame P) : Above below callers dests (f :: fs) := by
  obtain ⟨over, k, rfl, same⟩ := on
  exact ⟨f :: over, k, rfl, same⟩

theorem Above.append (on : Above below callers dests fs) (gs : List (Frame P)) :
    Above below callers dests (gs ++ fs) := by
  obtain ⟨over, k, rfl, same⟩ := on
  exact ⟨gs ++ over, k, by rw [List.append_assoc], same⟩

theorem Above.head (on : Above below callers dests (f :: fs)) :
    (f.dests = dests ∧ fs = below :: callers) ∨ Above below callers dests fs := by
  obtain ⟨over, k, eq, same⟩ := on
  cases over with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    exact .inl ⟨same, rfl⟩
  | cons p over => exact .inr ⟨over, k, (List.cons.inj eq).2, same⟩

/-- The top frame can change but for its destinations. -/
theorem Above.swap (on : Above below callers dests (f :: fs)) (same : f'.dests = f.dests) :
    Above below callers dests (f' :: fs) := by
  rcases on.head with ⟨own, rfl⟩ | on
  · exact ⟨[], f', rfl, same.trans own⟩
  · exact on.cons f'

/-- A row keeps the caller's frame below the callee, or returns to it. -/
theorem row_above (move : RowMove new ctl f fs gs md) (on : Above below callers dests (f :: fs)) :
    Above below callers dests gs ∨ (f.dests = dests ∧ fs = below :: callers ∧ ∃ rs, ctl = .ret rs) := by
  cases move with
  | next _ _ => exact .inl (on.swap rfl)
  | enter _ _ _ _ _ _ => exact .inl (on.swap rfl)
  | @call _ resume _ _ _ _ _ => exact .inl ((on.swap (f' := { f with point := resume }) rfl).cons _)
  | @inOrder _ _ n _ _ _ => exact .inl ((on.swap (f' := { f with point := n }) rfl).append _)
  | ret eq =>
    rcases on.head with ⟨own, rest⟩ | on
    · exact .inr ⟨own, rest, _, eq⟩
    · exact .inl on
  | tail _ _ => exact .inl (on.swap rfl)

/-- So does a move of a strand that executes no row. -/
theorem move_above [Code C P] {c : C} (move : Move c new fs md gs md') (waits : md ≠ .run)
    (on : Above below callers dests fs) : Above below callers dests gs := by
  cases move with
  | still _ _ _ => exact on
  | leave _ => exact on.swap rfl
  | leaveNone => exact on
  | next _ _ => exact absurd rfl waits
  | enter _ _ _ _ _ _ => exact absurd rfl waits
  | call _ _ => exact absurd rfl waits
  | inOrder _ _ => exact absurd rfl waits
  | ret _ => exact absurd rfl waits
  | tail _ _ => exact absurd rfl waits

/-- While a callee runs, the frame on top is of an activation begun after the
caller's. -/
theorem above_top (on : Above below callers dests (f :: fs))
    (order : (f :: fs).Pairwise fun f g => g.act.1 = f.act.1 ∧ g.act.2 < f.act.2) : below.act.2 < f.act.2 := by
  refine ((List.pairwise_cons.mp order).1 below ?_).2
  rcases on.head with ⟨_, rfl⟩ | ⟨over, k, rfl, _⟩
  · exact List.mem_cons_self
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- A callee directly above a frame of the caller's activation is the one that
returns to the caller. -/
theorem above_next {b : Frame P} (on : Above below callers dests (f :: b :: fs))
    (order : (f :: b :: fs).Pairwise fun f g => g.act.1 = f.act.1 ∧ g.act.2 < f.act.2) (same : b.act = below.act) :
    f.dests = dests ∧ b = below ∧ fs = callers := by
  rcases on.head with ⟨own, eq⟩ | on
  · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    exact ⟨own, rfl, rfl⟩
  · have lt := above_top on (List.pairwise_cons.mp order).2
    rw [same] at lt
    exact absurd lt (Nat.lt_irrefl _)

end Stack

/-! ## The step of a return -/

section Step

variable {C P : Type}

/-- The writes of values that are no references record one write each. -/
theorem writes_trace {s : StrandId} {holding : List ObjId} : ∀ (xs : List (Place × Held)) {m n : Machine P},
    m.record = true → (∀ x ∈ xs, x.2.targets = none) → writePairs m s holding xs = .ok n →
      n.trace = Creation.appendEvents m.trace s (m.originOf s)
        (xs.map fun x => EvKind.access { kind := .write, place := x.1 })
  | [], m, n, _, _, wrote => by
    simp only [writePairs, Except.ok.injEq] at wrote
    rw [← wrote, List.map_nil, Creation.append_nil]
  | (p, v) :: xs, m, n, record, plain, wrote => by
    simp only [writePairs] at wrote
    split at wrote
    · rename_i m1 first
      have value : v.targets = none := plain (p, v) List.mem_cons_self
      have strands := lifecycleWrite_strands first
      have one : m1.trace = Creation.appendEvents m.trace s (m.originOf s) [.access { kind := .write, place := p }] ∧
          m1.record = true := by
        simp only [lifecycleWrite] at first
        split at first
        · rename_i store _ _
          cases first
          have events : EvKind.ofWrite { kind := .write, place := p } p v =
              [.access { kind := .write, place := p }] := by
            cases path : p.path <;> simp [EvKind.ofWrite, RowEvent.ofWrite, path, value, RowEvent.toEvKind]
          refine ⟨?_, (Machine.emit_record _ _ _).trans record⟩
          rw [events]
          unfold Machine.emit
          rw [ite_eq_left (show ({ m with store := store } : Machine P).record = true from record)]
          rfl
        · cases first
      have origin : m1.originOf s = m.originOf s := by
        unfold Machine.originOf Machine.strand?
        rw [strands]
      rw [writes_trace xs one.2 (fun x hx => plain x (List.mem_cons_of_mem _ hx)) wrote, one.1, origin, List.map_cons,
        ← Creation.append_more]
      rfl
    · cases wrote

variable [Code C P] {c : C} {env : Env} {n n1 : Machine P} {s : StrandId} {h below : Frame P} {under : Strand P}
  {callers : List (Frame P)} {store : Store} {events : List RowEvent} {rs : List Owned}

/-- The step of a row that returns to a caller: the strand runs the caller's
frame, owing nothing. The store is the row's without the callee's bindings, the
results put at the destinations. The trace has the row's events, then the end of
the callee's bindings, then a write for each result. -/
theorem return_leaves (running : n.strand? s = some under) (due : under.pending = []) (mode : under.mode = .run)
    (frames : under.frames = h :: below :: callers) (straight : under.redirect = []) (record : n.record = true)
    (bare : n.unrecorded = n) (named : appliesNoWindow c h (below :: callers) = true)
    (row : execRow under.reach (Code.rowAt c h.point h.act) n.store [] = .ok store events (.ret rs))
    (step : stepBy c env n s = some n1) :
    n1.strand? s = some { under with steps := under.steps + 1, frames := below :: callers } ∧
      StepShares.Puts (store.dropActivation h.act) (h.dests.zip (rs.map Held.owned)) n1.store ∧
      (h.dests ≠ [] → rs.length = h.dests.length) ∧
      ∃ (M : Machine P) (o o' : StrandId), M.store = store ∧
        n1.trace = Creation.appendEvents
          (Creation.appendEvents (n.afterRow s store events).trace s o (activationEnd M h.act)) s o'
          ((h.dests.zip (rs.map Held.owned)).map fun x => .access { kind := .write, place := x.1 }) := by
  have sid : under.id = s := ExitOthers.strand_id running
  obtain ⟨u, es, control, rfl⟩ := ReplaySteps.rowNextOfBare bare named step running due mode frames row
  rw [show ReplaySteps.rowMachine n under.id store events = n.afterRow s store events by rw [sid]; rfl] at control
  have puts := (StepShares.return_store control straight).2
  obtain ⟨y, wrote, rfl, _, sizes⟩ := applyControl_ret_cons control
  rw [StepShares.return_pairs (st := { under with steps := under.steps + 1 }) straight] at wrote
  let M := n.afterRow s store events
  let dropped := (M.emit s (activationEnd M h.act)).dropActivation h.act
  change writePairs (((n.afterRow s store events).emit under.id
    (activationEnd (n.afterRow s store events) h.act)).dropActivation h.act) under.id under.writes
      (h.dests.zip (rs.map Held.owned)) = .ok y at wrote
  rw [sid] at wrote
  have here : (n.afterRow s store events).record = true := (Machine.afterRow_record n s store events).trans record
  have same : y.strands = n.strands := by
    rw [writePairs_strands wrote, Machine.dropActivation_strands, Machine.emit_strands, Machine.afterRow_strands]
  refine ⟨?_, ?_, sizes, M, M.originOf s, dropped.originOf s,
    Machine.afterRow_store n s store events, ?_⟩
  · rw [ExitOthers.commit_strand?]
    refine FrameStep.strand?_setStrand_self y
      (st := { under with steps := under.steps + 1, frames := below :: callers }) (y := under) sid ?_
    unfold Machine.strand?
    rw [same]
    exact running
  · rw [Machine.afterRow_store] at puts
    exact puts
  · have recorded : dropped.record = true := (Machine.emit_record M s (activationEnd M h.act)).trans here
    have trace := writes_trace (h.dests.zip (rs.map Held.owned)) recorded (fun x hx => by
        obtain ⟨_, _, eq⟩ := List.mem_map.mp (List.of_mem_zip hx).2
        exact congrArg Held.targets eq.symm) wrote
    have ended : dropped.trace = Creation.appendEvents M.trace s (M.originOf s) (activationEnd M h.act) := by
      show (M.emit s (activationEnd M h.act)).trace = _
      unfold Machine.emit
      rw [ite_eq_left (show M.record = true from here)]
      rfl
    rw [ended] at trace
    exact trace

end Step

/-! ## While the callee runs -/

section Waits

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {s : StrandId}

/-- From the machine after the row that called to a later one before which the
strand did not come back to the caller's frame, the strand keeps that frame and
the destinations of the call. -/
theorem called_since (good : ∀ n, Reaches R.code R.env (Machine.start R.code) n → R.run.Reached n ∧ R.run.AgreedRun n)
    {x : Machine P} {later : List (Machine P)} {below : Frame P} {callers : List (Frame P)} {dests : List Place}
    (found0 : ∃ st, x.strand? s = some st ∧ Above below callers dests st.frames) :
    ∀ (before : List (Machine P)) (y : Machine P), Execution R.code R.env (y :: before) →
      (x :: later) <:+ (y :: before) → y.ended = none →
      (∀ n rest, (n :: rest) <:+ (y :: before) → later.length ≤ rest.length → ¬ Ready n s below) →
      ∃ st, y.strand? s = some st ∧ Above below callers dests st.frames := by
  intro before
  induction before with
  | nil =>
    intro y _ sub _ _
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same _
      rw [← same]
      exact found0
    · exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)
  | cons y0 before ih =>
    intro y ex sub live none_
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same _
      rw [← same]
      exact found0
    obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
    have live0 := running_of_stepAt step
    obtain ⟨st1, found, on⟩ :=
      ih y0 earlier shorter live0 fun n rest sub' => none_ n rest (sub'.trans (List.suffix_cons _ _))
    obtain ⟨reach, history⟩ := good y0 (newest_reached earlier)
    have reached := newest_reached ex
    by_cases host : from_ = .host s
    · subst host
      obtain ⟨z, k, dest, writes, next, _, hz, mem, id_, _, mode, strands⟩ := HostCalls.produced_strands step
      obtain rfl := Option.some.inj (found.symm.trans hz)
      refine ⟨{ st1 with mode := .host k dest writes next (some (R.env.inputs.hostOutcome st1.origin k)) },
        strand_listed reached ?_ id_, on⟩
      rw [strands]
      exact List.mem_map.2 ⟨st1, mem, by simp⟩
    by_cases mine : from_ = .strand s
    · subst mine
      obtain ⟨u, effects, raw⟩ := stepBy_next step
      have eq : y = commit u effects := ReplaySteps.commitOf step raw
      obtain ⟨_, ⟨z, hz, active⟩, _⟩ := stepStrand_next_shape raw
      obtain rfl := Option.some.inj (found.symm.trans hz)
      obtain ⟨X, here, count⟩ : ∃ X, y.strand? s = some X ∧ X.steps = st1.steps + 1 := by
        rcases StrandSteps.ownCount (newest_reached earlier) step found with ended | own
        · rw [live] at ended
          cases ended
        · exact own
      have there : X ∈ u.strands := by
        have mem := List.mem_of_find?_eq_some here
        rw [eq] at mem
        exact mem
      have moved_ : ∀ z ∈ y0.strands, z.id = s → z ≠ X := by
        intro z mem own same
        obtain rfl := Option.some.inj (found.symm.trans (strand_listed (R := R) (newest_reached earlier) mem own))
        rw [← same] at count
        omega
      have own := ExitOthers.strand_id here
      by_cases mode : st1.mode = .run
      · cases frames : st1.frames with
        | nil =>
          obtain ⟨over, k, eq', _⟩ := on
          rw [frames] at eq'
          exact absurd eq'.symm (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
        | cons h rest =>
          by_cases due : st1.pending = []
          · obtain ⟨store, evs, ctl, stamp, windows, u', e', row, control, eq'⟩ :=
              ReplaySteps.rowNextWith step found due mode frames
            have there : X ∈ u'.strands := by
              have mem := List.mem_of_find?_eq_some here
              rw [eq'] at mem
              exact mem
            rcases control_ran (c := R.code) (new := fun _ => True) (st := { st1 with steps := st1.steps + 1, windows }) frames
                mode ⟨_, _, _, _, row⟩ (fun _ _ => trivial) control X there with old | ⟨moved, _⟩ | ⟨born, _⟩
            · rw [ReplaySteps.stamped_strands] at old
              exact absurd rfl (moved_ X old own)
            · rcases row_above moved (frames ▸ on) with on | ⟨_, rfl, rs, rfl⟩
              · exact ⟨X, here, on⟩
              · have straight : st1.redirect = [] :=
                  ((reached_strands reach.1 reach.2.2.1).2.2 st1 (List.mem_of_find?_eq_some found)).redirect
                have gone := (return_leaves found due mode frames straight (ExitHistory.recording reach)
                  (SeqRun.ReachedOver.unrecorded reach) (SeqRun.ReachedWith.unapplied reach raw found due mode frames row)
                  row step).1
                refine absurd ⟨live, _, gone, active, due, mode, callers, rfl⟩ (none_ y _ (List.suffix_refl _) ?_)
                have := shorter.length_le
                simp only [List.length_cons] at this ⊢
                omega
            · obtain ⟨_, _, _, _, _, _, ⟨_, _, zero⟩, _⟩ := born
              omega
          · obtain ⟨st2, found', _, frames', _⟩ := own_step reach history found mode frames (fun ready => by
              obtain ⟨_, z, hz, _, owes, _⟩ := ready
              obtain rfl := Option.some.inj (found.symm.trans hz)
              exact due owes) step
            exact ⟨st2, found', by rw [frames', ← frames]; exact on⟩
      · rcases strand_moves (c := R.code) (new := fun _ => True) found (fun _ _ _ _ _ => trivial) raw X there with
          old | ⟨move, _⟩ | born
        · exact absurd rfl (moved_ X old own)
        · exact ⟨X, here, move_above move mode on⟩
        · obtain ⟨_, _, _, _, _, _, ⟨_, _, zero⟩, _⟩ := born
          omega
    · exact ⟨st1, (record_kept reach found mine host step live).trans found, on⟩

/-- An open frame below the callee remains on the stack. A step
changing the held objects would have to pass through an empty holding,
which the stack invariant excludes while that frame is present. -/
theorem held_since (good : ∀ n, Reaches R.code R.env (Machine.start R.code) n → R.run.Reached n ∧ R.run.AgreedRun n)
    {x : Machine P} {later : List (Machine P)} {below : Frame P} {callers : List (Frame P)} {dests : List Place}
    {o : ObjId} {first : Strand P} (start : x.strand? s = some first) (held : o ∈ first.holding)
    (opened : ∃ g ∈ below :: callers, StateHeld.Opened R.run g) :
    ∀ (before : List (Machine P)) (y : Machine P), Execution R.code R.env (y :: before) →
      (x :: later) <:+ (y :: before) → y.ended = none →
      (∀ n rest, (n :: rest) <:+ (y :: before) → later.length ≤ rest.length →
        ∃ st, n.strand? s = some st ∧ Above below callers dests st.frames) →
      ∀ st, y.strand? s = some st → o ∈ st.holding := by
  intro before
  induction before with
  | nil =>
    intro y _ sub _ _ st found
    obtain ⟨rfl, _⟩ := List.cons.inj (List.suffix_cons_iff.mp sub |>.resolve_right
      (fun h => List.cons_ne_nil _ _ (List.suffix_nil.mp h)))
    obtain rfl := Option.some.inj (start.symm.trans found)
    exact held
  | cons y0 before ih =>
    intro y ex sub live between st found
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · obtain ⟨rfl, _⟩ := List.cons.inj eq
      obtain rfl := Option.some.inj (start.symm.trans found)
      exact held
    obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
    have size := shorter.length_le
    simp only [List.length_cons] at size
    obtain ⟨prev, atPrev, _⟩ := between y0 before (List.suffix_cons _ _) (by omega)
    have old := ih y0 earlier shorter (running_of_stepAt step)
      (fun n rest sub' => between n rest (sub'.trans (List.suffix_cons _ _))) prev atPrev
    have reach := (good y (newest_reached ex)).1
    rcases Parameters.step_holding (R := R) (good y0 (newest_reached earlier)).1 reach.arrived step
      (List.mem_of_find?_eq_some atPrev) (List.mem_of_find?_eq_some found)
      ((ExitOthers.strand_id found).trans (ExitOthers.strand_id atPrev).symm) with same | empty | empty
    · exact same.symm ▸ old
    · rw [empty] at old
      cases old
    · obtain ⟨z, hz, over, k, frames, _⟩ := between y (y0 :: before) (List.suffix_refl _) (by simp only [List.length_cons]; omega)
      obtain rfl := Option.some.inj (found.symm.trans hz)
      have stack := (atomicStackHolds C P Ty R.run y s st reach live found).1
      rw [empty, frames] at stack
      obtain ⟨g, mem, open_⟩ := opened
      exact absurd open_ (StateHeld.closed_opened (StateRuns.closed_stack _ stack g
        (List.mem_append_right _ (List.mem_cons_of_mem k mem))))

end Waits

/-! ## The caller's next arrival -/

section Source

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- An activation that called a function with a body arrives next in the machine
right after the callee's last row, at the point the call goes on at. The
callee's last row was executed at `n` with the call's destinations saved, and
that arrival's machine is its moment. -/
theorem returned_at {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId} {f : Frame SourcePt}
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f) {made : Machine SourcePt}
    {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store}
    {events : List RowEvent} {entry resume : SourcePt} {given : List (String × Held)} {dests : List Place}
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.call entry given dests resume))
    {k : Frame SourcePt} {rs : List Owned} {atEnd : Machine SourcePt}
    (ends : CalleeEnds R src prior s g.act earlier k rs atEnd) :
    ∃ under n later callers store' events', prior = n :: later ∧ n.strand? s = some under ∧
      under.frames = k :: { g with point := resume } :: callers ∧ under.pending = [] ∧ under.mode = .run ∧
      under.redirect = [] ∧ k.dests = dests ∧ f = { g with point := resume } ∧ g.act.2 < k.act.2 ∧
      (∀ o ∈ strand.holding, o ∈ under.holding) ∧
      strand.frames = g :: callers ∧ (∃ now, m.strand? s = some now ∧ now.frames = f :: callers) ∧
      execRow under.reach (Code.rowAt (R.code src) k.point k.act) n.store [] = .ok store' events' (.ret rs) ∧
      atEnd = n.afterRow s store' events' ∧ stepBy (R.started src start received) env n s = some m ∧
      R.Moment src m prior s f m.view [] := by
  have good : ∀ n, Reaches (R.started src start received) env (Machine.start (R.started src start received)) n →
      (w.realized src env start received).run.Reached n ∧ (w.realized src env start received).run.AgreedRun n :=
    fun _ reach => ⟨(h.runsAt free reach).source, (h.runsAt free reach).landed.run⟩
  obtain ⟨under, n, later, b, cs, returns_, after, frames, called⟩ := ends
  obtain ⟨before, readyN, last, running, store', events', ran, atEnd_⟩ := returns_
  have subn := before.trans (List.suffix_cons m prior)
  have exn := execution_suffix (m :: prior) n later ex subn
  have reachN := newest_reached exn
  have ownedN := (good n reachN).1
  have reachMade := newest_reached (execution_suffix (m :: prior) made earlier ex
    (row.before.trans (List.suffix_cons m prior)))
  have own : g.act = f.readAct := (read_ready (h.runsAt free reachMade).toLandsAt row.ready).symm.trans row.own
  -- The machine after the call's row has the callee above the caller's frame.
  obtain ⟨n0, sub0, mine, live0, _⟩ := left_by (h.runsAt free (newest_reached ex)).toLandsAt ex ready arrives row
  obtain ⟨goingMade, z, hz, _, due, mode, callers, frames0⟩ := id row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans hz)
  have first : ∃ st, n0.strand? s = some st ∧ Above { g with point := resume } callers dests st.frames ∧
      st.holding = strand.holding ∧ ∀ o ∈ strand.holding,
        ∃ frame ∈ ({ g with point := resume } : Frame SourcePt) :: callers,
          StateHeld.Opened (w.realized src env start received).run frame := by
    have fromCall := RootsLive.step_from (R := w.realized src env start received)
      (h.runsAt free (newest_reached (execution_suffix _ n0 (made :: earlier) ex sub0))).landed reachMade row.running mine
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, enter, _⟩ :=
      fromCall.callResume rowEventsAgreeShared due mode frames0 row.row
    obtain ⟨u, es, control, rfl⟩ := ReplaySteps.rowNextOfPlain (c := R.started src start received) mine row.running due
      mode frames0 row.row rfl
    have strands := Strands.call_strands control
    have sid : strand.id = s := ExitOthers.strand_id row.running
    let callee : Frame SourcePt :=
      { point := entry, act := (g.origin, ((ReplaySteps.rowMachine made strand.id store events).counts g.origin).acts),
        dests, origin := g.origin }
    let waiting := { strand with steps := strand.steps + 1, frames := callee :: { g with point := resume } :: callers }
    have reached := newest_reached (execution_suffix (m :: prior) _ (made :: earlier) ex sub0)
    have found : (commit u es).strand? s = some waiting := by
      refine strand_listed (R := w.realized src env start received) reached ?_ sid
      show waiting ∈ u.strands
      rw [strands, ReplaySteps.rowMachine_strands]
      exact List.mem_map.2 ⟨strand, List.mem_of_find?_eq_some row.running, by simp [waiting, callee]⟩
    refine ⟨waiting, found, ⟨[], callee, rfl, rfl⟩, rfl, fun o mem => ?_⟩
    have stack := (atomicStackHolds _ _ _ (w.realized src env start received).run _ s waiting
      (good _ reached).1 live0 found).1
    obtain ⟨frame, inStack, opened⟩ := CallKeeps.holding_opened _ _ stack (o := o) mem
    change frame ∈ callee :: { g with point := resume } :: callers at inStack
    rcases List.mem_cons.mp inStack with rfl | below
    · obtain ⟨_, _, b, _, point, _, label⟩ := opened
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans enter))
      cases label.symm.trans (Body.label_zero b (Pr.label_lt label))
    · exact ⟨frame, below, opened⟩
  obtain ⟨firstStrand, firstAt, above, holds, opened⟩ := first
  -- The caller executes no row until the callee returned.
  have waits : ∀ x rest, (x :: rest) <:+ prior → earlier.length < rest.length →
      ¬ Ready x s ({ g with point := resume } : Frame SourcePt) := by
    intro x rest sub' size there
    have reach := newest_reached (execution_suffix (m :: prior) x rest ex (sub'.trans (List.suffix_cons _ _)))
    exact row.last x rest sub' size _ ((read_ready (h.runsAt free reach).toLandsAt there).trans own) there
  have between : ∀ x rest, (x :: rest) <:+ prior → earlier.length < rest.length →
      ∃ st, x.strand? s = some st ∧ Above { g with point := resume } callers dests st.frames := by
    intro x rest sub' size
    have subx := sub'.trans (List.suffix_cons m prior)
    refine called_since (R := w.realized src env start received) good (later := made :: earlier) ⟨firstStrand, firstAt, above⟩ rest x
      (execution_suffix (m :: prior) x rest ex subx) ?_ (RootsLive.runs_before ex ready.1 subx) ?_
    · refine List.suffix_of_suffix_length_le sub0 subx ?_
      simp only [List.length_cons]
      omega
    · intro y rest' sub'' size'
      refine waits y rest' (sub''.trans sub') ?_
      simp only [List.length_cons] at size'
      omega
  have held : ∀ o ∈ strand.holding, o ∈ under.holding := by
    intro o mem
    refine held_since (R := w.realized src env start received) (dests := dests) (later := made :: earlier)
      good firstAt (holds.symm ▸ mem : o ∈ firstStrand.holding) (opened o mem) later n exn ?_ readyN.1 ?_ under running
    · refine List.suffix_of_suffix_length_le sub0 subn ?_
      simp only [List.length_cons]
      omega
    · intro x rest sub' size
      exact between x rest (sub'.trans before) (by simp only [List.length_cons] at size; omega)
  have order : ∀ x, (w.realized src env start received).run.Reached x → ∀ st, x.strand? s = some st →
      st.frames.Pairwise fun f g => g.act.1 = f.act.1 ∧ g.act.2 < f.act.2 := fun x reached st found =>
    StackOrder.activationOrder reached (List.mem_of_find?_eq_some found)
  obtain ⟨st, found, on⟩ := between n later before after
  obtain rfl := Option.some.inj (running.symm.trans found)
  have sorted := order n ownedN under running
  rw [frames] at on sorted
  have higher := above_top on sorted
  change g.act.2 < k.act.2 at higher
  obtain ⟨saved, eqB, eqC⟩ := above_next on sorted called
  subst b cs
  -- The next machine is the one the callee's return makes.
  obtain ⟨n1, sub1, from_, step⟩ := next_machine (m :: prior) n later ex subn (by
    have := before.length_le
    simp only [List.length_cons] at this ⊢
    omega)
  have live1 : n1.ended = none := RootsLive.runs_before ex ready.1 sub1
  have apart : k ≠ f := fun eq => by
    have same : k.act = f.act := by rw [eq]
    rw [same, ← read_ready (h.runsAt free (newest_reached ex)).toLandsAt ready, ← own] at higher
    exact Nat.lt_irrefl _ higher
  obtain ⟨_, z, hz, activeN, dueN, modeN, _, _⟩ := id readyN
  obtain rfl := Option.some.inj (running.symm.trans hz)
  have returns : from_ = .strand s := by
    apply Classical.byContradiction
    intro other
    have away := not_supplied (R := (w.realized src env start received).run) running (ready_away readyN running) step
    have same := record_kept (R := (w.realized src env start received).run) ownedN running other away step live1
    have again : Ready n1 s k := ⟨live1, under, same.trans running, activeN, dueN, modeN, _, frames⟩
    rcases List.suffix_cons_iff.mp sub1 with eq | shorter
    · obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact apart (ready_frame again ready)
    · have live : ∀ x : Machine SourcePt, x.strand? s = some under →
          (FrameSlot.mk s under.frames.tail.length k.act).live x = true := by
        intro x look
        rw [frames]
        exact FrameSlot.at_top look frames
      have stays : (FrameSlot.mk s under.frames.tail.length k.act).Through
          (n :: later) (n1 :: n :: later) := by
        refine ⟨List.suffix_cons _ _, fun x xs left right => ?_⟩
        rcases List.suffix_cons_iff.mp right with eq | older
        · cases eq
          exact live _ (same.trans running)
        · have eq := older.eq_of_length (Nat.le_antisymm older.length_le left.length_le)
          cases eq
          exact live _ running
      exact last n1 (n :: later) shorter (by simp) stays again
  subst returns
  have straight : under.redirect = [] :=
    ((reached_strands ownedN.1 ownedN.2.2.1).2.2 under (List.mem_of_find?_eq_some running)).redirect
  have gone := (return_leaves (c := R.started src start received) running dueN modeN frames straight
    (ExitHistory.recording ownedN) (reached_bare reachN) (appliesNoWindow_free _ _ _) ran step).1
  have back : Ready n1 s ({ g with point := resume } : Frame SourcePt) :=
    ⟨live1, _, gone, activeN, dueN, modeN, _, rfl⟩
  obtain ⟨newest, previous⟩ : n1 = m ∧ n :: later = prior := by
    rcases List.suffix_cons_iff.mp sub1 with eq | shorter
    · exact List.cons.inj eq
    · exact absurd back (waits n1 (n :: later) shorter (by simp only [List.length_cons]; omega))
  subst m prior
  have same : f = { g with point := resume } := ready_frame ready back
  refine ⟨under, n, later, callers, store', events', rfl, running, frames, dueN, modeN, straight, saved, same, higher, held,
    frames0, ⟨_, gone, congrArg (fun a => a :: callers) same.symm⟩, ran, atEnd_, step,
    .inr ⟨made, earlier, g, strand, store, events, _, row, rfl, n1, n :: later, List.suffix_refl _,
      ?_, ?_, ?_, rfl⟩⟩
  · simp only [List.length_cons]
    omega
  · obtain ⟨_, st, found, _, _, run, rest, at_⟩ := id ready
    exact ⟨st, f, rest, found, run, at_, rfl⟩
  · intro x rest sub' size size' runs
    have inside : (x :: rest) <:+ (n :: later) := by
      rcases List.suffix_cons_iff.mp sub' with eq | shorter
      · have := congrArg List.length eq
        simp only [List.length_cons] at this size'
        omega
      · exact shorter
    obtain ⟨st, found, on⟩ := between x rest inside size
    obtain ⟨st', top, below, found', _, at_, reads⟩ := runs
    obtain rfl := Option.some.inj (found.symm.trans found')
    have reach := newest_reached (execution_suffix (n1 :: n :: later) x rest ex sub')
    have sorted := order x (good x reach).1 st found
    have named := read_own (h.runsAt free reach).toLandsAt found (f := top) (by rw [at_]; exact List.mem_cons_self)
    rw [at_] at on sorted
    have lt := above_top on sorted
    change g.act.2 < top.act.2 at lt
    rw [← named, reads, ← own] at lt
    exact Nat.lt_irrefl _ lt

/-- The store and trace at the caller's next arrival share the same list
of writes. The strand still holds the same objects as at the end of the
callee, so the comparison in `BodyKept.kept` applies to that list's input. -/
theorem returned_writes {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId} {f : Frame SourcePt}
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f) {made : Machine SourcePt}
    {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store}
    {events : List RowEvent} {entry resume : SourcePt} {given : List (String × Held)} {dests : List Place}
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.call entry given dests resume))
    {k : Frame SourcePt} {rs : List Owned} {atEnd : Machine SourcePt}
    (ends : CalleeEnds R src prior s g.act earlier k rs atEnd) :
    f = { g with point := resume } ∧ g.act.2 < k.act.2 ∧ R.Moment src m prior s f m.view [] ∧
    StepShares.Puts (atEnd.store.dropActivation k.act) (dests.zip (rs.map Held.owned)) m.store ∧
    (dests ≠ [] → rs.length = dests.length) ∧
    ∃ under now, atEnd.strand? s = some under ∧ m.strand? s = some now ∧ now.holding = under.holding ∧
    ∃ (M : Machine SourcePt) (o o' : StrandId), M.store = atEnd.store ∧
      m.trace = Creation.appendEvents
        (Creation.appendEvents atEnd.trace s o (activationEnd M k.act)) s o'
        ((dests.zip (rs.map Held.owned)).map fun x => .access { kind := .write, place := x.1 }) := by
  obtain ⟨under, n, later, callers, u, es, rfl, running, frames, due, mode, straight, saved, same, higher, _, _, _,
    ran, rfl, step, moment⟩ := returned_at h free ex ready arrives row ends
  have reachN := newest_reached (execution_tail ex).2
  have record := ExitHistory.recording (h.runsAt free reachN).source
  obtain ⟨now, puts, sizes, M, o, o', stored, trace⟩ :=
    return_leaves (c := R.started src start received) running due mode frames straight record (reached_bare reachN)
      (appliesNoWindow_free _ _ _) ran step
  rw [saved] at puts sizes trace
  refine ⟨same, higher, moment, ?_, sizes, under, _, ?_, now, rfl, M, o, o', ?_, trace⟩
  · rw [Machine.afterRow_store]
    exact puts
  · unfold Machine.strand?
    rw [Machine.afterRow_strands]
    exact running
  · rw [Machine.afterRow_store]
    exact stored

theorem list_slot_apart {act : ActId} {i j : Nat} (lt : j < i) :
    (listSlot act i).overlaps (listSlot act j) = false := by
  apply ov_overlaps_of_root
  intro eq
  have names := (Root.binding.inj eq).2
  exact (Nat.ne_of_lt lt).symm (Nat.repr_inj.mp (Formed.append_cancel "#list" names))

/-- At the first arrival after a result-list call the machine has written
just its own slot. Compare earlier slots with the store after the final
row's events, before dropping the callee. No symbolic step is needed. -/
theorem returned_list_slot {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId} {f : Frame SourcePt}
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f) {made : Machine SourcePt}
    {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store}
    {events : List RowEvent} {entry resume : SourcePt} {given : List (String × Held)} {i : Nat} (plain : g.point.caller = none)
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.call entry given [listSlot g.act i] resume))
    {k : Frame SourcePt} {rs : List Owned} {atEnd : Machine SourcePt}
    (ends : CalleeEnds R src prior s g.act earlier k rs atEnd) :
    m.store.get? (listSlot f.readAct i) = some (.owned (packResults rs)) ∧
      ∀ j < i, m.store.get? (listSlot f.readAct j) = atEnd.store.get? (listSlot f.readAct j) := by
  obtain ⟨_, higher, _, puts, size, _⟩ := returned_writes h free ex ready arrives row ends
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (size (List.cons_ne_nil _ _))
  obtain ⟨u, _, put, rest⟩ := puts
  change m.store = u at rest
  have own : f.readAct = g.act := row.own.symm.trans ((SourcePt.reading_plain plain).1 _)
  rw [own, rest]
  refine ⟨StateProof.get?_put_self put, ?_⟩
  intro j lt
  rw [FrameStep.get?_put_apart put (list_slot_apart lt)]
  apply FrameStep.get?_of_root
  apply FrameStep.root?_drop_other
  intro name eq
  exact (Nat.ne_of_lt higher) (congrArg Prod.snd (Root.binding.inj eq).1)

end Source

end DescribeProof

end Kernel
