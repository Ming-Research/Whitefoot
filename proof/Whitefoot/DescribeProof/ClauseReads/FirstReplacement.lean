module

public import Whitefoot.DescribeProof.ClauseReads.Replaced
public import Whitefoot.CallProof.Forwarding
public import Whitefoot.OwnProofs.CallKeeps

/-!
# From a transfer to the first ready replacement

Follow the newly installed frame forward in the recorded execution. The
strand cannot run its next row until pending work is over. A return later
on the strand therefore gives a first ready machine even when the frame
has itself been replaced by the time of that return.
-/

@[expose] public section


namespace Kernel.ClauseReads

open DescribeProof ReadyArrivalsProof

variable {C P : Type} [Code C P] {c : C} {env : Env}
  {m n : Machine P} {g : Frame P} {x : Strand P}

/-- A release or drop keeps the frame waiting at its entry point. -/
private theorem waiting_step {src : StepSource} (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some n) (found : m.strand? x.id = some x)
    (due : x.pending ≠ []) (mode : x.mode = .run) :
    ∃ y, n.strand? x.id = some y ∧ Frozen x y := by
  by_cases own : src = .strand x.id
  · subst src
    have by_ : stepBy c env m x.id = some n := step
    cases hp : x.pending with
    | nil => exact (due hp).elim
    | cons p ps =>
      obtain ⟨u, e, raw, done⟩ := ReplaySteps.pendingNext by_ found hp
      rw [done]
      rcases ReplaySteps.pending_strands raw with ⟨_, _, _, strands⟩ | ⟨_, _, strands⟩
      all_goals
        have seen := ReplaySteps.found (n := u) found (by exact rfl) strands
      · exact ⟨_, seen,
          fun _ run => ⟨rfl, run, fun _ => rfl⟩⟩
      · refine ⟨_, seen, fun _ run => ⟨rfl, run, ?_⟩⟩
        intro frames
        change (x.completed || (x.frames.isEmpty && ps.isEmpty)) = x.completed
        simp [List.isEmpty_iff, frames]
  exact ⟨x, CallProof.other_step reach step found mode own, Frozen.refl x⟩

/-- Either the first ready point has occurred in the interval, or the
installed frame is still at the top with work pending. -/
private theorem clearing_until {v u : Machine P} {earlier later : List (Machine P)}
    {below : List (Frame P)} (initial : Clearing c env g v (u :: earlier) x)
    (top : x.frames = g :: below) (mode : x.mode = .run) (active : x.completed = false)
    (sub : (v :: u :: earlier) <:+ (n :: later)) (ex : Execution c env (n :: later))
    (live : n.ended = none) :
    (∃ a prior y, (a :: prior) <:+ (n :: later) ∧ (v :: u :: earlier) <:+ (a :: prior) ∧
      Clearing c env g a prior y ∧ y.id = x.id ∧ y.frames = g :: below ∧ Ready a y.id g) ∨
    ∃ y, Clearing c env g n later y ∧ y.id = x.id ∧ y.frames = g :: below ∧
      y.pending ≠ [] ∧ y.mode = .run ∧ y.completed = false := by
  induction later generalizing n with
  | nil =>
    have len := sub.length_le
    simp only [List.length_cons, List.length_nil] at len
    omega
  | cons m before ih =>
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · obtain ⟨rfl, tail⟩ := List.cons.inj eq
      obtain ⟨rfl, rfl⟩ := List.cons.inj tail
      by_cases due : x.pending = []
      · exact .inl ⟨_, _, x, List.suffix_refl _, List.suffix_refl _, initial, rfl, top,
          ready_of_mem (strandIds_nodup (newest_reached ex)) (EntryRecords.clearing_top initial).1
            live active due mode top⟩
      exact .inr ⟨x, initial, rfl, top, due, mode, active⟩
    obtain ⟨⟨src, step⟩, older⟩ := execution_tail ex
    rcases ih shorter older (running_of_stepAt step) with
      ⟨a, prior, y, pos, rest⟩ | ⟨z, path, sid, frames, due, run, done⟩
    · exact .inl ⟨a, prior, y, pos.trans (List.suffix_cons _ _), rest⟩
    have reach := newest_reached older
    have found := strand?_of_nodup (strandIds_nodup reach) (EntryRecords.clearing_top path).1
    obtain ⟨y, look, frozen⟩ := waiting_step reach step found due run
    obtain ⟨same, mode', active'⟩ := frozen due run
    have mem := List.mem_of_find?_eq_some look
    have id_ := ExitOthers.strand_id look
    have next := Clearing.more path due step mem id_ same
    have here := same.trans frames
    have awake := (active' (by rw [frames]; simp)).trans done
    by_cases empty : y.pending = []
    · exact .inl ⟨_, _, y, List.suffix_refl _, sub, next, id_.trans sid, here,
        ready_of_mem (strandIds_nodup (newest_reached ex)) mem live awake empty mode' here⟩
    exact .inr ⟨y, next, id_.trans sid, here, empty, mode', awake⟩

/-- Installation and the eventual running row bracket the first ready
point. The retained suffix starts at the actual argument evaluation. -/
theorem first_replacement {Ty : Type} [DecidableEq Ty] {R : Realized C P Ty}
    {w : CallWrites.Ongoing R.run} {v : Machine P} {st last : Strand P} {k : Nat}
    {earlier later : List (Machine P)}
    (made : R.run.StepFrom m w.call.strand st v) (transfer : w.Transfer m w.call.strand st k)
    (segment : AboveIn w.call.strand w.call.depth v m earlier (n :: later))
    (ex : Execution R.code R.env (n :: later))
    (run : RunningFrame R.code R.env n w.call.strand last g) :
    ∃ a b prior y h, AboveIn w.call.strand w.call.depth a b prior (n :: later) ∧
      (v :: m :: earlier) <:+ (a :: b :: prior) ∧
      (∃ z ∈ v.strands, h ∈ z.frames) ∧
      Clearing R.code R.env h a (b :: prior) y ∧ y.id = w.call.strand ∧
      y.frames = h :: w.below ∧ Ready a y.id h ∧ h.act = (w.call.act.1, k) := by
  obtain ⟨number, _, f, store, evs, entry, args, rel, frames, act, running, res⟩ := transfer
  have running := Realized.run_running.mp running
  have found := running.2.2.1
  have empty := running.2.2.2.1
  have mode := running.2.2.2.2.1
  have sid := ExitOthers.strand_id found
  have ready := ready_of_running running
  obtain ⟨_, z, there, active, _⟩ := ready
  have eq : z = st := Option.some.inj (there.symm.trans found)
  subst z
  have row : RanRow R.code m st.id st f w.below store evs (.tail entry args rel) := by
    rw [sid]
    exact ⟨ready_of_running running, found, frames, res⟩
  obtain ⟨u, e, raw, done⟩ := made.control empty mode frames res
  have strands := Strands.tail_strands raw
  have stored := Strands.tail_store raw
  rw [Machine.afterRow_strands, Machine.afterRow_counts] at strands
  rw [Machine.afterRow_store, Machine.afterRow_counts] at stored
  have valid : m.record = true → ∀ x v ts, (x, v) ∈ args → v.targets = some ts →
      refValid u.trace (.binding (f.origin, (m.counts f.origin).acts) x) = true := by
    intro record x val ts mem refers
    have now := transfer_valid raw (afterRow_record record _ _ _) mem refers
    rwa [Machine.afterRow_counts] at now
  have seen := ReplaySteps.found (n := u) found (by exact sid) strands
  let h : Frame P := { point := entry, act := (f.origin, (m.counts f.origin).acts),
                        dests := f.dests, origin := f.origin }
  have placed : ∃ x, Clearing R.code R.env h v (m :: earlier) x ∧ x.id = w.call.strand ∧
      x.frames = h :: w.below ∧ x.mode = .run ∧ x.completed = false := by
    have step : stepAt R.code R.env m (.strand w.call.strand) = some v := made.2.2.2.1
    rw [done] at step ⊢
    refine ⟨_, .installed step (List.mem_of_find?_eq_some seen) rfl ?_, sid, rfl, mode, active⟩
    simp only [empty, List.nil_append]
    exact Replaced.tail (st := st) row stored valid
  obtain ⟨x, installed, id_, top, runMode, awake⟩ := placed
  have atV : ∃ z ∈ v.strands, h ∈ z.frames :=
    ⟨x, (EntryRecords.clearing_top installed).1, by rw [top]; simp⟩
  rcases clearing_until installed top runMode awake segment.starts ex run.2.1 with
    ⟨a, prior, y, pos, after, path, same, shape, first⟩ | ⟨y, path, same, _, due, _⟩
  · cases prior with
    | nil =>
      have len := after.length_le
      simp only [List.length_cons, List.length_nil] at len
      omega
    | cons b prior =>
      refine ⟨a, b, prior, y, h, segment.from_later pos after, after, atV, path, same.trans id_, shape, first, ?_⟩
      have origin : f.act.1 = f.origin :=
        (FrameReach.struct_reaches running.1).org st (List.mem_of_find?_eq_some found) f (by rw [frames]; simp)
      rw [number, ← act, origin]
  · have atEnd := strand?_of_nodup (strandIds_nodup run.1) (EntryRecords.clearing_top path).1
    rw [same, id_] at atEnd
    obtain rfl := Option.some.inj (atEnd.symm.trans run.2.2.1)
    exact (due run.2.2.2.1).elim

/-- A frame already on the stack cannot be fresh at a later step. -/
private theorem installation_order {whole before prior : List (Machine P)} {v : Machine P}
    (ex : Execution c env whole) (one : (v :: m :: before) <:+ whole)
    (two : (n :: prior) <:+ whole) (frame : ∃ z ∈ v.strands, g ∈ z.frames)
    (fresh : ¬ FrameStep.Allocated n g.act) : prior.length ≤ before.length := by
  refine Nat.le_of_not_lt fun earlier => ?_
  have sub := List.suffix_of_suffix_length_le one two (by simp only [List.length_cons]; omega)
  have reach := newest_reached (execution_suffix _ v _ ex one)
  obtain ⟨z, mem, inside⟩ := frame
  have allocated := CallProof.frame_allocated reach mem (CallProof.mem_framed.mpr ⟨g, inside, rfl⟩)
  exact fresh (there_from prior n (execution_suffix _ n prior ex two) sub
    ⟨⟨z, strand?_of_nodup (strandIds_nodup reach) mem⟩, allocated⟩).2

open CallWrites

/-- At readiness the replacement writes only under the earlier selection.
The earlier activation's external roots are outside both activations. -/
theorem replacement_kept {Ty : Type} [DecidableEq Ty] {A : Realized C P Ty}
    {w : Ongoing A.run} {before store : Store} {args : List (String × Held)} {k : Nat}
    (h : ReadyArgs w m before args)
    (path : ReachesAbove A.code A.env w.call.strand w.call.depth m n)
    (reach : A.run.Reached n) (run : RunningFrame A.code A.env n w.call.strand x g)
    (stack : x.frames = g :: w.below) (act : g.act = (w.call.act.1, k))
    (lt : w.call.act.2 < k)
    (kept : ∀ r, EntryRecords.Survives x.id x.holding w.call.act r → (∀ z, r ≠ .binding g.act z) →
      n.store.root? r = store.root? r)
    {q : Place} (old : w.Old q.root) (safe : WritesUnder.Spared w.chosen q) :
    let next := replacing A n w.call.strand x g w.below w.call.fn w.body
    next.Old q.root ∧ n.store.root? q.root = store.root? q.root ∧ WritesUnder.Spared next.chosen q := by
  obtain ⟨j, le, now, current⟩ := h.current (Realized.run_passesAbove.mpr path) reach (Realized.run_running.mpr run) (by simp [stack])
  obtain ⟨_, _, _, _, _, _, holding⟩ := now.parts run.2.2.1
  have actor := ExitHistory.frame_ids reach run.2.1 (List.mem_of_find?_eq_some run.2.2.1)
    g (by rw [stack]; simp)
  have older : w.call.act.2 ≤ g.act.2 := by rw [act]; exact Nat.le_of_lt lt
  have outside : ∀ z, q.root ≠ .binding g.act z := by
    intro z eq
    rw [eq] at old
    exact Ongoing.young (w := w) (x := z) older old
  refine ⟨?_, kept _ ⟨?_, ?_⟩ outside, ?_⟩
  · cases eq : q.root with
    | binding a z =>
      rw [eq] at old
      simp only [Ongoing.Old] at old
      exact ⟨old.1.trans (congrArg Prod.fst act).symm,
        Nat.lt_of_lt_of_le old.2 (Nat.le_trans w.first.property older)⟩
    | state o =>
      rw [eq] at old
      simp only [Ongoing.Old] at old
      have same : x.holding = w.held := holding old.2
      exact ⟨show o ∈ x.holding by rw [same]; exact old.1, old.2⟩
    | constant => trivial
    | frozen | word => rw [eq] at old; cases old
  · cases eq : q.root with
    | binding a z =>
      rw [eq] at old
      simp only [Ongoing.Old] at old
      exact old.1.trans ((congrArg Prod.fst act).symm.trans actor)
    | state o =>
      rw [eq] at old
      simp only [Ongoing.Old] at old
      have same : x.holding = w.held := holding old.2
      rw [same]
      exact old.1
    | constant => trivial
    | frozen | word => rw [eq] at old; cases old
  · intro z eq
    rw [eq] at old
    exact Ongoing.young (w := w) (a := w.call.act) (x := z) (Nat.le_refl _) old
  · intro p chosen
    change p ∈ writeEntryPlaces n.store w.body g.act at chosen
    rw [current] at chosen
    obtain ⟨e, mem, writes, v, root, selected⟩ := writeEntry_iff.mp chosen
    obtain ⟨c, hc, cover⟩ := now.live.1 e mem writes v root p selected
    exact CallKeeps.protected_under (safe c hc) cover

section Source

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
  {start : EntryStart} {received : start.Formed}

/-- Tie the row recovered from cleanup to the precise step found by
splitting the interval. Every surviving root outside the new bindings
agrees with the argument store, even if the next row omits that root. -/
theorem received_at {a m v : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    {g : Frame SourcePt} {y : Strand SourcePt}
    (runs : RunsAt w permits src env start received a)
    (ex : Execution (R.started src start received) env (a :: prior))
    (path : Clearing (R.started src start received) env g a prior y)
    (ready : Ready a y.id g)
    (pos : (v :: m :: earlier) <:+ (a :: prior))
    (frame : ∃ z ∈ v.strands, g ∈ z.frames) (fresh : ¬ FrameStep.Allocated m g.act) :
    ∃ st f callers store events args rel,
      RanRow (R.started src start received) m y.id st f callers store events (.tail g.point args rel) ∧
      g.dests = f.dests ∧ EntryRows.Received a store g.act args ∧
      ∀ r, EntryRecords.Survives y.id y.holding f.act r → (∀ x, r ≠ .binding g.act x) →
        a.store.root? r = store.root? r := by
  obtain ⟨made, before, installed, st, f, callers, store, events, args, rel, sub, _, row,
    dests, new, bound, _, _, _, _, own, selected, preserved, _, witness, _⟩ :=
    EntryRows.clearing_bound path runs.toLandsAt ex
  have left := installation_order ex pos ((List.suffix_cons _ _).trans sub) frame new
  have right := installation_order ex sub ((List.suffix_cons _ _).trans pos) witness fresh
  have len : (installed :: made :: before).length = (v :: m :: earlier).length := by
    simp only [List.length_cons]
    omega
  have eq := (List.suffix_of_suffix_length_le sub pos (Nat.le_of_eq len)).eq_of_length len
  have same : made = m := (List.cons.inj (List.cons.inj eq).2).1
  subst made
  have kept := preserved ready.1
  refine ⟨st, f, callers, store, events, args, rel, row, dests,
    bound.after_cleanup (ExitHistory.recordedAt (runs.toLandsAt.suffix ex sub).landed.arrived)
      kept own (selected (runs.frozenUnread _ runs.reaches).1), ?_⟩
  intro r survives outside
  rw [kept.roots r survives, bound.stored]
  exact bindArgs_other _ _ _ _ outside

end Source

end Kernel.ClauseReads
