module

public import Whitefoot.CalleeExecution
public import Whitefoot.CallProof.StrandTurns

/-! # The local history of an outstanding operation

Keep the actual pre-row machine and the strand the control installed.
A strand that owes work cannot run another row until it discharges it.
The environment may change at the boundary of an isolated run. -/

@[expose] public section


namespace Kernel.CalleeRows

open FrameStep CallProof

variable {c : Started SiteCode} {env : Env} {m n : Machine SourcePt}
  {x X : Strand SourcePt} {src : StepSource} {s y : StrandId} {a : ActId}
  {b : Kernel.Begun} {t : Table} {E : Env → Prop}

-- The structural invariant is independent of which environment took the step.
theorem structural (old : FrameReach.Struct m) (step : stepAt c env m src = some n) :
    FrameReach.Struct n := by
  have inv := (stepAt_rel old.inv step).now
  have nd : (n.strands.map (·.id)).Nodup := by
    cases src with
    | strand s =>
      have k := (OwnStep.keptWalk c env s).step
        ⟨FrameStep.Rel.refl old.inv, old.nd, fun x hx => ⟨x, hx, .inl rfl⟩⟩ step
      exact k.ids
    | host | terminate =>
      rw [OwnStep.host_ids (fun _ eq => by cases eq) step]
      exact old.nd
  rcases FrameReach.taken old.inv old.nd old.org step with ⟨hs, ht⟩ | ⟨_, _, _, _, _, look, moved, _⟩
  · exact { inv, nd
            org := by rw [hs]; exact old.org
            apart := by rw [hs]; exact old.apart
            once := by rw [hs]; exact old.once
            alive := by rw [hs, ht]; exact old.alive
            done := by rw [hs]; exact old.done
            kids := by rw [hs]; exact old.kids }
  · exact old.step (List.mem_of_find?_eq_some look) inv nd moved

theorem line_allocated (old : FrameReach.Struct m) {fuel : Nat} {g : Frame SourcePt}
    (mem : g ∈ m.frameLine fuel s) : Allocated m g.act := by
  induction fuel generalizing s with
  | zero => simp [Machine.frameLine] at mem
  | succ k ih =>
    cases look : m.strand? s with
    | none => simp [Machine.frameLine, look] at mem
    | some st =>
      simp only [Machine.frameLine, look] at mem
      rcases List.mem_append.mp mem with here | more
      · apply old.allocated (List.mem_of_find?_eq_some look)
        exact List.mem_append_left _ (List.mem_map.mpr
          ⟨FrameReach.key g, List.mem_map.mpr ⟨g, here, rfl⟩, rfl⟩)
      · split at more
        · exact ih more
        · cases more

theorem began_allocated (old : FrameReach.Struct m) (hit : m.beginning? y a s = some b) :
    Allocated m a := by
  obtain ⟨_, _, row, _⟩ := beginning_iff.mp hit
  simp only [Machine.rowOf, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at row
  obtain ⟨g, mem, rfl⟩ := row.1.2
  exact line_allocated old (List.mem_filter.mp mem).1

/-- One actual row and its immediate effect on the executing strand.
The old slot and the physical queue are kept separately. -/
structure Issued (c : Started SiteCode) (E : Env → Prop) (y : StrandId) (a : ActId)
    (s : StrandId) (slot : Option Kernel.Begun) (X : Strand SourcePt) where
  env : Env
  allowed : E env
  before : Machine SourcePt
  after : Machine SourcePt
  st : Strand SourcePt
  head : Frame SourcePt
  rest : Frames
  store : Store
  events : List RowEvent
  ctl : Control SourcePt
  prior : Option Kernel.Begun
  shape : FrameReach.Struct before
  ready : ∀ {ty}, Inputs c ty → Aligned before.members c before
  look : before.strand? s = some st
  step : stepBy c env before s = some after
  result : after.strand? s = some X
  ran : StepUses.Ran c before st head rest store events ctl
  turn : RowTurn (fun d => ¬ Allocated before d) (CallProof.Took env before head) st head rest ctl after X
  updated : slot = (before.beginning? y a s).or prior
  numbered : slot ≠ none → Allocated before a

def Busy (x : Strand SourcePt) : Prop := x.pending ≠ [] ∨ x.mode ≠ .run

theorem Busy.noRow (busy : Busy x) (look : m.strand? s = some x) :
    m.beginning? y a s = none := by
  simp only [Machine.beginning?, Machine.ownRow?, rowFrame?, look, Option.bind_some]
  split
  · rename_i empty run
    exact (busy.elim (· empty) (· run)).elim
  · rfl

/-- Later local steps, including host production, have no new source row.
Intervening steps on other strands leave this record alone. -/
inductive Trail (c : Started SiteCode) (E : Env → Prop) (y : StrandId) (a : ActId) (s : StrandId) :
    Strand SourcePt → Option Kernel.Begun → Prop where
  | seed {x : Strand SourcePt} {v} (mode : x.mode = .run) (empty : x.pending = [])
      (single : ∃ g, x.frames = [g]) : Trail c E y a s x v
  | row {x X v w} (earlier : Trail c E y a s x v) (issue : Issued c E y a s w X)
      (same : issue.st = x) (prior : issue.prior = v) : Trail c E y a s X w
  | late {x X v} (earlier : Trail c E y a s x v)
      (turn : LateTurn x X) (busy : Continuing x X)
      (queued : x.pending ≠ [] → ∀ o hd seen q, X.mode = .atomic o hd seen q → X.mode = x.mode)
      (link : ∃ env m n src, E env ∧ stepAt c env m src = some n ∧
        m.strand? s = some x ∧ n.strand? s = some X) : Trail c E y a s X v
  | unchanged {x v w} (earlier : Trail c E y a s x v) (idle : ¬ Busy x)
      (update : ∃ m : Machine SourcePt, m.strand? s = some x ∧ FrameReach.Struct m ∧
        (∀ {ty}, Inputs c ty → Aligned m.members c m) ∧ w = (m.beginning? y a s).or v) :
      Trail c E y a s x w

structure Account (c : Started SiteCode) (E : Env → Prop) (y : StrandId) (a : ActId)
    (m : Machine SourcePt) (t : Table) : Prop where
  shape : FrameReach.Struct m
  ready : ∀ {ty ms}, Inputs c ty → Ready ms c m
  numbered : ∀ s, t s ≠ none → Allocated m a
  trail : ∀ s x, m.strand? s = some x → Trail c E y a s x (t s)

theorem Account.initial : Account c E y a (Machine.start c) (fun _ => none) := by
  refine ⟨FrameReach.struct_start c, fun i => i.ready, fun _ h => (h rfl).elim, ?_⟩
  intro s x look
  have mem : x ∈ (Machine.start c : Machine SourcePt).strands := List.mem_of_find?_eq_some look
  rw [List.mem_singleton.mp mem]
  exact .seed rfl rfl ⟨_, rfl⟩

theorem Account.next (old : Account c E y a m t) (ne : (m.beginning? y a s).or (t s) ≠ none) :
    Allocated m a := by
  cases hit : m.beginning? y a s with
  | some b => exact began_allocated old.shape hit
  | none => rw [hit] at ne; exact old.numbered s ne


theorem Account.strand (old : Account c E y a m t) (allow : E env)
    (step : stepBy c env m s = some n) :
    Account c E y a n (stillExecuting t ((m.beginning? y a s).or (t s)) m s) := by
  have move : stepAt c env m (.strand s) = some n := step
  have growth := FrameReach.allocated_grows old.shape.inv move (d := a)
  refine ⟨structural old.shape move, fun i => (old.ready i).step i move, ?_, ?_⟩
  · intro z
    unfold stillExecuting
    split
    · exact fun h => growth (old.next h)
    · exact fun h => growth (old.numbered z h)
  intro z Z hz
  have idZ := found_id hz
  have mem : Z ∈ n.strands := List.mem_of_find?_eq_some hz
  have kept : Z ∈ m.strands → Trail c E y a z Z (stillExecuting t ((m.beginning? y a s).or (t s)) m s z) := by
    intro before
    have look := strand?_of_nodup old.shape.nd before
    rw [idZ] at look
    have prior := old.trail z Z look
    by_cases same : z = s
    · subst same
      rw [stillExecuting, ite_eq_left (Or.inl rfl)]
      by_cases busy : Busy Z
      · rw [busy.noRow look]
        exact prior
      · exact .unchanged prior busy ⟨m, look, old.shape, fun i => (old.ready i).2 (Future.refl m), rfl⟩
    · simpa [stillExecuting, same, look] using prior
  obtain ⟨u, eff, raw⟩ := stepBy_next step
  have done := ReplaySteps.commitOf step raw
  obtain ⟨_, ⟨st, look, _⟩, _⟩ := stepStrand_next_shape raw
  have mem' : Z ∈ u.strands := by rw [done] at mem; exact mem
  rcases strand_detail old.shape.inv look raw with same | ⟨X, idX, _, _, turn, all⟩
  · exact kept (same Z mem')
  rcases all Z mem' with rfl | ⟨before, _⟩ | ⟨_, mode, empty, g, frames, _⟩
  · have eq := idZ.symm.trans (idX.trans (found_id look))
    rw [eq] at hz ⊢
    rw [stillExecuting, ite_eq_left (Or.inl rfl)]
    have prior := old.trail s st look
    rcases turn with ⟨f, fs, store, evs, ctl, ran, row⟩ | ⟨late, busy⟩
    · exact .row prior ⟨env, allow, m, n, st, f, fs, store, evs, ctl, t s, old.shape,
        (fun i => (old.ready i).2 (Future.refl m)), look, step, hz, ran, row.same (by rw [done]; rfl), rfl, old.next⟩ rfl rfl
    · have owes : Busy st := busy.imp_right And.left
      rw [owes.noRow look]
      refine .late prior late busy ?_ ⟨env, m, n, .strand s, allow, move, look, hz⟩
      intro ne _ _ _ _ _
      cases owes : st.pending with
      | nil => exact (ne owes).elim
      | cons p ps =>
        obtain ⟨w, e, queue, endStep⟩ := ReplaySteps.pendingNext step look owes
        have out : w.strand? s = some Z := by rw [endStep] at hz; exact hz
        have set : ∀ {Y : Strand SourcePt}, w.strands = Strands.setL m.strands Y → Y.id = s → Z = Y :=
          fun sh h => Option.some.inj (out.symm.trans (ReplaySteps.found look h sh))
        rcases ReplaySteps.pending_strands queue with ⟨_, _, _, eq⟩ | ⟨_, _, eq⟩
        all_goals
          have id := found_id look
          exact congrArg (·.mode) (set eq id)
  · exact kept before
  · exact .seed mode empty ⟨g, frames⟩

theorem Account.host (old : Account c E y a m t) (allow : E env)
    (other : ∀ s, src ≠ .strand s) (step : stepAt c env m src = some n) :
    Account c E y a n t := by
  refine ⟨structural old.shape step, fun i => (old.ready i).step i step,
    fun z h => FrameReach.allocated_grows old.shape.inv step (old.numbered z h), ?_⟩
  intro z Z hz
  have kept : Z ∈ m.strands → Trail c E y a z Z (t z) := by
    intro mem
    have look := strand?_of_nodup old.shape.nd mem
    rw [found_id hz] at look
    exact old.trail z Z look
  have mem : Z ∈ n.strands := List.mem_of_find?_eq_some hz
  cases src with
  | strand s => exact (other s rfl).elim
  | terminate =>
    simp only [stepAt, terminateStep] at step
    repeat' split at step
    all_goals first | (cases step; done) | (cases step; exact kept mem)
  | host s =>
    have link := step
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold produceStep at step
    split at step <;> try contradiction
    rename_i st look
    split at step <;> try contradiction
    rename_i k d ws q mode
    split at step <;> try contradiction
    dsimp only at step
    split at step <;> try contradiction
    rename_i made
    cases step
    obtain ⟨u, wrote, rfl⟩ := produce_writes made
    let X := {st with mode := Mode.host k d ws q (some (env.inputs.hostOutcome st.origin k))}
    have present : Z ∈ Strands.setL m.strands X := by
      change Z ∈ Strands.setL u.strands X at mem
      rw [writePairs_strands wrote, Machine.emit_strands] at mem
      exact mem
    rcases set_cases present with rfl | ⟨before, _⟩
    · have id : X.id = s := show st.id = s from found_id look
      have eq := (found_id hz).symm.trans id
      subst z
      refine .late (old.trail s st look) ?_ ?_ (fun _ _ _ _ _ h => by cases h) ⟨env, _, _, .host s, allow, link, look, hz⟩
      · refine late_still rfl rfl (fun _ _ _ e => by cases e) ?_
        intro _ _ _ _ _ eq
        cases eq
        exact ⟨_, mode⟩
      · by_cases pending : st.pending = []
        · exact .inr ⟨(by rw [mode]; intro e; cases e), pending, fun _ _ _ _ e => by cases e⟩
        · exact .inl pending
    · exact kept before

theorem Account.follow {who : StrandId → Prop} {now : Table}
    (old : Account c E y a m t) (allow : E env)
    (path : FollowedRuns c env (Machine.beginning? y a) who m t n now) : Account c E y a n now := by
  induction path with
  | refl => exact old
  | step _ _ _ step ih => exact ih.strand allow step
  | host _ _ other step ih => exact ih.host allow other step

theorem accountRun (path : FollowedRuns c env (Machine.beginning? y a) (fun _ => True)
    (Machine.start c) (fun _ => none) m t) : Account c (· = env) y a m t :=
  Account.initial.follow rfl path

theorem accountAlone {now : Table} (pre : FollowedRuns c env (Machine.beginning? y a) (fun _ => True)
    (Machine.start c) (fun _ => none) m t)
    (path : FollowedRuns c env.solo (Machine.beginning? y a) (· = s) m t n now) :
    Account c (fun e => e = env ∨ e = env.solo) y a n now :=
  (Account.initial.follow (.inl rfl) pre).follow (.inr rfl) path

#print axioms accountRun
#print axioms accountAlone

end Kernel.CalleeRows
