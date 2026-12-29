import Whitefoot.CalleeExecution
import Whitefoot.CallProof.StrandTurns

/-! # The local history of an outstanding operation

Keep the actual pre-row machine and the strand the control installed.
A strand that owes work cannot run another row until it discharges it.
The environment may change at the boundary of an isolated run. -/

namespace Kernel.CalleeRows

open FrameStep CallProof

variable {c : Started SiteCode} {env : Env} {m n : Machine SourcePt}
  {x X : Strand SourcePt} {src : StepSource} {s y : StrandId} {a : ActId}
  {b : Kernel.Begun} {t : Table} {E : Env → Prop}

-- The structural invariant is independent of which environment took the step.
private theorem structural (old : FrameReach.Struct m) (step : stepAt c env m src = some n) :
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
  look : before.strand? s = some st
  step : stepBy c env before s = some after
  result : after.strand? s = some X
  ran : StepUses.Ran c before st head rest store events ctl
  turn : RowTurn (fun d => ¬ Allocated before d) (Took env before head) st head rest ctl after X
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
      (link : ∃ env m n src, E env ∧ stepAt c env m src = some n ∧
        m.strand? s = some x ∧ n.strand? s = some X) : Trail c E y a s X v
  | unchanged {x v w} (earlier : Trail c E y a s x v) (idle : ¬ Busy x)
      (update : ∃ m, m.strand? s = some x ∧ w = (m.beginning? y a s).or v) :
      Trail c E y a s x w

structure Account (c : Started SiteCode) (E : Env → Prop) (y : StrandId) (a : ActId)
    (m : Machine SourcePt) (t : Table) : Prop where
  shape : FrameReach.Struct m
  numbered : ∀ s, t s ≠ none → Allocated m a
  trail : ∀ s x, m.strand? s = some x → Trail c E y a s x (t s)

theorem Account.initial : Account c E y a (Machine.start c) (fun _ => none) := by
  refine ⟨FrameReach.struct_start c, fun _ h => (h rfl).elim, ?_⟩
  intro s x look
  have mem : x ∈ (Machine.start c : Machine SourcePt).strands := List.mem_of_find?_eq_some look
  rw [List.mem_singleton.mp mem]
  exact .seed rfl rfl ⟨_, rfl⟩

theorem Account.next (old : Account c E y a m t) (ne : (m.beginning? y a s).or (t s) ≠ none) :
    Allocated m a := by
  cases hit : m.beginning? y a s with
  | some b => exact began_allocated old.shape hit
  | none => rw [hit] at ne; exact old.numbered s ne

end Kernel.CalleeRows
