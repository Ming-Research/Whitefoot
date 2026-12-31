module

public import Whitefoot.CallStatements
public import Whitefoot.ConcurrencyProof.ReplaySteps
public import Whitefoot.ConcurrencyProof.ReplayEffects
public import Whitefoot.OwnProofs.CallEntry

/-! # What a self-tail transfer leaves (FN-10)

The step that executes a transfer replaces the running frame by one of the
new activation, whose parameters hold the arguments, above the same callers,
and queues the remaining releases and the end of the replaced activation.
-/

@[expose] public section


namespace Kernel
namespace Transfers

variable {C P : Type} [Code C P] {c : C} {env : Env} {m m' : Machine P} {s : StrandId} {st : Strand P}
  {f : Frame P} {callers : List (Frame P)} {e : P} {args : List (String × Held)}
  {rel : List (Place × (Owned → List ObjId))}

/-- The strand's record and the store after the step of a row that is a
transfer. -/
theorem transferred (look : m.strand? s = some st) (frames : st.frames = f :: callers) (owes : st.pending = [])
    (mode : st.mode = .run) (row : Code.rowAt c f.point f.act = .finish (.tail e args rel))
    (step : stepBy c env m s = some m') :
    ∃ act : ActId, m'.store = bindArgs m.store act args ∧
      m'.strand? s = some { st with
        steps := st.steps + 1
        frames := { point := e, act, dests := f.dests, origin := f.origin } :: callers
        pending := st.pending ++ (rel.map fun x => (st.reached x.1, x.2)).map (fun x => Pending.release x.1 x.2) ++
          [Pending.drop f.act] } := by
  obtain ⟨m₂, es, control, done⟩ := ReplaySteps.rowNextOfPlain (store := m.store) (evs := [])
    (ctl := .tail e args rel) step look owes mode frames (by rw [row]; rfl) rfl
  have strands := Strands.tail_strands control
  rw [ReplaySteps.rowMachine_strands] at strands
  refine ⟨(f.origin, ((ReplaySteps.rowMachine m st.id m.store []).counts f.origin).acts), ?_, ?_⟩
  · rw [done]
    show m₂.store = _
    simp only [applyControl] at control
    split at control
    · cases control
    · split at control
      · cases control
      · cases control
        rw [ReplayEffects.setStrand_store, ReplayEffects.setCounts_store, Machine.emit_store,
          ReplaySteps.rowMachine_store]
  · rw [done]
    have id_ : st.id = s := ReplaySteps.foundId look
    exact ReplaySteps.found look id_ strands

end Transfers

open Transfers in
theorem tailTransferKeepsStack : TailTransferKeepsStack := by
  intro C P _ c env m m' s st st' f callers e args rel look frames owes mode row step look'
  obtain ⟨act, _, after⟩ := transferred look frames owes mode row step
  rw [after] at look'
  cases look'
  rw [frames]
  rfl

open Transfers in
theorem tailTransferAsCall : TailTransferAsCall := by
  intro C P _ c env m m' s st f callers e args rel look frames owes mode row names step
  obtain ⟨act, store, after⟩ := transferred look frames owes mode row step
  refine ⟨_, _, after, rfl, rfl, rfl, fun a mem => ?_, ?_⟩
  · rw [store]
    show (bindArgs m.store act args).root? (.binding act a.1) = some a.2
    exact bindArgs_lookup m.store act args names mem
  · simp only [List.map_map]
    rfl

end Kernel
