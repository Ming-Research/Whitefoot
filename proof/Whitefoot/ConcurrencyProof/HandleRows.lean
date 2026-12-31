module

public import Whitefoot.ConcurrencyProof.HandleBridges
public import Whitefoot.ConcurrencyProof.SerialJoins

/-! # Handle conservation at the rows actually executed -/

@[expose] public section


namespace Kernel

variable {C P : Type} [Code C P] {c : C} {env : Env} {last : Machine P}

/-- A fact of completed rows on any path to the endpoint. A member may
already be running in parallel, or returning without an ownership node. -/
def OnTakenRows (c : C) (env : Env) (last : Machine P)
    (fact : Machine P → Frame P → Store → Control P → Prop) : Prop :=
  ∀ (m : Machine P) (st : Strand P) (f : Frame P) (fs : List (Frame P)) (u : Store)
    (events : List RowEvent) (ctl : Control P),
    StepTaken c env last m st.id → st ∈ m.strands → st.mode = .run → st.pending = [] →
    st.frames = f :: fs → execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok u events ctl →
    fact m f u ctl

/-- The construct table's handle accounting and the host declarations at
the actual row, independently of how many sites have been taken. -/
def ActualRowHandleFacts (c : C) (env : Env) (last : Machine P) : Prop :=
  OnTakenRows c env last fun m f u ctl =>
    (storeHandles u ++ ctl.carriedHandles).Perm (storeHandles m.store) ∧
    ctl.hostHandles env f.origin (m.counts f.origin) u = []

def RowCellsSafe (c : C) (env : Env) (last : Machine P) : Prop :=
  OnTakenRows c env last fun _ _ _ ctl => ∀ cl ∈ ctl.cells, cl.family.MakesNoHandle

namespace HandleRows

theorem joining (safe : RowCellsSafe c env last) {a : Machine P} (before : Reaches c env (Machine.start c) a)
    (after : Reaches c env a last) :
    ∀ s st, a.strand? s = some st → ∀ ids cells next, st.mode = .joining ids cells next →
      ∀ cl ∈ cells, cl.family.MakesNoHandle := by
  refine SerialJoins.along (last := last) (I := fun m => ∀ s st, m.strand? s = some st →
    ∀ ids cells next, st.mode = .joining ids cells next → ∀ cl ∈ cells, cl.family.MakesNoHandle)
    ?_ before (.refl _) ?_ after
  · intro m n src reach step rest ih s st look ids cells next mode
    rcases SerialJoins.records reach step look with same | ⟨x, eq, here, _, entered⟩ |
        ⟨_, _, _, never⟩ | ⟨run, _⟩
    · exact ih s st same ids cells next mode
    · subst eq
      rcases entered ids cells next mode with ⟨_, kept⟩ |
        ⟨run, idle, _, _, f, fs, u, evs, ctl, frames, row, how⟩
      · exact ih s x here ids cells next (kept.symm.trans mode)
      rcases how with ⟨rfl, _⟩ | ⟨entries, rfl, _⟩
      · simp
      have taken : StepTaken c env last m x.id :=
        ⟨reach, n, by rw [ReplaySteps.foundId here]; exact step, rest⟩
      exact safe m x f fs u evs (.overlap entries cells next) taken (List.mem_of_find?_eq_some here)
        run idle frames row
    · exact absurd mode (never ids cells next)
    · rw [run] at mode
      cases mode
  · intro s st look ids cells next mode
    rw [(SerialJoins.start_strand look).1] at mode
    cases mode

theorem host_values {o : StrandId} {cs : Counts} {u : Store} {fn : HostFn} {args : List Owned}
    {waits : Bool} {dest : Place} {writes : List Place} {next : P}
    (bare : (Control.host fn args waits dest writes next).hostHandles env o cs u = []) :
    (env.inputs.hostOutcome o cs.hostCalls).handleList = [] ∧
    ∀ w ∈ writes.zip (env.inputs.hostWrites o cs.hostCalls), w.2.handleList = [] := by
  simp only [Control.hostHandles, List.append_eq_nil_iff] at bare
  refine ⟨bare.1.1.2, fun w mem => List.eq_nil_iff_forall_not_mem.mpr fun i hi => ?_⟩
  have bad : i ∈ (env.inputs.hostWrites o cs.hostCalls).flatMap Held.handleList :=
    List.mem_flatMap.mpr ⟨w.2, (List.of_mem_zip mem).2, hi⟩
  rw [bare.1.2] at bad
  cases bad

theorem immediate {m : Machine P} {o : StrandId} {u : Store} {ctl : Control P}
    (bare : ctl.hostHandles env o (m.counts o) u = []) : ctl.deliversNoHandle env m o := by
  cases ctl with
  | input => exact bare
  | host fn args waits dest writes next =>
    cases waits
    · exact host_values bare
    · trivial
  | _ => trivial

end HandleRows
end Kernel
