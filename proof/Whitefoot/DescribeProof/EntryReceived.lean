module

public import Whitefoot.DescribeProof.EntryRows
public import Whitefoot.OwnProofs.PassedValid

/-!
# Arguments at first readiness

The physical return proof and the symbolic arrival proof both need the
bindings after cleanup. The evidence here comes from the executed rows
and the protected roots during cleanup, before either proof uses it.
-/

@[expose] public section


namespace Kernel.DescribeProof.EntryRows

/-- What the first ready machine reads from the argument row. The row
may precede the arrival by any number of pending or intervening steps.
Only the selected argument contents have to agree with that row. -/
structure Received (m : Machine SourcePt) (store : Store) (act : ActId) (args : List (String × Held)) : Prop where
  bindings : EntryBindings m store act args
  valid : ∀ x v ts, (x, v) ∈ args → v.targets = some ts → refValid m.trace (.binding act x) = true
  selected : ∀ x v ts, (x, v) ∈ args → v.targets = some ts → ∀ p ∈ ts,
    (∀ z, p.root ≠ .binding act z) → m.store.root? p.root = store.root? p.root

theorem Received.kept {m : Machine SourcePt} {store : Store} {act : ActId} {args : List (String × Held)}
    (h : Received m store act args) (x : String) (v : Held) (mem : (x, v) ∈ args)
    (p : Place) (hp : p ∈ heldPlaces v) (w : Held) (there : store.get? p = some w) :
    store.get? p = m.store.get? p := by
  have targets : v.targets = some (heldPlaces v) := by
    cases v <;> first | rfl | cases hp
  refine (FrameStep.get?_of_root (h.selected x v _ mem targets p hp ?_)).symm
  intro z eq
  have gone := h.bindings.fresh z
  rw [← eq] at gone
  rw [FrameStep.get?_of_root?_none gone] at there
  cases there

/-- The same entry evidence supports physical return validity and the
selection needed by the contract of an activation that transfers. -/
theorem Received.readyArgs {C Ty : Type} [Code C SourcePt] [DecidableEq Ty] {A : Realized C SourcePt Ty}
    {W : CallWrites.Ongoing A.run} {m : Machine SourcePt} {store : Store} {args : List (String × Held)}
    (h : Received m store W.call.act args) (under : W.At m) (first : W.first.val = W.call.act.2)
    (reach : A.run.Reached m) {y : Strand SourcePt} {g : Frame SourcePt}
    (running : RunningFrame A.code A.env m W.call.strand y g) (act : g.act = W.call.act) :
    CallWrites.ReadyArgs W m store args := by
  refine ⟨under, first, reach, ⟨y, g, .of_running (Realized.run_running.mpr running), act⟩, fun mem => h.bindings.placed _ _ mem, h.valid, ?_⟩
  intro x v ts mem targets p hp old
  refine h.selected x v ts mem targets p hp fun z eq => ?_
  rw [eq] at old
  exact CallWrites.Ongoing.young (w := W) (a := W.call.act) (x := z) (Nat.le_refl _)
    (old.resolve_left (by simp [Root.isFrozen]))

/-- Calls and starts without cleanup are ready at installation. -/
theorem Bound.received {m : Machine SourcePt} {store : Store} {act : ActId} {args : List (String × Held)}
    (h : Bound m store act args) : Received m store act args := by
  refine ⟨h.bindings, h.valid, fun _ _ _ _ _ p _ outside => ?_⟩
  rw [h.stored]
  exact bindArgs_other _ _ _ _ outside

/-- Transfer the binding event's validity and the captured contents
through cleanup. The protected roots must include the selecting keys
and range support even when the range itself has no elements. -/
theorem Bound.after_cleanup {installed m : Machine SourcePt} {store : Store} {act : ActId}
    {args : List (String × Held)} {Z : Root → Prop} (bound : Bound installed store act args)
    (logged : ExitHistory.Logged installed.store installed.trace)
    (kept : EntryRecords.Preserved Z installed m) (own : ∀ x, Z (.binding act x))
    (selected : ∀ x v ts, (x, v) ∈ args → v.targets = some ts →
      ∀ p ∈ ts ++ v.support.places, Z p.root) : Received m store act args := by
  refine ⟨⟨fun x => (kept.roots _ (own x)).trans (bound.bindings.roots x),
    bound.distinct, bound.fresh⟩, ?_, ?_⟩
  · intro x v ts mem targets
    obtain ⟨_, _, last, _⟩ := logged _ _ _ (bound.bindings.placed x v mem) targets
    have safe := selected x v ts mem targets
    exact kept.valid last (bound.valid x v ts mem targets) (own x)
      (fun p hp => safe p (List.mem_append.mpr (.inl hp)))
      (fun p hp => safe p (List.mem_append.mpr (.inr hp)))
  intro x v ts mem targets p hp outside
  have safe := selected x v _ mem targets p (List.mem_append.mpr (.inl hp))
  rw [kept.roots p.root safe, bound.stored]
  exact bindArgs_other _ _ _ _ outside

section Source

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart}
  {received : entryStart.Formed}

/-- The transfer evaluated the arguments before the releases. At readiness
their bindings and selected contents still agree with that evaluation. -/
theorem clearing_received {w : Witness R} {permits : HostPermits} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {y : Strand SourcePt} {g : Frame SourcePt}
    (path : Clearing (R.started src entryStart received) env g m prior y)
    (h : LandsAt w permits src env entryStart received m)
    (ex : Execution (R.started src entryStart received) env (m :: prior)) (live : m.ended = none)
    (plain : ReferencesOrdinary m.store) :
    ∃ made earlier installed st f callers store events args rel,
      (installed :: made :: earlier) <:+ (m :: prior) ∧ (made :: earlier) <:+ prior ∧
      RanRow (R.started src entryStart received) made y.id st f callers store events (.tail g.point args rel) ∧
      g.dests = f.dests ∧ ¬ FrameStep.Allocated made g.act ∧ Bound installed store g.act args ∧
      Received m store g.act args := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, sub, before, ran, dests, fresh, bound, _, _, _, _,
    own, selected, preserved, _⟩ := clearing_bound path h ex
  exact ⟨_, _, _, _, _, _, _, _, _, _, sub, before, ran, dests, fresh, bound,
    bound.after_cleanup (ExitHistory.recordedAt (h.suffix ex sub).landed.arrived)
      (preserved live) own (selected plain)⟩

end Source

end Kernel.DescribeProof.EntryRows
