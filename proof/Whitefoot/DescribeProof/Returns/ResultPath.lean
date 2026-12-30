import Whitefoot.CallProof.RowComposes
import Whitefoot.DescribeProof.Returns.Contribution

/-!
# The caller's own path for a saved result
-/

namespace Kernel.DescribeProof.Returns

/-- A host's effects are separate from its one result. -/
def SingleDestination {P : Type} (dest : Place) : Control P → Prop
  | .call _ _ ds _ => ds = [dest]
  | .host _ _ _ d _ _ => d = dest
  | _ => False

/-- Membership rules out the binding-only branch. The length check
then identifies the exact contribution zipped with the result. -/
theorem singleton_destination {T : Type} {view : BodyView T} {n : Nat} {act : ActId}
    {places : CodePath → List Place} {dest : Place} {p : CodePath}
    (written : p ∈ view.written n) (result : ResultsTo places act (view.contributes n) [dest]) :
    dest ∈ places p := by
  unfold BodyView.written at written
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp written
  unfold ResultsTo at result
  dsimp only at result
  split at result
  · rename_i empty
    rw [empty] at mem
    cases mem
  · obtain ⟨length, each⟩ := result
    generalize (view.contributes n).filter (·.write) = targets at length each mem
    cases targets with
    | nil => cases mem
    | cons x xs =>
      have tail : xs.length = 0 := (Nat.succ.inj length).symm
      obtain rfl := List.length_eq_zero_iff.mp tail
      rw [List.mem_singleton.mp mem]
      exact each (dest, x) List.mem_cons_self

theorem result_path {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {made : Machine SourcePt} {earlier prior : List (Machine SourcePt)} {s : StrandId} {g : Frame SourcePt}
    {i j n : Nat} {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause} {view : BodyView R.BodyTy}
    {o : OverlapAt R.BodyTy} {act : ActId} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {ctl : Control SourcePt} {dest : Place} {p : CodePath}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (past : DescribedSoFar (R := R) src env start received made earlier)
    (row : CallRow R src prior s act made earlier g strand store events ctl)
    (node : OwnWriteApart.NodeRow R w src made g i j body fn view n o)
    (single : SingleDestination dest ctl) (written : p ∈ view.written n) :
    dest ∈ (w.realization src).placesAt made g (w.views.name i) n p := by
  letI := R.bodyTypes src
  obtain ⟨live, _, found, _, pending, mode, rest, stack⟩ := row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans found)
  have run : RunningFrame (R.started src start received) env made s strand g :=
    ⟨newest_reached past.execution, live, row.running, pending, mode, rest, stack⟩
  obtain ⟨hf, hb, hn, _⟩ := ViewsProof.viewAt_some node.view
  subst n
  have site := h.runs.1 g.point i j node.node
  have realizes := h.calls.realizes free
  have named := realizes.2.1 made s strand g _ _ fn view store events ctl run site hf hb row.row
  have member : dest ∈ ctl.callWrites := by
    cases ctl with
    | call _ _ ds _ =>
      change ds = [dest] at single
      subst ds
      exact List.mem_singleton_self dest
    | host _ _ _ d _ _ =>
      change d = dest at single
      subst d
      exact List.mem_cons_self
    | _ => cases single
  obtain ⟨_, _, _, call, _⟩ :=
    CallProof.node_of_control_write (fr := g) h.accepts.calls realizes.1 site hf hb row.row member
  rw [call] at named
  refine singleton_destination (act := g.readAct) written ?_
  cases ctl with
  | call entry passed ds resume =>
    change ds = [dest] at single
    subst ds
    exact (show _ ∧ _ from named).1
  | host name passed waits d writes next =>
    change d = dest at single
    subst d
    exact (show _ ∧ _ from named).1
  | _ => cases single

end Kernel.DescribeProof.Returns
