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
    cases ctl <;> simp only [SingleDestination] at single
    case call => simp [Control.callWrites, single]
    case host => simp [Control.callWrites, single]
    all_goals contradiction
  obtain ⟨cs, x, _, call, _⟩ := CallProof.node_of_control_write h.accepts.calls realizes.1 site hf hb row.row member
  rw [call] at named
  apply singleton_destination written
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
