import Whitefoot.DescribeProof.Forms.ObjectEnd
import Whitefoot.DescribeProof.Returns.Turns
import Whitefoot.DescribeProof.Entries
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

private theorem single_member {P : Type} {dest : Place} {ctl : Control P}
    (single : SingleDestination dest ctl) : dest ∈ ctl.callWrites := by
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

private theorem single_result {T K P : Type} {prog : Prog T K} {places : CodePath → List Place}
    {act : ActId} {site : CallSite} {count : Nat} {xs : List PathAccess} {ctl : Control P} {dest : Place}
    (single : SingleDestination dest ctl)
    (named : CallControlRealized prog places act (.call site count) xs ctl) :
    ResultsTo places act xs [dest] := by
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

set_option maxHeartbeats 800000 in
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
  have run := (FormsProof.ready_running (R := R) (src := src) (newest_reached past.execution)
    row.ready row.running).1
  obtain ⟨hf, hb, hn, _⟩ := ViewsProof.viewAt_some node.view
  subst n
  have site := h.runs.1 g.point i j node.node
  have realizes := h.calls.realizes free
  have named := realizes.2.1 made s strand g (w.views.name i) (w.views.node i j) fn view store events ctl run site hf hb row.row
  have member := single_member single
  obtain ⟨_, _, _, call, _⟩ :=
    CallProof.node_of_control_write (fr := g) h.accepts.calls realizes.1 site hf hb row.row member
  rw [call] at named
  exact singleton_destination written (single_result single named)

set_option maxHeartbeats 800000 in
/-- Keep one and the same path for the parameter, the saved place
and every anchored cut. The caller is strictly before the newest turn. -/
theorem selected_result_cuts {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {s : StrandId} {g : Frame SourcePt}
    {i j n : Nat} {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause} {view : BodyView R.BodyTy}
    {o : OverlapAt R.BodyTy} {q : SPt} {before after first rest : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} {initial state : State (R.setting src)}
    {inputs args : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {strand : Strand SourcePt}
    {act : ActId} {store : Store} {events : List RowEvent} {ctl : Control SourcePt} {dest : Place}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (row : CallRow R src prior s act made earlier g strand store events ctl)
    (single : SingleDestination dest ctl)
    (node : OwnWriteApart.NodeRow R w src made g i j body fn view n o)
    (at_ : ArgumentsAt R src made earlier s g q before info after initial inputs a1 args)
    {ref path kind ver} (cut : after = first ++ .through ref path kind ver :: rest)
    (atCut : state = (callContinuation (R.setting src) (initial.applyAll before) info).applyAll first)
    {u : SValuation} {t : RefTarget} {d : FormalReads}
    (only : (state.targetsOf state.nodes.length ref).filter
      (RefTarget.selected u (evalAll (R.setting src) u state)) = [t])
    (formal : state.formal? t.root = some d) :
    ∃ p ∈ view.written n, p.root = .refParam d.parameter ∧
      (∃ pair ∈ state.targetSteps t path, p.isAt pair.1 pair.2 = true) ∧
      dest ∈ (w.realization src).placesAt made g (w.views.name i) n p ∧
      ∀ k ≤ (anchorSteps p.steps).length,
        ∃ z ∈ (w.realization src).placesAt made g (w.views.name i) n (p.upTo k), z.covers dest = true := by
  letI := R.bodyTypes src
  have past := soFar_before so row.before
  obtain ⟨p, written, root, pair⟩ := continuation_contribution h node at_ cut atCut only formal
  have named := result_path h free past row node single written
  refine ⟨p, written, root, pair, named, ?_⟩
  have newest : turn m prior prior.length = m := turn_eq (List.suffix_refl _)
  have ordered : NoneTaken (turn m prior prior.length) := by rw [newest]; exact so.inOrder
  have lt : earlier.length < prior.length := row.before.length_le
  have targets := (h.callRuns free _ _ (turn_run so.execution) ordered).stored earlier.length lt
  rw [turn_eq (row.before.trans (List.suffix_cons m prior))] at targets
  have run := (FormsProof.ready_running (R := R) (src := src) (newest_reached past.execution)
    row.ready row.running).1
  obtain ⟨hf, hb, hn, _⟩ := ViewsProof.viewAt_some node.view
  subst n
  have site := h.runs.1 g.point i j node.node
  exact CallProof.result_cuts h.accepts.calls (h.calls.realizes free).1 h.callPaths.written
    targets run site hf hb row.row (single_member single) written named

end Kernel.DescribeProof.Returns
