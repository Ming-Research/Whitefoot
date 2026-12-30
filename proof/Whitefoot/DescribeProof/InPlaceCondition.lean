import Whitefoot.DescribeProof.InPlaceSuffix

/-!
# Testing an operation after a partial move

The Boolean determines the branch fact even when the two destinations
coincide. The local edge has no cleanup, but the actual edge still has
to remove the held operands.
-/

namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof Arrivals
open _root_.Kernel.DescribeProof.Formed (liveEdges walkLeaves)

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)} {s : StrandId}
  {f g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
  {ctl : Control SourcePt} {w : Witness R} {permits : HostPermits} {fn : SourceFn} {s0 : Tree}
  {initial : State (R.setting src)} {inputs domain args : SValuation → Prop}
  {a : ArrivalAt (R.setting src)} {move : PartMove} {ed e : SymEdge (R.setting src)}
  {c actual : SymCall (R.setting src)} {before : List (Act (R.setting src))}

theorem second_test_receives {truth : Bool} {site : String} {k : Nat} {q : Arrival}
    (branch : c.after = [.branch c.info.result truth site])
    (type : c.info.resultTy = (R.setting src).truth)
    (target : testArm fn g.point.pos move.stmt k = some q)
    (control : ctl = .goto { fn := g.point.fn, pos := q.1.1, phase := q.1.2 })
    (quiet : leavingRootsBy posInfo fn g.point.pos 0 g.point.pos (leavePhase k) [] = [])
    (selected : ∀ callee targs u own r, CalledInPlace R src made s g callee targs u own r →
      u = store ∧ own = events ∧ r = Owned.bool truth)
    (spent : SecondSpent made s g move events)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (known : CodeKnown R src)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (kept : OthersKeep R src env made earlier) (writes : WritesTake R src env start made earlier)
    (mem : ed ∈ mkEdge fn (opening g.point) [] k (testArm fn g.point.pos move.stmt k) before (some c) [])
    (lift : e = leaving g.point (move.held.map fun z => binderName z.1 g.point.pos) ed)
    (live : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn)
    (call : e.call = some actual)
    (at_ : ArgumentsAt R src made earlier s g e.callPoint e.acts actual.info
      (walkLeaves e actual.after).2 initial domain a args)
    (empty : hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct = [])
    : Receives R src m prior s f made earlier g e actual initial a args := by
  refine second_receives h free known ex ready arrives row here kept writes mem lift live call at_ empty ?_
  intro own value ts operation b S vs origin _ _ _ _
  obtain ⟨saved, records, valueEq⟩ := selected _ _ _ _ _ operation
  subst value
  have within_ : Formed.Within c.after := by rw [branch]; exact Formed.within_one rfl
  obtain ⟨same, _, _⟩ := second_arguments mem lift call at_ within_
  let first : List (Act (R.setting src)) := [.branch actual.info.result truth site]
  have shape : c.after = first := by unfold first; rw [same, branch]
  rw [shape] at within_ ⊢
  refine ⟨?_, first, [], within_, Opening.closed_cons rfl Opening.closed_nil, ?_⟩
  · intro name member
    simpa only [List.append_nil] using spent name member [] (fun _ h => nomatch h)
  obtain ⟨_, _, wf, _⟩ := call_continues_of_reads h.accepts h.reads h.laws at_.into at_.state
  have formed := (call_transfer h.accepts h.reads at_.into at_.state).2.2
  obtain ⟨canon, ty⟩ := ResultDeclaration.result_type h.laws wf formed
  have typed : S.tyOf (S.canon actual.info.result) = some (R.setting src).truth := by
    unfold S
    rw [canon, ty, same, type]
  have along := branch_along (after_call origin (show b.place = _ from at_.place))
    (taken_branch (st := S) (prior := vs) (a := b) (truth := truth) (site := site) typed (fun _ hv _ => by
      unfold S
      rw [canon]
      exact hv.2.1))
  have valid : ValidAs made s g.readAct own (S.applyAll first) b := by
    apply valid_branch (acts := []) (st0 := S) (v := actual.info.result) (truth := truth) (site := site)
    intro r _
    dsimp only [b]
    rw [afterRow_events]
    exact (h.validity _ _).1
  let es := mkEdge fn (opening g.point) [] k (testArm fn g.point.pos move.stmt k) first none []
  have finish := does_goOn_from (P := opening g.point) (stmt := move.stmt) (i := k) (k := k)
    (taken := []) (established := []) (fn := fn)
    (target := testEdge fn.body g.point.pos move.stmt (followingWith fn.body g.point.pos) k)
    (owns := []) (es := es) (Site := True) (r := strand.reach) (extra := []) (aside := [])
    (Formed.own_stays here.stands _) quiet within_ (congrFun at_.place) along
    (fun _ h => nomatch h) (fun _ h => nomatch h) (RowLeaves.same valid [])
    (fun d member => by simp only [List.append_nil, List.map_nil] at member; exact member)
  refine finish.1 _ _ _ ?_
  change execRow strand.reach (goOn (opening g.point) (testArm fn g.point.pos move.stmt k))
    a.store own = .ok store events ctl
  rw [target, saved, records, control]
  rfl

end Kernel.DescribeProof.InPlaceCalls
