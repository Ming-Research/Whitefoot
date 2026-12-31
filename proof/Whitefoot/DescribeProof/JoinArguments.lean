module

public import Whitefoot.DescribeProof.CallWay
public import Whitefoot.DescribeProof.JoinStarts
public import Whitefoot.DescribeProof.JoinTarget

/-!
# The arrival that supplies a join's arguments (part L8, #2187)

The join's row and its edge are read at one statement. The row begins
the wait without changing storage or making an event, and the edge uses
the names of the arguments directly at the arrival of that row.
-/

@[expose] public section


namespace Kernel.DescribeProof.JoinEdges

open FormsProof OwedRows OwedJoins _root_.Kernel.DescribeProof.Formed

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
  {s : StrandId} {f g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
  {dest : Place} {next : SourcePt}

theorem join_arguments (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.joinOne dest next)) :
    (R.symbolic src).opens (PointReading.statement g.point) = [] ∧ store = made.store ∧ events = [] ∧
    (next.phase = 5 ∨ next.phase = 6) ∧
    ∃ fn ∈ (R.source src).fns, ∃ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn,
      e.src = g.point ∧ e.dst = next ∧ e.acts = [] ∧ e.passed = [] ∧
      ∃ c x ver st inputs, e.call = some c ∧ dest = Place.binding g.readAct (binderName x g.point.pos) ∧
        c.after = [.declare x (binderName x g.point.pos) c.info.result ver] ∧
        ArgumentsAt R src made earlier s g e.callPoint [] c.info c.after st inputs
          (R.reading src made earlier s g) inputs ∧
        VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of g.point) (R.reading src made earlier s g) inputs ∧
        ∃ caller rd fuel expr launch r site acts,
          startCall (R.params src) (R.stateParams src) (R.source src) caller rd fuel expr launch r site = some (acts, c.info) := by
  have before := soFar_before so row.before
  have runs := h.runsAt free (newest_reached before.execution)
  have plain := Others.ready_plain runs row.ready
  obtain ⟨st, fn, t, state, inputs, here⟩ := here_of runs covered (so.before _ row.before) row.ready
    (SiteCode.has_of_ran h.contexts.sites plain row.row)
  have eqSt : st = strand := Option.some.inj (here.at_.symm.trans row.running)
  subst st
  obtain ⟨kept, settle⟩ := JoinStarts.code_kept h
  have good : (R.code src).Good g.point := by
    obtain ⟨_, y, found, _, _, _, rest, frames⟩ := row.ready
    exact (SourceStops.settled settle (newest_reached before.execution) y (List.mem_of_find?_eq_some found)).1 g
      (by rw [frames]; exact List.mem_cons_self)
  obtain ⟨_, k, _, owes, _, _, _, pos, five⟩ :=
    own_execRow_finishes strand.reach (kept.rows _ g.act good) row.row
  rw [SourceJoins.owes_plain here.caller] at owes
  obtain ⟨_, _, fn', found, _, tree, ck, at_, binds⟩ := owes
  have eqFn : fn' = fn := Option.some.inj (found.symm.trans here.fn_)
  subst fn'
  rw [pos, here.stands] at at_
  obtain rfl := Option.some.inj at_
  obtain ⟨fn', mem, named, _, _, e, edge, source⟩ := point_edge h.accepts h.reads here.caller here.state
  have eqName : fn' = fn := same_of_nodup_map h.reads.functionKeys fn' mem fn here.mem (named.symm.trans here.named)
  subst fn'
  have from_ := (edge_from edge).1
  rw [source] at from_
  obtain ⟨finish, phases, goes, acts, passed, info, ver, caller, rd, fuel, expr, launch, r, site, args, call, read⟩ :=
    takes_one (act := g.act) here.caller five here.fn_ here.stands binds from_
  have live := (edge_live h.accepts h.reads here.caller here.state here.fn_ from_ goes).2.2
  have into := (call_route h.accepts h.reads here.mem live call).1
  rw [source, acts] at into
  have ran := row.row
  rcases here.row ran (fun _ eq => by cases eq) with own | ⟨_, _, eq⟩
  · rw [own, finish] at ran
    simp only [execRow, RowResult.ok.injEq, Control.joinOne.injEq] at ran
    obtain ⟨storeEq, eventsEq, destEq, nextEq⟩ := ran
    refine ⟨?_, storeEq.symm, eventsEq.symm, nextEq ▸ phases, fn, here.mem, e, live, source, nextEq, acts, passed, _, k.2, ver,
      state, inputs, call, ?_, rfl, ⟨into, here.state, here.walked, .nil _ _ _, rfl, rfl, rfl, here.started⟩,
      here.follows, caller, rd, fuel, expr, launch, r, site, args, read⟩
    · rw [(SourcePt.reading_plain here.caller).2.1]
      exact Opening.opens_away h.reads here.mem here.named fun _ => by rw [five]; decide
    · rw [here.own]
      exact destEq.symm
  · cases eq

end Kernel.DescribeProof.JoinEdges
