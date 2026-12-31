module

public import Whitefoot.ConcurrencyProof.ObjectEvents
public import Whitefoot.DescribeProof.JoinStarts
public import Whitefoot.DescribeProof.Moments
public import Whitefoot.DescribeProof.ReturnLeaves

/-!
# The trace from the argument row to the return (part L8, #2187)

The row's events precede the bindings installed by the call. The machine
after that step and the one running the last row belong to the same
execution. Thus the trace of the last row extends the one that consumed
the operands, including when the callee returns on its first step.
-/

@[expose] public section


namespace Kernel.DescribeProof

open ReadyArrivalsProof FormsProof

private theorem emit_prefix {P : Type} (m : Machine P) (s : StrandId) (ks : List EvKind) :
    m.trace.toList <+: (m.emit s ks).trace.toList := by
  obtain ⟨es, eq, _⟩ := OtherSteps.emit_appends m s ks
  rw [eq, FrameStep.trace_toList_append]
  exact List.prefix_append _ _

private theorem call_prefix {P : Type} {env : Env} {m n : Machine P} {st : Strand P} {g : Frame P}
    {rest : List (Frame P)} {entry resume : P} {args : List (String × Held)} {dests : List Place}
    {acc : List Access} {eff done : List Effect}
    (step : applyControl env m st g rest (.call entry args dests resume) acc eff = .next n done) :
    m.trace.toList <+: n.trace.toList := by
  simp only [applyControl] at step
  cases step
  let act := (g.origin, (m.counts g.origin).acts)
  exact emit_prefix ({ m with store := bindArgs m.store act args } : Machine P) st.id (bindEvents act args)

theorem arguments_trace {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {m made atEnd : Machine SourcePt} {prior earlier : List (Machine SourcePt)} {s : StrandId}
    {f g k : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {entry resume : SourcePt} {given : List (String × Held)} {dests : List Place} {rs : List Owned}
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.call entry given dests resume))
    (ends : CalleeEnds R src prior s g.act earlier k rs atEnd) :
    ∃ new : List Event, atEnd.trace = (made.emit s (events.map RowEvent.toEvKind)).trace ++ new.toArray := by
  obtain ⟨first, sub, step, _⟩ := left_by (h.runsAt free (newest_reached ex)).toLandsAt ex ready arrives row
  have started : (made.emit s (events.map RowEvent.toEvKind)).trace.toList <+: first.trace.toList := by
    obtain ⟨_, z, hz, _, due, mode, callers, frames⟩ := id row.ready
    obtain rfl := Option.some.inj (row.running.symm.trans hz)
    obtain ⟨u, es, control, rfl⟩ := ReplaySteps.rowNextOfPlain (c := R.started src start received)
      step row.running due mode frames row.row rfl
    have first : (made.afterRow strand.id store events).trace.toList <+: u.trace.toList := call_prefix control
    rw [afterRow_events, ExitOthers.strand_id row.running] at first
    exact first
  obtain ⟨under, n, later, _, _, returns_, after, _⟩ := ends.returns
  have last := returns_.before.trans (List.suffix_cons m prior)
  have inside : (first :: made :: earlier) <:+ (n :: later) := by
    refine List.suffix_of_suffix_length_le sub last ?_
    simp only [List.length_cons]
    omega
  have reach := newest_reached (execution_suffix (m :: prior) first _ ex sub)
  have path := JoinStarts.suffix_reaches later n first _ (execution_suffix (m :: prior) n later ex last) inside
  obtain ⟨t, evs, _, rfl⟩ := returns_.row
  have full := (started.trans (ObjectPlaces.tracePrefix reach path)).trans
    (emit_prefix n s (evs.map RowEvent.toEvKind))
  obtain ⟨new, eq⟩ := full
  refine ⟨new, ?_⟩
  rw [afterRow_events]
  rw [← FrameStep.trace_toList_append] at eq
  have roundtrip (a : Array Event) : a.toList.toArray = a := by simp
  simpa only [roundtrip] using congrArg List.toArray eq.symm

end Kernel.DescribeProof
