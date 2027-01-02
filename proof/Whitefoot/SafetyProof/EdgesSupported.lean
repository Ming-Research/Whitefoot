module

public import Whitefoot.DescribeProof.ReferentVersions.CallRuns
public import Whitefoot.DescribeProof.ReferentVersions.CallValidity
public import Whitefoot.DescribeProof.ReferentVersions.SpotsRuns
public import Whitefoot.SafetyProof.HistorySupport
public import Whitefoot.SafetyProof.Ownership
public import Whitefoot.SafetyProof.Pieces
public import Whitefoot.SafetyProof.SourceBindings

/-! # The edges of an execution that launches no group are supported (part L8, #2259)

Each activation's first reading fixes the row its function is checked against.
The rows of the activations so chosen give the acts, the cuts and the
selections of every edge (`HistoryRows.support`). Such an execution has no call
member, so a return leaves nothing to compare, and the parameters whose
referents are read keep their references (`FixedSteps.of_source`). -/

@[expose] public section


namespace Kernel.SafetyAssembly.Input

open DescribeProof DescribeProof.FormalsApart ReferentVersions StateProof ReadyArrivalsProof

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {m : Event} {st : Strand SourcePt} {f : Frame SourcePt}

/-- A frame of an execution that launches no group is no member's. -/
private theorem no_member (h : LandsAt w permits src env start received m) (mem : st ∈ m.strands)
    (frame : f ∈ st.frames) : f.point.callAct? = none ∧ f.point.inside = none := by
  rcases barePoints (c := R.started src start received) (sourceJudged h.accepts) h.contexts.sites
    (sitesFollow_of_formed h.contexts.sites) h.rows.texts h.rows.once h.reaches h.launchFree st mem f frame with
    plain | ⟨_, _, role, _⟩
  · simp only [SourcePt.callAct?, SourcePt.inside, plain, and_self]
  · simp only [SourcePt.callAct?, SourcePt.inside, role, and_self]

private theorem standing_frame {s : StrandId} (ready : Ready m s f ∨ Reader.WaitsAtGuard m s f) :
    ∃ st ∈ m.strands, f ∈ st.frames := by
  rcases ready with ⟨_, st, look, _, _, _, rest, frames⟩ | ⟨st, rest, _, _, _, _, look, _, _, frames⟩
  · exact ⟨st, List.mem_of_find?_eq_some look, by rw [frames]; exact List.mem_cons_self⟩
  · exact ⟨st, List.mem_of_find?_eq_some look, by rw [frames]; exact List.mem_cons_self⟩

/-- **`EdgesSupported`**: one choice of the activations' effect rows supports
every edge of an execution that launches no group. -/
theorem edgesSupported : EdgesSupported := by
  intro covered formed roots ways selects refs passes written R w permits src env start received h free m prior so
  have know := runsKnown covered formed h.static
  have sites := h.contexts.sites
  have texts := h.rows.texts
  have once := h.rows.once
  have ex := so.execution
  have filled : FilledAtSource R src env start received :=
    written covered formed roots ways selects refs R w permits src env start received h free
  have cuts := run_cuts covered roots ways selects refs passes loopHeadersUnderCuts callWritesUnderCuts
    endedStayEnded written h free so
  obtain ⟨track, tracks⟩ := tracks_history w know ex so.inOrder h.accepts sites texts once
  have rows : HistoryRows w src (m :: prior) track := by
    intro s act ms p a inputs sub trace st state
    obtain ⟨_, mem⟩ := Formed.stated_entry h.reads state
    rw [Formed.symbolic_table] at mem
    obtain ⟨fn, member, part⟩ := List.mem_flatMap.mp mem
    have name : p.fn = fn.name := Formed.part_named R src h.reads member _ part
    obtain ⟨body, row, begins⟩ := traced_start h covered free so trace sub member name
    have here := cuts s act fn member body row
    exact ⟨fn, body, member, name, row, tracks s act ms p a inputs sub trace fn member name body row,
      begins st state, trace_cases h covered free so filled row member here, here⟩
  have reached : ∀ u ys, u :: ys <:+ m :: prior →
      Reaches (R.started src start received) env (Machine.start (R.started src start received)) u :=
    fun u ys part => newest_reached (execution_suffix _ u ys ex part)
  have caller : start.CallerPlain := by
    obtain ⟨_, _, typed, _⟩ := h.base.entry.2.typed
    exact typed.callerPlain
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, real, _⟩ := codeRealizes h.accepts h.ownership free h.unlaunched
  refine ⟨track, fun n ys sub => ?_⟩
  have exn := execution_suffix _ n ys ex sub
  have noneN := noneTaken_suffix prior m n ys ex so.inOrder sub
  have longer : ∀ u zs, u :: zs <:+ ys → u :: zs <:+ m :: prior := fun _ _ part =>
    (part.trans (List.suffix_cons _ _)).trans sub
  refine rows.support know h.accepts h.ends h.entries sub (filled n ys (so_at so sub))
    (fun s act fn member body row ms p a before within _ name q a1 args a2 ended pre post info st into state
      e mem t target d formal => row.call_written h free so member within name ended into state mem target formal)
    ex h.validity so.inOrder sites texts once so.calls (free m (reached m prior (List.suffix_refl _)))
    h.contexts.places ?_ ?_
  · intro s f ready member
    obtain ⟨st, mem, frame⟩ := standing_frame ready
    have none_ := (no_member (h.runsAt free (reached n ys sub)).toLandsAt mem frame).1
    simp [none_] at member
  · intro s f _ r d used found v u zs part begun alloc
    obtain ⟨p, a, inputs, trace⟩ := begun
    have within : u :: zs <:+ n :: ys := (List.suffix_cons _ _).trans part
    obtain ⟨st, _, state, _⟩ := know.covered _ _ _ (traced_run trace)
    obtain ⟨fn, body, member, name, _, eq, _⟩ := rows _ _ _ _ _ _ (within.trans sub) trace st state
    rw [eq] at used found
    exact FixedSteps.of_source w know h.accepts sites texts once h.contexts.names caller
      (fun x xs part => free x (reached x xs (longer x xs part))) exn noneN h.contexts.places
      (fun x xs part => (real x trivial).1 (noneTaken_suffix prior m x xs ex so.inOrder (longer x xs part)))
      (fun x xs part y hy _ g gs frames _ => (no_member (h.runsAt free (reached x xs (longer x xs part))).toLandsAt
        hy (by rw [frames]; exact List.mem_cons_self)).2)
      within trace member name used found v u zs part ⟨p, a, inputs, trace⟩ alloc

#print axioms edgesSupported

end Kernel.SafetyAssembly.Input
