module

public import Whitefoot.DescribeProof.SiteFrames

/-!
# Whose activation a frame is read in (part L8, #2021)

A frame is read in its own activation, or at a member's point in the one that
reached the site. The proved `SiteFramesStand` says of both that the frame's strand
runs their origins (`Machine.originsRun`), where the members are calls
(`read_origin`), so each root of a ready strand's state that is placed in a binding
of the activation the frame is read in is of such an origin (`placed_origin`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over the machine's steps.
-/

@[expose] public section


namespace Kernel.DescribeProof.Origins

/-- The activation a member's statement belongs to is of a frame of the stack. -/
theorem caller_stands : ∀ frames : List (Frame SourcePt), callersStand frames = true → ∀ f ∈ frames, ∀ act,
    f.point.callAct? = some act → ∃ g ∈ frames, g.act = act
  | [], _, _, mem, _, _ => by cases mem
  | k :: below, stand, f, mem, act, caller => by
    unfold callersStand at stand
    obtain ⟨here, rest⟩ := Bool.and_eq_true_iff.1 stand
    rcases List.mem_cons.1 mem with rfl | mem
    · rw [caller] at here
      obtain ⟨g, inside, same⟩ := List.any_eq_true.1 (show (below.any (·.act == act)) = true from here)
      exact ⟨g, List.mem_cons_of_mem _ inside, beq_iff_eq.1 same⟩
    · obtain ⟨g, inside, same⟩ := caller_stands below rest f mem act caller
      exact ⟨g, List.mem_cons_of_mem _ inside, same⟩

/-- Each frame of a strand is read in an activation of an origin the strand runs. -/
theorem read_origin {m : Machine SourcePt} {c : SiteCode} (sites : SiteFrames m)
    (calls : m.CallsOrLaunch c) {st : Strand SourcePt} (mem : st ∈ m.strands)
    {f : Frame SourcePt} (frame : f ∈ st.frames) : f.readAct.1 ∈ m.originsRun st.id := by
  obtain ⟨owned, stands, _⟩ := sites
  have inside : f.point.inside = none := by
    rcases (calls st mem f frame).1 with plain | ⟨_, call⟩ | ⟨_, launch⟩
    · simp [SourcePt.inside, plain]
    · simp [SourcePt.inside, call]
    · simp [SourcePt.inside, launch]
  cases caller : f.point.callAct? with
  | none =>
    have own : f.readAct = f.act := by
      show f.point.callAct?.getD ((f.point.inside.map (·.base)).getD f.act) = f.act
      rw [caller, inside]
      rfl
    rw [own]
    exact (owned st mem).1 f frame
  | some act =>
    have read : f.readAct = act := by
      show f.point.callAct?.getD ((f.point.inside.map (·.base)).getD f.act) = act
      rw [caller]
      rfl
    obtain ⟨g, inside, same⟩ := caller_stands st.frames (stands st mem) f frame act caller
    rw [read, ← same]
    exact (owned st mem).1 g inside

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}

/-- Each root of a ready strand's state that is placed in a binding of the
activation the strand's frame is read in lies in an activation of an origin the
strand runs, in every execution that takes no overlap site's permission. -/
theorem placed_origin {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env entryStart received m prior) {s : StrandId} {f : Frame SourcePt}
    (ready : Ready m s f) {state : State (R.setting src)} (_ : R.stateAt src (SPt.of f.point) = some state) :
    ∀ x ∈ state.roots, ∀ p a y, (R.reading src m prior s f).place x.1 = some p → p.root = .binding a y →
      a = f.readAct → a.1 ∈ m.originsRun s := by
  intro _ _ _ a _ _ _ same
  obtain ⟨_, st, found, _, _, _, callers, frames⟩ := ready
  have run := read_origin (siteFramesStand R w permits src env entryStart received h.toSitePremises (.inr h.unlaunched) free m prior so)
    (so.calls _ List.mem_cons_self) (List.mem_of_find?_eq_some found) (f := f) (by rw [frames]; exact List.mem_cons_self)
  rw [same, ← beq_iff_eq.1 (List.find?_some (p := fun z : Strand SourcePt => z.id == s) found)]
  exact run

end Kernel.DescribeProof.Origins
