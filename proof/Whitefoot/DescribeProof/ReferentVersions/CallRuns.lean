module

public import Whitefoot.DescribeProof.ReferentVersions.CallValidity
public import Whitefoot.DescribeProof.ReferentVersions.SpotsRuns
public import Whitefoot.DescribeProof.ReferentVersions.WrittenMeasures

/-!
# What a call writes under a parameter (#2263)

After a call the store holds values of their types at what the parameters followed
refer to: a valid one by the reference in its binding (`called_there`), and one the row
writes by the places the activation was given (`called_spots`). A measure the row names
alone holds what it held before the call (`RowStart.measures_kept`). Any other place
the call wrote under a parameter lies below a typed value the row names, or holds the
same in both versions (`RowStart.return_writes`).
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof FormsProof DescribeProof DescribeProof.FormalsApart DescribeProof.RootsMade

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- What a call writes under a parameter is under the cuts of the row, for one source
program whose writes through references find what they replace. -/
theorem callsUnderCuts_at (covered : RunsCovered) (roots : SourceRootsTyped) (ways : EveryDescribed KeepsWays)
    (selects : ReferencesSelect) (refs : ReferentsTyped) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (so : DescribedSoFar (R := R) src env start received m prior)
    (filled : FilledAtSource R src env start received) (s : StrandId) (id : ActId) {g : SourceFn}
    (hg : g ∈ (R.source src).fns) {body : Body R.BodyTy} (row : FnRow R w src g body) :
    CallsUnderCuts R src s id g.name body.row (knownOf R src g) (UsedIn R src g.name) (m :: prior) := by
  intro ms p a inputs within trace name q a1 args a2 ended pre post info st into state taken alive lasts before
    params result view each v hv cover
  have know := runsKnown covered acceptedCodeFormed h.static
  have ret := (each v hv cover).1
  obtain ⟨_, other, begins⟩ := traced_start h covered free so trace within hg name
  obtain rfl := row.unique other
  obtain ⟨edge, _, call⟩ := call_transfer h.accepts h.reads into state
  have listed : (p, some st, pre ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
    rw [List.append_nil]
    exact edge
  obtain ⟨S, types, physical, obs⟩ := windows_after h covered free so row hg trace within name state listed taken hv cover
  obtain ⟨found, x, at_, hx, raw⟩ := know.covered _ _ _ (traced_run trace)
  obtain rfl := Option.some.inj (at_.symm.trans state)
  have after := called_physical h covered free so row hg name within ended into state (begins _ state) taken hv cover ret
    (traced_auxiliary h covered free so row hg
      (fun _ _ _ run name _ _ _ _ _ _ _ into state taken => row.run_windowCuts h.static hg run name into state taken) trace within name _ state x hx raw).1 physical
    (auxiliary_standard obs)
  have spots := called_spots h covered free so row hg name within
    filled trace ended into state
    (begins _ state) taken hv cover ret
    (traced_spots h covered free so filled
      (ways R w permits src env start received h free m prior so) row hg trace within name)
  refine S.return_writes (last := a2.store) h.laws (row.selected h hg listed name) call cover ret (before v hv cover)
    (row.windowCuts h.static hg trace name into state taken v hv cover) (fun _ _ => rfl)
    (S.measures_kept (b := a2) h.static row hg listed name types call cover ret.1.1 physical after) ?_
  intro r d held old _ ty formal tracked cap root type _ _
  have rooted := StateProof.mem_of_lookup _ root
  obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (r, old) rooted
  dsimp only at agree
  unfold RootAgreement at agree
  rw [formal] at agree
  obtain ⟨c, ty', F⟩ := Iterations.formalParts_of h.laws agree
  obtain rfl := Option.some.inj
    (cap.symm.trans (StateProof.CallWrites.formal_frame cover (StateProof.CallWrites.call_rooted call) rooted formal F).1)
  obtain rfl := Option.some.inj (type.symm.trans F.verTy)
  rcases tracked with live | listed'
  · obtain ⟨used, valid⟩ := lasts r d live (S.formal formal)
    have earlier : Unended a1 d := endedStayEnded covered acceptedCodeFormed roots ways selects refs R w permits src env start received
      h free m prior so s id g hg _ row ms p a inputs within trace name q a1 args a2 ended pre post info _ into state taken
      ⟨v, hv, cover⟩ ret.1.2.1 r d used (S.formal formal) valid
    obtain ⟨n, later, rfl⟩ := traced_some trace
    exact called_there (a2 := a2) (view := view) h covered (refs covered acceptedCodeFormed roots ways selects R w permits src env start received h free n later
      (so_at so within)) (ways R w permits src env start received h free n later (so_at so within)) trace name state ended
      into taken each hv cover used earlier valid formal F.entryTy F.capture
  exact spots.there ret.1.1 h.laws S cover (transfer_params h.accepts h.reads h.laws listed)
    (fun _ _ formal => transfer_versions h.accepts h.reads h.laws listed formal)
    (referent_of h hg listed name S) formal F.entryTy F.capture listed'

/-- The same for every source program. -/
theorem callWritesUnderCuts : CallWritesUnderCuts :=
  fun written covered formed roots ways selects refs R w permits src env start received h free _ _ so s id _ hg _ row =>
    callsUnderCuts_at covered roots ways selects refs h free so
      (written covered formed roots ways selects refs R w permits src env start received h free) s id hg row

/-- **What an act through a reference needs of the version below its target** holds at
every cut, given the two facts of a run still open here: that a loop's back edge comes from
a run through the loop's entry, and that a write finds what it replaces. -/
theorem targetVersionsHeld (entries : LoopsPassTheirEntry) (written : WrittenReferentsThere) : TargetVersionsHeld :=
  fun covered _ roots ways selects refs =>
    targetVersionsThere covered roots ways selects refs entries loopHeadersUnderCuts callWritesUnderCuts endedStayEnded
      written

end Kernel.ReferentVersions
