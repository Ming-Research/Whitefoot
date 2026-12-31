module

public import Whitefoot.DescribeProof.Returns.ArgumentPlaces

/-! # Layout and number comparisons from the argument paths

The places of the read and written references are taken from the same
argument evaluation. The lookup at each offset gives both the path
comparison for selected lengths and the bound for a shortened window.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open HeldReferences StateProof

theorem lengths_of_arguments {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (h : DescribePremises w permits src env start received)
    (frames : FramesAgree) (reach : ParametersReachStorage)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (b : BodyReturn R src m prior)
    (passes : RowPassesArguments R src env start b.made b.earlier)
    (paths : ∀ v, b.args v → CoversUnder (R.setting src) b.state b.a1 v →
      ∃ A, Aligned (R.setting src) b.a1.store A ∧
        ∀ name r, (name, r) ∈ b.info.refs →
          HeldReferences.Tracked (R.setting src) b.state v b.a1.store A (b.state.canon r)) :
    b.Lengths := by
  intro D a2 restored v hv cov e he read _ ty referent present r refs _ t only target
  obtain ⟨A, aligned, tracked⟩ := paths v hv cov
  have know := FormalsApart.runsKnown covered formed h.static
  have call := ClauseReads.continuation_formed (acceptedCodeFormed R src h.accepts h.reads) b.at_.into b.at_.state
  obtain ⟨_, _, _, wf, _⟩ := continuation_arguments h covered free so passes b.row b.at_ b.given
  have args := entry_arguments h free so hv cov
  obtain ⟨heads, _, _⟩ := restored_heads h covered free so passes restored hv cov he read
  have listed := mem_of_lookup _ refs
  have known := (passed_known call).2 e.name r listed
  have settled : HeldReferences.Settled (R.setting src) b.state v b.a1.store A t e.held ty := by
    rcases (args.2.2 e he).2 with ⟨_, _, val, _⟩ | ⟨r', _, other, content, typed, _⟩
    · exact absurd (List.mem_map.mpr ⟨_, listed, rfl⟩)
        (CallReads.nodup_apart (CallReads.formed_of call).keys e.name
          (List.mem_map.mpr ⟨_, mem_of_lookup _ val, rfl⟩))
    have eq := Option.some.inj (refs.symm.trans other)
    subst r'
    have canon := Growing.canon_of_has wf (has_of_tyOf typed)
    obtain ⟨tg, one, chosen⟩ := tracked_name canon (tracked e.name r listed) content typed referent known
    obtain rfl := (List.cons.inj (only.symm.trans one)).1
    exact chosen
  have before := CallWriteApart.attributed_before frames reach covered formed R w permits src env start received
    h free m prior so b.s b.f b.ready b.arrived b.made b.earlier b.g b.strand b.store b.events b.control
    b.row b.q b.before b.info b.after b.st b.inputs b.a1 b.args b.at_ v hv cov
  have written : ∀ arg t rty, (R.setting src).referent t = some rty →
      ∀ d, Kernel.WaysKept.WritesPlace (R.setting src) b.state b.info v b.a1.store arg t d →
      ∀ p tp, (p, tp) ∈ arg.typedPlaces rty → A p tp :=
    fun _ _ _ refers _ writes =>
      written_aligned (a := b.a1) wf call tracked (fun w hw => (before w hw).1) refers writes
  constructor
  · intro _
    refine restored_target h covered free so passes restored hv cov he read heads present ?_ target
    intro p a c el tp path suffix origin here there along walk
    exact (walk_slots h know covered free so restored hv cov he read heads present aligned written settled
      origin here there along walk).1
  · intro p a c el tp path suffix origin here there along walk i _ u storage x y z n leads left right element slot pre
    obtain ⟨slots, support⟩ := walk_slots h know covered free so restored hv cov he read heads present aligned written
      settled origin here there along walk
    have after := slots u storage x y z n leads left right element slot pre
    exact ⟨support u storage x y z n leads left right element slot pre,
      length_of_slot h.laws element slot after _ _ _⟩

end Kernel.DescribeProof.Returns
