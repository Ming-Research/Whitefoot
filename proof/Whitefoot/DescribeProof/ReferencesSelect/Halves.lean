module

public import Whitefoot.DescribeStatements.References

/-!
# The two halves of what a live reference selects

`ReferencesSelect` says of a live reference that its one selected target resolves to
the place it holds, and that a read through it finds that target. The first is
`ReferencesSelectSources`, and the second holds of every reference
(`SelectedTargetsKept`).
-/

@[expose] public section


namespace Kernel

theorem selects_of_halves {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (kept : KeepsTargets R src env start m prior)
    (source : SelectsSources R src env start m prior) : SelectsReferences R src env start m prior := by
  intro s act p a inputs stands st acts pre post transfer state split a1 out taken v hv cover
  obtain ⟨values, versions, rest⟩ :=
    source s act p a inputs stands st acts pre post transfer state split a1 out taken v hv cover
  have kept := kept s act p a inputs stands st acts pre post transfer state split a1 out taken v hv cover
  exact ⟨fun ref h t ty content typed referent known live =>
      ⟨values ref h t ty content typed referent known live, kept ref⟩,
    (fun root ver p h t ty mem place valid content typed referent known =>
      ⟨versions root ver p h t ty mem place valid content typed referent known, kept ver⟩), rest⟩

theorem referencesSelect_of_halves (targets : SelectedTargetsKept) (sources : ReferencesSelectSources) :
    ReferencesSelect := by
  intro covered formed ways R w permits src env start received h free m prior so
  exact selects_of_halves (targets covered formed R w permits src env start received h free m prior so)
    (sources covered formed ways R w permits src env start received h free m prior so)

end Kernel
