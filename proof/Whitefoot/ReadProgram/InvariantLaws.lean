module

public import Whitefoot.ReadProgram.CarrierLaws
public import Whitefoot.ReadProgram.SourceProof

@[expose] public section


namespace Kernel.ReadProgram.Declarations

private theorem invariantList {sc : NameScope} {d : Modules.DeclView} {n : Tree} {a : DeclaredInvariants}
    (read : declaredInvariantsOf sc d n = some a) : writtenInvariants n = some a.invariants := by
  unfold declaredInvariantsOf at read
  obtain ⟨is, hi, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
  cases read
  exact hi

private theorem noDeclarations (g : Given) (p : SourceProgram)
    (none_ : ∀ t ∈ (builtOf g p).source.decls, writtenInvariants t = some []) :
    (builtOf g p).carrying.table.all (·.2.invariants.isEmpty) = true := by
  let b := builtOf g p
  have ds : b.source.decls = b.units.filterMap (·.2) := assemble_decls built_nodes
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨⟨s,id,d⟩, hd, he⟩ := List.mem_filterMap.mp he
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp he
  unfold Built.structInvariants at hd
  split at hd
  · obtain ⟨m, _, h⟩ := List.mem_flatMap.mp hd
    obtain ⟨⟨file,decl⟩, _, h⟩ := List.mem_filterMap.mp h
    dsimp only at h
    split at h
    · cases h
    obtain ⟨n, hn, e⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨u, hu, tree⟩ := Option.bind_eq_some_iff.mp hn
    have mem : n ∈ b.source.decls := by
      rw [ds]
      exact List.mem_filterMap.mpr ⟨u, List.mem_of_find?_eq_some hu, tree⟩
    cases e
    have nil := Option.some.inj ((invariantList ha).symm.trans (none_ n mem))
    change a.invariants.isEmpty = true
    rw [nil]; rfl
  · cases hd

theorem noInvariants (g : Given) (p : SourceProgram) (prm : RowParams)
    (none_ : ∀ t ∈ (builtOf g p).source.decls, writtenInvariants t = some []) :
    let b := builtOf g p
    ∀ t : MT, (chapterInput b (outerOf b) prm).chapterSetting.carries t = [] := by
  intro b t
  rw [carries]
  have h := noDeclarations g p none_
  unfold Carrying.carries Carrying.judged
  split
  · rfl
  · rw [h]; rfl

end Kernel.ReadProgram.Declarations
