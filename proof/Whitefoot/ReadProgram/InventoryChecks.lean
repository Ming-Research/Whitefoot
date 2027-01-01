module

public import Whitefoot.ReadProgram.ReaderProof

@[expose] public section


namespace Kernel.ReadProgram
variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

theorem host_record (ok : (reader g std).Accepts p) {u : Modules.BoundUnit}
    (unit : Modules.boundUnit (ReadRecords.readProgram p) = .ok u) {m : Modules.ModId}
    (listed : m ∈ u.modules) {n : String} (supplied : suppliedByBuild std (.decl m n) = true) :
    ∃ face deps, hostInterface m.path = some (face,deps) ∧
      (ReadRecords.readProgram p).deps m = deps.map (fun n => ⟨p.stdRoot,[n]⟩) ∧
      (ReadRecords.readProgram p).recordsOf m = [m.interfaceFile] ∧
      (p.records.filter (·.1 == m.interfaceFile)).map (·.2.2) = [bytesOf face] := by
  have h : (decide (p.stdRoot = std) && complete g p && hostRecords p) = true := (Bool.and_eq_true_iff.mp ok.read).1
  obtain ⟨⟨root,_⟩,records⟩ := (show (decide (p.stdRoot = std) = true ∧ complete g p = true) ∧
    hostRecords p = true by simpa only [Bool.and_eq_true] using h)
  unfold hostRecords at records
  simp only [unit] at records
  have checked := List.all_eq_true.mp records m listed
  unfold suppliedByBuild at supplied
  obtain ⟨pkg,hit⟩ := Bool.and_eq_true_iff.mp supplied
  obtain ⟨⟨face,deps⟩,found⟩ := Option.isSome_iff_exists.mp hit
  refine ⟨face,deps,found,?_⟩
  have same : m.pkg = p.stdRoot := (eq_of_beq pkg).trans (of_decide_eq_true root).symm
  simp [hostRecord,same,found] at checked
  exact ⟨checked.1.1,checked.1.2,by simpa using checked.2⟩

def Built.symbolicRelations (b : Built) : RelSetting :=
  { b.relationInput.relSetting with isInteger := fun t : MT => match t with
      | .owned (.param _) => true
      | u => b.relationInput.relSetting.isInteger u }

def Built.admitsInvariants (b : Built) (id : DeclId) : Bool :=
  match id with
  | .program m name =>
    (moduleDecls b.parts.raw m).any fun (_, view) =>
      view.kind == .struct && view.name == name &&
      (b.inv.find? id).any fun decl =>
        !decl.isOpaque && view.fields.all fun field => !field.isPublic || field.readonly
  | _ => false

def symbolicType (id : DeclId) (d : DeclaredInvariants) : Ty :=
  .named id ((List.range d.typeParams.length).map Ty.param)
    ((List.range d.constParams.length).map CArg.param) []

theorem invariant_checked (ok : (reader g std).Accepts p) {id : DeclId} {d : DeclaredInvariants}
    (member : (id,d) ∈ (builtOf g p).carrying.table) :
    let b := builtOf g p
    let ty := MT.owned (symbolicType id d)
    let items := d.invariants.map (·.measures b.symbolicRelations ty)
    ∀ item ∈ items, typeInvariantFailure b.symbolicRelations
      { declAdmits := b.admitsInvariants id, binder := some (item.binder,ty)
        consts := b.constantNames } items item = none := by
  have all := invariant_formed ok
  unfold Built.invariantFailures at all
  have empty := List.flatMap_eq_nil_iff.mp all (id,d) member
  exact List.filterMap_eq_nil_iff.mp empty
end Kernel.ReadProgram
