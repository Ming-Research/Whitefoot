import Whitefoot.TypeProof.Expansion

/-! # Source evidence for the arguments of a declaration -/

namespace Kernel.L3
open Modules (Program DeclView DeclRef Site TyW)

/-- The format of the records, independently of resolution, typing and
the success of any argument expansion. -/
def CompleteRecords (p : Program) : Prop :=
  ∀ f d, d ∈ (p.view f).decls → SourceRecord.shape d = true

namespace SourceRecord

theorem generic_ok {d : DeclView} (h : genericHeader d = true) {g : Modules.Generic}
    (hg : g ∈ d.header.generics) : genericParam g = true := by
  unfold genericHeader at h
  cases e : d.kind <;> rw [e] at h <;> first | exact List.all_eq_true.mp h g hg | rw [List.isEmpty_iff.mp h] at hg; contradiction

end SourceRecord

theorem SourceFormat.genericParams {sc : NameScope} (source : SourceFormat sc.p)
    (mem : (sc.f, sc.d) ∈ moduleDecls sc.p sc.m) :
    ∀ g ∈ sc.d.header.generics, SourceRecord.genericParam g = true := by
  obtain ⟨file, _, row⟩ := List.mem_flatMap.mp mem
  obtain ⟨d, hd, eq⟩ := List.mem_map.mp row
  have same : d = sc.d := congrArg Prod.snd eq
  have shape := source.shape file d hd
  rw [same] at shape
  simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at shape
  exact fun _ hg => SourceRecord.generic_ok shape.1 hg

/-- groupScope reads the path. The parameter's own grammar establishes
that the receiver actually allocates the forwarded binders. -/
theorem introduction_kind {sc src : NameScope} {g : Modules.Generic} {r : DeclRef}
    (valid : SourceRecord.genericParam g = true) (group : groupScope sc g = some (r, src)) :
    g.kind = "interface" := by
  cases path : g.group with
  | none => simp [groupScope, path] at group
  | some q =>
    unfold SourceRecord.genericParam at valid
    rw [path] at valid
    split at valid <;> simp_all

/-- No binding declaration of the program declares generic parameters,
as no record the grammar forms does. A binding's scope then supplies no
parameter to the arguments it contributes, whichever written route (its
name or one of its members' names) enters it. -/
def BindingHeadersEmpty (p : Program) : Prop :=
  ∀ f d, d ∈ (p.view f).decls → d.kind = .binding → d.header.generics = []

/-- A binding target names its own record in the same program. -/
theorem binding_source {sc : NameScope} {pt : Point} {s : Site} {q : Modules.Path}
    {r : DeclRef} {b : DeclView} {src : NameScope}
    (target : groupTarget sc pt s q = some (.binding r b)) (scope : scopeOf sc r b = some src) :
    src.p = sc.p ∧ src.d = b ∧ b.kind = .binding ∧ b ∈ (sc.p.view src.f).decls := by
  have kind : b.kind = .binding := by
    have binding : ∀ k : Modules.DeclKind, (k == .binding) = true → k = .binding := by
      intro k
      cases k <;> decide
    unfold groupTarget at target
    split at target <;> try contradiction
    split at target
    · rename_i h
      cases target
      exact binding _ h
    · split at target <;> cases target
  obtain ⟨⟨m, f⟩, found, rfl⟩ := Option.map_eq_some_iff.mp scope
  refine ⟨rfl, rfl, kind, ?_⟩
  cases r with
  | prel => contradiction
  | decl n name =>
    unfold declSource at found
    obtain ⟨g, hg, eq⟩ := Option.map_eq_some_iff.mp found
    cases eq
    have mem := List.find?_some hg
    obtain ⟨d, hd, same⟩ := List.any_eq_true.mp mem
    have he : d = b := of_decide_eq_true (Bool.and_eq_true_iff.mp same).2
    exact he ▸ hd

/-- The scope a binding target selects has an empty header. -/
theorem BindingHeadersEmpty.target {sc : NameScope} (headers : BindingHeadersEmpty sc.p)
    {pt : Point} {s : Site} {q : Modules.Path} {r : DeclRef} {b : DeclView} {src : NameScope}
    (target : groupTarget sc pt s q = some (.binding r b)) (scope : scopeOf sc r b = some src) :
    src.d.header.generics = [] := by
  obtain ⟨_, decl, kind, mem⟩ := binding_source target scope
  rw [decl]
  exact headers src.f b mem kind

theorem CompleteRecords.bindingHeaders {p : Program} (source : CompleteRecords p) :
    BindingHeadersEmpty p := by
  intro f b mem kind
  have shape := source f b mem
  simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at shape
  simpa only [SourceRecord.genericHeader, kind, List.isEmpty_iff] using shape.1

theorem SourceFormat.bindingHeaders {p : Program} (source : SourceFormat p) :
    BindingHeadersEmpty p :=
  CompleteRecords.bindingHeaders source.shape

/-- Every registered module whose interface record declares something
lists that record among its own [MOD-2]. A type another module's
interface declares is then a declaration of that module's inventory,
which gives it a header. -/
def InterfacesRecorded (p : Program) : Prop :=
  ∀ n, SourceRecord.interfaceRecorded p n = true

theorem SourceFormat.interfacesRecorded {p : Program} (source : SourceFormat p) :
    InterfacesRecorded p :=
  source.interfaces

end Kernel.L3
