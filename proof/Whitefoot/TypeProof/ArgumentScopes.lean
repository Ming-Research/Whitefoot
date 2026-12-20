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

/-- Only follow a binding selected by a token in this list. Nested
arguments have their own name tokens in the same prefix stream. -/
def SelectsBinding (sc : NameScope) (pt : Point) (s : Site) (ws : List TyW)
    (r : DeclRef) (b : DeclView) (src : NameScope) : Prop :=
  ∃ w ∈ ws, ∃ q, Modules.WTok.name q 0 ∈ w ∧
    groupTarget sc pt s q = some (.binding r b) ∧ scopeOf sc r b = some src

/-- A binding can introduce further arguments in its application and
in any entry, including inside the arguments of a selected function. -/
inductive Enters : NameScope → Point → Site → List TyW → DeclView → Prop where
  | here (sc pt s ws r b src) :
      SelectsBinding sc pt s ws r b src → Enters sc pt s ws b
  | args (sc pt s ws r) (b : DeclView) (src q items d) :
      SelectsBinding sc pt s ws r b src → b.bindsTo = some (q, items) →
      Enters src none (b.sitesAt 0 0 b.site).argument items d → Enters sc pt s ws d
  | entry (sc pt s ws r) (b : DeclView) (src) (e : Modules.BindEntry) (d) :
      SelectsBinding sc pt s ws r b src → e ∈ b.entries →
      Enters src none e.site (e.qualifier ++ e.targs) d → Enters sc pt s ws d

def ClosedBindings (sc : NameScope) (pt : Point) (s : Site) (ws : List TyW) : Prop :=
  ∀ b, Enters sc pt s ws b → b.header.generics = []

theorem binding_source {sc : NameScope} {pt : Point} {s : Site} {ws : List TyW}
    {r : DeclRef} {b : DeclView} {src : NameScope}
    (selected : SelectsBinding sc pt s ws r b src) :
    src.p = sc.p ∧ src.d = b ∧ b.kind = .binding ∧ b ∈ (sc.p.view src.f).decls := by
  obtain ⟨_, _, q, _, target, scope⟩ := selected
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

theorem closedBindings_of_headers {sc : NameScope}
    (headers : ∀ f d, d ∈ (sc.p.view f).decls → d.kind = .binding → d.header.generics = [])
    (pt : Point) (s : Site) (ws : List TyW) : ClosedBindings sc pt s ws := by
  intro b path
  induction path with
  | here sc pt s ws r b src selected =>
    obtain ⟨_, _, kind, mem⟩ := binding_source selected
    exact headers src.f b mem kind
  | args _ _ _ _ _ _ _ _ _ _ selected _ _ ih =>
    apply ih
    rw [(binding_source selected).1]
    exact headers
  | entry _ _ _ _ _ _ _ _ _ selected _ _ ih =>
    apply ih
    rw [(binding_source selected).1]
    exact headers

theorem CompleteRecords.closedBindings {sc : NameScope} (source : CompleteRecords sc.p)
    (pt : Point) (s : Site) (ws : List TyW) : ClosedBindings sc pt s ws := by
  apply closedBindings_of_headers
  intro f b mem kind
  have shape := source f b mem
  simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at shape
  simpa only [SourceRecord.genericHeader, kind, List.isEmpty_iff] using shape.1

theorem SourceFormat.closedBindings {sc : NameScope} (source : SourceFormat sc.p)
    (pt : Point) (s : Site) (ws : List TyW) : ClosedBindings sc pt s ws :=
  CompleteRecords.closedBindings source.shape pt s ws

end Kernel.L3
