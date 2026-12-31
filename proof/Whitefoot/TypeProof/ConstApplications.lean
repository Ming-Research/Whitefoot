module

public import Whitefoot.TypeProof.EntryConsts

/-! # Declaration facts for const applications (L3, piece 14.4.2)

Every part sees the same source program and both ways to locate a slot,
for a symbolic argument and a closed one alike. Only the last part reads
the parameter that receives it. -/

@[expose] public section


namespace Kernel
namespace L3

def AtConstApplications
    (P : NameScope → ConstSlot → Point → Modules.Site → Modules.Domain →
      Modules.Path → List Modules.TyW → Prop) : Prop :=
  ∀ pr l3 sel p u, ModulesPass pr l3 sel p u →
    ∀ m ∈ p.unitModules, ∀ f d, (f, d) ∈ moduleDecls p m →
      let sc := NameScope.of pr l3 p m f d
      ∀ (slot : ConstSlot) a,
        elabConst slot.source slot.point slot.sites.argument slot.value = .ok a →
        (slot ∈ sc.d.constSlots sc ∨ ∃ ty, WrittenConst sc slot ty) →
        ∀ pt s dom q items, ConstApplication sc slot.root slot.head pt s dom q items →
          P sc slot pt s dom q items

def ConstPosition (slot : ConstSlot) (xs : List Argument) : Prop :=
  ∃ c, xs[slot.position]? = some (.constant c)

end L3
open L3

/-- A parameter or other non-nominal head can close by Expands.atom
without a derivation for its written children. Recover the child list
at the original occurrence. The typePart witness excludes Run itself. -/
def ParameterHeadExpansions : Prop :=
  ∀ pr l3 sel p u, L3.ModulesPass pr l3 sel p u →
    ∀ m ∈ p.unitModules, ∀ f d, (f, d) ∈ moduleDecls p m →
      let sc := NameScope.of pr l3 p m f d
      ∀ root head pt s q items, L3.ConstApplication sc root head pt s .typeName q items →
        (∃ t a, shapeTy sc pt s (.name q items.length :: items.flatten) = .ok t ∧
          (∀ id ts cs fs, t ≠ .named id ts cs fs) ∧ L3.typePart a = some t) →
        ∃ xs, L3.Expands sc pt s items xs

/-- Expand the complete actual list at the selected head. -/
def ConstApplicationExpansions : Prop :=
  AtConstApplications fun sc _ pt s _ _ items => ∃ xs, Expands sc pt s items xs

/-- Trace bindings and forwarded groups locally, preserving the ordinal
among all arguments, including function arguments. -/
def ConstApplicationPositions : Prop :=
  AtConstApplications fun sc slot pt s _ _ items =>
    ∀ xs, Expands sc pt s items xs →
      ConstSourceInputs sc pt (constDeclarations sc.p) items ∧ ConstPosition slot xs

/-- The two lookups agree. The collected branch still needs its declared
integer type, which the written branch already carries. -/
def ConstApplicationReceivers : Prop :=
  AtConstApplications fun sc slot pt s dom q items =>
    ∀ xs, Expands sc pt s items xs → ConstPosition slot xs →
      ConstHeadAgrees sc pt s dom q ∧
      (slot ∈ sc.d.constSlots sc → ∃ ty, ReceivesConst sc dom q slot.position ty)

theorem constApplicationSources_of_parts (expansions : ConstApplicationExpansions)
    (positions : ConstApplicationPositions) (receivers : ConstApplicationReceivers) :
    ConstApplicationSources := by
  intro pr l3 sel p u pass m hm f d hd slot a hel origin pt s dom q items app
  obtain ⟨xs, ex⟩ :=
    expansions pr l3 sel p u pass m hm f d hd slot a hel origin pt s dom q items app
  obtain ⟨inputs, pos⟩ :=
    positions pr l3 sel p u pass m hm f d hd slot a hel origin pt s dom q items app xs ex
  obtain ⟨agrees, recv⟩ :=
    receivers pr l3 sel p u pass m hm f d hd slot a hel origin pt s dom q items app xs ex pos
  exact ⟨agrees, inputs, ⟨xs, ex⟩, recv⟩

example (expansions : ConstApplicationExpansions) (positions : ConstApplicationPositions)
    (receivers : ConstApplicationReceivers) (verdicts : ModuleVerdictSources)
    (once : InventoryConditionsGiveOnce) (written : WrittenConstsEvaluate) :
    EntryConstChecks :=
  entryConstChecks_of (constApplicationSources_of_parts expansions positions receivers)
    verdicts once written

end Kernel
