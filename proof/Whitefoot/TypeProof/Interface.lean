import Whitefoot.StatementsL3
import Whitefoot.Chapter6Statements
import Whitefoot.TypeProof.Storage

/-! # Shared statements of the type proofs

Each piece imports this module and takes the statements it uses as
premises. The composition applies them to the same inventory, instance
encoder and program as the module and entry checks.
-/

namespace Kernel

/-- Supply the two TYPE-12 columns to L13 and use the actual computation
for both conclusions. EntryCoverage reads the rows checked by L13 with
entryChecks visit, including the nominal visits that produced no errors.
The full instance representation is shared across entries. None of these
premises assumes that an entry check succeeds. -/
def ActualEntryChecks : Prop :=
  ∃ enc, L3.EncodingFaithful enc ∧ ∃ visit : L3.NominalVisits,
    ∀ base l3 sel supplied p u,
      let inv := Inventory.ofProgram base l3 p
      let pr := L3.withRows inv base
      Inventory.ofProgram pr l3 p = inv ∧
      (L3.ModulesPass pr l3 sel p u →
        L3.ViewOf enc pr l3 p ∧ L3.EntryCoverage visit pr l3 supplied p u ∧
        ∀ r, L3.Entry pr l3 p r → ∀ i, L3.Reachable pr l3 p r i →
          let typed := p.typed pr l3
          L3.CheckedAt enc pr l3 p i ∧
          (L3.EntrySuccess enc pr l3 p r →
            (∀ t, L3.TypeRoot pr l3 p i t → L3.WalksParts pr inv t) ∧
            (Modules.usesHeapOnOwn pr typed (enc.pack i) = true ↔ L3.UsesHeap pr l3 p enc i)))

end Kernel
