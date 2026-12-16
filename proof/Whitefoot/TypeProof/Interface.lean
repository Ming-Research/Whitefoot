import Whitefoot.StatementsL3
import Whitefoot.Chapter6Statements
import Whitefoot.TypeProof.Storage

/-! # Shared statements of the type proofs

Each piece imports this module and takes the statements it uses as
premises. The composition applies them to the same inventory, instance
encoder and program as the module and entry checks.
-/

namespace Kernel

/-- Supply the premises of L13's EntriesIndependent after deriving the
TYPE-12 parameters and constructing the checks from each program. -/
def L3.EntryInputsIndependent (visit : L3.NominalVisits) (base : Modules.Params) (fuel : Nat)
    (l3 : L3Params) (p : Modules.Program) : Prop :=
  ∀ es e,
    let q := Modules.withEntries p es
    L3.GraphForms p → L3.GraphForms q →
    let pr := L3.withRows (Inventory.ofProgram base l3 p) base
    let changed := L3.withRows (Inventory.ofProgram base l3 q) base
    let a := p.typed pr l3
    let b := q.typed changed l3
    pr = changed ∧ b = Modules.withEntries a es ∧ Modules.boundUnit a = Modules.boundUnit b ∧
    Modules.EntryInputsAgree pr fuel (chapter6Judgments pr l3)
      (L3.entryChecks visit pr l3 p) (L3.entryChecks visit changed l3 q) a b e

/-- Supply the two TYPE-12 columns to L13 and use the actual computation
for both conclusions. EntryCoverage reads the rows checked by L13 with
entryChecks visit, including the nominal visits that produced no errors.
The full instance representation is shared across entries. None of these
premises assumes that an entry check succeeds. Every fuel at which the
walks ended gives the same results. With selected call targets and
well-typed external interfaces and the source records read by selected
definitions, some fuel ends the walks. -/
def ActualEntryChecks : Prop :=
  ∃ enc, L3.EncodingFaithful enc ∧ ∃ visit : L3.NominalVisits,
    ∀ base l3 sel supplied p u,
      let inv := Inventory.ofProgram base l3 p
      let pr := L3.withRows inv base
      let typed := p.typed pr l3
      Inventory.ofProgram pr l3 p = inv ∧
      (L3.ModulesPass pr l3 sel p u → L3.CallTargetsSelected pr l3 p → L3.RowsInDomain pr l3 →
        L3.DefinitionRecords pr l3 p →
        ∃ n, ∀ fuel, n ≤ fuel → ∀ e, L3.Selected pr l3 p e →
          Modules.entryWalksEnd pr fuel (L3.entryChecks visit pr l3 p) typed e = true) ∧
      ∀ fuel,
        L3.EntryChecksIndependent visit pr fuel l3 p ∧
        L3.EntryInputsIndependent visit base fuel l3 p ∧
        (L3.ModulesPass pr l3 sel p u →
          L3.ViewOf enc pr l3 p ∧ L3.EntryCoverage visit pr fuel l3 supplied p u ∧
          ∀ r, L3.Entry pr l3 p r → ∀ i, L3.Reachable pr l3 p r i →
            L3.CheckedAt enc pr l3 p i ∧
            (L3.EntrySuccess enc pr l3 p r →
              (∀ t, L3.TypeRoot pr l3 p i t → L3.WalksParts pr fuel inv t) ∧
              ∀ b, Modules.usesHeapOnOwn pr fuel typed (enc.pack i) = some b →
                (b = true ↔ L3.UsesHeap pr l3 p enc i)))

end Kernel
