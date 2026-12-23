import Fixtures.Views

namespace Kernel.Modules.Fixtures.Views

open Kernel.L3
open Chapter6Testing

/-! ## Successful lookup with overlapping operation metadata

TYPE-6 reserves operation names at source declarations. A prelude
function has no such declaration in the module's inventory. -/

#guard (type6Inventory fixtureParams l3Fixture (program [unitGeneric "imin" [] 10]) bundleModule).any
  (fun r => r.rule == "TYPE-6" && r.payload.head? == some "condition 1")

private def swapItems : List ItemView :=
  [unitGeneric "g" [] 60, .decl (fnView "main"
    { results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }
    [stmt (.letE "a" (.atom (lit "1" "u8" (cat 13 14)))) (cat 12 15),
     stmt (.letE "b" (.atom (lit "2" "u8" (cat 17 18)))) (cat 16 19),
     stmt (.call (callW (here "swap") (cat 20 28)
       [("first", .borrow (place "a" (cat 22 23))), ("second", .borrow (place "b" (cat 25 26)))]))
       (cat 20 29),
     callStmt "g" [] 30, returnUnit (cat 37 41)] (cat 10 11))]

private def swapProgram := program swapItems
private def byName := { l3Fixture with opNames := "swap" :: l3Fixture.opNames }
-- The kind classifies prelude operations. Neither a direct exchange nor
-- an ordinary source function changes into one by spelling alone.
private def byKind : L3Params :=
  { l3Fixture with
    opKind := fun s =>
      if s == "swap" || s == "g" then some .other else l3Fixture.opKind s }

#guard clean byName swapProgram bound
#guard clean byKind swapProgram bound
#guard externalResults fixtureParams byName swapProgram
#guard externalResults fixtureParams byKind swapProgram

private theorem swapFormat : SourceFormat swapProgram :=
  bundleFormat (items := swapItems) rfl (by decide +kernel)

example : clean byName swapProgram bound = true ↔
    ∃ sel, ModulesPass fixtureParams byName sel swapProgram bound :=
  clean_iff swapFormat rfl

example : clean byKind swapProgram bound = true ↔
    ∃ sel, ModulesPass fixtureParams byKind sel swapProgram bound :=
  clean_iff swapFormat rfl

private def swapEdge : Site × Inst := (cat 20 28, ⟨.prel "swap", [], []⟩)
private def sourceEdge : Site × Inst := (cat 30 35, ⟨.decl bundleModule "g", [], []⟩)
private def edges := [swapEdge, sourceEdge]

#guard written byName swapProgram (root entry) == edges
#guard written byKind swapProgram (root entry) == edges
#guard recorded l3Fixture swapProgram (root entry) == edges
#guard recorded byName swapProgram (root entry) == edges
#guard (recorded byKind swapProgram (root entry)).contains swapEdge
#guard (recorded byKind swapProgram (root entry)).contains sourceEdge

end Kernel.Modules.Fixtures.Views
