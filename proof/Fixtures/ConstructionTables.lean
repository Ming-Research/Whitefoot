import Fixtures.ReadBodyTypes
import Fixtures.ChapterSetting
import Fixtures.TypeStops
import Whitefoot.ReadingTables

/-! # Construction lookups for an enum and a struct in one body -/

namespace Probe.ConstructionTables
open Kernel Kernel.Modules.Fixtures.Forms Kernel.ReadBodies.Fixtures

private def program :=
  "struct Flag { value: Bool; } " ++
  "fn flags() -> result: Flag pure { let b = True(); return Flag(value: b); }"

private def flag : Ty := .named (.program bundleModule "Flag") [] [] []
private def decl : Decl := { fields := [{ name := "value", ty := Ty.bool }] }
private def input : ChapterInput := { ChapterSettingCases.input with inv := Inventory.of [("Flag",decl)] }

private def exprs (i : Nat) : List Tree :=
  ((stmtAt (bodyOf program "flags") [i]).elim [] Tree.own).filter (·.prod == "expr")

private def answers (i : Nat) :=
  (typesOf program ⟨.decl bundleModule "flags",[],[]⟩ "flags").map fun bt =>
    (exprs i).map (bt.expr [i])

#guard accepted program
#guard answers 0 == some [own Ty.bool]
#guard answers 1 == some [own flag]
#guard (cellsOf (programOf program)).cells.fields flag == [Ty.bool]

private def params := { TypeStops.prm with callee := ReadProgram.calleeAt [] }

private def lookup (call : Tree) : Option Ty := do
  let c ← call.kids.find? (·.prod == "callee")
  match calleePath (c.tokens.length * 4 + 8) c with
  | ["True"] => some Ty.bool
  | ["Flag"] => some flag
  | _ => none

private def types := { TypeStops.types with construction := lookup }

private def source := readSource (.node "program" (itemsOf (headText ++ program ++ mainText)))

private def tagAt (i : Nat) (t : Ty) : Option Nat := do
  let call ← (← (exprs i).head?).kids.head?
  guard (lookup call == some t)
  let .construction tag _ := resolveCall params source call | none
  return tag

#guard tagAt 0 Ty.bool == some 1
#guard tagAt 1 flag == some 0
#guard fitsTy input.cells flag (.agg false 0 (.full (.agg false 1 .nil) .nil))
#guard !fitsTy input.cells flag (.agg false 1 (.full (.agg false 1 .nil) .nil))

theorem tables : RowTypeTables types input.cells params source := by
  apply RowTypeTables.ofReader input types params source [] rfl
  intro ck t found
  simp only [types,lookup,Tree.kids] at found
  cases node : ck.find? (·.prod == "callee") with
  | none => rw [node] at found; cases found
  | some c =>
    rw [node] at found
    simp only [bind,Option.bind] at found
    split at found
    · cases found; exact .inl rfl
    · rename_i path
      cases found
      exact .inr ⟨_,_,_,_,decl,c,"Flag",rfl,rfl,rfl,rfl,rfl,node,path,rfl⟩
    · cases found

end Probe.ConstructionTables
