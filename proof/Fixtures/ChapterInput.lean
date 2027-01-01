import Whitefoot.ChapterSetting

/-! The chapter input shared by executable cases and their setting laws. -/

namespace ChapterSettingCases

open Kernel

/-- `struct Pair { head: Array<u8, 2>, tail: u16 }`,
`enum Shape { Dot, Rect(width: u8, height: u8) }` and an enum of no variant. -/
def own : List (String × Decl) :=
  [("Pair", { fields := [{ name := "head", ty := Ty.prelude "Array" [Ty.u8] [.lit 2] },
      { name := "tail", ty := .int 16 false }] }),
    ("Shape", { kind := .enum, variants := [{ name := "Dot" },
      { name := "Rect", fields := [{ name := "width", ty := Ty.u8 }, { name := "height", ty := Ty.u8 }] }] }),
    ("Never", { kind := .enum })]

def input : ChapterInput where
  symbolicLayout _ := (1024, 1)
  inv := Inventory.of own
  order := {}
  consts x := if x == "limit" then some (.owned Ty.u64, some 9) else none
  rowPaths _ _ := []
  rowWrites _ := []
  rowOp _ := none
  constructed _ _ := none
  rowRefs _ := []
  component f := [f]
  Carried := Unit
  carries _ := []
  carriedClause _ := ("w", .rel (.cmp .eq (.lit 8 false 0) (.lit 8 false 0)))
  accessible _ _ := true
  partDepth := 2

def σ : StateSetting := input.chapterSetting

end ChapterSettingCases
