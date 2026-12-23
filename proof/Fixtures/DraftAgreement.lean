import Fixtures.Chapter6Testing
import Fixtures.RootValuesProbe
import Fixtures.VerdictInputs
import Whitefoot.Boundary

/-! # What the type model reports beside what the draft states (#1307)

A trial of this item's research: each `#eval` fails with the report the
model gives, so that the check's error list shows it. -/

namespace Kernel.Modules.Fixtures.DraftAgreement

open Kernel.Modules
open Kernel.Modules.Fixtures
open Kernel.Modules.Fixtures.Chapter6Testing

private def showRej (r : Rejection) : String := s!"{r.rule} {r.site.start}..{r.site.stop} {r.payload}"

private def verdict (p : Program) : String :=
  match runProbe p with
  | .accept => "accept"
  | .reject r => "reject " ++ showRej r
  | .input w => "input " ++ w
  | .unfinished => "unfinished"

private def everything (p : Program) (m : ModId := bundleModule) : String :=
  toString ((tagged (chapter5Judgments fixtureParams ++ Kernel.chapter6Judgments fixtureParams l3Fixture)
    (p.typed fixtureParams l3Fixture) m).map fun x => showRej x.2)

private def say (name got : String) : IO Unit := throw (IO.userError s!"PROBE {name}: {got}")

/-! ## 1. A returned expression [FN-1] -/

private def returning (es : List ExprW) : Program :=
  constructed [.decl (fnView "f" u8Sig [stmt (.ret es) (cat 103 130)] (cat 100 101)), mainWith []]
#eval say "1 u8 for u8" (verdict (returning [.atom (lit "1" "u8" (cat 110 114))]))
#eval say "1 u16 for u8" (verdict (returning [.atom (lit "1" "u16" (cat 110 115))]))
#eval say "1 two for one" (verdict (returning [.atom (lit "1" "u8" (cat 110 114)), .atom (lit "2" "u8" (cat 116 120))]))

/-! ## 2. The scope a declaration is read in [CONST-1] -/

private def cellReader (formal : Nat) (viaAlias : Bool) : Program :=
  let k : TyW := cTerm (.name "k")
  let head := if viaAlias then "Local" else "Cell"
  moduleProgram [[], ["data"]] [rootMain, rootIface, graphFile, dataIface]
    (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := (if viaAlias then [pathAlias "Local" true ["data", "Cell"] dataIface 0 1] else []) ++ [
       .decl { kind := .struct, name := "Cell", isPublic := true, site := ⟨dataIface, 2, 14⟩,
               header := { generics := [{ name := "n", kind := "const", ty := tyP "u64" }] },
               fields := [{ name := "size", ty := tyP "u8", isPublic := true, site := ⟨dataIface, 15, 23⟩ }] },
       constIn dataIface true "k" (tyP "u64") [.num 3 "u64"] 25,
       constIn dataIface true "item" (tyN head [k])
         [.construct (here head) [k] none ["size"], .num 1 "u8"] 60] }),
     (rootMain, { items := caseAliases ⟨rootMain, 0, 1⟩ ⟨rootMain, 1, 2⟩ ++
       [pathAlias "item" false ["data", "item"] rootMain 2 3, pathAlias "Outer" true ["data", "Cell"] rootMain 3 4,
        .decl { kind := .struct, name := "Cell", site := ⟨rootMain, 10, 26⟩,
                header := { generics := [{ name := "T" }] },
                fields := [{ name := "size", ty := tyN "T", site := ⟨rootMain, 27, 34⟩ }] },
        constIn rootMain false "k" (tyP "u64") [.num 5 "u64"] 36,
        .decl (fnDef "take" rootMain 70 75 [stmt (.ret [.atom (lit "unit" "" ⟨rootMain, 80, 84⟩)]) ⟨rootMain, 78, 85⟩]
          { params := [{ name := "x", ty := tyN "Outer" [cTerm (.num formal)] }],
            results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }),
        .decl (mainView [stmt (.call (callW (here "take") ⟨rootMain, 102, 114⟩ [("x", rd "item" ⟨rootMain, 106, 110⟩)]))
            ⟨rootMain, 102, 115⟩, exitWith "0" ⟨rootMain, 120, 150⟩] ⟨rootMain, 90, 100⟩)] }),
     (rootIface, rootInterface rootIface)]
#eval say "2 k=3 direct" (verdict (cellReader 3 false))
#eval say "2 k=5 direct" (verdict (cellReader 5 false))
#eval say "2 k=3 alias" (verdict (cellReader 3 true))
#eval say "2 k=5 alias" (verdict (cellReader 5 true))

/-! ## 3. A struct destructuring that writes arguments [GRAM-4] -/

private def tagSource (args : String) : String :=
  "struct Tag<const n: u64> { size: u8; }\nfn f(t: Tag<255>) -> r: unit pure { let Tag" ++ args ++
    "(size: s) = t; return unit; }\n"
private def derives (t : String) : String :=
  match Kernel.judgeRecord .source (Kernel.bytesOf t) with
  | .derived .. => "derived"
  | .segment _ => "segment"
  | .complete _ => "complete syntax"
#eval say "3 none" (derives (tagSource ""))
#eval say "3 255" (derives (tagSource "<255>"))

private def tagRecord (args : List TyW) : Program :=
  let tag : DeclView :=
    { kind := .struct, name := "Tag", site := cat 10 15,
      header := { generics := [{ name := "n", kind := "const", ty := tyP "u64" }] },
      fields := [{ name := "size", ty := tyP "u8", site := cat 16 20 }] }
  withMain [.decl tag,
    .decl (unitDecl "f" [] 100 [stmt (.letDestr (here "Tag") args [("size", "s")] false (place "t" (cat 113 114)) false)
      (cat 102 115)] [{ name := "t", ty := tyN "Tag" [cTerm (.num 255)] }])]
#eval say "3 record none" (verdict (tagRecord []))
#eval say "3 record 255" (verdict (tagRecord [cTerm (.num 255)]))
#eval say "3 record 7" (verdict (tagRecord [cTerm (.num 7)]))

/-! ## 10. A reference binding as an operand [TYPE-7, OP-7] -/

private def refBinding (z : ExprW) : Program :=
  constructed [mainWith [stmt (.letE "a" (.atom (lit "1" "u8" (cat 802 805)))) (cat 800 806),
    stmt (.letE "r" (.atom (.borrow (place "a" (cat 808 809))))) (cat 807 810), stmt (.letE "z" z) (cat 811 830)]]
#eval say "10 binding in infix" (verdict (refBinding (.infix "+" (rd "r" (cat 813 814)) (lit "1" "u8" (cat 817 821)) (cat 812 821))))
#eval say "10 binding in equality" (verdict (refBinding (.infix "==" (rd "r" (cat 813 814)) (lit "1" "u8" (cat 817 821)) (cat 812 821))))
#eval say "10 binding in imin" (verdict (refBinding (.call { callW (here "imin") (cat 812 829)
  with args := [("", rd "r" (cat 813 814)), ("", lit "1" "u8" (cat 817 821))] })))
#eval say "10 row selection of L5" (toString (repr (judgeOp7 (Inventory.of []) [] .operator "+" [Ty.u8, Ty.int 16 false] [])))

/-! ## 1. The return judgment of L6 at chapter 6's types -/

#eval say "1 L6 type" (toString ((returnCheck 0 [Ty.u8] [(.owned, Ty.int 16 false)]).map fun f => f.ordinal))
#eval say "1 L6 count" (toString ((returnCheck 0 [Ty.u8] [(.owned, Ty.u8), (.owned, Ty.u8)]).map fun f => f.ordinal))

/-! ## 14. A member construction of a type that has no variants [TYPE-5] -/

private def memberOf (head member : String) (args : List TyW := []) : Program :=
  constructed [structOf "Pair" [("a", tyP "u8")] 10,
    .decl { kind := .enum, name := "Sign", variants := ["Neg"], site := cat 30 36 },
    mainWith [letCall "s" { callW (here head) (cat 802 812) (member := some member) with bare := args } (cat 800 813)]]
#eval say "14 Option::Some" (verdict (constructed [mainWith
  [letCall "s" { callW (here "Option") (cat 802 812) [("value", lit "1" "u8" (cat 806 810))] (member := some "Some") with
    bare := [tyP "u8"] } (cat 800 813)]]))
#eval say "14 Run" (verdict (memberOf "Run" "v"))
#eval say "14 Pair" (verdict (memberOf "Pair" "v"))
#eval say "14 Box" (verdict (memberOf "Box" "v" [tyP "u8"]))
#eval say "14 Sign::Neg" (verdict (memberOf "Sign" "Neg"))
#eval say "14 Sign::Pos" (verdict (memberOf "Sign" "Pos"))
#eval say "14 Pair everything" (everything (memberOf "Pair" "v"))


end Kernel.Modules.Fixtures.DraftAgreement
