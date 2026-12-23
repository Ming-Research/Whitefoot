import Fixtures.Chapter6Testing
import Fixtures.RootValuesProbe
import Fixtures.VerdictInputs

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
        .decl { fnDef "take" rootMain 70 75 [stmt (.ret [.atom (lit "unit" "" ⟨rootMain, 80, 84⟩)]) ⟨rootMain, 78, 85⟩]
          { params := [{ name := "x", ty := tyN "Outer" [cTerm (.num formal)] }],
            results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] } },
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
  withMain [.decl { kind := .struct, name := "Tag", site := cat 10 15,
      header := { generics := [{ name := "n", kind := "const", ty := tyP "u64" }] },
      fields := [{ name := "size", ty := tyP "u8", site := cat 16 20 }] },
    .decl (unitDecl "f" [] 100 [stmt (.letDestr (here "Tag") args [("size", "s")] false (place "t" (cat 113 114)) false)
      (cat 102 115)] [{ name := "t", ty := tyN "Tag" [cTerm (.num 255)] }])]
#eval say "3 record none" (verdict (tagRecord []))
#eval say "3 record 255" (verdict (tagRecord [cTerm (.num 255)]))
#eval say "3 record 7" (verdict (tagRecord [cTerm (.num 7)]))

/-! ## 5. The site of a run in a field's and a result's type argument [TYPE-8] -/

private def fieldRun : DeclView :=
  { kind := .struct, name := "H", site := cat 32 60, fields := [{ name := "item", ty := sRunU8, site := cat 40 58 }],
    argumentSites := [((0, 0), { argument := cat 48 57 }), ((0, 1), { argument := cat 50 56 })] }
#eval say "5 field" (toString (repr (type8Reports (withMain [sNominal, .decl fieldRun]) fieldRun)))
private def paramRun : DeclView :=
  { unitDecl "k" [] 100 [] [{ name := "x", ty := sRunU8 }] with
    argumentSites := [((0, 0), { argument := cat 104 114 }), ((0, 1), { argument := cat 106 113 })] }
#eval say "5 parameter" (toString (repr (type8Reports (withMain [sNominal, .decl paramRun]) paramRun)))

/-! ## 9. A record's order [TYPE-6] -/

private def useOne (x : String) (a : Nat) (scope : List Nat) : StmtW :=
  stmt (.letE s!"u{a}" (.atom (rd x (cat (a + 2) (a + 3))))) (cat a (a + 5)) scope
private def bindOne (x : String) (a : Nat) (scope : List Nat) : StmtW :=
  stmt (.letE x (.atom (lit "1" "u8" (cat (a + 2) (a + 5))))) (cat a (a + 6)) scope
private def branch (a : Nat) : StmtW :=
  stmt (.ifS (.infix "==" (lit "1" "u8" (cat a (a + 3))) (lit "1" "u8" (cat (a + 4) (a + 7))) (cat a (a + 7))) 0 1)
    (cat a (a + 8))
#eval say "9 branch in order" (verdict (constructed [mainWith [branch 800, bindOne "x" 810 [0], useOne "x" 820 [0]]]))
#eval say "9 branch out of order" (verdict (constructed [mainWith [branch 800, useOne "x" 820 [0], bindOne "x" 830 [0]]]))
#eval say "9 loop out of order" (verdict RootValuesProbe.loopFirst)
#eval say "9 use before outer" (verdict (constructed [mainWith [branch 800, useOne "x" 820 [0], bindOne "x" 830 []]]))

/-! ## 10. A reference operand [OP-7] -/

#eval say "10 reference" (verdict RootValuesProbe.refOperand)
#eval say "10 value" (verdict RootValuesProbe.valueOperand)
private def infixRef (borrow : Bool) : Program :=
  constructed [mainWith [bindOne "a" 800 [],
    stmt (.letE "z" (.infix "+" (if borrow then .borrow (place "a" (cat 813 814)) else rd "a" (cat 813 814))
      (lit "1" "u8" (cat 817 821)) (cat 812 821))) (cat 810 822)]]
#eval say "10 infix reference" (verdict (infixRef true))
#eval say "10 infix value" (verdict (infixRef false))
private def mixedOperands : Program :=
  constructed [mainWith [bindOne "a" 800 [],
    stmt (.letE "z" (.infix "+" (rd "a" (cat 813 814)) (lit "1" "u16" (cat 817 822)) (cat 812 822))) (cat 810 823)]]
#eval say "10 u8 + u16" (verdict mixedOperands)

/-! ## 14. A member construction of a type that has no variants [TYPE-5] -/

private def memberOf (head member : String) (args : List TyW := []) : Program :=
  constructed [structOf "Pair" [("a", tyP "u8")] 10,
    .decl { kind := .enum, name := "Sign", variants := ["Neg"], site := cat 30 36 },
    mainWith [letCall "s" { callW (here head) (cat 802 812) (member := some member) with bare := args } (cat 800 813)]]
#eval say "14 Run" (verdict (memberOf "Run" "v"))
#eval say "14 Pair" (verdict (memberOf "Pair" "v"))
#eval say "14 Box" (verdict (memberOf "Box" "v" [tyP "u8"]))
#eval say "14 Sign::Neg" (verdict (memberOf "Sign" "Neg"))
#eval say "14 Sign::Pos" (verdict (memberOf "Sign" "Pos"))
#eval say "14 Pair everything" (everything (memberOf "Pair" "v"))

/-! ## 16. Written positions PROG-5 reads -/

private def heapFree (ds : List ItemView) : Program :=
  bundleProgram constructedFile { items := .heap (cat 0 1) :: caseAliases (cat 1 2) (cat 2 3) ++ ds ++ [mainWith []] }
private def onHeap (ds : List ItemView) : String := everything (heapFree ds)
private def boxU8 : TyW := tyN "Box" [tyP "u8"]
private def takesTy (t : TyW) : FnSigW := { unitSig with params := [{ name := "x", kind := "&", ty := t }] }
private def ofT : ItemView := .decl (ifaceView "I" [] (cat 200 210) [{ name := "T" }])
private def runs : ItemView := .decl (ifaceView "J" [{ name := "run", sig := unitSig, site := cat 222 225 }] (cat 220 230))
private def pick : ItemView := .decl (unitDecl "pick" [{ name := "T" }] 240)
private def positions (t : TyW) : List (String × List ItemView) :=
  [("ordinary parameter", [.decl (unitDecl "k" [] 300 [] [{ name := "x", kind := "&", ty := t }])]),
   ("member signature", [.decl (ifaceView "K" [{ name := "get", sig := takesTy t, site := cat 312 315 }] (cat 310 320))]),
   ("function parameter signature", [.decl (unitDecl "k" [{ name := "g", kind := "fn", fnSig := some (takesTy t) }] 300)]),
   ("binding actual", [ofT, .decl (bindingView "B" "I" [t] [] (cat 330 340))]),
   ("entry actual", [runs, pick, .decl (bindingView "C" "J" []
     [{ member := "run", fn := here "pick", targs := [t], site := cat 352 356 }] (cat 350 360))])]
#eval say "16 box" (toString ((positions boxU8).map fun (n, ds) => (n, onHeap ds)))
#eval say "16 u8" (toString ((positions (tyP "u8")).map fun (n, ds) => (n, onHeap ds)))
private def initializer (t : TyW) : List ItemView :=
  [.decl { kind := .struct, name := "Mark", site := cat 300 304, header := { generics := [{ name := "T" }] },
           fields := [{ name := "size", ty := tyP "u8", site := cat 305 309 }] },
   .decl (constItem "mark" (tyN "Mark" [t]) [.construct (here "Mark") [t] none ["size"], .num 1 "u8"] (cat 310 340))]
#eval say "16 const" (onHeap (initializer boxU8))

/-! ## 13, 17 and 18. A contract's names [MOD-15] -/

private def at' (a b : Nat) : Site := ⟨rootIface, a, b⟩
private def headers (declared defined : Sig) (extra : List DeclView := []) : Program :=
  let declaration : DeclView :=
    { kind := .func, name := "f", isPublic := true, doc := true, generic := !declared.generics.isEmpty,
      header := declared, site := at' 90 99 }
  let definition : DeclView :=
    { fnDef "f" rootMain 50 70 [retAtom (lit "0" "u8" (mainAt 80 84)) (mainAt 73 85)] defined with
      generic := !defined.generics.isEmpty }
  { host := { dirs := [[]], files := [graphFile, rootIface, rootMain] }, stdRoot := ["lib"],
    graphs := [([], { rows := [row [] []] })], main := .graph [],
    records := [(rootIface, { items := (extra ++ [declaration]).map ItemView.decl }),
      (rootMain, { items := [.decl definition] })] }
private def refs (cs : List Clause) (row : List STok := [.lit "pure"]) : Sig :=
  { u8Sig with params := [{ name := "n", kind := "&", ty := tyN "Slots" [tyP "u8", cTerm (.num 4)] },
      { name := "m", ty := tyP "u64" }], row, clauses := cs }
private def len : List STok := [.binder "n", .lit ".len"]
private def above (e : List STok) : Clause := .requires (e ++ [.lit ">", .binder "m"])
#eval say "18 place" (everything (headers (refs [.define "v" len, above [.binder "v"]]) (refs [above len])) rootMod)
#eval say "18 one name" (everything (headers (refs [.define "v" [.binder "m"], above [.binder "v"]])
  (refs [above [.binder "m"]])) rootMod)
#eval say "18 compound" (everything (headers (refs [.define "v" (len ++ [.lit "+", .lit "1"]), above [.binder "v"]])
  (refs [above (len ++ [.lit "+", .lit "1"])])) rootMod)
#eval say "18 place of a definition" (everything (headers (refs [.define "w" [.binder "n"], .define "v" [.binder "w", .lit ".len"],
  above [.binder "v"]]) (refs [above len])) rootMod)

private def readsOf (x : String) : List STok := [.lit "reads", .lit "(", .binder x, .lit ")"]
private def atomV : List Clause := [.define "v" [.binder "n"]]
#eval say "13 v for n" (everything (headers (refs atomV (readsOf "v")) (refs atomV (readsOf "n"))) rootMod)
#eval say "13 v and v" (everything (headers (refs atomV (readsOf "v")) (refs atomV (readsOf "v"))) rootMod)
private def compound (v : String) : Sig :=
  refs [.define v [.binder "m", .lit "+", .lit "1"]] (readsOf v)
#eval say "13 compound" (everything (headers (compound "v") (compound "w")) rootMod)
private def bothNames : Sig :=
  { refs [.define "n" [.binder "m"]] (readsOf "n") with }
#eval say "13 definition named as a parameter" (everything (headers bothNames (refs [.define "n" [.binder "m"]] (readsOf "m"))) rootMod)

private def ranged (name x : String) : Clause :=
  .requires [.lit "forall", .binder name, .lit "(", .binder x, .lit "in", .lit "0", .lit "..", .binder "m",
    .lit ")", .lit ":", .binder x, .lit ">=", .lit "0"]
#eval say "17 variable" (everything (headers (refs [ranged "p" "x"]) (refs [ranged "p" "y"])) rootMod)
#eval say "17 clause name" (everything (headers (refs [ranged "p" "x"]) (refs [ranged "q" "x"])) rootMod)

end Kernel.Modules.Fixtures.DraftAgreement
