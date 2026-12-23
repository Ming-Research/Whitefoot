import Fixtures.Chapter6Testing
import Fixtures.RootValuesProbe
import Fixtures.VerdictInputs
import Whitefoot.Boundary
import Whitefoot.TypeProof.Storage

/-! # Agreement of the type model with the draft (#1307)

Programs in the source format on which the model's verdict, or the site and
rule of its report, is the one the draft states. `agree` fails with every
answer that differs, so a failure shows what the model gives. -/

namespace Kernel.Modules.Fixtures.DraftAgreement

open Kernel.Modules
open Kernel.Modules.Fixtures
open Kernel.Modules.Fixtures.Chapter6Testing

/-- Each case's name, the model's answer and the draft's. -/
private def agree (cases : List (String × String × String)) : IO Unit := do
  let wrong := cases.filter fun (_, got, want) => got != want
  unless wrong.isEmpty do
    throw (IO.userError ("\n".intercalate (wrong.map fun (n, got, want) => s!"{n}: {got}, not {want}")))

/-- `agree` detects a differing answer. -/
#guard_msgs (drop error) in
#eval agree [("control", "accept", "TYPE-5 0..1")]

private def placed (r : Rejection) : String := s!"{r.rule} {r.site.start}..{r.site.stop}"

private def verdict (p : Program) : String :=
  match runProbe p with
  | .accept => "accept"
  | .reject r => placed r
  | .input w => "input " ++ w
  | .unfinished => "unfinished"

/-- Every report of chapters 5 and 6 on a module. -/
private def reports (p : Program) (m : ModId := bundleModule) : List Rejection :=
  (tagged (chapter5Judgments fixtureParams ++ Kernel.chapter6Judgments fixtureParams l3Fixture)
    (p.typed fixtureParams l3Fixture) m).map (·.2)

/-- The sites one rule reports at, in the reports' order. -/
private def sitesOf (rule : String) (p : Program) (m : ModId := bundleModule) : String :=
  " ".intercalate (((reports p m).filter (·.rule == rule)).map placed)

/-! ## A contract's names [MOD-15] -/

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
private def difference (p : Program) : String :=
  match reports p rootMod with
  | [] => "corresponds"
  | rs => " ".intercalate (rs.map fun r => s!"{r.rule} {r.payload}")
private def differs (what : String) : String := s!"MOD-15 {[what]}"
private def pair (a b : Sig) : String := difference (headers a b)
private def more : List STok := [.lit "+", .lit "1"]
private def indexed4 (t : STok) : List STok := [.binder "n", .lit "[", t, .lit "]", .lit ".size"]

-- A definition of a place is erased as a definition of a name is, with its
-- uses in later definitions; a compound definition is not.
#eval agree [
  ("a place", pair (refs [.define "v" len, above [.binder "v"]]) (refs [above len]), "corresponds"),
  ("a name", pair (refs [.define "v" [.binder "m"], above [.binder "v"]]) (refs [above [.binder "m"]]), "corresponds"),
  ("a chain", pair (refs [.define "w" [.binder "n"], .define "v" [.binder "w", .lit ".len"], above [.binder "v"]])
    (refs [above len]), "corresponds"),
  ("in a later definition", pair
    (refs [.define "v" len, .define "k" ([.binder "v"] ++ more), above [.binder "k"]])
    (refs [.define "k" (len ++ more), above [.binder "k"]]), "corresponds"),
  ("a subscripted place", pair (refs [.define "i" [.binder "m"], .define "v" (indexed4 (.binder "i")), above [.binder "v"]])
    (refs [above (indexed4 (.binder "m"))]), "corresponds"),
  ("a compound definition", pair (refs [.define "v" (len ++ more), above [.binder "v"]])
    (refs [above (len ++ more)]), differs "contract clause 1"),
  ("another field", pair (refs [.define "v" len, above [.binder "v"]])
    (refs [above [.binder "n", .lit ".cap"]]), differs "contract clause 1")]

-- A function parameter's contract follows the same rule.
private def passing (cs : List Clause) : Sig :=
  { refs [] with generics := [{ name := "g", kind := "fn", fnSig := some
      { params := [{ name := "n", kind := "&", ty := tyN "Slots" [tyP "u8", cTerm (.num 4)] }, { name := "m", ty := tyP "u64" }],
        results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"], clauses := cs } }] }
#eval agree [
  ("a parameter's place", pair (passing [.define "v" len, above [.binder "v"]]) (passing [above len]), "corresponds"),
  ("a parameter's other field", pair (passing [.define "v" len, above [.binder "v"]])
    (passing [above [.binder "n", .lit ".cap"]]), differs "generic 1")]

-- An effect row names no definition.
private def readsOf (x : String) : List STok := [.lit "reads", .lit "(", .binder x, .lit ")"]
private def rowed (v x : String) (e : List STok) : Sig := refs [.define v e] (readsOf x)
#eval agree [
  ("v for n", pair (rowed "v" "v" [.binder "n"]) (rowed "v" "n" [.binder "n"]), differs "the effect row"),
  ("v and v", pair (rowed "v" "v" [.binder "n"]) (rowed "v" "v" [.binder "n"]), "corresponds"),
  ("compound", pair (rowed "v" "v" (.binder "m" :: more)) (rowed "w" "w" (.binder "m" :: more)), differs "the effect row")]

-- A range clause's variable is renamed; its name is compared as written.
private def ranged (name x : String) : Clause :=
  .requires [.lit "forall", .binder name, .lit "(", .binder x, .lit "in", .lit "0", .lit "..", .binder "m",
    .lit ")", .lit ":", .binder x, .lit ">=", .lit "0"]
#eval agree [
  ("variable", pair (refs [ranged "p" "x"]) (refs [ranged "p" "y"]), "corresponds"),
  ("clause name", pair (refs [ranged "p" "x"]) (refs [ranged "q" "x"]), differs "contract clause 1"),
  ("clause name of a definition", pair (refs [.define "q" [.binder "m"], ranged "q" "x"])
    (refs [.define "q" [.binder "m"], ranged "p" "x"]), differs "contract clause 1")]

/-! ## Written positions [PROG-5]

A module without the heap reports each written `Box<u8>` where it is
written, in every declaration's header, application and constant. -/

private def heapFree (ds : List ItemView) : Program :=
  bundleProgram constructedFile { items := .heap (cat 0 1) :: caseAliases (cat 1 2) (cat 2 3) ++ ds ++ [mainWith []] }
private def onHeap (ds : List ItemView) : String := sitesOf "PROG-5" (heapFree ds)
private def boxU8 : TyW := tyN "Box" [tyP "u8"]
private def at1 (root : Nat) (t : TyW) (d : DeclView) : DeclView :=
  { d with argumentSites := [((root, 0), { argument := cat 900 900 }), ((root, t.length - 2), { argument := cat 901 909 })] }
private def takesTy (t : TyW) : FnSigW := { unitSig with params := [{ name := "x", kind := "&", ty := t }] }
private def ofT : ItemView := .decl (ifaceView "I" [] (cat 200 210) [{ name := "T" }])
private def runs : ItemView := .decl (ifaceView "J" [{ name := "run", sig := unitSig, site := cat 222 225 }] (cat 220 230))
private def pick : ItemView := .decl (unitDecl "pick" [{ name := "T" }] 240)
private def mark : ItemView :=
  .decl { kind := .struct, name := "Mark", site := cat 300 304, header := { generics := [{ name := "T" }] },
          fields := [{ name := "size", ty := tyP "u8", site := cat 305 309 }] }
/-- Each position with `t` written in it. Its own site is the declaration's
or the member's, where the declaration records none for the argument. -/
private def positions (t : TyW) : List (String × List ItemView) :=
  [("ordinary parameter", [.decl (unitDecl "k" [] 300 [] [{ name := "x", kind := "&", ty := t }])]),
   ("member signature", [.decl (ifaceView "K" [{ name := "get", sig := takesTy t, site := cat 312 315 }] (cat 310 320))]),
   ("function parameter", [.decl (unitDecl "k" [{ name := "g", kind := "fn", fnSig := some (takesTy t) }] 300)]),
   ("binding argument", [ofT, .decl (bindingView "B" "I" [t] [] (cat 330 340))]),
   ("entry argument", [runs, pick, .decl (bindingView "C" "J" []
     [{ member := "run", fn := here "pick", targs := [t], site := cat 352 356 }] (cat 350 360))]),
   ("initializer", [mark, .decl (constItem "mark" (tyN "Mark" [tyP "u8"])
     [.construct (here "Mark") [t] none ["size"], .num 1 "u8"] (cat 310 340))])]
#eval agree (List.zipWith (fun (n, ds) want => (n, onHeap ds, want)) (positions boxU8)
  ["PROG-5 300..301", "PROG-5 312..315", "PROG-5 300..301", "PROG-5 330..340", "PROG-5 352..356", "PROG-5 310..340"])
#eval agree ((positions (tyP "u8")).map fun (n, ds) => (n, onHeap ds, ""))

-- `Option<Box<u8>>` is reported at `Box<u8>` alone, at any depth.
private def optional (t : TyW) : TyW := tyN "Option" [t]
private def parameterOf (t : TyW) : DeclView := unitDecl "k" [] 300 [] [{ name := "x", kind := "&", ty := t }]
#eval agree [
  ("one level", onHeap [.decl (at1 0 (optional boxU8) (parameterOf (optional boxU8)))], "PROG-5 901..909"),
  ("two levels", onHeap [.decl (at1 0 (optional (optional boxU8)) (parameterOf (optional (optional boxU8))))],
    "PROG-5 901..909")]

-- A binding that supplies `Box<u8>` is reported where it writes it and, at
-- the use, at the type whose list the binding stands in.
private def grouped : ItemView :=
  .decl { kind := .struct, name := "M", site := cat 370 374,
          header := { generics := [{ name := "I", kind := "interface", group := some (here "I"), binders := ["T"] }] },
          fields := [{ name := "size", ty := tyP "u8", site := cat 375 379 }] }
private def supplied : DeclView :=
  { parameterOf (optional (tyN "M" [tyN "B"])) with
    argumentSites := [((0, 0), { argument := cat 304 320 }), ((0, 1), { argument := cat 311 319 }),
      ((0, 2), { argument := cat 313 318 })] }
#eval agree [("supplied", onHeap [ofT, .decl (bindingView "B" "I" [boxU8] [] (cat 330 340)), grouped, .decl supplied],
  "PROG-5 330..340 PROG-5 311..319")]

/-! ## The site of a form without a place [TYPE-8] -/

private def spans (root : Nat) (ss : List (Nat × Site)) : List ((Nat × Nat) × ArgumentSites) :=
  ss.map fun (tok, s) => ((root, tok), { argument := s })
private def typed8 (d : DeclView) : String := sitesOf "TYPE-8" (withMain [sNominal, .decl d])
private def runU8 : TyW := tyN "Run" [tyP "u8"]
private def fieldRun (t : TyW) (payload : Bool) (ss : List (Nat × Site)) : DeclView :=
  { kind := if payload then .enum else .struct, name := "H", site := cat 32 60,
    variants := if payload then ["V"] else [],
    fields := [{ name := "item", ty := t, site := cat 40 58, variant := if payload then some "V" else none }],
    argumentSites := spans 0 ss }
private def signatureRun (t : TyW) (kind : String) (result : Bool) (ss : List (Nat × Site)) : DeclView :=
  let x : Param := { name := "x", kind, ty := t }
  let d := unitDecl "k" [] 100 [] (if result then [] else [x])
  { d with
    header := if result then { d.header with results := [{ x with name := "r" }] } else d.header
    argumentSites := spans 0 ss }
private def twoRuns : DeclView :=
  { kind := .struct, name := "P", site := cat 62 66, header := { generics := [{ name := "A" }, { name := "B" }] },
    fields := [{ name := "size", ty := tyP "u8", site := cat 67 70 }] }
private def inner : List (Nat × Site) := [(0, cat 48 57), (1, cat 50 56)]
#eval agree [
  ("field", typed8 (fieldRun sRunU8 false inner), "TYPE-8 50..56"),
  ("payload field", typed8 (fieldRun sRunU8 true inner), "TYPE-8 50..56"),
  ("whole field", typed8 (fieldRun runU8 false [(0, cat 48 57)]), "TYPE-8 48..57"),
  ("parameter", typed8 (signatureRun sRunU8 "" false [(0, cat 104 114), (1, cat 106 113)]), "TYPE-8 106..113"),
  ("whole parameter", typed8 (signatureRun runU8 "" false [(0, cat 104 114)]), "TYPE-8 104..114"),
  ("result", typed8 (signatureRun sRunU8 "" true [(0, cat 104 114), (1, cat 106 113)]), "TYPE-8 106..113"),
  ("reference parameter", typed8 (signatureRun runU8 "&" false [(0, cat 104 114)]), ""),
  ("two forms", sitesOf "TYPE-8" (withMain [.decl twoRuns, .decl (fieldRun (tyN "P" [runU8, runU8]) false
    [(0, cat 41 57), (1, cat 43 49), (3, cat 50 56)])]), "TYPE-8 43..49 TYPE-8 50..56"),
  ("no recorded sites", typed8 (fieldRun sRunU8 false []), "TYPE-8 40..58")]

/-! ## A returned expression's type and count [FN-1] -/

local instance : DecidableEq Kernel.Ty := Kernel.Ty.decEq
private def returned (ts : List Kernel.Ty) : Option (Option Nat) :=
  (returnCheck 0 [Kernel.Ty.u8] (ts.map fun t => (.owned, t))).map (·.ordinal)
#guard returned [Kernel.Ty.u8] == none
#guard returned [Kernel.Ty.int 16 false] == some (some 0)
#guard returned [Kernel.Ty.u8, Kernel.Ty.u8] == some none

/-! ## The scope a declaration's argument is read in [CONST-1]

`data` declares `item: Cell<k>` beside its own `k = 3`, and the reader has a
`Cell` and a `k = 5` of its own. The declared type is `Cell<3>` for it. -/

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
#eval agree [
  ("direct, 3", verdict (cellReader 3 false), "accept"), ("direct, 5", verdict (cellReader 5 false), "TYPE-5 106..110"),
  ("alias, 3", verdict (cellReader 3 true), "accept"), ("alias, 5", verdict (cellReader 5 true), "TYPE-5 106..110")]

/-! ## A struct destructuring writes no arguments [GRAM-4] -/

private def tagSource (args : String) : String :=
  "struct Tag<const n: u64> { size: u8; }\nfn f(t: Tag<255>) -> r: unit pure { let Tag" ++ args ++
    "(size: s) = t; return unit; }\n"
private def derives (t : String) : String :=
  match Kernel.judgeRecord .source (Kernel.bytesOf t) with
  | .derived .. => "derived"
  | .segment _ => "segment"
  | .complete _ => "complete syntax"
#eval agree [("no arguments", derives (tagSource ""), "derived"), ("arguments", derives (tagSource "<255>"), "complete syntax")]

/-! ## A binder is in scope from its statement to the end of its block [TYPE-6] -/

private def useOne (x : String) (a : Nat) (scope : List Nat) : StmtW :=
  stmt (.letE s!"u{a}" (.atom (rd x (cat (a + 2) (a + 3))))) (cat a (a + 5)) scope
private def bindOne (x : String) (a : Nat) (scope : List Nat) : StmtW :=
  stmt (.letE x (.atom (lit "1" "u8" (cat (a + 2) (a + 5))))) (cat a (a + 6)) scope
private def branch (a : Nat) : StmtW :=
  stmt (.ifS (.infix "==" (lit "1" "u8" (cat a (a + 3))) (lit "1" "u8" (cat (a + 4) (a + 7))) (cat a (a + 7))) 0 1)
    (cat a (a + 8))
#eval agree [
  ("branch in order", verdict (constructed [mainWith [branch 800, bindOne "x" 810 [0], useOne "x" 820 [0]]]), "accept"),
  ("branch out of order", verdict (constructed [mainWith [branch 800, useOne "x" 820 [0], bindOne "x" 830 [0]]]), "TYPE-5 822..823"),
  ("before the outer binder", verdict (constructed [mainWith [branch 800, useOne "x" 820 [0], bindOne "x" 830 []]]),
    "TYPE-5 822..823")]

/-! ## No row takes mixed integer operands [OP-7] -/

#guard match judgeOp7 (Inventory.of []) [] .operator "+" [Kernel.Ty.u8, Kernel.Ty.int 16 false] [] with
  | .reject rule .. => rule == "OP-7"
  | _ => false

end Kernel.Modules.Fixtures.DraftAgreement
