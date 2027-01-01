import Fixtures.Chapter6Testing
import Fixtures.RootValuesProbe
import Fixtures.VerdictInputs
import Whitefoot.Boundary
import Whitefoot.OpTable
import Whitefoot.TypeProof.Storage

/-! # Agreement of the type model with the specification (#1307)

Programs in the source format on which the model's verdict, or the site and
rule of its report, is the one the specification states. `agree` fails with every
answer that differs, so a failure shows what the model gives. -/

namespace Kernel.Modules.Fixtures.TypeAgreement

open Kernel.Modules
open Kernel.Modules.Fixtures
open Kernel.Modules.Fixtures.Chapter6Testing
open Kernel.Modules.Reader (stdDir)

/-- Each case's name, the model's answer and the specification's. -/
private def agree (cases : List (String × String × String)) : IO Unit := do
  let wrong := cases.filter fun (_, got, want) => got != want
  unless wrong.isEmpty do
    throw (IO.userError ("\n".intercalate (wrong.map fun (n, got, want) => s!"{n}: {got}, not {want}")))

-- `agree` detects a differing answer.
#guard_msgs (drop error) in
#eval agree [("control", "accept", "TYPE-5 0..1")]

private def placed (r : Rejection) : String := s!"{r.rule} {r.site.start}..{r.site.stop}"

private def judge (p : Program) : Verdict :=
  check fixtureParams probeFuel (selectFor p) (Kernel.chapter6Judgments fixtureParams l3Fixture)
    (perFunction (Kernel.chapter6InstanceCheck fixtureParams l3Fixture)) fixtureSupplied (p.typed fixtureParams l3Fixture)

private def verdict (p : Program) : String :=
  match judge p with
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
    { kind := .func, name := "f", isPublic := true, doc := true,
      header := declared, site := at' 90 99 }
  let definition : DeclView :=
    fnDef "f" rootMain 50 70 [retAtom (lit "0" "u8" (mainAt 80 84)) (mainAt 73 85)] defined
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
  let g : FnSigW :=
    { params := [{ name := "n", kind := "&", ty := tyN "Slots" [tyP "u8", cTerm (.num 4)] }, { name := "m", ty := tyP "u64" }],
      results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"], clauses := cs }
  { refs [] with generics := [{ name := "g", kind := "fn", fnSig := some g }] }
#eval agree [
  ("a parameter's place", pair (passing [.define "v" len, above [.binder "v"]]) (passing [above len]), "corresponds"),
  ("a parameter's other field", pair (passing [.define "v" len, above [.binder "v"]])
    (passing [above [.binder "n", .lit ".cap"]]), differs "generic 1")]

-- An effect row names no definition.
private def readsOf (x : String) : List STok := [.lit "reads", .binder x]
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
    (refs [.define "q" [.binder "m"], ranged "p" "x"]), differs "contract clause 1"),
  ("variable of a parameter's clause", pair (passing [ranged "p" "x"]) (passing [ranged "p" "y"]), "corresponds"),
  ("name of a parameter's clause", pair (passing [ranged "p" "x"]) (passing [ranged "q" "x"]), differs "generic 1")]

/-! ## Written positions [PROG-5]

A module without the heap reports each written `Box<u8>` where it is
written, in every declaration's header, application and constant. -/

private def heapFree (ds : List ItemView) : Program :=
  bundleProgram constructedFile { items := .heap (cat 0 1) :: caseAliases (cat 1 2) (cat 2 3) ++ ds ++ [mainWith []] }
private def onHeap (ds : List ItemView) : String := sitesOf "PROG-5" (heapFree ds)
/-- Recorded sites of the tokens of one written type or application. -/
private def spans (root : Nat) (ss : List (Nat × Site)) : List ((Nat × Nat) × ArgumentSites) :=
  ss.map fun (tok, s) => ((root, tok), { argument := s })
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
/-- Each position with `t` written in it. If `recorded`, the declaration has
the site of `t`, and of the head of the application `t` is an argument of. -/
private def positions (t : TyW) (recorded := false) : List (String × List ItemView) :=
  let sited (root : Nat) (ss : List (Nat × Site)) (d : DeclView) : ItemView :=
    .decl (if recorded then { d with argumentSites := spans root ss } else d)
  [("ordinary parameter", [sited 0 [(0, cat 302 309)] (unitDecl "k" [] 300 [] [{ name := "x", kind := "&", ty := t }])]),
   ("member signature", [sited 0 [(0, cat 313 314)]
     (ifaceView "K" [{ name := "get", sig := takesTy t, site := cat 312 315 }] (cat 310 320))]),
   ("function parameter", [sited 1 [(0, cat 303 308)]
     (unitDecl "k" [{ name := "g", kind := "fn", fnSig := some (takesTy t) }] 300)]),
   ("binding argument", [ofT, sited 0 [(0, cat 331 332), (1, cat 334 339)] (bindingView "B" "I" [t] [] (cat 330 340))]),
   ("entry argument", [runs, pick, sited 1 [(0, cat 352 353), (1, cat 354 355)] (bindingView "C" "J" []
     [{ member := "run", fn := here "pick", targs := [t], site := cat 352 356 }] (cat 350 360))]),
   ("initializer", [mark, sited 1 [(0, cat 311 312), (1, cat 314 320)] (constItem "mark" (tyN "Mark" [tyP "u8"])
     [.construct (here "Mark") [t] none ["size"], .num 1 "u8"] (cat 310 340))]),
   ("nested construction", [mark, sited 2 [(0, cat 322 323), (1, cat 325 330)] (constItem "mark" (tyN "Mark" [tyP "u8"])
     [.construct (here "Mark") [tyP "u8"] none ["size"], .construct (here "Mark") [t] none ["size"], .num 1 "u8"]
     (cat 310 340))])]
#eval agree (List.zipWith (fun (n, ds) want => (n, onHeap ds, want)) (positions boxU8 true)
  ["PROG-5 302..309", "PROG-5 313..314", "PROG-5 303..308", "PROG-5 334..339", "PROG-5 354..355", "PROG-5 314..320",
   "PROG-5 325..330"])
-- Without a recorded site the report is at the declaration, member or entry.
#eval agree (List.zipWith (fun (n, ds) want => (n ++ ", no recorded site", onHeap ds, want)) (positions boxU8)
  ["PROG-5 300..301", "PROG-5 312..315", "PROG-5 300..301", "PROG-5 330..340", "PROG-5 352..356", "PROG-5 310..340",
   "PROG-5 310..340"])
#eval agree ((positions (tyP "u8") true).map fun (n, ds) => (n, onHeap ds, ""))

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

-- `&M<B>`, where `B` supplies `Run<u8>`, writes no such form, so the report is
-- at the enclosing site, for a function's own parameter and for a parameter of
-- its function parameter's signature alike.
private def suppliedRun (nested : Bool) : String :=
  let x : Param := { name := "x", kind := "&", ty := tyN "M" [tyN "B"] }
  let sites (root : Nat) := spans root [(0, cat 304 320), (1, cat 311 319)]
  let d := if nested
    then { unitDecl "k" [{ name := "g", kind := "fn", fnSig := some { unitSig with params := [x] } }] 300 with
      argumentSites := sites 1 }
    else { unitDecl "k" [] 300 [] [x] with argumentSites := sites 0 }
  " ".intercalate (((reports (constructed [ofT, .decl (bindingView "B" "I" [runU8] [] (cat 330 340)), grouped, .decl d,
    mainWith []])).filter fun r => r.rule == "TYPE-8" && r.site.start < 330).map placed)
#eval agree [("own parameter", suppliedRun false, "TYPE-8 300..301"),
  ("signature", suppliedRun true, "TYPE-8 300..301")]

/-! ## A selection through a reference [OWN-13]

`let e = E::B(b: 1_u16); let r = &e; match <scrutinee> { A(a: v) => {} B(b: w) => { let y = <use>; } }` -/

private def selecting (scrut : AtomW) (variant : String) (use : ExprW) : Program :=
  constructed
    [.decl { kind := .enum, name := "E", variants := ["A", "B"], site := cat 10 15,
             fields := [{ name := "a", ty := tyP "u8", variant := some "A", site := cat 16 18 },
                        { name := "b", ty := tyP "u16", variant := some "B", site := cat 19 21 }] },
     mainWith
       [stmt (.letE "e" (.call (callW (here "E") (cat 800 815) [("b", lit "1" "u16" (cat 805 810))]
           (member := some "B")))) (cat 800 816),
        stmt (.letE "r" (.atom (.borrow (place "e" (cat 818 819))))) (cat 817 820),
        stmt (.matchS (.atom scrut) [
          { head := .variant "A" [("a", "v")] false, inner := 0, site := cat 830 835 },
          { head := .variant variant [("b", "w")] false, inner := 1, site := cat 836 840 }]) (cat 821 841),
        stmt (.letE "y" use) (cat 850 861) [1]]]
private def whole : ExprW := .atom (rd "w" (cat 855 856))
private def through : ExprW := .atom (rd "w" (cat 855 857) [.referent])
private def summed (steps : List PStep) : ExprW :=
  .infix "+" (rd "w" (cat 852 853) steps) (lit "1" "u16" (cat 855 858)) (cat 851 859)
private def scrutinees : List (String × AtomW) :=
  [("e", rd "e" (cat 823 824)), ("r^", rd "r" (cat 823 825) [.referent]), ("r", rd "r" (cat 823 824)),
   ("&e", .borrow (place "e" (cat 823 824))), ("&r^", .borrow (place "r" (cat 823 825) [.referent]))]
private def selections (variant : String) (use : ExprW) (wants : List String) : IO Unit :=
  agree (List.zipWith (fun x want => (x.1, verdict (selecting x.2 variant use), want)) scrutinees wants)
-- A binder is the payload where the match selects a value, and a reference to
-- it where the match selects through one; `r` written alone selects nothing.
#eval selections "B" whole ["accept", "accept", "TYPE-7 823..824", "accept", "accept"]
#eval selections "B" through ["TYPE-7 855..857", "accept", "TYPE-7 823..824", "accept", "accept"]
#eval selections "B" (summed []) ["accept", "TYPE-7 852..853", "TYPE-7 823..824", "TYPE-7 852..853", "TYPE-7 852..853"]
#eval selections "B" (summed [.referent]) ["TYPE-7 852..853", "accept", "TYPE-7 823..824", "accept", "accept"]
#eval selections "C" (.atom (lit "1" "u8" (cat 855 856)))
  ["TYPE-6 836..840", "TYPE-6 836..840", "TYPE-7 823..824", "TYPE-6 836..840", "TYPE-6 836..840"]

private def enumE : ItemView :=
  .decl { kind := .enum, name := "E", variants := ["A", "B"], site := cat 10 15,
          fields := [{ name := "a", ty := tyP "u8", variant := some "A", site := cat 16 18 },
                     { name := "b", ty := tyP "u16", variant := some "B", site := cat 19 21 }] }
private def intoE (scrut : AtomW) (a inner : Nat) (scope : List Nat) : StmtW :=
  stmt (.matchS (.atom scrut) [
    { head := .variant "A" [("a", "v")] false, inner, site := cat (a + 4) (a + 6) },
    { head := .variant "B" [("b", "w")] false, inner := inner + 1, site := cat (a + 7) (a + 9) }]) (cat a (a + 10)) scope
-- `match &o { N(p: q) => { match q^ { A(a: v) => {} B(b: w) => { let y = <use>; } } } }`.
private def nested (use : ExprW) : Program :=
  constructed [enumE,
    .decl { kind := .enum, name := "O", variants := ["N"], site := cat 30 35,
            fields := [{ name := "p", ty := tyN "E", variant := some "N", site := cat 36 38 }] },
    mainWith [
      stmt (.letE "e" (.call (callW (here "E") (cat 800 805) [("b", lit "1" "u16" (cat 802 803))] (member := some "B")))) (cat 800 806),
      stmt (.letE "o" (.call (callW (here "O") (cat 808 814) [("p", .move (place "e" (cat 810 811)))] (member := some "N")))) (cat 807 815),
      stmt (.matchS (.atom (.borrow (place "o" (cat 818 819)))) [
        { head := .variant "N" [("p", "q")] false, inner := 0, site := cat 820 821 }]) (cat 816 822),
      intoE (rd "q" (cat 826 828) [.referent]) 824 1 [0], stmt (.letE "y" use) (cat 850 861) [0, 2]]]
#eval agree [("nested, w^", verdict (nested through), "accept"),
  ("nested, w + 1", verdict (nested (summed [])), "TYPE-7 852..853")]

-- A write through a binder or a copied reference is admitted where the
-- reference it came from admits one [SET-1].
private def writing (row : List STok) (ty : TyW) (body : List StmtW) : String :=
  let f := unitDecl "f" [] 100 body [{ name := "r", kind := "&", ty }]
  sitesOf "SET-1" (constructed [enumE, .decl { f with header := { f.header with row } }, mainWith []])
private def writes (x : String) : List STok := [.lit "writes", .binder x]
private def setTo (x sfx : String) (scope : List Nat) : StmtW :=
  stmt (.assign (place x (cat 140 142) [.referent]) (.atom (lit "2" sfx (cat 143 145))) true) (cat 139 146) scope
private def intoR : List StmtW := [intoE (rd "r" (cat 126 128) [.referent]) 124 0 [], setTo "w" "u16" [1]]
private def copied : List StmtW := [stmt (.letE "s" (.atom (rd "r" (cat 126 127)))) (cat 124 128), setTo "s" "u8" []]
#eval agree [
  ("binder, written row", writing (writes "r") (tyN "E") intoR, ""),
  ("binder, pure row", writing [.lit "pure"] (tyN "E") intoR, "SET-1 140..142"),
  ("copy, written row", writing (writes "r") (tyP "u8") copied, ""),
  ("copy, pure row", writing [.lit "pure"] (tyP "u8") copied, "SET-1 140..142")]

-- `let a = 1_u8; let s = if c { give <first>; } else { give <second>; } set s^ = 2_u8;`
-- in `fn f(r: &u8, c: Bool) <row>`: each delivery has to admit the write.
private def delivering (row : List STok) (first second : AtomW) : String :=
  let f := unitDecl "f" [] 100
    [stmt (.letE "a" (.atom (lit "1" "u8" (cat 120 122)))) (cat 119 123), stmt (.letValue "s" 0) (cat 124 138),
     stmt (.ifS (.atom (rd "c" (cat 125 126))) 1 2) (cat 125 137) [0],
     stmt (.give (.atom first)) (cat 127 130) [0, 1], stmt (.give (.atom second)) (cat 131 134) [0, 2],
     setTo "s" "u8" []]
    [{ name := "r", kind := "&", ty := tyP "u8" }, { name := "c", ty := tyN "Bool" }]
  sitesOf "SET-1" (constructed [.decl { f with header := { f.header with row } }, mainWith []])
private def ownA : AtomW := .borrow (place "a" (cat 128 129))
private def paramR : AtomW := rd "r" (cat 132 133)
#eval agree [
  ("own then read-only", delivering [.lit "pure"] ownA paramR, "SET-1 140..142"),
  ("read-only then own", delivering [.lit "pure"] paramR ownA, "SET-1 140..142"),
  ("both writable", delivering (writes "r") ownA paramR, ""),
  ("both writable, swapped", delivering (writes "r") paramR ownA, "")]

-- A write reaches what the variable names there, on every path that enters
-- [REF-1]. In `fn f(r: &u8, c: Bool)` with `let a = 1_u8; let s = &a; let t = &a;`.
private def rebinding (body : List StmtW) : String :=
  let f := unitDecl "f" [] 100
    ([stmt (.letE "a" (.atom (lit "1" "u8" (cat 120 122)))) (cat 119 123), stmt (.letE "s" (.atom ownA)) (cat 124 125),
      stmt (.letE "t" (.atom ownA)) (cat 125 126)] ++ body)
    [{ name := "r", kind := "&", ty := tyP "u8" }, { name := "c", ty := tyN "Bool" }]
  sitesOf "SET-1" (constructed [.decl f, mainWith []])
private def names (x : String) (a : AtomW) (scope : List Nat := []) : StmtW :=
  stmt (.assign (place x (cat 131 132)) (.atom a) true) (cat 130 134) scope
private def branches (a b : Nat) (scope : List Nat := []) : StmtW := stmt (.ifS (.atom (rd "c" (cat 126 127))) a b) (cat 126 138) scope
private def counted (inner : Nat) : StmtW :=
  stmt (.forLoop none "i" (lit "0" "u64" (cat 127 128)) (lit "3" "u64" (cat 128 129)) inner) (cat 126 139)
private def leave (k : StmtKind) (scope : List Nat) : StmtW := stmt k (cat 135 136) scope
#eval agree [
  ("a parameter rebound", rebinding [names "r" ownA, setTo "r" "u8" []], ""),
  ("a parameter rebound in one branch", rebinding [branches 0 1, names "r" ownA [0], setTo "r" "u8" []], "SET-1 140..142"),
  ("a branch that returns", rebinding [branches 0 1, names "s" paramR [0],
    leave (.ret [.atom (lit "unit" "" (cat 135 136))]) [0], setTo "s" "u8" []], ""),
  ("a branch that breaks", rebinding [stmt (.loop none 0) (cat 126 139), branches 1 2 [0], names "s" paramR [0, 1],
    leave (.brk none) [0, 1], names "s" ownA [0], setTo "s" "u8" []], "SET-1 140..142"),
  ("rebound before the break", rebinding [stmt (.loop none 0) (cat 126 139), names "s" paramR [0], names "s" ownA [0],
    leave (.brk none) [0], setTo "s" "u8" []], ""),
  ("a branch that continues", rebinding [counted 0, branches 1 2 [0], names "s" paramR [0, 1], leave (.cont none) [0, 1],
    names "s" ownA [0], setTo "s" "u8" []], "SET-1 140..142"),
  ("a labeled break past a loop", rebinding [stmt (.loop (some "@out") 0) (cat 126 139), stmt (.loop none 1) (cat 126 138) [0],
    names "s" paramR [0, 1], leave (.brk (some "@out")) [0, 1], setTo "s" "u8" []], "SET-1 140..142"),
  ("through a second variable, two iterations on", rebinding [counted 0, setTo "t" "u8" [0], names "t" (rd "s" (cat 132 133)) [0],
    names "s" paramR [0]], "SET-1 140..142")]

/-! ## A reference where a value is required [TYPE-5, TYPE-7]

`let a = 1_u8; let n = 1_u64; let r = &a;` before each statement. A binding
whose referent the position takes is TYPE-7's; a borrow, and a binding of
another referent, TYPE-5's. -/

private def refTo (more : List StmtW) : Program :=
  constructed [mainWith ([stmt (.letE "a" (.atom (lit "1" "u8" (cat 802 805)))) (cat 800 806),
    stmt (.letE "n" (.atom (lit "1" "u64" (cat 808 809)))) (cat 807 810),
    stmt (.letE "r" (.atom (.borrow (place "a" (cat 812 813))))) (cat 811 814)] ++ more)]
private def integerMatch (a : AtomW) : StmtW :=
  stmt (.matchS (.atom a) [{ head := .lit "0" [.prim "u8"], inner := 0, site := cat 830 835 },
    { head := .otherwise, inner := 1, site := cat 836 840 }]) (cat 821 841)
private def letZ (e : ExprW) : StmtW := stmt (.letE "z" e) (cat 850 862)
private def plus (op : String) (l r : AtomW) : ExprW := .infix op l r (cat 851 861)
private def left (sfx : String) : AtomW := lit "1" sfx (cat 852 854)
private def right (sfx : String) : AtomW := lit "1" sfx (cat 856 858)
private def rLeft : AtomW := rd "r" (cat 852 853)
private def rRight : AtomW := rd "r" (cat 856 857)
private def minOf (l r : AtomW) : ExprW := .call (callW (here "imin") (cat 851 861) [("", l), ("", r)])
private def assigned (e : ExprW) : StmtW := stmt (.assign (place "a" (cat 822 823)) e true) (cat 821 828)
private def upTo (a : AtomW) : StmtW := stmt (.forLoop none "i" (lit "0" "u64" (cat 823 824)) a 0) (cat 821 828)
private def borrowed (x : String) (s : Site) : AtomW := .borrow (place x s)
#eval agree ([
  ("match r", [integerMatch (rd "r" (cat 823 824))], "TYPE-7 823..824"),
  ("match &a", [integerMatch (borrowed "a" (cat 823 824))], "TYPE-5 823..824"),
  ("match r^", [integerMatch (rd "r" (cat 823 825) [.referent])], "accept"),
  ("a = &a", [assigned (.atom (borrowed "a" (cat 826 827)))], "TYPE-5 826..827"),
  ("a = r", [assigned (.atom (rd "r" (cat 826 827)))], "TYPE-7 826..827"),
  ("a = 1_u16", [assigned (.atom (lit "1" "u16" (cat 826 827)))], "TYPE-5 826..827"),
  ("..&n", [upTo (borrowed "n" (cat 826 827))], "TYPE-5 826..827"),
  ("..r", [upTo (rd "r" (cat 826 827))], "TYPE-5 826..827"),
  ("..n", [upTo (rd "n" (cat 826 827))], "accept"),
  ("r + 1_u8", [letZ (plus "+" rLeft (right "u8"))], "TYPE-7 852..853"),
  ("r^ + 1_u8", [letZ (plus "+" (rd "r" (cat 852 854) [.referent]) (right "u8"))], "accept"),
  ("r == 1_u8", [letZ (plus "==" rLeft (right "u8"))], "TYPE-7 852..853"),
  ("1_u8 + r", [letZ (plus "+" (left "u8") rRight)], "TYPE-7 856..857"),
  ("1_u16 + r", [letZ (plus "+" (left "u16") rRight)], "TYPE-5 856..857"),
  ("&a + 1_u8", [letZ (plus "+" (borrowed "a" (cat 852 853)) (right "u8"))], "TYPE-5 852..853"),
  ("imin(r, 1_u8)", [letZ (minOf rLeft (right "u8"))], "TYPE-7 852..853"),
  ("imin(1_u8, r)", [letZ (minOf (left "u8") rRight)], "TYPE-7 856..857"),
  ("imin(&a, 1_u8)", [letZ (minOf (borrowed "a" (cat 852 853)) (right "u8"))], "TYPE-5 852..853")
  ].map fun (n, more, want) => (n, verdict (refTo more), want))

-- `fn f(r: &<ty>) -> x: <result> pure { <statement> }`: OP-5, ERR-3 and FN-1
-- own a reference to another type at their positions. Typing reports OP-5's.
private def given (ty result : TyW) (s : StmtKind) : String :=
  let f := unitDecl "f" [] 100 [] [{ name := "r", kind := "&", ty }]
  let p := constructed [structOf "Pair" [("a", tyP "u8")] 10,
    .decl { f with header := { f.header with results := [{ name := "x", ty := result }] }, stmts := [stmt s (cat 120 130)] },
    mainWith []]
  " ".intercalate (((reports p).filter fun r => ["TYPE-5", "TYPE-7", "OP-5"].contains r.rule).map placed)
private def r122 : ExprW := .atom (rd "r" (cat 122 123))
private def okU8 : TyW := tyN "Result" [tyP "u8", tyP "u8"]
#eval agree [
  ("if, Bool", given (tyN "Bool") (tyP "u8") (.ifS r122 0 1), "TYPE-7 122..123"),
  ("if, u8", given (tyP "u8") (tyP "u8") (.ifS r122 0 1), "OP-5 122..123"),
  ("guard, Bool", given (tyN "Bool") (tyP "u8") (.guardS r122), "TYPE-7 122..123"),
  ("guard, u8", given (tyP "u8") (tyP "u8") (.guardS r122), "OP-5 122..123"),
  ("forward, Result", given okU8 okU8 (.letProp "z" r122), "TYPE-7 122..123"),
  ("forward, u8", given (tyP "u8") okU8 (.letProp "z" r122), ""),
  ("return, u8", given (tyP "u8") (tyP "u8") (.ret [r122]), "TYPE-7 122..123"),
  ("return, u16", given (tyP "u16") (tyP "u8") (.ret [r122]), ""),
  ("first operand of no row", given (tyN "Pair") (tyP "u8")
    (.letE "z" (.call (callW (here "imin") (cat 121 129) [("", rd "r" (cat 122 123)), ("", lit "1" "u8" (cat 125 127))]))),
    "TYPE-5 122..123")]

-- A shift's and a rotation's operands are of types T and u32 [OP-17]: the
-- first position takes `u8` whatever the count is, and the count takes `u32`.
#eval agree (["ishl", "ishr", "ishl.wrap", "ishr.wrap", "ishl.defined", "ishr.defined", "irotl", "irotr"].map fun op =>
  let u8Ref : Option Kernel.MT := some (.ref (.one Kernel.Ty.u8))
  let faults := Kernel.rowOperandFaults (Kernel.Inventory.of []) [] op [] [(rLeft, u8Ref), (rRight, u8Ref)]
  (op, " ".intercalate (faults.map fun r => s!"{placed r} {r.payload.getD 1 ""}"),
    "TYPE-7 852..853 " ++ (Kernel.RefKind.one Kernel.Ty.u8).text ++ " TYPE-5 856..857 u32"))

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
  | _ => "refused"
#eval agree [("no arguments", derives (tagSource ""), "derived"), ("arguments", derives (tagSource "<255>"), "refused")]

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

/-! ## A construction that writes a variant after a type name [TYPE-5]

Condition 8 rejects it unless a source enum of the name declares the
variant. The prelude's variants are written alone. -/

private def pairAndSign : List ItemView :=
  [structOf "Pair" [("a", tyP "u8")] 10,
   .decl { kind := .enum, name := "Sign", variants := ["Neg"], site := cat 30 36 }]
private def built (head : String) (variant : Option String) (args : List TyW := [])
    (fields : List (String × AtomW) := []) : Program :=
  constructed (pairAndSign ++ [mainWith
    [letCall "s" { callW (here head) (cat 802 812) fields (member := variant) with bare := args } (cat 800 813)]])
private def one : List (String × AtomW) := [("value", lit "1" "u8" (cat 806 810))]
#eval agree [
  ("Run::v()", verdict (built "Run" (some "v")), "TYPE-5 802..812"),
  ("Pair::v()", verdict (built "Pair" (some "v")), "TYPE-5 802..812"),
  ("Sign::Pos()", verdict (built "Sign" (some "Pos")), "TYPE-5 802..812"),
  ("Option<u8>::Some(value: 1_u8)", verdict (built "Option" (some "Some") [tyP "u8"] one), "TYPE-5 802..812"),
  ("Sign::Neg()", verdict (built "Sign" (some "Neg")), "accept"),
  ("Some<u8>(value: 1_u8)", verdict (built "Some" none [tyP "u8"] one), "accept"),
  ("Box<u8>::v()", verdict (built "Box" (some "v") [tyP "u8"]), "TYPE-2 802..812")]
#guard [("Run", "v", [], []), ("Pair", "v", [], []), ("Sign", "Pos", [], []), ("Option", "Some", [tyP "u8"], one)].all
  fun (head, variant, args, fields) =>
    ((reports (built head (some variant) args fields)).map (·.payload)) == [["condition 8", head, variant]]

-- Each operand is checked once, whichever other condition the construction
-- fails, and no field of an undeclared variant gives it a type.
private def operandSites (head : String) (variant : Option String) (args : List TyW) (a : AtomW) : String :=
  " ".intercalate ((((reports (built head variant args [("value", a)])).filter (·.site == cat 806 810))).map placed)
private def unknown : AtomW := rd "missing" (cat 806 810)
#eval agree [
  ("Option<u8>::Some(value: missing)", operandSites "Option" (some "Some") [tyP "u8"] unknown, "TYPE-5 806..810"),
  ("Sign<u8>::Pos(value: missing)", operandSites "Sign" (some "Pos") [tyP "u8"] unknown, "TYPE-5 806..810"),
  ("Run::v(value: missing)", operandSites "Run" (some "v") [] unknown, "TYPE-5 806..810"),
  ("Box<u8>::v(value: missing)", operandSites "Box" (some "v") [tyP "u8"] unknown, "TYPE-5 806..810"),
  ("Some<u8>(value: missing)", operandSites "Some" none [tyP "u8"] unknown, "TYPE-5 806..810"),
  ("Option<u8>::Some(value: 1_u16)", operandSites "Option" (some "Some") [tyP "u8"] (lit "1" "u16" (cat 806 810)), ""),
  ("Some<u8>(value: 1_u16)", operandSites "Some" none [tyP "u8"] (lit "1" "u16" (cat 806 810)), "TYPE-5 806..810")]

private def constSign (variant : String) : Program :=
  withMain (pairAndSign ++ [.decl (constItem "c" (tyN "Sign") [.construct (here "Sign") [] (some variant) []] (cat 40 60))])
#eval agree [
  ("const, Pos", sitesOf "TYPE-5" (constSign "Pos"), "TYPE-5 40..60"),
  ("const, Neg", verdict (constSign "Neg"), "accept")]

/-! ## A name the prelude does not declare [PRE-1] -/

#guard (Kernel.prelClasses fixtureParams l3Fixture "BoxSlots").isEmpty
#eval agree [("BoxSlots()", verdict (built "BoxSlots" none), "TYPE-6 802..812"),
  ("slots_new", verdict (constructed [mainWith
    [letCall "v" (callW (here "slots_new") (cat 802 812) [] [tyP "u8", cTerm (.num 3)]) (cat 800 813)]]), "accept")]

/-! ## A package's type beside a host type of its path [TYPE-1]

`pkg::time` declares `enum Instant { Start(); }` and the standard library's
`time` the opaque `Instant`. The two are distinct types. -/

private def instants (passed : Bool) : Program :=
  let file : FileId := (["time"], "module.wfm")
  let host : FileId := (stdDir ++ ["time"], "module.wfm")
  let start := letCall "s" (callW (here "Chosen") ⟨rootMain, 102, 112⟩ (member := some "Start")) ⟨rootMain, 100, 113⟩
  let call := stmt (.call (callW (here "take") ⟨rootMain, 114, 119⟩ [("x", rd "s" ⟨rootMain, 116, 117⟩)])) ⟨rootMain, 114, 120⟩
  moduleProgram [[], ["time"]] [rootMain, rootIface, graphFile, file]
    { rows := [row ["time"] [], row [] [pkgP ["time"], stdP ["process"], stdP ["time"]]],
      entries := [entryOf "main" ["main"] false] }
    [(file, { items := [.decl { kind := .enum, name := "Instant", variants := ["Start"], isPublic := true, site := ⟨file, 0, 40⟩ }] }),
     (host, { items := [.decl { kind := .struct, name := "Instant", isPublic := true, isOpaque := true, site := ⟨host, 0, 20⟩ }] }),
     (rootMain, { items := caseAliases ⟨rootMain, 0, 1⟩ ⟨rootMain, 1, 2⟩ ++
       [pathAlias "Chosen" true ["time", "Instant"] rootMain 2 3,
        .aliasItem { name := "Moment", upper := true, path := stdP ["time", "Instant"], site := ⟨rootMain, 3, 4⟩ },
        .decl (fnDef "take" rootMain 70 75 [stmt (.ret [.atom (lit "unit" "" ⟨rootMain, 80, 84⟩)]) ⟨rootMain, 78, 85⟩]
          { params := [{ name := "x", ty := tyN "Moment" }], results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }),
        .decl (mainView (start :: (if passed then [call] else []) ++ [exitWith "0" ⟨rootMain, 121, 150⟩]) ⟨rootMain, 90, 99⟩)] }),
     (rootIface, rootInterface rootIface)]
#eval agree [("built", verdict (instants false), "accept"), ("passed", verdict (instants true), "TYPE-5 116..117")]

/-! ## A const argument that another module declares [CONST-1]

`fn f(x: &Narrow<k>)` with `struct Narrow<const n: u8>` and `alias k = pkg::data::k;`:
the constant's own type is compared with `n`'s. -/

private def otherConstant (ty : String) : String :=
  let p := moduleProgram [[], ["data"]] [rootMain, rootIface, graphFile, dataIface]
    (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := [constIn dataIface true "k" (tyP ty) [.num 3 ty] 25] }),
     (rootMain, { items := caseAliases ⟨rootMain, 0, 1⟩ ⟨rootMain, 1, 2⟩ ++
       [pathAlias "k" false ["data", "k"] rootMain 2 3,
        .decl { kind := .struct, name := "Narrow", site := ⟨rootMain, 10, 26⟩,
                header := { generics := [{ name := "n", kind := "const", ty := tyP "u8" }] },
                fields := [{ name := "size", ty := tyP "u8", site := ⟨rootMain, 27, 34⟩ }] },
        .decl (fnDef "f" rootMain 70 75 [stmt (.ret [.atom (lit "unit" "" ⟨rootMain, 80, 84⟩)]) ⟨rootMain, 78, 85⟩]
          { params := [{ name := "x", kind := "&", ty := tyN "Narrow" [cTerm (.name "k")] }],
            results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }),
        .decl (mainView [exitWith "0" ⟨rootMain, 120, 150⟩] ⟨rootMain, 90, 100⟩)] }),
     (rootIface, rootInterface rootIface)]
  match judge p with
  | .accept => "accept"
  | .reject r => r.rule
  | _ => "no verdict"
#eval agree [("u8", otherConstant "u8", "accept"), ("u64", otherConstant "u64", "CONST-1")]

/-! ## The type of a const parameter [CONST-1] -/

private def constParameter (t : TyW) (header : Bool) : String :=
  let g : Generic := { name := "n", kind := "const", ty := t, site := some (cat 212 224) }
  " ".intercalate (((reports (constructed [
    if header then .decl (ifaceView "I" [] (cat 200 230) [g])
    else .decl { kind := .struct, name := "S", site := cat 200 230, header := { generics := [g] },
                 fields := [{ name := "size", ty := tyP "u8", site := cat 231 238 }] },
    mainWith []])).map placed).eraseDups)
#eval agree ([false, true].flatMap fun header => [
  (s!"Bool, {header}", constParameter (tyN "Bool") header, "CONST-1 212..224"),
  (s!"an application, {header}", constParameter (tyN "Option" [tyP "u8"]) header, "CONST-1 212..224"),
  (s!"an undeclared type, {header}", constParameter (tyN "Missing") header, "TYPE-5 200..230"),
  (s!"u8, {header}", constParameter (tyP "u8") header, ""),
  (s!"i64, {header}", constParameter (tyP "i64") header, "")])

/-! ## The offset of a subscript and the endpoints of a range [OP-4, TYPE-5, TYPE-7]

`fn f(a: &Array<u8, 4>, m: &ConcurrentHashMap<u64>, x: &P, v: &Run<u8>, key: &[u8], pages: &Run<u8>, …) { let y = <atom>; }` -/

private def named (x : String) (s : Site) : AtomW := .read (place x s [])
private def number (n : Nat) (sfx : String) (s : Site) : AtomW := .lit (toString n) [.prim sfx] s
private def offsetAt : Site := cat 123 124
private def endAt : Site := cat 125 126
private def typedPlace (a : AtomW) : String :=
  let ps : List Param := [{ name := "a", kind := "&", ty := tyN "Array" [tyP "u8", cTerm (.num 4)] },
    { name := "m", kind := "&", ty := tyN "ConcurrentHashMap" [tyP "u64"] },
    { name := "x", kind := "&", ty := tyN "P" }, { name := "v", kind := "&", ty := runU8 },
    { name := "key", kind := "&", ty := .run :: tyP "u8" }, { name := "pages", kind := "&", ty := runU8 },
    { name := "p64", kind := "&", ty := tyP "u64" },
    { name := "p32", kind := "&", ty := tyP "u32" }, { name := "n64", ty := tyP "u64" },
    { name := "n32", ty := tyP "u32" }, { name := "n8", ty := tyP "u8" },
    { name := "b", kind := "&", ty := tyN "Array" [tyP "u64", cTerm (.num 4)] }]
  let f := unitDecl "f" [] 100 [stmt (.letE "y" (.atom a)) (cat 118 128)] ps
  " ".intercalate ((reports (constructed [structOf "P" [("size", tyP "u8"), ("wide", tyP "u64")] 10, .decl f, mainWith []])).map placed)
private def subscript (x : String) (i : AtomW) : String := typedPlace (.borrow (place x (cat 120 127) [.referent, .index i]))
private def ranged' (lo hi : AtomW) : String := typedPlace (.borrow (place "a" (cat 120 127) [.referent, .range lo hi]))
#eval agree [
  ("a reference to u64", subscript "a" (named "p64" offsetAt), "TYPE-7 123..124"),
  ("a reference to u32", subscript "a" (named "p32" offsetAt), "OP-4 123..124"),
  ("an owned u8", subscript "a" (named "n8" offsetAt), "OP-4 123..124"),
  ("a u8 literal", subscript "a" (number 1 "u8" offsetAt), "OP-4 123..124"),
  ("an undeclared name", subscript "a" (named "nothing" offsetAt), "TYPE-5 123..124"),
  ("an owned u64", subscript "a" (named "n64" offsetAt), ""),
  ("a u64 literal", subscript "a" (number 1 "u64" offsetAt), ""),
  ("a run", subscript "v" (named "n8" offsetAt), "OP-4 123..124"),
  ("a map, a u64", subscript "m" (named "n64" offsetAt), "OP-4 123..124"),
  ("a map, a literal", subscript "m" (number 1 "u64" offsetAt), "OP-4 123..124"),
  ("a map, a reference to u64", subscript "m" (named "p64" offsetAt), "OP-4 123..124"),
  ("a map, a byte run", subscript "m" (named "key" offsetAt), ""),
  ("a map, a run across pages", subscript "m" (named "pages" offsetAt), "OP-4 123..124"),
  ("a plain struct", subscript "x" (number 0 "u64" offsetAt), "OP-4 123..124"),
  ("after a failed step", typedPlace (rd "x" (cat 120 127) [.referent, .field "absent", .index (named "nothing" offsetAt)]),
    "TYPE-5 123..124 TYPE-5 120..127"),
  ("after a failed base", typedPlace (rd "none" (cat 120 127) [.index (named "nothing" offsetAt)]),
    "TYPE-5 123..124 TYPE-5 120..127"),
  ("start, a reference to u64", ranged' (named "p64" offsetAt) (number 3 "u64" endAt), "TYPE-7 123..124"),
  ("end, a reference to u64", ranged' (number 0 "u64" offsetAt) (named "p64" endAt), "TYPE-7 125..126"),
  ("end, an owned u32", ranged' (number 0 "u64" offsetAt) (named "n32" endAt), "TYPE-5 125..126"),
  ("start, a u8 literal", ranged' (number 0 "u8" offsetAt) (number 3 "u64" endAt), "TYPE-5 123..124"),
  ("end, an undeclared name", ranged' (number 0 "u64" offsetAt) (named "nothing" endAt), "TYPE-5 125..126"),
  ("both u64", ranged' (named "n64" offsetAt) (number 3 "u64" endAt), "")]

/-! ### Offsets with steps of their own [GRAM-5]

With `b: &Array<u64, 4>` and `P`'s field `wide: u64`, an offset is any atom, judged by its own type; each failure
stands at the atom that has it, once. -/

private def innerAt : Site := cat 124 125
private def stepped (x : String) (steps : List PStep) (s : Site := offsetAt) : AtomW := rd x s (.referent :: steps)
private def keyPart (x : String) : AtomW :=
  .borrow (place x offsetAt [.referent, .range (number 0 "u64" innerAt) (number 2 "u64" innerAt)])
#eval agree [
  ("a[p64^]", subscript "a" (stepped "p64" []), ""),
  ("a[x^.wide]", subscript "a" (stepped "x" [.field "wide"]), ""),
  ("a[b^[1]]", subscript "a" (stepped "b" [.index (number 1 "u64" innerAt)]), ""),
  ("a[b^[b^[n64]]]", subscript "a" (stepped "b" [.index (stepped "b" [.index (named "n64" innerAt)] innerAt)]), ""),
  ("a[p64^ .. x^.wide]", ranged' (stepped "p64" []) (stepped "x" [.field "wide"] endAt), ""),
  ("m[&key^[0 .. 2]]", subscript "m" (keyPart "key"), ""),
  ("a[p32^]", subscript "a" (stepped "p32" []), "OP-4 123..124"),
  ("a[x^.size], a u8", subscript "a" (stepped "x" [.field "size"]), "OP-4 123..124"),
  ("a[b^[p32^]]", subscript "a" (stepped "b" [.index (stepped "p32" [] innerAt)]), "OP-4 124..125"),
  ("a[b^[nothing]]", subscript "a" (stepped "b" [.index (named "nothing" innerAt)]), "TYPE-5 124..125"),
  ("a[n64^], no reference", subscript "a" (stepped "n64" []), "TYPE-7 123..124"),
  ("a[p64^ .. x^.size]", ranged' (stepped "p64" []) (stepped "x" [.field "size"] endAt), "TYPE-5 125..126"),
  ("m[&b^[0 .. 2]], a run of u64", subscript "m" (keyPart "b"), "OP-4 123..124"),
  ("m[key^[0 .. 2]], a run read", subscript "m" (stepped "key" [.range (number 0 "u64" innerAt) (number 2 "u64" innerAt)]),
    "TYPE-7 123..124")]

private def one64 (s : Site) : AtomW := lit "1" "u64" s
private def store (x : String) (steps : List PStep) (scope : List Nat := []) : StmtW :=
  stmt (.assign (place x (cat 140 142) steps) (.atom (one64 (cat 143 145))) true) (cat 139 146) scope
private def bound (r : String) (e : AtomW) (scope : List Nat := []) : StmtW := stmt (.letE r (.atom e)) (cat 118 126) scope

/-! ## The place a subscript selects [OP-4, REF-4, TYPE-10, TYPE-12, PRE-1]

`fn f(m: &ConcurrentHashMap<u64>, g: &Segments<u8>, s: &Paged<u8>, b: &Box<Array<u8, 4>>, x: &Q, key: &[u8], ks: KeySet, w: &Ring<u8, 4>)`
calls the callee whose parameter `n` has the type the selected place should
have: an entry `Option<u64>`, the entries of a key set `Entries<u64>`, a segment or a page `&[u8]`, a range of paged
storage `&Run<u8>`. A range of a ring or of segmented storage selects no place
of a type: REF-4 refuses it where the reference forms, and typing adds nothing. -/

private def selectedAfter (body : List StmtW) (want : TyW) (a : AtomW) : String :=
  let g := unitDecl "g" [] 300 [] [{ name := "n", kind := "&", ty := want }]
  let ps : List Param := [{ name := "m", kind := "&", ty := tyN "ConcurrentHashMap" [tyP "u64"] },
    { name := "g", kind := "&", ty := tyN "Segments" [tyP "u8"] },
    { name := "s", kind := "&", ty := tyN "Paged" [tyP "u8"] },
    { name := "b", kind := "&", ty := tyN "Box" [tyN "Array" [tyP "u8", cTerm (.num 4)]] },
    { name := "x", kind := "&", ty := tyN "Q" }, { name := "key", kind := "&", ty := .run :: tyP "u8" }, { name := "ks", ty := tyN "KeySet" },
    { name := "w", kind := "&", ty := tyN "Ring" [tyP "u8", cTerm (.num 4)] }]
  let f := unitDecl "f" [] 100 (body ++ [stmt (.call (callW (here "g") (cat 118 128) [("n", a)])) (cat 118 129)]) ps
  " ".intercalate ((reports (constructed [structOf "Q" [("size", tyP "u8")] 10, .decl g, .decl f, mainWith []])).map placed)
private def selected : TyW → AtomW → String := selectedAfter []
private def borrowOf (x : String) (steps : List PStep) : AtomW := .borrow (place x (cat 120 127) (.referent :: steps))
private def first64 : PStep := .index (number 0 "u64" offsetAt)
private def sliceU8 : TyW := .run :: tyP "u8"
private def optionU64 : TyW := tyN "Option" [tyP "u64"]
private def entriesU64 : TyW := tyN "Entries" [tyP "u64"]
private def underSet : AtomW := borrowOf "m" [.index (named "ks" offsetAt)]
private def underKey : AtomW := borrowOf "m" [.index (named "key" offsetAt)]
#eval agree [
  ("a map's entry", selected (tyN "Option" [tyP "u64"]) (borrowOf "m" [.index (named "key" offsetAt)]), ""),
  ("a map's entry as unit", selected (tyP "unit") (borrowOf "m" [.index (named "key" offsetAt)]), "TYPE-5 120..127"),
  ("a segment", selected sliceU8 (borrowOf "g" [first64]), ""),
  ("a segment as an element", selected (tyP "u8") (borrowOf "g" [first64]), "TYPE-5 120..127"),
  ("a segment's element", selected (tyP "u8") (borrowOf "g" [first64, first64]), ""),
  ("a page", selected sliceU8 (borrowOf "s" [.field "pages", first64]), ""),
  ("a page's element", selected (tyP "u8") (borrowOf "s" [.field "pages", first64, first64]), ""),
  ("an element of paged storage", selected (tyP "u8") (borrowOf "s" [first64]), ""),
  ("a range of paged storage", selected runU8 (borrowOf "s" [.range (number 0 "u64" offsetAt) (number 1 "u64" endAt)]), ""),
  ("a range of a ring", selected sliceU8 (borrowOf "w" [.range (number 0 "u64" offsetAt) (number 1 "u64" endAt)]), ""),
  ("a range of segments", selected sliceU8 (borrowOf "g" [.range (number 0 "u64" offsetAt) (number 1 "u64" endAt)]), ""),
  ("an element of a ring as a run", selected sliceU8 (borrowOf "w" [first64]), "TYPE-5 120..127"),
  ("a box", selected (tyP "u8") (borrowOf "b" [first64]), "OP-4 123..124"),
  ("a box's content", selected (tyP "u8") (borrowOf "b" [.field "inner", first64]), ""),
  ("pages of a plain struct", selected sliceU8 (borrowOf "x" [.field "pages", first64]), "TYPE-5 120..127"),
  ("a key set's entries", selected entriesU64 underSet, ""),
  ("a key set's entries as one entry", selected optionU64 underSet, "TYPE-5 120..127"),
  ("a key's entry as entries", selected entriesU64 underKey, "TYPE-5 120..127"),
  ("an entry of a key set's entries", selectedAfter [bound "q" underSet] optionU64 (borrowOf "q" [first64]), ""),
  ("the length of a key set's entries", selectedAfter [bound "q" underSet,
    bound "y" (rd "q" (cat 120 127) [.referent, .field "len"])] optionU64 underKey, "")]

/-! ## The positions of a run selector and of a key-set offset [OP-4]

A segment or a page is a borrow's complete place, a length's base or a further
subscript's base, and a map is subscripted by a key set only as a borrow's
complete place. `body` precedes a call whose argument has its parameter's type. -/

private def subscripted (body : List StmtW) : String :=
  selectedAfter body (tyP "u8") (.borrow (place "g" (cat 160 167) [.referent, .index (number 0 "u64" (cat 163 164)),
    .index (number 0 "u64" (cat 165 166))]))
private def readOf (x : String) (steps : List PStep) : StmtW := bound "y" (rd x (cat 120 127) (.referent :: steps))
private def range01 : PStep := .range (number 0 "u64" endAt) (number 1 "u64" (cat 126 127))
private def pageOf : List PStep := [.field "pages", first64]
#eval agree [
  ("a segment read", subscripted [readOf "g" [first64]], "OP-4 123..124"),
  ("a page read", subscripted [readOf "s" pageOf], "OP-4 123..124"),
  ("a range of a segment", subscripted [bound "y" (borrowOf "g" [first64, range01])], "OP-4 123..124"),
  ("a range of a page", subscripted [bound "y" (borrowOf "s" (pageOf ++ [range01]))], "OP-4 123..124"),
  ("a segment assigned", subscripted [store "g" [.referent, first64]], "OP-4 123..124"),
  ("a map read by a key set", subscripted [readOf "m" [.index (named "ks" offsetAt)]], "OP-4 123..124"),
  ("a segment's length", subscripted [readOf "g" [first64, .field "len"]], ""),
  ("a page's length", subscripted [readOf "s" (pageOf ++ [.field "len"])], ""),
  ("a segment's length borrowed", subscripted [bound "y" (borrowOf "g" [first64, .field "len"])], "MSR-1 120..127"),
  ("a segment borrowed", subscripted [bound "y" (borrowOf "g" [first64])], ""),
  ("a segment's element borrowed", subscripted [bound "y" (borrowOf "g" [first64, first64])], ""),
  ("a map borrowed by a key set", subscripted [bound "y" underSet], ""),
  ("a range of a named segment", subscripted [bound "q" (borrowOf "g" [first64]), bound "y" (borrowOf "q" [range01])], "")]

/-! ## Writes that reach a measure or a readonly field [TYPE-2]

`g(n: &u64) writes n` and `h(n: &u64) reads n` are the callees. In
`readonlyBody`, `struct Item { readonly size: u64; readonly status: Status; }`
is declared in the module of `f` or in another one. -/

private def callee (name : String) (a : Nat) (row : List STok) : ItemView :=
  let g := unitDecl name [] a [] [{ name := "n", kind := "&", ty := tyP "u64" }]
  .decl { g with header := { g.header with row } }
private def pass (f : String) (a : AtomW) (scope : List Nat := []) : StmtW :=
  stmt (.call (callW (here f) (cat 150 158) [("n", a)])) (cat 150 159) scope
private def argAt : Site := cat 153 154
private def rebound (r : String) (e : AtomW) (scope : List Nat := []) : StmtW :=
  stmt (.assign (place r (cat 131 132)) (.atom e) true) (cat 130 134) scope
private def lenOf (w : String) (steps : List PStep) : AtomW := .borrow (place w (cat 122 125) (steps ++ [.field "len"]))
private def ordinary : AtomW := .borrow (place "own" (cat 122 125))
private def measureBody (body : List StmtW) : String :=
  let ps : List Param := [{ name := "o", ty := tyN "Slots" [tyP "u8", cTerm (.num 4)] },
    { name := "w", kind := "&", ty := tyN "Slots" [tyP "u8", cTerm (.num 4)] },
    { name := "x", kind := "&", ty := runU8 }, { name := "s", kind := "&", ty := tyN "Paged" [tyP "u8"] },
    { name := "c", ty := tyN "Bool" }]
  let f := unitDecl "f" [] 100 (stmt (.letE "own" (.atom (one64 (cat 112 113)))) (cat 111 114) :: body) ps
  let row := writes "w" ++ writes "x" ++ writes "s"
  " ".intercalate ((reports (constructed [callee "g" 300 (writes "n"), callee "h" 340 (readsOf "n"),
    .decl { f with header := { f.header with row } }, mainWith []])).map placed)
private def rValue : List PStep := [.referent]
#eval agree [
  ("the length of a run", measureBody [store "x" [.referent, .field "len"]], "TYPE-2 140..142"),
  ("the length of the pages", measureBody [store "s" [.referent, .field "pages", .field "len"]], "TYPE-2 140..142"),
  ("reading both", measureBody [bound "y" (rd "x" (cat 122 125) [.referent, .field "len"]),
    bound "z" (rd "s" (cat 122 125) [.referent, .field "pages", .field "len"])], ""),
  ("directly", measureBody [pass "g" (.borrow (place "o" argAt [.field "len"]))], "TYPE-2 153..154"),
  ("owned, assigned", measureBody [bound "r" (lenOf "o" []), store "r" rValue], "TYPE-2 140..142"),
  ("owned, passed", measureBody [bound "r" (lenOf "o" []), pass "g" (rd "r" argAt)], "TYPE-2 153..154"),
  ("owned, borrowed again", measureBody [bound "r" (lenOf "o" []), pass "g" (.borrow (place "r" argAt rValue))],
    "TYPE-2 153..154"),
  ("written parameter, assigned", measureBody [bound "r" (lenOf "w" rValue), store "r" rValue], "TYPE-2 140..142"),
  ("written parameter, passed", measureBody [bound "r" (lenOf "w" rValue), pass "g" (rd "r" argAt)], "TYPE-2 153..154"),
  ("written parameter, borrowed again", measureBody [bound "r" (lenOf "w" rValue),
    pass "g" (.borrow (place "r" argAt rValue))], "TYPE-2 153..154"),
  ("a copy", measureBody [bound "r" (lenOf "o" []), bound "q" (rd "r" (cat 122 123)), store "q" rValue], "TYPE-2 140..142"),
  ("a borrow through it", measureBody [bound "r" (lenOf "o" []), bound "q" (.borrow (place "r" (cat 122 124) rValue)),
    store "q" rValue], "TYPE-2 140..142"),
  ("rebound in one branch", measureBody [bound "r" ordinary, branches 0 1, rebound "r" (lenOf "o" []) [0], store "r" rValue],
    "TYPE-2 140..142"),
  ("rebound later in a loop", measureBody [bound "r" ordinary, counted 0, store "r" rValue [0],
    rebound "r" (lenOf "o" []) [0]], "TYPE-2 140..142"),
  ("a delivery", measureBody [stmt (.letValue "r" 0) (cat 118 136), stmt (.ifS (.atom (rd "c" (cat 119 120))) 1 2) (cat 119 135) [0],
    stmt (.give (.atom (lenOf "o" []))) (cat 121 126) [0, 1], stmt (.give (.atom ordinary)) (cat 127 130) [0, 2],
    store "r" rValue], "TYPE-2 140..142"),
  ("read", measureBody [bound "r" (lenOf "o" []), bound "y" (rd "r" (cat 122 124) rValue), pass "h" (rd "r" argAt)], ""),
  ("rebound on every path", measureBody [bound "r" (lenOf "o" []), branches 0 1, rebound "r" ordinary [0],
    rebound "r" ordinary [1], store "r" rValue, pass "g" (rd "r" argAt)], "")]

private def readonlyBody (inside : Bool) (body : List StmtW) : String :=
  let at' (a b : Nat) : Site := ⟨dataIface, a, b⟩
  let types : List ItemView := [
    .decl { kind := .enum, name := "Inner", isPublic := true, variants := ["Held"], site := at' 10 14,
            fields := [{ name := "count", ty := tyP "u64", isPublic := true, variant := some "Held", site := at' 15 18 }] },
    .decl { kind := .enum, name := "Status", isPublic := true, variants := ["Ready", "Over"], site := at' 20 24,
            fields := [{ name := "count", ty := tyP "u64", isPublic := true, variant := some "Ready", site := at' 25 28 },
              { name := "more", ty := tyN "Inner", isPublic := true, variant := some "Over", site := at' 29 32 }] },
    .decl { kind := .struct, name := "Item", isPublic := true, site := at' 40 44,
            fields := [{ name := "size", ty := tyP "u64", isPublic := true, readonly := true, site := at' 45 50 },
              { name := "status", ty := tyN "Status", isPublic := true, readonly := true, site := at' 51 56 },
              { name := "free", ty := tyN "Status", isPublic := true, site := at' 57 62 }] }]
  let f := unitDecl "f" [] 100 body [{ name := "x", kind := "&", ty := tyN "Item" }]
  let users : List ItemView := [callee "g" 300 (writes "n"), callee "h" 340 (readsOf "n"),
    .decl { f with header := { f.header with row := writes "x" } }]
  let own : FileId := (["data"], "item.wf")
  let user : FileId := ([], "main.wf")
  let aliases := caseAliases (cat 0 1) (cat 1 2) ++ if inside then [] else
    [pathAlias "Item" true ["data", "Item"] user 2 3, pathAlias "Status" true ["data", "Status"] user 3 4,
      pathAlias "Inner" true ["data", "Inner"] user 4 5]
  let p := moduleProgram [[], ["data"]] [user, rootIface, graphFile, dataIface, own]
    (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := types }), (own, { items := if inside then users else [] }),
      (user, { items := aliases ++ (if inside then [] else users) ++ [mainWith []] }),
      (rootIface, rootInterface rootIface)]
  " ".intercalate ((reports p (if inside then dataMod else rootMod)).map placed)
/-- `match x^.<field> { Ready(count: c) => { } Over(more: d) => { } }`, its blocks 0 and 1. -/
private def onStatus (field : String) : StmtW :=
  stmt (.matchS (.atom (rd "x" (cat 120 125) [.referent, .field field])) [
    { head := .variant "Ready" [("count", "c")] false, inner := 0, site := cat 126 128 },
    { head := .variant "Over" [("more", "d")] false, inner := 1, site := cat 128 130 }]) (cat 118 170)
/-- `match d^ { Held(count: e) => { } }` in block 1, its block 2. -/
private def onInner : StmtW :=
  stmt (.matchS (.atom (rd "d" (cat 131 132) [.referent])) [
    { head := .variant "Held" [("count", "e")] false, inner := 2, site := cat 133 134 }]) (cat 131 168) [1]
#eval agree ([(false, "TYPE-2 140..142", "TYPE-2 153..154"), (true, "", "")].flatMap fun (inside, target, argument) =>
  let sizeOf : AtomW := .borrow (place "x" (cat 122 125) [.referent, .field "size"])
  [("a field, assigned", readonlyBody inside [bound "r" sizeOf, store "r" rValue], target),
   ("a field, passed", readonlyBody inside [bound "r" sizeOf, pass "g" (rd "r" argAt)], argument),
   ("a field, read", readonlyBody inside [bound "r" sizeOf, pass "h" (rd "r" argAt)], ""),
   ("a selection, assigned", readonlyBody inside [onStatus "status", store "c" rValue [0]], target),
   ("a selection, passed", readonlyBody inside [onStatus "status", pass "g" (rd "c" argAt) [0]], argument),
   ("a selection, read", readonlyBody inside [onStatus "status", bound "y" (rd "c" (cat 122 124) rValue) [0],
     pass "h" (rd "c" argAt) [0]], ""),
   ("a nested selection", readonlyBody inside [onStatus "status", onInner, store "e" rValue [1, 2]], target),
   ("an ordinary field", readonlyBody inside [onStatus "free", store "c" rValue [0]], ""),
   ("an ordinary field, nested", readonlyBody inside [onStatus "free", onInner, pass "g" (rd "e" argAt) [1, 2]], "")].map
     fun (n, got, want) => (s!"{n}, inside {inside}", got, want))

/-! ## Offsets and endpoints of every binding class [OP-4, TYPE-5, TYPE-7]

`fn f<const N: u64, const K: u8>(a: &Array<u8, 4>, m: &ConcurrentHashMap<u64>, v: &Run<u8>, key: &[u8], ps: &KeySet,
p64: &u64, n32: u32, n8: u8)`, with `const C: u64 = 1_u64;` and `const D: u8 = 1_u8;`. A subscript's offset is judged by
[OP-4] and [TYPE-7], a range's endpoint by [TYPE-5] and [TYPE-7], whatever class of binding names it. -/

private def classed (body : List StmtW) : String :=
  let gs : List Generic := [{ name := "N", kind := "const", ty := tyP "u64" }, { name := "K", kind := "const", ty := tyP "u8" }]
  let ps : List Param := [{ name := "a", kind := "&", ty := tyN "Array" [tyP "u8", cTerm (.num 4)] },
    { name := "m", kind := "&", ty := tyN "ConcurrentHashMap" [tyP "u64"] }, { name := "v", kind := "&", ty := runU8 },
    { name := "key", kind := "&", ty := sliceU8 }, { name := "ps", kind := "&", ty := tyN "KeySet" },
    { name := "p64", kind := "&", ty := tyP "u64" }, { name := "n32", ty := tyP "u32" }, { name := "n8", ty := tyP "u8" }]
  let f := unitDecl "f" gs 100 body ps
  let d : ItemView := .decl { kind := .constDecl, name := "D", constTy := tyP "u8", cvalue := [.num 1 "u8"], site := cat 40 49 }
  " ".intercalate ((reports (constructed [constU64 "C" [.num 1 "u64"] 20, d,
    .decl { f with header := { f.header with row := writes "a" } }, mainWith []])).map placed).eraseDups
private def offsetOf (x : String) (i : AtomW) : String := classed [bound "y" (borrowOf x [.index i])]
private def endpoints (lo hi : AtomW) : String := classed [bound "y" (borrowOf "a" [.range lo hi])]
#eval agree [
  ("a const generic u64", offsetOf "a" (named "N" offsetAt), ""),
  ("a const generic u8", offsetOf "a" (named "K" offsetAt), "OP-4 123..124"),
  ("a named const u64", offsetOf "a" (named "C" offsetAt), ""),
  ("a named const u8", offsetOf "a" (named "D" offsetAt), "OP-4 123..124"),
  ("a loop's binder", classed [counted 0, bound "y" (borrowOf "a" [.index (named "i" offsetAt)]) [0]], ""),
  ("a byte run in an array", offsetOf "a" (named "key" offsetAt), "OP-4 123..124"),
  ("a key set's reference in an array", offsetOf "a" (named "ps" offsetAt), "OP-4 123..124"),
  ("a key set's reference in a map", offsetOf "m" (named "ps" offsetAt), "TYPE-7 123..124"),
  ("an element of a range", classed [bound "y" (borrowOf "a" [.range (number 0 "u64" endAt) (number 2 "u64" endAt),
    .index (named "n8" offsetAt)])], "OP-4 123..124"),
  ("a target's offset", classed [stmt (.assign (place "a" (cat 120 127) [.referent, .index (named "p64" offsetAt)])
    (.atom (lit "1" "u8" (cat 143 145))) true) (cat 119 146)], "TYPE-7 123..124"),
  ("endpoints, a const generic u8", endpoints (named "K" offsetAt) (named "N" endAt), "TYPE-5 123..124"),
  ("endpoints, consts", endpoints (named "C" offsetAt) (named "N" endAt), ""),
  ("endpoints, a loop's binder", classed [counted 0, bound "y" (borrowOf "a" [.range (number 0 "u64" offsetAt)
    (named "i" endAt)]) [0]], ""),
  ("both endpoints", endpoints (named "p64" offsetAt) (named "n32" endAt), "TYPE-7 123..124 TYPE-5 125..126"),
  ("an endpoint, a byte run", endpoints (named "key" offsetAt) (number 3 "u64" endAt), "TYPE-5 123..124"),
  ("a range of a range reference", classed [bound "y" (borrowOf "key" [.range (named "n32" offsetAt) (number 3 "u64" endAt)])],
    "TYPE-5 123..124")]

/-! ## More selected places [REF-4, TYPE-10, MSR-1, OP-4]

A range step over a range reference keeps the origin's kind, and so does one over a run; the selector `all` of segmented
storage forms a contiguous range over every element [REF-4]. -/

private def pagesField (steps : List PStep) (want : TyW) : String :=
  let g := unitDecl "g" [] 300 [] [{ name := "n", kind := "&", ty := want }]
  let f := unitDecl "f" [] 100 [stmt (.call (callW (here "g") (cat 118 128) [("n", borrowOf "x" steps)])) (cat 118 129)]
    [{ name := "x", kind := "&", ty := tyN "Book" }, { name := "v", kind := "&", ty := runU8 }]
  " ".intercalate ((reports (constructed [structOf "Book" [("pages", tyN "Array" [tyP "u8", cTerm (.num 4)])] 10,
    .decl g, .decl f, mainWith []])).map placed)
private def range12 : PStep := .range (number 0 "u64" offsetAt) (number 1 "u64" endAt)
#eval agree [
  ("a source field named pages", pagesField [.field "pages", first64] (tyP "u8"), ""),
  ("a range of that field", pagesField [.field "pages", range12] sliceU8, ""),
  ("a range of a range reference", selected sliceU8 (borrowOf "key" [range12]), ""),
  ("a range of a named page", selectedAfter [bound "q" (borrowOf "s" pageOf)] sliceU8 (borrowOf "q" [range12]), ""),
  ("a range of a named range of pages", selectedAfter [bound "q" (borrowOf "s" [range12])] runU8 (borrowOf "q" [range12]), ""),
  ("that range as contiguous", selectedAfter [bound "q" (borrowOf "s" [range12])] sliceU8 (borrowOf "q" [range12]),
    "TYPE-5 120..127"),
  ("a page's length borrowed", subscripted [bound "y" (borrowOf "s" (pageOf ++ [.field "len"]))], "MSR-1 120..127"),
  ("a map selected by a key set", subscripted [stmt (.matchS (.atom (rd "m" (cat 120 127)
    [.referent, .index (named "ks" offsetAt)])) []) (cat 118 129)], "OP-4 123..124"),
  ("a segment as an argument", selected (tyP "u8") (rd "g" (cat 120 127) [.referent, first64]), "OP-4 123..124")]
#eval agree [
  ("every element of segments", selected sliceU8 (borrowOf "g" [.field "all"]), ""),
  ("every element of segments as one element", selected (tyP "u8") (borrowOf "g" [.field "all"]), "TYPE-5 120..127"),
  ("an element of every element", selectedAfter [bound "q" (borrowOf "g" [.field "all"])] (tyP "u8") (borrowOf "q" [first64]), ""),
  ("every element read", subscripted [readOf "g" [.field "all"]], "TYPE-5 120..127"),
  ("a step after every element", selected (tyP "u8") (borrowOf "g" [.field "all", first64]), "TYPE-5 120..127"),
  ("every element of a plain struct", selected sliceU8 (borrowOf "x" [.field "all"]), "TYPE-5 120..127"),
  ("every element of a ring", selected sliceU8 (borrowOf "w" [.field "all"]), "TYPE-5 120..127")]

/-! ## More writes through references [TYPE-2, SET-1, OWN-13, REF-1]

Every measure and prelude readonly field, a prelude callee, deliveries and jumps, and places below a readonly field. -/

private def swapped (a : AtomW) : StmtW :=
  stmt (.call (callW (here "swap") (cat 150 158) [("first", a), ("second", .borrow (place "own" (cat 156 157)))]))
    (cat 150 159)
private def preludeBody (body : List StmtW) : String :=
  let ps : List Param := [{ name := "a", ty := tyN "Array" [tyP "u8", cTerm (.num 4)] },
    { name := "o", ty := tyN "Slots" [tyP "u8", cTerm (.num 4)] }, { name := "q", ty := tyN "Ring" [tyP "u8", cTerm (.num 4)] },
    { name := "z", kind := "&", ty := tyN "Frozen" [tyP "u64"] }, { name := "k", ty := tyN "KeySet" }, { name := "c", ty := tyN "Bool" }]
  let f := unitDecl "f" [] 100 (stmt (.letE "own" (.atom (one64 (cat 112 113)))) (cat 111 114) :: body) ps
  " ".intercalate ((reports (constructed [callee "g" 300 (writes "n"), callee "h" 340 (readsOf "n"), .decl f, mainWith []])).map placed)
private def fieldRef (x : String) (steps : List PStep) : StmtW := bound "r" (.borrow (place x (cat 122 125) steps))
private def leaveAt (k : StmtKind) (scope : List Nat) : StmtW := stmt k (cat 135 136) scope
#eval agree [
  ("an array's len", preludeBody [fieldRef "a" [.field "len"], store "r" rValue], "TYPE-2 140..142"),
  ("a window's cap", preludeBody [fieldRef "o" [.field "cap"], store "r" rValue], "TYPE-2 140..142"),
  ("a ring's head", preludeBody [fieldRef "q" [.field "head"], pass "g" (rd "r" argAt)], "TYPE-2 153..154"),
  ("a key set's bytes", preludeBody [fieldRef "k" [.field "bytes"], store "r" rValue], "TYPE-2 140..142"),
  ("a frozen object's value", preludeBody [fieldRef "z" [.referent, .field "inner"], store "r" rValue], "TYPE-2 140..142"),
  ("a prelude callee", preludeBody [fieldRef "o" [.field "len"], swapped (rd "r" argAt)], "TYPE-2 153..154"),
  ("a prelude callee, an ordinary place", preludeBody [stmt (.letE "two" (.atom (one64 (cat 115 116)))) (cat 114 117),
    fieldRef "two" [], swapped (rd "r" argAt)], ""),
  ("a branch that breaks", preludeBody [bound "r" ordinary, stmt (.loop none 0) (cat 126 139), branches 1 2 [0],
    rebound "r" (lenOf "o" []) [0, 1], leaveAt (.brk none) [0, 1], rebound "r" ordinary [0], store "r" rValue], "TYPE-2 140..142"),
  ("a branch that returns", preludeBody [bound "r" ordinary, branches 0 1, rebound "r" (lenOf "o" []) [0],
    leaveAt (.ret [.atom (lit "unit" "" (cat 135 136))]) [0], store "r" rValue], ""),
  ("two iterations on", preludeBody [bound "r" ordinary, bound "q2" ordinary, counted 0, store "q2" rValue [0],
    rebound "q2" (rd "r" (cat 132 133)) [0], rebound "r" (lenOf "o" []) [0]], "TYPE-2 140..142")]

/-- `f(x: &Item, o: Item)`, its row writing `x` or pure, outside the module that declares
`struct Item { readonly size: u64; readonly status: Status; readonly part: Part; readonly bytes: Array<u64, 4>; free: Status;
readonly rows: Box<Segments<u64>>; lines: Box<Segments<u64>>; }`. -/
private def itemBody (row : List STok) (body : List StmtW) : String :=
  let at' (a b : Nat) : Site := ⟨dataIface, a, b⟩
  let field (name : String) (ty : TyW) (a : Nat) (readonly := true) : FieldView :=
    { name, ty, isPublic := true, readonly, site := at' a (a + 2) }
  let types : List ItemView := [
    .decl { kind := .enum, name := "Status", isPublic := true, variants := ["Ready"], site := at' 20 24,
            fields := [{ name := "count", ty := tyP "u64", isPublic := true, variant := some "Ready", site := at' 25 28 }] },
    .decl { kind := .struct, name := "Part", isPublic := true, site := at' 30 34, fields := [field "n" (tyP "u64") 35 false] },
    .decl { kind := .struct, name := "Item", isPublic := true, site := at' 40 44,
            fields := [field "size" (tyP "u64") 45, field "status" (tyN "Status") 48, field "part" (tyN "Part") 51,
              field "bytes" (tyN "Array" [tyP "u64", cTerm (.num 4)]) 54, field "free" (tyN "Status") 57 false,
              field "rows" (tyN "Box" [tyN "Segments" [tyP "u64"]]) 60, field "lines" (tyN "Box" [tyN "Segments" [tyP "u64"]]) 63 false] }]
  let f := unitDecl "f" [] 100 (stmt (.letE "own" (.atom (one64 (cat 112 113)))) (cat 111 114) :: body)
    [{ name := "x", kind := "&", ty := tyN "Item" }, { name := "o", ty := tyN "Item" }]
  let partCallee := unitDecl "p" [] 380 [] [{ name := "n", kind := "&", ty := tyN "Part" }]
  let users : List ItemView := [callee "g" 300 (writes "n"),
    .decl { partCallee with header := { partCallee.header with row := [.lit "writes", .binder "n", .lit ".n"] } },
    .decl { f with header := { f.header with row } }]
  let own : FileId := (["data"], "item.wf")
  let user : FileId := ([], "main.wf")
  let aliases := caseAliases (cat 0 1) (cat 1 2) ++ [pathAlias "Item" true ["data", "Item"] user 2 3,
    pathAlias "Status" true ["data", "Status"] user 3 4, pathAlias "Part" true ["data", "Part"] user 4 5]
  let p := moduleProgram [[], ["data"]] [user, rootIface, graphFile, dataIface, own]
    (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := types }), (own, { items := [] }), (user, { items := aliases ++ users ++ [mainWith []] }),
      (rootIface, rootInterface rootIface)]
  " ".intercalate ((reports p rootMod).map placed)
private def ready (scrut : AtomW) (scope : List Nat := []) (inner : Nat := 0) : StmtW :=
  stmt (.matchS (.atom scrut) [{ head := .variant "Ready" [("count", "c")] false, inner, site := cat 126 128 }]) (cat 118 170) scope
private def below (steps : List PStep) : StmtW := fieldRef "x" (.referent :: steps)
#eval agree [
  ("a field below", itemBody (writes "x") [below [.field "part"], store "r" [.referent, .field "n"]], "TYPE-2 140..142"),
  ("a borrow of a field below", itemBody (writes "x") [below [.field "part"],
    pass "g" (.borrow (place "r" argAt [.referent, .field "n"]))], "TYPE-2 153..154"),
  ("a row that writes a field below", itemBody (writes "x") [below [.field "part"], pass "p" (rd "r" argAt)], "TYPE-2 153..154"),
  ("an element", itemBody (writes "x") [below [.field "bytes", first64], store "r" rValue], "TYPE-2 140..142"),
  ("an element of a range", itemBody (writes "x") [below [.field "bytes", range12], store "r" [.referent, .index
    (number 0 "u64" (cat 141 142))]], "TYPE-2 140..142"),
  ("an element of every segment", itemBody (writes "x") [below [.field "rows", .field "inner", .field "all"], store "r" [.referent, .index
    (number 0 "u64" (cat 141 142))]], "TYPE-2 140..142"),
  ("an element of every segment, an ordinary field", itemBody (writes "x") [below [.field "lines", .field "inner", .field "all"],
    store "r" [.referent, .index (number 0 "u64" (cat 141 142))]], ""),
  ("a selection through a binding", itemBody (writes "x") [below [.field "status"], ready (rd "r" (cat 120 125) rValue),
    store "c" rValue [0]], "TYPE-2 140..142"),
  ("a selection of a borrow", itemBody (writes "x") [ready (.borrow (place "x" (cat 120 125) [.referent, .field "status"])),
    store "c" rValue [0]], "TYPE-2 140..142"),
  ("a selection of an owned item's borrow", itemBody (writes "x") [ready (.borrow (place "o" (cat 120 125) [.field "status"])),
    pass "g" (rd "c" argAt) [0]], "TYPE-2 153..154"),
  ("an own-place selection", itemBody (writes "x") [ready (rd "o" (cat 120 125) [.field "status"]), store "c" [] [0]], ""),
  ("a delivered binder", itemBody (writes "x") [stmt (.letValue "r" 0) (cat 118 136),
    ready (rd "x" (cat 120 125) [.referent, .field "status"]) [0] 1, stmt (.give (.atom (rd "c" (cat 130 131)))) (cat 129 132) [0, 1],
    store "r" rValue], "TYPE-2 140..142"),
  ("the same name in a later match", itemBody (writes "x") [ready (rd "x" (cat 120 125) [.referent, .field "status"]),
    ready (rd "x" (cat 120 125) [.referent, .field "free"]) [] 1, store "c" rValue [1]], ""),
  -- Where TYPE-2 rejects the target, SET-1 forms no rejection.
  ("an unwritten parameter", itemBody [.lit "pure"] [below [.field "size"], store "r" rValue], "TYPE-2 140..142"),
  ("an unwritten parameter, an ordinary field", itemBody [.lit "pure"] [ready (rd "x" (cat 120 125) [.referent, .field "free"]),
    store "c" rValue [0]], "SET-1 140..142")]

/-! ## Const parameters of every declaration [CONST-1] -/

private def constOn (kind : String) (gs : List Generic) : String :=
  let d : ItemView := match kind with
    | "fn" => .decl { unitDecl "k" gs 200 with site := cat 200 201 }
    | _ => .decl { kind := .enum, name := "E", variants := ["A"], site := cat 200 230, header := { generics := gs } }
  " ".intercalate (((reports (constructed [d, mainWith []])).map placed).eraseDups)
private def constN (t : TyW) : Generic := { name := "n", kind := "const", ty := t, site := some (cat 212 224) }
#eval agree (["fn", "enum"].flatMap fun kind => [
  (s!"Bool, {kind}", constOn kind [constN (tyN "Bool")], "CONST-1 212..224"),
  (s!"unit, {kind}", constOn kind [constN (tyP "unit")], "CONST-1 212..224"),
  (s!"f64, {kind}", constOn kind [constN (tyP "f64")], "CONST-1 212..224"),
  (s!"a type parameter, {kind}", constOn kind [{ name := "T", bound := some "Int" }, constN (tyN "T")], "CONST-1 212..224"),
  (s!"i8, {kind}", constOn kind [constN (tyP "i8")], "")])

end Kernel.Modules.Fixtures.TypeAgreement
