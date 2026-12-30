import Fixtures.Chapter6Testing
import Whitefoot.Boundary
import Whitefoot.OpTable

/-! # Corner cases of the type model's agreement with the specification

`TypeAgreement` holds a guard for each corrected place. These programs move
the same forms to other positions. Each expectation is a rule of
`spec/kernel-spec.md`, named at the check. -/

namespace Kernel.Modules.Fixtures.TypeAgreementTesting

open Kernel.Modules
open Kernel.Modules.Fixtures
open Kernel.Modules.Fixtures.Chapter6Testing

/-- Each case's name, the model's answer and the specification's. -/
private def agree (cases : List (String × String × String)) : IO Unit := do
  let wrong := cases.filter fun (_, got, want) => got != want
  unless wrong.isEmpty do
    throw (IO.userError ("\n".intercalate (wrong.map fun (n, got, want) => s!"{n}: {got}, not {want}")))

private def placed (r : Rejection) : String := s!"{r.rule} {r.site.start}..{r.site.stop}"

private def reports (p : Program) (m : ModId := bundleModule) : List Rejection :=
  (tagged (chapter5Judgments fixtureParams ++ Kernel.chapter6Judgments fixtureParams l3Fixture)
    (p.typed fixtureParams l3Fixture) m).map (·.2)

private def sitesOf (rules : List String) (p : Program) : String :=
  " ".intercalate (((reports p).filter fun r => rules.contains r.rule).map placed)

/-! ## References where a value is required [TYPE-5, TYPE-7, OP-17]

`fn f(<params>) -> r: unit pure { let a = 1_u8; <body> }` beside
`struct Pair { a: u8; }` and `fn take(x: u8)`, `fn borrow(x: &u8)`. -/

private def u8Ref : Param := { name := "p", kind := "&", ty := tyP "u8" }
private def inBody (params : List Param) (body : List StmtW) (row : List STok := [.lit "pure"]) : Program :=
  let f := unitDecl "f" [] 100 (stmt (.letE "a" (.atom (lit "1" "u8" (cat 122 123)))) (cat 121 124) :: body) params
  constructed [structOf "Pair" [("a", tyP "u8")] 10,
    .decl (unitDecl "take" [] 30 [] [{ name := "x", ty := tyP "u8" }]),
    .decl (unitDecl "borrow" [] 60 [] [{ name := "x", kind := "&", ty := tyP "u8" }]),
    .decl { f with header := { f.header with row } }, mainWith []]
private def judged (params : List Param) (body : List StmtW) : String :=
  " ".intercalate (((reports (inBody params body)).filter fun r => 100 ≤ r.site.start).map placed)
private def one (e : ExprW) : List StmtW := [stmt (.letE "z" e) (cat 130 150)]
private def op (name : String) (args : List AtomW) (targs : List TyW := []) : ExprW :=
  .call (callW (here name) (cat 131 149) (args.map ("", ·)) targs)
private def p1 : AtomW := rd "p" (cat 135 136)
private def p2 : AtomW := rd "p" (cat 140 141)
private def and1 : AtomW := .borrow (place "a" (cat 135 137))
private def and2 : AtomW := .borrow (place "a" (cat 140 142))
private def n1 (sfx : String) : AtomW := lit "1" sfx (cat 135 137)
private def n2 (sfx : String) : AtomW := lit "1" sfx (cat 140 142)
private def u32Ref : Param := { name := "p", kind := "&", ty := tyP "u32" }
private def boolRef : Param := { name := "p", kind := "&", ty := tyN "Bool" }
private def boolVal : Param := { name := "b", ty := tyN "Bool" }
private def pairVal : Param := { name := "q", ty := tyN "Pair" }
private def callOf (f : String) (a : AtomW) : List StmtW := [stmt (.call (callW (here f) (cat 131 149) [("x", a)])) (cat 130 150)]

-- A borrow and a reference binding as an argument, a construction's field and
-- a field's new value; a reference parameter takes both.
#eval agree [
  ("take(x: &a)", judged [u8Ref] (callOf "take" and1), "TYPE-5 135..137"),
  ("take(x: p)", judged [u8Ref] (callOf "take" p1), "TYPE-7 135..136"),
  ("take(x: a)", judged [u8Ref] (callOf "take" (rd "a" (cat 135 136))), ""),
  ("borrow(x: &a)", judged [u8Ref] (callOf "borrow" and1), ""),
  ("borrow(x: p)", judged [u8Ref] (callOf "borrow" p1), ""),
  ("take(x: p), &u32", judged [u32Ref] (callOf "take" p1), "TYPE-5 135..136"),
  ("Pair(a: &a)", judged [u8Ref] (one (.call (callW (here "Pair") (cat 131 149) [("a", and1)]))), "TYPE-5 135..137"),
  ("Pair(a: p)", judged [u8Ref] (one (.call (callW (here "Pair") (cat 131 149) [("a", p1)]))), "TYPE-7 135..136"),
  ("q.a = p", judged [u8Ref, pairVal]
    [stmt (.assign (place "q" (cat 131 134) [.field "a"]) (.atom p1) true) (cat 130 150)], "TYPE-7 135..136"),
  ("q.a = &a", judged [u8Ref, pairVal]
    [stmt (.assign (place "q" (cat 131 134) [.field "a"]) (.atom and1) true) (cat 130 150)], "TYPE-5 135..137")]

-- Operands of both sides, of one operand, of a conversion and of `==`.
#eval agree [
  ("p + p", judged [u8Ref] (one (.infix "+" p1 p2 (cat 131 149))), "TYPE-7 135..136 TYPE-7 140..141"),
  ("&a + &a", judged [u8Ref] (one (.infix "+" and1 and2 (cat 131 149))), "TYPE-5 135..137 TYPE-5 140..142"),
  ("cvt<u8, u16>(p)", judged [u8Ref] (one (op "cvt" [p1] [tyP "u8", tyP "u16"])), "TYPE-7 135..136"),
  ("cvt<u8, u16>(&a)", judged [u8Ref] (one (op "cvt" [and1] [tyP "u8", tyP "u16"])), "TYPE-5 135..137"),
  ("p == b", judged [boolRef, boolVal] (one (.infix "==" p1 (rd "b" (cat 140 141)) (cat 131 149))), "TYPE-7 135..136"),
  ("b == p", judged [boolRef, boolVal] (one (.infix "==" (rd "b" (cat 135 136)) p2 (cat 131 149))), "TYPE-7 140..141"),
  ("b == b", judged [boolRef, boolVal] (one (.infix "==" (rd "b" (cat 135 136)) (rd "b" (cat 140 141)) (cat 131 149))), "")]

-- A shift's operands are of types T and u32 [OP-17]. Its first operand's
-- family takes every integer type, whatever the second operand is.
#eval agree [
  ("ishl(p, 1_u32)", judged [u8Ref] (one (op "ishl" [p1, n2 "u32"])), "TYPE-7 135..136"),
  ("ishl(1_u8, p), &u32", judged [u32Ref] (one (op "ishl" [n1 "u8", p2])), "TYPE-7 140..141"),
  ("ishl(1_u8, p), &u8", judged [u8Ref] (one (op "ishl" [n1 "u8", p2])), "TYPE-5 140..141"),
  ("ishl(1_u8, 1_u32)", judged [u8Ref] (one (op "ishl" [n1 "u8", n2 "u32"])), "")]
private def firstOf (e : ExprW) : String := (((judged [u8Ref] (one e)).splitOn " ").take 2) |> " ".intercalate
#eval agree [
  ("ishl(p, 1_u8)", firstOf (op "ishl" [p1, n2 "u8"]), "TYPE-7 135..136"),
  ("ishl(p, p)", firstOf (op "ishl" [p1, p2]), "TYPE-7 135..136")]
-- TYPE-5's condition 4 names the expected type, here the count's.
#eval agree [("the count's expected type", toString (((reports (inBody [u8Ref] (one (op "ishl" [n1 "u8", p2])))).filter
    fun r => r.rule == "TYPE-5").map fun r => r.payload.any fun x => (x.splitOn "u32").length > 1), "[true]")]

/-! ## Writes through a local reference [SET-1, REF-1, GIVE-2]

In `fn f(p: &u8, c: Bool) <row>`, with the owned `a`. -/

private def cond : Param := { name := "c", ty := tyN "Bool" }
private def writesP : List STok := [.lit "writes", .binder "p"]
private def refIs (x : String) (a : AtomW) (scope : List Nat := []) : StmtW := stmt (.letE x (.atom a)) (cat 125 129) scope
private def rebind (x : String) (a : AtomW) (scope : List Nat := []) : StmtW :=
  stmt (.assign (place x (cat 131 132)) (.atom a) true) (cat 130 139) scope
private def write (x : String) (scope : List Nat := []) : StmtW :=
  stmt (.assign (place x (cat 145 147) [.referent]) (.atom (lit "2" "u8" (cat 148 149))) true) (cat 144 150) scope
private def branch (inner other : Nat) (scope : List Nat := []) : StmtW :=
  stmt (.ifS (.atom (rd "c" (cat 126 127))) inner other) (cat 125 143) scope
private def give (a : AtomW) (scope : List Nat) : StmtW := stmt (.give (.atom a)) (cat 133 143) scope
private def set1 (body : List StmtW) (row : List STok := [.lit "pure"]) : String :=
  sitesOf ["SET-1", "TYPE-5", "TYPE-7"] (inBody [u8Ref, cond] body row)
private def refused : String := "SET-1 145..147"

-- `let s = <first>; s = <second>; set s^ = 2_u8;`: the write reaches the path
-- the variable names there [REF-1].
#eval agree [
  ("p, then &a", set1 [refIs "s" p1, rebind "s" and1, write "s"], ""),
  ("&a, then p", set1 [refIs "s" and1, rebind "s" p1, write "s"], refused),
  ("&a, then p, written row", set1 [refIs "s" and1, rebind "s" p1, write "s"] writesP, ""),
  -- At a join and at a loop's header the variable names every path that enters.
  ("&a, then p in one branch", set1 [refIs "s" and1, branch 0 1, rebind "s" p1 [0], write "s"], refused),
  ("p, then &a in one branch", set1 [refIs "s" p1, branch 0 1, rebind "s" and1 [0], write "s"], refused),
  ("p, then &a in both branches", set1 [refIs "s" p1, branch 0 1, rebind "s" and1 [0], rebind "s" and1 [1], write "s"], ""),
  ("&a, then p after the write in a loop", set1 [refIs "s" and1,
    stmt (.forLoop none "i" (lit "0" "u64" (cat 126 127)) (lit "3" "u64" (cat 128 129)) 0) (cat 125 150),
    write "s" [0], rebind "s" p1 [0]], refused)]

-- A second name keeps the path it was given [REF-1], a counted loop may run no
-- iteration, and an arm of a value initializer ends at its delivery [GIVE-2].
private def count3 (inner : Nat) (scope : List Nat := []) : StmtW :=
  stmt (.forLoop none "i" (lit "0" "u64" (cat 126 127)) (lit "3" "u64" (cat 128 129)) inner) (cat 125 150) scope
private def anyLoop (label : Option String) (inner : Nat) (scope : List Nat := []) : StmtW :=
  stmt (.loop label inner) (cat 125 150) scope
private def jump (k : StmtKind) (scope : List Nat) : StmtW := stmt k (cat 141 142) scope
private def valued (first second : List StmtW) : List StmtW :=
  [refIs "s" and1, stmt (.letValue "z" 0) (cat 125 143), branch 1 2 [0]] ++ first ++ [give (n1 "u8") [0, 1]] ++ second ++
    [give (n1 "u8") [0, 2]]
#eval agree [
  ("t = s, then s = &a, write t", set1 [refIs "s" p1, refIs "t" (rd "s" (cat 126 127)), rebind "s" and1, write "t"], refused),
  ("t = s, then s = p, write t", set1 [refIs "s" and1, refIs "t" (rd "s" (cat 126 127)), rebind "s" p1, write "t"], ""),
  ("s = &p^", set1 [refIs "s" and1, rebind "s" (.borrow (place "p" (cat 135 137) [.referent])), write "s"], refused),
  ("p, then &a in a counted loop", set1 [refIs "s" p1, count3 0, rebind "s" and1 [0], write "s"], refused),
  ("p, then &a in a loop that breaks after it", set1 [refIs "s" p1, anyLoop none 0, rebind "s" and1 [0], jump (.brk none) [0], write "s"], ""),
  ("p, continued to the outer loop", set1 [refIs "s" and1, anyLoop (some "@o") 0, write "s" [0], anyLoop none 1 [0],
    rebind "s" p1 [0, 1], jump (.cont (some "@o")) [0, 1]], refused),
  ("p, before a return in a loop", set1 [refIs "s" and1, count3 0, write "s" [0], branch 1 2 [0], rebind "s" p1 [0, 1],
    jump (.ret [.atom (lit "unit" "" (cat 141 142))]) [0, 1]], ""),
  ("p in one valued arm", set1 (valued [rebind "s" p1 [0, 1]] [] ++ [write "s"]), refused),
  ("p in the other arm alone", set1 (valued [rebind "s" p1 [0, 1]] [write "s" [0, 2]]), ""),
  ("p, then &a before each delivery", set1 (valued [rebind "s" p1 [0, 1], rebind "s" and1 [0, 1]] [] ++ [write "s"]), "")]

#eval agree [
  ("a copy of a copy", set1 [refIs "s" p1, refIs "t" (rd "s" (cat 126 127)), write "t"], refused),
  ("a borrow through a reference", set1 [refIs "s" (.borrow (place "p" (cat 126 128) [.referent])), write "s"], refused),
  ("a borrow of an owned value", set1 [refIs "s" and1, write "s"], ""),
  -- One spelling in two blocks is two bindings.
  ("own in the other block", set1 [branch 0 1, refIs "s" p1 [0], refIs "s" and1 [1], write "s" [1]], ""),
  ("read-only in the other block", set1 [branch 0 1, refIs "s" and1 [0], refIs "s" p1 [1], write "s" [1]], refused),
  ("a loop's binder", sitesOf ["SET-1"] (inBody [u8Ref] [
    stmt (.forLoop none "i" (lit "0" "u64" (cat 126 127)) (lit "3" "u64" (cat 128 129)) 0) (cat 125 150),
    refIs "s" (.borrow (place "i" (cat 133 134))) [0],
    stmt (.assign (place "s" (cat 145 147) [.referent]) (.atom (lit "2" "u64" (cat 148 149))) true) (cat 144 150) [0]]), refused)]

-- `let s = if c { let t = if c { give p; } else { give p; } <in> give &a; } else { give &a; } <after>`:
-- a delivery goes to its own initializer alone.
private def nestedValue (within after : List StmtW) : String :=
  set1 ([stmt (.letValue "s" 0) (cat 125 143), branch 1 2 [0], stmt (.letValue "t" 3) (cat 126 142) [0, 1],
    branch 4 5 [0, 1, 3], give p1 [0, 1, 3, 4], give p1 [0, 1, 3, 5]] ++ within ++ [give and1 [0, 1], give and1 [0, 2]] ++ after)
#eval agree [("outer", nestedValue [] [write "s"], ""), ("inner", nestedValue [write "t" [0, 1]] [], refused)]

-- `enum Two { A(a: u8); B(b: u8); }`, `let s = match <scrutinee> { A(a: v) => { give v; } B(b: w) => { give w; } }`.
private def two : ItemView :=
  .decl { kind := .enum, name := "Two", variants := ["A", "B"], site := cat 10 15,
          fields := [{ name := "a", ty := tyP "u8", variant := some "A", site := cat 16 18 },
                     { name := "b", ty := tyP "u8", variant := some "B", site := cat 19 21 }] }
private def givenBinder (scrut : AtomW) (row : List STok) : String :=
  let f := unitDecl "f" [] 100 [stmt (.letValue "s" 0) (cat 125 143),
      stmt (.matchS (.atom scrut) [{ head := .variant "A" [("a", "v")] false, inner := 1, site := cat 131 132 },
        { head := .variant "B" [("b", "w")] false, inner := 2, site := cat 133 134 }]) (cat 126 142) [0],
      give (rd "v" (cat 135 136)) [0, 1], give (rd "w" (cat 137 138)) [0, 2], write "s"]
    [{ name := "p", kind := "&", ty := tyN "Two" }, { name := "e", ty := tyN "Two" }]
  sitesOf ["SET-1", "TYPE-5", "TYPE-6", "TYPE-7"] (constructed [two, .decl { f with header := { f.header with row } }, mainWith []])
#eval agree [
  ("binders of p^", givenBinder (rd "p" (cat 127 129) [.referent]) [.lit "pure"], refused),
  ("binders of p^, written row", givenBinder (rd "p" (cat 127 129) [.referent]) writesP, ""),
  ("binders of &e", givenBinder (.borrow (place "e" (cat 127 129))) [.lit "pure"], ""),
  ("binders of &p^", givenBinder (.borrow (place "p" (cat 127 129) [.referent])) [.lit "pure"], refused)]

-- `match p^ { A(a: v) => { <body> } B(b: w) => {} }` in a pure `fn f(p: &Two)`, beside `let o = 1_u8; let s = &o;`.
private def inArm (body after : List StmtW) : String :=
  let f := unitDecl "f" [] 100 ([stmt (.letE "o" (.atom (lit "1" "u8" (cat 122 123)))) (cat 121 124),
      refIs "s" (.borrow (place "o" (cat 126 127))),
      stmt (.matchS (.atom (rd "p" (cat 127 129) [.referent])) [
        { head := .variant "A" [("a", "v")] false, inner := 0, site := cat 131 132 },
        { head := .variant "B" [("b", "w")] false, inner := 1, site := cat 133 134 }]) (cat 126 142)] ++ body ++ after)
    [{ name := "p", kind := "&", ty := tyN "Two" }]
  sitesOf ["SET-1", "TYPE-5", "TYPE-6", "TYPE-7"] (constructed [two, .decl f, mainWith []])
#eval agree [
  ("a binder rebound", inArm [rebind "v" (.borrow (place "o" (cat 135 136))) [0], write "v" [0]] [], ""),
  ("rebound to a binder", inArm [rebind "s" (rd "v" (cat 135 136)) [0]] [write "s"], refused),
  ("rebound to a binder, then back", inArm [rebind "s" (rd "v" (cat 135 136)) [0],
    rebind "s" (.borrow (place "o" (cat 135 136))) [0]] [write "s"], "")]

/-! ## Payloads of a generic prelude enum through a reference [OWN-13] -/

private def optional (scrut : AtomW) (use : ExprW) : String :=
  let f := unitDecl "f" [] 100 [
      stmt (.matchS (.atom scrut) [{ head := .variant "Some" [("value", "w")] false, inner := 0, site := cat 131 132 },
        { head := .variant "None" [] false, inner := 1, site := cat 133 134 }]) (cat 126 142),
      stmt (.letE "z" use) (cat 144 155) [0]]
    [{ name := "p", kind := "&", ty := tyN "Option" [tyP "u8"] }, { name := "e", ty := tyN "Option" [tyP "u8"] }]
  " ".intercalate (((reports (constructed [.decl f, mainWith []])).filter fun r => 100 ≤ r.site.start).map placed)
private def plusW (steps : List PStep) : ExprW :=
  .infix "+" (rd "w" (cat 145 146) steps) (lit "1" "u8" (cat 148 150)) (cat 145 150)
#eval agree [
  ("p^, w + 1", optional (rd "p" (cat 127 129) [.referent]) (plusW []), "TYPE-7 145..146"),
  ("p^, w^ + 1", optional (rd "p" (cat 127 129) [.referent]) (plusW [.referent]), ""),
  ("&e, w^ + 1", optional (.borrow (place "e" (cat 127 129))) (plusW [.referent]), ""),
  ("e, w + 1", optional (rd "e" (cat 127 129)) (plusW []), ""),
  ("p", optional (rd "p" (cat 127 128)) (.atom (lit "1" "u8" (cat 145 146))), "TYPE-7 127..128")]

/-! ## Definitions of one atom [MOD-15, GRAM-5] -/

private def at' (a b : Nat) : Site := ⟨rootIface, a, b⟩
private def pair (a b : List Clause) : String :=
  let sig (cs : List Clause) : Sig :=
    { u8Sig with params := [{ name := "n", kind := "&", ty := tyN "Slots" [tyP "u8", cTerm (.num 4)] },
        { name := "m", ty := tyP "u64" }], row := [.lit "pure"], clauses := cs }
  let declaration : DeclView :=
    { kind := .func, name := "f", isPublic := true, doc := true, header := sig a, site := at' 90 99 }
  let p : Program :=
    { host := { dirs := [[]], files := [graphFile, rootIface, rootMain] }, stdRoot := ["lib"],
      graphs := [([], { rows := [row [] []] })], main := .graph [],
      records := [(rootIface, { items := [.decl declaration] }),
        (rootMain, { items := [.decl (fnDef "f" rootMain 50 70 [retAtom (lit "0" "u8" (mainAt 80 84)) (mainAt 73 85)] (sig b))] })] }
  match reports p rootMod with
  | [] => "corresponds"
  | rs => " ".intercalate (rs.map (·.rule))
private def n : STok := .binder "n"
private def m : STok := .binder "m"
private def v : STok := .binder "v"
private def t (s : String) : STok := .lit s
private def over (e : List STok) : Clause := .requires (e ++ [t ">", m])
private def at0 (e : List STok) : List STok := [n, t "[", t "0_u64", t "]"] ++ e
private def replaced (e : List STok) : String := pair [.define "v" e, over [v]] [over e]
#eval agree [
  ("an entry place", replaced [t "entry", t "(", n, t "^", t ")", t ".len"], "corresponds"),
  ("a payload", replaced (at0 [t ".Some", t ".value"]), "corresponds"),
  ("a literal", replaced [t "4_u64"], "corresponds"),
  ("a page's length", replaced [n, t "^", t ".pages", t "[", m, t "]", t ".len"], "corresponds"),
  ("a sum of two places", replaced (at0 [t "+"] ++ at0 []), "MOD-15"),
  ("a sum of two entry places", replaced [t "entry", t "(", m, t ")", t "+", t "entry", t "(", m, t ")"], "MOD-15"),
  ("a call", replaced [.binder "g", t "(", m, t ")"], "MOD-15"),
  ("a variant atom", replaced (at0 [t "is", t "Some"]), "MOD-15"),
  ("unchanged", replaced [n, t "unchanged"], "MOD-15"),
  ("unused, one atom", pair [.define "v" [n, t "^", t ".len"], over [m]] [over [m]], "corresponds"),
  ("unused, compound", pair [.define "v" [m, t "+", m], over [m]] [over [m]], "MOD-15"),
  ("in ensures", pair [.define "v" [n, t "^", t ".len"], .ensures [v, t ">", m]] [.ensures [n, t "^", t ".len", t ">", m]],
    "corresponds"),
  ("a callable of the definition's name", pair [.define "v" [m], over [v, t "(", v, t ")"]] [over [v, t "(", m, t ")"]],
    "corresponds")]

-- `forall <name>(<x> in 0..<end>): <x> >= 0` [REL-3]: the clause's name and its
-- variable are in two domains.
private def ranged (name x : String) (last : STok) : Clause :=
  .requires [t "forall", .binder name, t "(", .binder x, t "in", t "0", t "..", last, t ")", t ":", .binder x, t ">=", t "0"]
#eval agree [
  ("a definition as the end", pair [.define "v" [m], ranged "k" "x" v] [ranged "k" "x" m], "corresponds"),
  ("a variable of the clause's name", pair [ranged "k" "k" m] [ranged "k" "x" m], "corresponds"),
  ("a clause renamed with its variable", pair [ranged "k" "k" m] [ranged "x" "x" m], "MOD-15"),
  ("two clauses exchanged", pair [ranged "k" "x" m, ranged "l" "x" m] [ranged "l" "x" m, ranged "k" "x" m], "MOD-15")]

/-! ## Written positions [PROG-5] -/

private def boxU8 : TyW := tyN "Box" [tyP "u8"]
private def onHeap (ds : List ItemView) : String :=
  sitesOf ["PROG-5"] (bundleProgram constructedFile
    { items := .heap (cat 0 1) :: caseAliases (cat 1 2) (cat 2 3) ++ ds ++ [mainWith []] })
private def pick : ItemView := .decl (unitDecl "pick" [{ name := "T" }] 240)
private def mark : ItemView :=
  .decl { kind := .struct, name := "Mark", site := cat 300 304, header := { generics := [{ name := "T" }, { name := "U" }] },
          fields := [{ name := "size", ty := tyP "u8", site := cat 305 309 }] }
private def takesFn : ItemView := .decl (unitDecl "run" [{ name := "g", kind := "fn", fnSig := some unitSig }] 270)
private def user (body : List StmtW) : ItemView := .decl (unitDecl "k" [] 400 body)
private def payloadBox : ItemView :=
  .decl { kind := .enum, name := "H", variants := ["V"], site := cat 40 45,
          fields := [{ name := "x", ty := boxU8, variant := some "V", site := cat 46 48 }] }
private def resultBox : MemberView :=
  { name := "get", site := cat 312 315, sig := { unitSig with results := [{ name := "r", ty := boxU8 }] } }
private def spans (root : Nat) (ss : List (Nat × Site)) : List ((Nat × Nat) × ArgumentSites) :=
  ss.map fun (tok, s) => ((root, tok), { argument := s })
private def parameterOf (ty : TyW) (ss : List (Nat × Site)) : List ItemView :=
  [mark, .decl { unitDecl "k" [] 400 [] [{ name := "x", kind := "&", ty }] with argumentSites := spans 0 ss }]
#eval agree [
  ("a call's argument", onHeap [pick, user [stmt (.call (callW (here "pick") (cat 431 439) [] [boxU8])) (cat 430 440)]], "PROG-5 431..439"),
  ("a construction's argument", onHeap [mark, user [letCall "z"
    { callW (here "Mark") (cat 431 439) [("size", lit "1" "u8" (cat 435 437))] with bare := [boxU8, tyP "u8"] } (cat 430 440)]],
    "PROG-5 431..439"),
  ("a function argument's argument", onHeap [pick, takesFn, user [stmt (.call (callW (here "run") (cat 431 439) []
    [WTok.fnArg (here "pick") 1 :: boxU8])) (cat 430 440)]], "PROG-5 431..439"),
  ("a payload field", onHeap [payloadBox], "PROG-5 46..48"),
  ("a member's result", onHeap [.decl (ifaceView "K" [resultBox] (cat 310 320))], "PROG-5 312..315"),
  -- Each complete written type is a use of its own.
  ("two equal arguments", onHeap (parameterOf (tyN "Mark" [boxU8, boxU8]) [(0, cat 501 520), (1, cat 503 508), (3, cat 510 515)]),
    "PROG-5 503..508 PROG-5 510..515"),
  ("a box of a box", onHeap (parameterOf (tyN "Box" [boxU8]) [(0, cat 501 520), (1, cat 503 508)]), "PROG-5 501..520 PROG-5 503..508")]

/-! ## A form without a place below a function argument or a run [TYPE-8] -/

private def nOfFn : ItemView :=
  .decl { kind := .struct, name := "N", site := cat 62 66, header := { generics := [{ name := "g", kind := "fn", fnSig := some unitSig }] },
          fields := [{ name := "size", ty := tyP "u8", site := cat 67 70 }] }
private def fieldOf8 (ty : TyW) (ss : List (Nat × Site)) : String :=
  let holder : DeclView :=
    { kind := .struct, name := "H", site := cat 32 60, fields := [{ name := "item", ty, site := cat 40 58 }],
      argumentSites := spans 0 ss }
  sitesOf ["TYPE-8"] (withMain [sNominal, nOfFn, .decl (unitDecl "h" [] 240), .decl holder])
private def nOfH : TyW := [.name (here "N") 1, .fnArg (here "h") 0]
#eval agree [
  ("S<Run<N<fn h>>>", fieldOf8 (tyN "S" [tyN "Run" [nOfH]]) [(0, cat 41 57), (1, cat 43 56), (2, cat 47 55)], "TYPE-8 43..56"),
  ("S<S<Run<u8>>>", fieldOf8 (tyN "S" [tyN "S" [tyN "Run" [tyP "u8"]]]) [(0, cat 41 57), (1, cat 43 56), (2, cat 47 55)], "TYPE-8 47..55"),
  ("&[S<Run<u8>>]", sitesOf ["TYPE-8"] (withMain [sNominal, .decl { unitDecl "k" [] 100 []
      [{ name := "x", kind := "&", ty := WTok.run :: tyN "S" [tyN "Run" [tyP "u8"]] }] with
    argumentSites := spans 0 [(0, cat 104 118), (1, cat 105 117), (2, cat 107 115)] }]), "TYPE-8 107..115")]

/-! ## Constructions that write a variant [TYPE-5] -/

private def enums : List ItemView :=
  [structOf "Pair" [("a", tyP "u8")] 10,
   .decl { kind := .enum, name := "Sign", variants := ["Neg"], site := cat 30 36 },
   .decl { kind := .enum, name := "Maybe", variants := ["Has"], site := cat 40 46, header := { generics := [{ name := "T" }] },
           fields := [{ name := "x", ty := tyN "T", variant := some "Has", site := cat 47 49 }] },
   .decl { kind := .struct, name := "Hold", site := cat 50 56, fields := [{ name := "sign", ty := tyN "Sign", site := cat 57 59 }] }]
private def built (head variant : String) (args : List TyW := []) (fields : List (String × AtomW) := []) : String :=
  " ".intercalate ((reports (constructed (enums ++ [mainWith
    [letCall "s" { callW (here head) (cat 802 812) fields (member := some variant) with bare := args } (cat 800 813)]]))).map
      fun r => s!"{r.rule} {r.payload.headD ""}")
private def inConst (ty : TyW) (value : List CVTok) : String :=
  sitesOf ["TYPE-5"] (withMain (enums ++ [.decl (constItem "c" ty value (cat 60 80))]))
#eval agree [
  ("Maybe<u8>::Has(x: 1_u8)", built "Maybe" "Has" [tyP "u8"] [("x", lit "1" "u8" (cat 806 810))], ""),
  ("Maybe<u8>::Nope()", built "Maybe" "Nope" [tyP "u8"], "TYPE-5 condition 8"),
  ("const Pair::v", inConst (tyN "Pair") [.construct (here "Pair") [] (some "v") []], "TYPE-5 60..80"),
  ("const, nested Pos", inConst (tyN "Hold") [.construct (here "Hold") [] none ["sign"], .construct (here "Sign") [] (some "Pos") []],
    "TYPE-5 60..80"),
  ("const, nested Neg", inConst (tyN "Hold") [.construct (here "Hold") [] none ["sign"], .construct (here "Sign") [] (some "Neg") []],
    "")]

-- `data`'s enum reached through an alias: `data` declares `Neg` alone.
private def reached (variant : String) : String :=
  let p := moduleProgram [[], ["data"]] [rootMain, rootIface, graphFile, dataIface]
    (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := [.decl { kind := .enum, name := "Sign", variants := ["Neg"], isPublic := true, site := ⟨dataIface, 2, 14⟩ }] }),
     (rootMain, { items := caseAliases ⟨rootMain, 0, 1⟩ ⟨rootMain, 1, 2⟩ ++ [pathAlias "Far" true ["data", "Sign"] rootMain 2 3,
        .decl (mainView [letCall "s" (callW (here "Far") ⟨rootMain, 102, 114⟩ (member := some variant)) ⟨rootMain, 100, 115⟩,
          exitWith "0" ⟨rootMain, 120, 150⟩] ⟨rootMain, 90, 100⟩)] }),
     (rootIface, rootInterface rootIface)]
  " ".intercalate ((reports p rootMod).map placed)
#eval agree [("Far::Neg()", reached "Neg", ""), ("Far::Pos()", reached "Pos", "TYPE-5 102..114")]

/-! ## Offsets that are places with steps of their own [GRAM-5, OP-4, TYPE-5, TYPE-7]

`fn f<T, I: Int, const N: u64>(a: &Array<u8, 4>, b: &Array<u64, 4>, m: &ConcurrentHashMap<u64>, x: &P, key: &[u8],
v: &Run<u8>, p64: &u64, n64: u64, n32: u32, ks: KeySet, kr: &KeySet, h: H, e: Array<Two, 2>)`, with
`struct P { size: u8; wide: u64; }` and `struct H { keys: KeySet; }`. Each offset is an atom judged by its own type;
the whole list of reports is compared, so a failure reported twice differs. -/

private def offA : Site := cat 123 124
private def offB : Site := cat 125 126
private def inA : Site := cat 134 135
private def inB : Site := cat 136 137
private def deepA : Site := cat 138 139
private def word (n : Nat) (s : Site) : AtomW := lit (toString n) "u64" s
private def offsetBody (body : List StmtW) : String :=
  let gs : List Generic := [{ name := "T" }, { name := "I", bound := some "Int" }, { name := "N", kind := "const", ty := tyP "u64" }]
  let ps : List Param := [{ name := "a", kind := "&", ty := tyN "Array" [tyP "u8", cTerm (.num 4)] },
    { name := "b", kind := "&", ty := tyN "Array" [tyP "u64", cTerm (.num 4)] },
    { name := "m", kind := "&", ty := tyN "ConcurrentHashMap" [tyP "u64"] }, { name := "x", kind := "&", ty := tyN "P" },
    { name := "key", kind := "&", ty := .run :: tyP "u8" }, { name := "v", kind := "&", ty := runU8 },
    { name := "p64", kind := "&", ty := tyP "u64" }, { name := "n64", ty := tyP "u64" }, { name := "n32", ty := tyP "u32" },
    { name := "ks", ty := tyN "KeySet" }, { name := "kr", kind := "&", ty := tyN "KeySet" }, { name := "h", ty := tyN "H" },
    { name := "e", ty := tyN "Array" [tyN "Two", cTerm (.num 2)] }]
  let f := unitDecl "f" gs 100 body ps
  let table : ItemView := .decl (constItem "tab" (tyN "Array" [tyP "u64", cTerm (.num 2)]) [.list 2, .num 1 "u64", .num 2 "u64"] (cat 50 58))
  let row := [.lit "writes", .binder "a"] ++ [.lit "writes", .binder "b"]
  " ".intercalate (((reports (constructed [two, structOf "P" [("size", tyP "u8"), ("wide", tyP "u64")] 30,
    structOf "H" [("keys", tyN "KeySet")] 40, table, .decl { f with header := { f.header with row } }, mainWith []])).filter
      fun r => 100 ≤ r.site.start).map placed)
private def boundTo (a : AtomW) : StmtW := stmt (.letE "y" (.atom a)) (cat 118 142)
private def ofPlace (x : String) (steps : List PStep) : AtomW := .borrow (place x (cat 120 141) (.referent :: steps))
private def under (x : String) (i : AtomW) : String := offsetBody [boundTo (ofPlace x [.index i])]
private def bAt (i : AtomW) (s : Site := offA) : AtomW := rd "b" s [.referent, .index i]
private def keyRun (x : String) : AtomW := .borrow (place x offA [.referent, .range (word 0 inA) (word 2 inB)])

#eval agree [
  ("a[b^.len], a measure", under "a" (rd "b" offA [.referent, .field "len"]), ""),
  ("a[tab[1]], a constant table", under "a" (rd "tab" offA [.index (word 1 inA)]), ""),
  ("a[b^[N]]", under "a" (bAt (rd "N" inA)), ""),
  ("a[b^[0..2][1]]", under "a" (rd "b" offA [.referent, .range (word 0 inA) (word 2 inB), .index (word 1 deepA)]), ""),
  ("a[b^[0..2].len]", under "a" (rd "b" offA [.referent, .range (word 0 inA) (word 2 inB), .field "len"]), ""),
  ("a[b^[b^[p64^]]]", under "a" (bAt (rd "b" inA [.referent, .index (rd "p64" deepA [.referent])])), ""),
  ("a[&n64]", under "a" (.borrow (place "n64" offA)), "OP-4 123..124"),
  ("a[b^], the whole array", under "a" (rd "b" offA [.referent]), "OP-4 123..124"),
  ("a[key^], a complete run", under "a" (rd "key" offA [.referent]), "TYPE-7 123..124"),
  ("a[x^.absent]", under "a" (rd "x" offA [.referent, .field "absent"]), "TYPE-5 123..124"),
  ("a[x.wide], no referent step", under "a" (rd "x" offA [.field "wide"]), "TYPE-7 123..124"),
  ("a[b^[n32]]", under "a" (bAt (rd "n32" inA)), "OP-4 134..135"),
  ("a[b^[p64]]", under "a" (bAt (rd "p64" inA)), "TYPE-7 134..135"),
  ("a[b^[0..n32][0]]", under "a" (rd "b" offA [.referent, .range (word 0 inA) (rd "n32" inB), .index (word 0 deepA)]), "TYPE-5 136..137"),
  ("a[b^[b^[n32]]]", under "a" (bAt (rd "b" inA [.referent, .index (rd "n32" deepA)])), "OP-4 138..139"),
  ("two failures in one range, in order", offsetBody [boundTo (ofPlace "a" [.range (bAt (rd "n32" inA)) (bAt (rd "p64" inB) offB)])],
    "OP-4 134..135 TYPE-7 136..137"),
  ("names of two depths and the base's, each once", offsetBody [boundTo (.borrow (place "none" (cat 120 141)
    [.index (rd "gone" offA [.index (rd "lost" inA)])]))], "TYPE-5 134..135 TYPE-5 123..124 TYPE-5 120..141")]

-- A key is a byte run formed in place, of any storage that gives one, or a
-- key-set place, which only a borrow's complete place takes [OP-4, TYPE-12].
#eval agree [
  ("&m[&key^[0..2]]", under "m" (keyRun "key"), ""),
  ("&m[&a^[0..2]], of an array", under "m" (keyRun "a"), ""),
  ("&m[&v^[0..2]], a run across pages", under "m" (keyRun "v"), "OP-4 123..124"),
  ("&m[&key^[n32..2]]", under "m" (.borrow (place "key" offA [.referent, .range (rd "n32" inA) (word 2 inB)])), "TYPE-5 134..135"),
  ("&m[kr^], a key set below a reference", under "m" (rd "kr" offA [.referent]), ""),
  ("&m[h.keys], a key set in a field", under "m" (rd "h" offA [.field "keys"]), ""),
  ("m[kr^], read", offsetBody [boundTo (rd "m" (cat 120 141) [.referent, .index (rd "kr" offA [.referent])])], "OP-4 123..124"),
  ("&a[kr^]", under "a" (rd "kr" offA [.referent]), "OP-4 123..124")]

-- `move ks` hands over the set's value and names no key-set place, so it is no
-- offset of the map: tests/conformance/cases/
-- share-neg-map-moved-key-set-offset-one-object.wf is refused by OP-4.
#eval agree [
  ("&m[ks]", under "m" (rd "ks" offA), ""),
  ("&m[move ks]", under "m" (.move (place "ks" offA)), "OP-4 123..124"),
  ("&m[move h.keys]", under "m" (.move (place "h" offA [.field "keys"])), "OP-4 123..124")]

-- An offset's failure is reported once wherever its place stands, and a place
-- that is written reads its offsets, a measure among them [TYPE-2, SET-1].
private def lost : AtomW := bAt (rd "lost" inA)
private def setAt (i : AtomW) (v : AtomW) : StmtW :=
  stmt (.assign (place "a" (cat 120 127) [.referent, .index i]) (.atom v) true) (cat 118 142)
#eval agree [
  ("an operand", offsetBody [stmt (.letE "y" (.infix "+" (rd "a" (cat 120 127) [.referent, .index lost]) (lit "1" "u8" (cat 128 129))
    (cat 120 141))) (cat 118 142)], "TYPE-5 134..135"),
  ("a target", offsetBody [setAt lost (lit "1" "u8" (cat 128 129))], "TYPE-5 134..135"),
  ("a loop's endpoint", offsetBody [stmt (.forLoop none "i" (word 0 (cat 119 120)) lost 0) (cat 118 142)], "TYPE-5 134..135"),
  ("a scrutinee", offsetBody [stmt (.matchS (.atom (rd "e" (cat 120 127) [.index lost])) []) (cat 118 142)], "TYPE-5 134..135"),
  ("a borrowed length", offsetBody [boundTo (rd "b" (cat 120 127) [.referent, .range (word 0 offB) lost, .field "len"])], "TYPE-5 134..135"),
  ("a target at a measure", offsetBody [setAt (rd "b" offA [.referent, .field "len"]) (lit "1" "u8" (cat 128 129))], ""),
  ("a target at an element", offsetBody [setAt (bAt (rd "p64" inA [.referent])) (lit "1" "u8" (cat 128 129))], "")]

-- A generic numeric literal needs a parameter with a numeric bound [FORM-5, FN-2],
-- and its suffix is resolved as a type name is [TYPE-5, TYPE-6]; the same literals in a `let` are the control.
private def hasReport (all one : String) : String := if (all.splitOn one).length > 1 then "true" else all
private def generic (T : String) (s : Site := offA) : AtomW := .lit "0" (tyN T) s
#eval agree [
  ("let y = 0_I", offsetBody [boundTo (generic "I")], ""),
  ("let y = 0_T", offsetBody [boundTo (generic "T")], "FN-2 123..124"),
  ("a[0_I]", under "a" (generic "I"), "OP-4 123..124"),
  ("a[0_T] reports FN-2", hasReport (under "a" (generic "T")) "FN-2 123..124", "true"),
  ("a[b^[0_T]] reports FN-2", hasReport (under "a" (bAt (generic "T" inA))) "FN-2 134..135", "true"),
  ("a target a[0_T]", hasReport (offsetBody [setAt (generic "T") (lit "1" "u8" (cat 128 129))]) "FN-2 123..124", "true"),
  ("a range's bound 0_T", hasReport (offsetBody [boundTo (ofPlace "a" [.range (word 0 inA) (generic "T")])]) "FN-2 123..124", "true"),
  ("a destructured e[0_T]", hasReport (offsetBody [stmt (.letDestr (here "Two") [] [] true
    (place "e" (cat 120 127) [.index (generic "T")]) false) (cat 118 142)]) "FN-2 123..124", "true")]
#eval agree [
  ("let y = 0_Nope reports TYPE-5", hasReport (offsetBody [boundTo (generic "Nope")]) "TYPE-5 123..124", "true"),
  ("a[0_Nope] reports TYPE-5", hasReport (under "a" (generic "Nope")) "TYPE-5 123..124", "true")]

-- The same literal is judged in every statement form that writes a place, and at
-- any depth, as often as in a `let`: once for a missing bound, and for an
-- undeclared suffix as the `let` beside it is. Each row counts the reports at
-- the literal; the reports elsewhere are not compared.
private def timesReported (all one : String) : String := toString ((all.splitOn one).length - 1)
private def aAt (i : AtomW) (s : Site := cat 120 127) : AtomW := rd "a" s [.referent, .index i]
private def writtenIn (i : AtomW) : List (String × StmtW) := [
  ("a let", stmt (.letE "y" (.atom (aAt i))) (cat 118 142)),
  ("an operand", stmt (.letE "y" (.infix "+" (lit "1" "u8" (cat 128 129)) (aAt i) (cat 120 141))) (cat 118 142)),
  ("an assigned value", stmt (.assign (place "n64" (cat 119 120)) (.atom (aAt i)) true) (cat 118 142)),
  ("a loop's endpoint", stmt (.forLoop none "i" (word 0 (cat 119 120)) (aAt i) 0) (cat 118 142)),
  ("a scrutinee", stmt (.matchS (.atom (aAt i)) []) (cat 118 142)),
  ("a condition", stmt (.ifS (.atom (aAt i)) 0 1) (cat 118 142)),
  ("a returned value", stmt (.ret [.atom (aAt i)]) (cat 118 142)),
  ("a call's argument", stmt (.call { callee := here "f", args := [("a", aAt i)], site := cat 119 141 }) (cat 118 142)),
  ("a moved place", stmt (.letE "y" (.atom (.move (place "e" (cat 120 127) [.index i])))) (cat 118 142))]
#eval agree ((writtenIn (generic "T")).map fun (name, s) =>
  (name ++ ", 0_T", timesReported (offsetBody [s]) "FN-2 123..124", "1"))
#eval agree ((writtenIn (bAt (generic "T" inA))).map fun (name, s) =>
  (name ++ ", 0_T one deeper", timesReported (offsetBody [s]) "FN-2 134..135", "1"))
#eval agree ((writtenIn (bAt (generic "Nope" inA))).map fun (name, s) =>
  (name ++ ", 0_Nope one deeper", timesReported (offsetBody [s]) "TYPE-5 134..135",
    timesReported (offsetBody [boundTo (generic "Nope" inA)]) "TYPE-5 134..135"))
-- The controls: a bound parameter's literal is refused by OP-4 alone, and a
-- `u64` literal in the same places by nothing at the literal.
#eval agree ((writtenIn (bAt (generic "I" inA))).map fun (name, s) =>
  (name ++ ", 0_I one deeper", timesReported (offsetBody [s]) "FN-2 134..135" ++ timesReported (offsetBody [s]) "OP-4 134..135", "01"))
#eval agree ((writtenIn (bAt (word 1 inA))).map fun (name, s) =>
  (name ++ ", 1_u64 one deeper", timesReported (offsetBody [s]) "134..135", "0"))
#eval agree [
  ("a key's bound 0_T", timesReported (under "m" (.borrow (place "key" offA [.referent, .range (generic "T" inA) (word 2 inB)]))) "FN-2 134..135", "1"),
  ("a target's inner range bound", timesReported (offsetBody [setAt (rd "b" offA [.referent, .range (word 0 inA) (generic "T" inB),
    .index (word 0 deepA)]) (lit "1" "u8" (cat 128 129))]) "FN-2 136..137", "1"),
  ("&m[move kr^], through a reference", under "m" (.move (place "kr" offA [.referent])), "OP-4 123..124")]

-- A private field read in an offset is reached from its own module alone [MOD-5].
private def privateOffset (nested : Bool) (field : String) : String :=
  let at_ (a b : Nat) : Site := ⟨dataIface, a, b⟩
  let fields : List FieldView := [{ name := "shown", ty := tyP "u64", isPublic := true, site := at_ 45 50 },
    { name := "hidden", ty := tyP "u64", site := at_ 51 56 }]
  let types : List ItemView := [.decl { kind := .struct, name := "Item", isPublic := true, site := at_ 40 44, fields }]
  let read (s : Site) : AtomW := rd "x" s [.referent, .field field]
  let f := unitDecl "f" [] 100 [boundTo (if nested then ofPlace "b" [.index (bAt (read inA))] else ofPlace "b" [.index (read inA)])]
    [{ name := "x", kind := "&", ty := tyN "Item" }, { name := "b", kind := "&", ty := tyN "Array" [tyP "u64", cTerm (.num 4)] }]
  let user : FileId := ([], "main.wf")
  let p := moduleProgram [[], ["data"]] [user, rootIface, graphFile, dataIface] (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := types }),
     (user, { items := caseAliases (cat 0 1) (cat 1 2) ++ [pathAlias "Item" true ["data", "Item"] user 2 3, .decl f, mainWith []] }),
     (rootIface, rootInterface rootIface)]
  " ".intercalate ((reports p rootMod).map placed)
#eval agree ([false, true].flatMap fun nested => [
  (s!"a public field, nested {nested}", privateOffset nested "shown", ""),
  (s!"a private field, nested {nested}", privateOffset nested "hidden", "MOD-5 134..135")])

end Kernel.Modules.Fixtures.TypeAgreementTesting
