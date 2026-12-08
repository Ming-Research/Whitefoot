import Fixtures.Modules

/-!
# Probes of chapter 6's rules on conformance cases

Each probe is a single-record conformance case transcribed by hand into the
record view (`Whitefoot/Modules/View.lean`): its declarations and its
functions' statements, with the span of the source text each writes as its
site. Nothing that typing gives is written: chapter 6 derives it, and the
verdict is part L13's `check` with chapter 6's judgments (`runProbe`). A
`#guard` checks that each probe gets its expected verdict, and section C of
`lake exe runs` checks each expectation against the manifest as the draft's
rule maps read it.

The sample follows the owner's choice for part L3 (#764): a probe for each
rejecting condition of chapter 6's rules that a case rejects for, and
accepting cases beside them. `notProbed` lists the conditions no case
rejects for.
-/

namespace Kernel.Modules.Fixtures

open Kernel.Modules

/-! ## Building transcriptions -/

/-- A bundle case's record. -/
def caseFile (id : String) : FileId := ([], id ++ ".wf")

/-- A written primitive type, and a written type name with its arguments. -/
def tyP (kw : String) : TyW := [.prim kw]
def tyN (n : String) (args : List TyW := []) : TyW := .name (here n) args.length :: args.flatten

/-- A literal with its suffix keyword, none for the unit literal. -/
def lit (text sfx : String) (s : Site) : AtomW := .lit text (if sfx.isEmpty then [] else [.prim sfx]) s

def place (x : String) (s : Site) (steps : List PStep := []) : PlaceW := { base := x, steps, site := s }
def rd (x : String) (s : Site) (steps : List PStep := []) : AtomW := .read (place x s steps)
def mv (x : String) (s : Site) (steps : List PStep := []) : AtomW := .move (place x s steps)

def callW (q : Path) (s : Site) (args : List (String × AtomW) := []) (targs : List TyW := [])
    (member : Option String := none) : CallW :=
  { callee := q, member, targs, args, site := s }

def stmt (k : StmtKind) (s : Site) (scope : List Nat := []) : StmtW := { scope, kind := k, site := s }

/-- `return exit_status(code: c_u8);`, the callee spelled `q`. -/
def exitWith (c : String) (s : Site) (scope : List Nat := []) (q : Path := here "exit_status") : StmtW :=
  stmt (.ret [.call (callW q s [("code", lit c "u8" s)])]) s scope

/-- `return std::process::exit_status(code: c_u8);`. -/
def stdExitWith (c : String) (s : Site) (scope : List Nat := []) : StmtW :=
  exitWith c s scope (stdP ["process", "exit_status"])

/-- The two aliases most cases open with. -/
def caseAliases (a b : Site) : List ItemView :=
  [.aliasItem { name := "ExitStatus", upper := true, path := stdP ["process", "ExitStatus"], site := a },
   .aliasItem { name := "exit_status", upper := false, path := stdP ["process", "exit_status"], site := b }]

/-- `fn main() -> status: std::process::ExitStatus pure`. -/
def stdMainSig : Sig :=
  { results := [{ name := "status", ty := [.name (stdP ["process", "ExitStatus"]) 0] }], row := [.lit "pure"] }

def fnView (name : String) (header : Sig) (stmts : List StmtW) (s : Site) : DeclView :=
  { kind := .func, name, body := true, header, stmts, site := s }

def mainView (stmts : List StmtW) (s : Site) (header : Sig := mainSig) : DeclView := fnView "main" header stmts s

def caseProbe (id : String) (kind : ProbeKind) (rule : Option String) (items : List ItemView) : Probe :=
  { id, kind, rule, program := some (bundleProgram (caseFile id) { items }) }

def rejects (id rule : String) (items : List ItemView) : Probe := caseProbe id .reject (some rule) items
def accepts (id : String) (items : List ItemView) : Probe := caseProbe id .accept none items

/-! ## TYPE-6 -/

-- tests/conformance/cases/type6-neg-shadow.wf
def type6Shadow : Probe :=
  let f := caseFile "type6-neg-shadow"
  rejects "type6-neg-shadow" "TYPE-6" (caseAliases ⟨f, 0, 44⟩
      ⟨f, 45, 91⟩ ++
    [.decl (mainView
      [stmt (.letE "a" (.atom (lit "1" "i32" ⟨f, 209, 214⟩))) ⟨f, 201, 215⟩,
       stmt (.letE "a" (.atom (lit "2" "i32" ⟨f, 226, 231⟩))) ⟨f, 218, 232⟩,
       exitWith "0" ⟨f, 235, 266⟩] ⟨f, 93, 129⟩)])

-- tests/conformance/cases/type6-neg-dup-variant.wf
def type6DupVariant : Probe :=
  let f := caseFile "type6-neg-dup-variant"
  rejects "type6-neg-dup-variant" "TYPE-6"
    [.decl { kind := .enum, name := "A", variants := ["Dup", "Dup"], site := ⟨f, 0, 6⟩ }]

-- tests/conformance/cases/type6-neg-local-beside-const.wf
def type6LocalBesideConst : Probe :=
  let f := caseFile "type6-neg-local-beside-const"
  rejects "type6-neg-local-beside-const" "TYPE-6" (caseAliases ⟨f, 0, 44⟩
      ⟨f, 45, 91⟩ ++
    [.decl { kind := .constDecl, name := "width", constTy := tyP "u32", cvalue := [.num 8 "u32"],
             site := ⟨f, 93, 118⟩ },
     .decl (mainView
      [stmt (.letE "width" (.atom (lit "4" "u32" ⟨f, 347, 352⟩))) ⟨f, 335, 353⟩,
       exitWith "0" ⟨f, 356, 387⟩] ⟨f, 120, 156⟩)])

-- tests/conformance/cases/continue-neg-outside-loop.wf
def continueOutsideLoop : Probe :=
  let f := caseFile "continue-neg-outside-loop"
  rejects "continue-neg-outside-loop" "TYPE-6"
    [.decl (mainView
      [stmt (.cont none) ⟨f, 97, 106⟩,
       stdExitWith "0" ⟨f, 109, 154⟩]
      ⟨f, 0, 50⟩ stdMainSig)]

-- tests/conformance/cases/continue-neg-unknown-label.wf
def continueUnknownLabel : Probe :=
  let f := caseFile "continue-neg-unknown-label"
  rejects "continue-neg-unknown-label" "TYPE-6"
    [.decl (mainView
      [stmt (.loop none 0) ⟨f, 97, 103⟩,
       stmt (.cont (some "missing")) ⟨f, 108, 126⟩ [0]]
      ⟨f, 0, 50⟩ stdMainSig)]

-- tests/conformance/cases/continue-neg-non-enclosing-label.wf
def continueNonEnclosing : Probe :=
  let f := caseFile "continue-neg-non-enclosing-label"
  rejects "continue-neg-non-enclosing-label" "TYPE-6"
    [.decl (mainView
      [stmt (.loop (some "ended") 0) ⟨f, 97, 110⟩,
       stmt (.brk none) ⟨f, 115, 121⟩ [0],
       stmt (.loop none 1) ⟨f, 128, 134⟩,
       stmt (.cont (some "ended")) ⟨f, 139, 155⟩ [1]]
      ⟨f, 0, 50⟩ stdMainSig)]

-- tests/conformance/cases/x-typ-match-foreign-variant.wf
def matchForeignVariant : Probe :=
  let f := caseFile "x-typ-match-foreign-variant"
  rejects "x-typ-match-foreign-variant" "TYPE-6" (caseAliases ⟨f, 0, 44⟩
      ⟨f, 45, 91⟩ ++
    [.decl { kind := .enum, name := "Signal", variants := ["Ready", "Busy"], site := ⟨f, 93, 104⟩ },
     .decl (mainView
      [stmt (.letE "s" (.call (callW (here "Signal") ⟨f, 323, 338⟩ (member := some "Ready"))))
         ⟨f, 315, 339⟩,
       stmt (.matchS (.atom (rd "s" ⟨f, 342, 349⟩)) [
         { head := .variant "Some" [("value", "v")] false, inner := 0, site := ⟨f, 356, 375⟩ },
         { head := .variant "Busy" [] false, inner := 1, site := ⟨f, 386, 397⟩ }]) ⟨f, 342, 351⟩,
       exitWith "0" ⟨f, 410, 441⟩] ⟨f, 131, 167⟩)])

/-! ## TYPE-2 -/

-- tests/conformance/cases/type2-neg-box-constructor-call.wf
def boxConstructorCall : Probe :=
  let f := caseFile "type2-neg-box-constructor-call"
  rejects "type2-neg-box-constructor-call" "TYPE-2" (caseAliases ⟨f, 0, 44⟩
      ⟨f, 45, 91⟩ ++
    [.decl (mainView
      [stmt (.letE "b" (.call (callW (here "Box") ⟨f, 526, 550⟩ [("inner", lit "7" "u64" ⟨f, 544, 549⟩)]
         [tyP "u64"]))) ⟨f, 518, 551⟩,
       stmt (.letE "v" (.atom (rd "b" ⟨f, 562, 569⟩ [.field "inner"]))) ⟨f, 554, 570⟩,
       stmt (.ifS (.infix "==" (rd "v" ⟨f, 576, 586⟩) (lit "7" "u64" ⟨f, 581, 586⟩) ⟨f, 576, 586⟩) 0 1)
         ⟨f, 573, 588⟩,
       exitWith "1" ⟨f, 604, 635⟩ [1],
       exitWith "0" ⟨f, 642, 673⟩] ⟨f, 93, 129⟩)])

-- tests/conformance/cases/type2-neg-box-destructuring-let.wf
def boxDestructuring : Probe :=
  let f := caseFile "type2-neg-box-destructuring-let"
  rejects "type2-neg-box-destructuring-let" "TYPE-2" (caseAliases ⟨f, 0, 44⟩
      ⟨f, 45, 91⟩ ++
    [.decl (mainView
      [stmt (.letE "b" (.call (callW (here "box_new") ⟨f, 602, 630⟩
         [("value", lit "7" "u64" ⟨f, 624, 629⟩)] [tyP "u64"]))) ⟨f, 594, 631⟩,
       stmt (.letDestr (here "Box") [] [("inner", "n")] false (place "b" ⟨f, 654, 660⟩) true)
         ⟨f, 634, 661⟩,
       stmt (.ifS (.infix "==" (rd "n" ⟨f, 667, 677⟩) (lit "7" "u64" ⟨f, 672, 677⟩) ⟨f, 667, 677⟩) 0 1)
         ⟨f, 664, 679⟩,
       exitWith "1" ⟨f, 695, 726⟩ [1],
       exitWith "0" ⟨f, 733, 764⟩] ⟨f, 93, 129⟩)])

/-! ## TYPE-5 -/

-- tests/conformance/cases/type5-neg-constructor-call-boundary-1.wf
def constructorCallBoundary : Probe :=
  let f := caseFile "type5-neg-constructor-call-boundary-1"
  rejects "type5-neg-constructor-call-boundary-1" "TYPE-5" (caseAliases
      ⟨f, 0, 44⟩ ⟨f, 45, 91⟩ ++
    [.decl { kind := .struct, name := "Empty", site := ⟨f, 93, 107⟩ },
     .decl (mainView
      [stmt (.letE "value" (.call (callW (here "Empty") ⟨f, 164, 178⟩ [] [tyP "u64"])))
         ⟨f, 152, 179⟩,
       exitWith "0" ⟨f, 182, 213⟩] ⟨f, 111, 147⟩)])

/-! ## TYPE-7 -/

-- tests/conformance/cases/type7-neg-deref-nonref.wf
def derefNonReference : Probe :=
  let f := caseFile "type7-neg-deref-nonref"
  rejects "type7-neg-deref-nonref" "TYPE-7" (caseAliases ⟨f, 0, 44⟩
      ⟨f, 45, 91⟩ ++
    [.decl (mainView
      [stmt (.letE "a" (.atom (lit "42" "i32" ⟨f, 381, 387⟩))) ⟨f, 373, 388⟩,
       stmt (.letE "v" (.atom (rd "a" ⟨f, 399, 401⟩ [.referent]))) ⟨f, 391, 402⟩,
       exitWith "0" ⟨f, 405, 436⟩] ⟨f, 93, 129⟩)])

/-! ## SET-1 -/

-- tests/conformance/cases/set1-neg-counted-binder-write.wf
def countedBinderWrite : Probe :=
  let f := caseFile "set1-neg-counted-binder-write"
  rejects "set1-neg-counted-binder-write" "SET-1" (caseAliases ⟨f, 0, 44⟩
      ⟨f, 45, 91⟩ ++
    [.decl (mainView
      [stmt (.forLoop (some "items") "i" (lit "0" "u64" ⟨f, 253, 258⟩) (lit "1" "u64" ⟨f, 260, 265⟩) 0)
         ⟨f, 236, 268⟩,
       stmt (.assign (place "i" ⟨f, 273, 278⟩) (.atom (lit "1" "u64" ⟨f, 281, 286⟩)) true) ⟨f, 273, 287⟩ [0],
       exitWith "0" ⟨f, 294, 325⟩] ⟨f, 93, 129⟩)])

/-! ## TYPE-10 -/

-- tests/conformance/cases/win2-neg-window-part-write-target.wf
def windowPartWrite : Probe :=
  let f := caseFile "win2-neg-window-part-write-target"
  rejects "win2-neg-window-part-write-target" "TYPE-10" (caseAliases
      ⟨f, 0, 44⟩ ⟨f, 45, 91⟩ ++
    [.decl (mainView
      [stmt (.letE "r" (.call (callW (here "slots_new") ⟨f, 335, 356⟩ []
         [tyP "u64", [.const { left := .num 4 }]]))) ⟨f, 327, 357⟩,
       stmt (.assign (place "r" ⟨f, 364, 370⟩ [.field "next"]) (.atom (lit "5" "u64" ⟨f, 373, 378⟩)) true)
         ⟨f, 360, 379⟩,
       stmt (.letE "n" (.atom (rd "r" ⟨f, 390, 395⟩ [.field "len"]))) ⟨f, 382, 396⟩,
       stmt (.ifS (.infix "==" (rd "n" ⟨f, 402, 412⟩) (lit "0" "u64" ⟨f, 407, 412⟩) ⟨f, 402, 412⟩) 0 1)
         ⟨f, 399, 414⟩,
       exitWith "1" ⟨f, 430, 461⟩ [1],
       exitWith "0" ⟨f, 468, 499⟩] ⟨f, 93, 129⟩)])

/-! ## CONST-1 -/

-- tests/conformance/cases/const1-neg-eval-overflow.wf
def constEvalOverflow : Probe :=
  let f := caseFile "const1-neg-eval-overflow"
  let twice : ConstW := { left := .name "n", op := some ("*", "", .num 2) }
  rejects "const1-neg-eval-overflow" "CONST-1" (caseAliases ⟨f, 0, 44⟩
      ⟨f, 45, 91⟩ ++
    [.decl (fnView "doubled"
      { generics := [{ name := "n", kind := "const", ty := tyP "u64" }],
        params := [{ name := "count", ty := tyP "u64" }],
        results := [{ name := "result", ty := tyN "Slots" [tyP "u64", [.const twice]] }], row := [.lit "pure"] }
      [stmt (.ret [.call (callW (here "slots_new") ⟨f, 246, 271⟩ [] [tyP "u64", [.const twice]])])
         ⟨f, 239, 272⟩]
      ⟨f, 93, 163⟩),
     .decl (mainView
      [stmt (.letE "cells" (.call (callW (here "doubled") ⟨f, 557, 601⟩
         [("count", lit "7" "u64" ⟨f, 595, 600⟩)] [[.const { left := .num 9223372036854775808 }]])))
         ⟨f, 545, 602⟩,
       exitWith "0" ⟨f, 605, 636⟩] ⟨f, 276, 312⟩)])

/-! ## Accepted cases -/

-- tests/conformance/cases/fn6-pos-recursion.wf
def recursion : Probe :=
  let f := caseFile "fn6-pos-recursion"
  accepts "fn6-pos-recursion" (caseAliases ⟨f, 0, 44⟩
      ⟨f, 45, 91⟩ ++
    [.decl (fnView "sumto"
      { params := [{ name := "n", ty := tyP "i32" }], results := [{ name := "result", ty := tyP "i32" }],
        row := [.lit "pure"] }
      [stmt (.ifS (.infix "<=" (rd "n" ⟨f, 335, 345⟩) (lit "0" "i32" ⟨f, 340, 345⟩) ⟨f, 335, 345⟩) 0 1)
         ⟨f, 332, 347⟩,
       stmt (.ret [.atom (lit "0" "i32" ⟨f, 359, 364⟩)]) ⟨f, 352, 365⟩ [0],
       stmt (.letE "m" (.infix "-" (rd "n" ⟨f, 389, 398⟩) (lit "1" "i32" ⟨f, 393, 398⟩) ⟨f, 389, 398⟩))
         ⟨f, 381, 399⟩ [1],
       stmt (.letE "r" (.call (callW (here "sumto") ⟨f, 412, 423⟩ [("n", rd "m" ⟨f, 412, 423⟩)])))
         ⟨f, 404, 424⟩ [1],
       stmt (.ret [.infix "+wrap" (rd "n" ⟨f, 436, 445⟩) (rd "r" ⟨f, 436, 445⟩) ⟨f, 436, 445⟩])
         ⟨f, 429, 446⟩ [1]]
      ⟨f, 93, 129⟩),
     .decl (mainView
      [stmt (.letE "s" (.call (callW (here "sumto") ⟨f, 503, 518⟩ [("n", lit "4" "i32" ⟨f, 512, 517⟩)])))
         ⟨f, 495, 519⟩,
       stmt (.ifS (.infix "==" (rd "s" ⟨f, 525, 536⟩) (lit "10" "i32" ⟨f, 530, 536⟩) ⟨f, 525, 536⟩) 0 1)
         ⟨f, 522, 538⟩,
       exitWith "201" ⟨f, 554, 587⟩ [1],
       exitWith "0" ⟨f, 594, 625⟩] ⟨f, 454, 490⟩)])

-- tests/conformance/cases/fn2-pos-eq-bound.wf
def eqBound : Probe :=
  let f := caseFile "fn2-pos-eq-bound"
  let pairAt (x : String) (a b : String) (s : Site) : StmtW :=
    stmt (.letE x (.call (callW (here "BoundPair") s [("x", lit a "u32" s), ("y", lit b "u32" s)]))) s
  let same (x : String) (t : TyW) (l r : AtomW) (s : Site) : StmtW :=
    stmt (.letE x (.call (callW (here "same") s [("left", l), ("right", r)] [t]))) s
  accepts "fn2-pos-eq-bound"
    [.decl { kind := .struct, name := "BoundPair", site := ⟨f, 0, 18⟩,
             fields := [{ name := "x", ty := tyP "u32", site := ⟨f, 21, 28⟩ },
                        { name := "y", ty := tyP "u32", site := ⟨f, 31, 38⟩ }] },
     .decl (fnView "same"
      { generics := [{ name := "T", bound := some "Eq" }],
        params := [{ name := "left", ty := tyN "T" }, { name := "right", ty := tyN "T" }],
        results := [{ name := "result", ty := tyN "Bool" }], row := [.lit "pure"] }
      [stmt (.ret [.infix "==" (rd "left" ⟨f, 108, 121⟩) (rd "right" ⟨f, 108, 121⟩) ⟨f, 108, 121⟩])
         ⟨f, 101, 122⟩]
      ⟨f, 42, 96⟩),
     .decl (mainView
      [pairAt "first" "7" "9" ⟨f, 181, 223⟩,
       pairAt "second" "7" "10" ⟨f, 226, 270⟩,
       same "equal" (tyN "BoundPair") (rd "first" ⟨f, 303, 328⟩)
         (rd "first" ⟨f, 303, 328⟩) ⟨f, 273, 330⟩,
       same "unequal" (tyN "BoundPair") (rd "first" ⟨f, 365, 391⟩)
         (rd "second" ⟨f, 365, 391⟩)
         ⟨f, 333, 393⟩,
       same "integers" (tyP "i32") (lit "-3" "i32" ⟨f, 423, 435⟩) (lit "-3" "i32" ⟨f, 437, 450⟩)
         ⟨f, 396, 452⟩,
       stmt (.ifS (.atom (rd "equal" ⟨f, 455, 463⟩)) 0 1) ⟨f, 455, 465⟩,
       stdExitWith "1" ⟨f, 481, 526⟩ [1],
       stmt (.ifS (.atom (rd "unequal" ⟨f, 533, 543⟩)) 2 3) ⟨f, 533, 545⟩,
       stdExitWith "2" ⟨f, 550, 595⟩ [2],
       stmt (.ifS (.atom (rd "integers" ⟨f, 602, 613⟩)) 4 5) ⟨f, 602, 615⟩,
       stdExitWith "3" ⟨f, 631, 676⟩ [5],
       stdExitWith "0" ⟨f, 683, 728⟩]
      ⟨f, 126, 176⟩ stdMainSig)]

/-! ## The probes -/

def chapter6Probes : List Probe :=
  [type6Shadow, type6DupVariant, type6LocalBesideConst, continueOutsideLoop, continueUnknownLabel,
   continueNonEnclosing, matchForeignVariant, boxConstructorCall, boxDestructuring, constructorCallBoundary,
   derefNonReference, countedBinderWrite, windowPartWrite, constEvalOverflow, recursion, eqBound]

#eval chapter6Probes.map fun p => (p.id, match p.program with
  | some prog => reprStr (runProbe prog)
  | none => "")

#guard chapter6Probes.all Probe.agrees

end Kernel.Modules.Fixtures
