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

/-- The uses of `std::process` that a case without the two aliases writes: the
result type of `fn main() -> status: std::process::ExitStatus pure` and the
callee of each `return std::process::exit_status(...);`. -/
def stdUses (items : List ItemView) : List Use :=
  items.flatMap fun
    | .decl d =>
      let use (dom : Domain) (name : String) (role : Role) (start : Nat) : Use :=
        let q := stdP ["process", name]
        { kind := .path dom q, role, site := { d.site with start, stop := start + q.text.length } }
      (if d.header.results == stdMainSig.results then [use .typeName "ExitStatus" .signature (d.site.start + 21)] else []) ++
        d.stmts.filterMap fun
          | { kind := .ret [.call c], .. } =>
            if c.callee == stdP ["process", "exit_status"] then some (use .callable "exit_status" .body c.site.start) else none
          | _ => none
    | _ => []

def caseProbe (id : String) (kind : ProbeKind) (rule : Option String) (items : List ItemView) : Probe :=
  { id, kind, rule, program := some (bundleProgram (caseFile id) { items, uses := stdUses items }) }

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
       exitWith "0" ⟨f, 235, 266⟩] ⟨f, 93, 268⟩)])

-- tests/conformance/cases/type6-neg-dup-variant.wf
def type6DupVariant : Probe :=
  let f := caseFile "type6-neg-dup-variant"
  rejects "type6-neg-dup-variant" "TYPE-6"
    [.decl { kind := .enum, name := "A", variants := ["Dup", "Dup"], site := ⟨f, 0, 28⟩ }]

-- tests/conformance/cases/type6-neg-local-beside-const.wf
def type6LocalBesideConst : Probe :=
  let f := caseFile "type6-neg-local-beside-const"
  rejects "type6-neg-local-beside-const" "TYPE-6" (caseAliases ⟨f, 0, 44⟩
      ⟨f, 45, 91⟩ ++
    [.decl { kind := .constDecl, name := "width", constTy := tyP "u32", cvalue := [.num 8 "u32"],
             site := ⟨f, 93, 118⟩ },
     .decl (mainView
      [stmt (.letE "width" (.atom (lit "4" "u32" ⟨f, 347, 352⟩))) ⟨f, 335, 353⟩,
       exitWith "0" ⟨f, 356, 387⟩] ⟨f, 120, 389⟩)])

-- tests/conformance/cases/continue-neg-outside-loop.wf
def continueOutsideLoop : Probe :=
  let f := caseFile "continue-neg-outside-loop"
  rejects "continue-neg-outside-loop" "TYPE-6"
    [.decl (mainView
      [stmt (.cont none) ⟨f, 97, 106⟩,
       stdExitWith "0" ⟨f, 109, 154⟩]
      ⟨f, 0, 156⟩ stdMainSig)]

-- tests/conformance/cases/continue-neg-unknown-label.wf
def continueUnknownLabel : Probe :=
  let f := caseFile "continue-neg-unknown-label"
  rejects "continue-neg-unknown-label" "TYPE-6"
    [.decl (mainView
      [stmt (.loop none 0) ⟨f, 97, 130⟩,
       stmt (.cont (some "missing")) ⟨f, 108, 126⟩ [0]]
      ⟨f, 0, 132⟩ stdMainSig)]

-- tests/conformance/cases/continue-neg-non-enclosing-label.wf
def continueNonEnclosing : Probe :=
  let f := caseFile "continue-neg-non-enclosing-label"
  rejects "continue-neg-non-enclosing-label" "TYPE-6"
    [.decl (mainView
      [stmt (.loop (some "ended") 0) ⟨f, 97, 125⟩,
       stmt (.brk none) ⟨f, 115, 121⟩ [0],
       stmt (.loop none 1) ⟨f, 128, 159⟩,
       stmt (.cont (some "ended")) ⟨f, 139, 155⟩ [1]]
      ⟨f, 0, 161⟩ stdMainSig)]

-- tests/conformance/cases/x-typ-match-foreign-variant.wf
def matchForeignVariant : Probe :=
  let f := caseFile "x-typ-match-foreign-variant"
  rejects "x-typ-match-foreign-variant" "TYPE-6" (caseAliases ⟨f, 0, 44⟩
      ⟨f, 45, 91⟩ ++
    [.decl { kind := .enum, name := "Signal", variants := ["Ready", "Busy"], site := ⟨f, 93, 129⟩ },
     .decl (mainView
      [stmt (.letE "s" (.call (callW (here "Signal") ⟨f, 323, 338⟩ (member := some "Ready"))))
         ⟨f, 315, 339⟩,
       stmt (.matchS (.atom (rd "s" ⟨f, 348, 349⟩)) [
         { head := .variant "Some" [("value", "v")] false, inner := 0, site := ⟨f, 356, 381⟩ },
         { head := .variant "Busy" [] false, inner := 1, site := ⟨f, 386, 403⟩ }]) ⟨f, 342, 407⟩,
       exitWith "0" ⟨f, 410, 441⟩] ⟨f, 131, 443⟩)])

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
       stmt (.ifS (.infix "==" (rd "v" ⟨f, 576, 577⟩) (lit "7" "u64" ⟨f, 581, 586⟩) ⟨f, 576, 586⟩) 0 1)
         ⟨f, 573, 639⟩,
       exitWith "1" ⟨f, 604, 635⟩ [1],
       exitWith "0" ⟨f, 642, 673⟩] ⟨f, 93, 675⟩)])

-- tests/conformance/cases/type2-neg-box-destructuring-let.wf
def boxDestructuring : Probe :=
  let f := caseFile "type2-neg-box-destructuring-let"
  rejects "type2-neg-box-destructuring-let" "TYPE-2" (caseAliases ⟨f, 0, 44⟩
      ⟨f, 45, 91⟩ ++
    [.decl (mainView
      [stmt (.letE "b" (.call (callW (here "box_new") ⟨f, 602, 630⟩
         [("value", lit "7" "u64" ⟨f, 624, 629⟩)] [tyP "u64"]))) ⟨f, 594, 631⟩,
       stmt (.letDestr (here "Box") [] [("inner", "n")] false (place "b" ⟨f, 659, 660⟩) true)
         ⟨f, 634, 661⟩,
       stmt (.ifS (.infix "==" (rd "n" ⟨f, 667, 668⟩) (lit "7" "u64" ⟨f, 672, 677⟩) ⟨f, 667, 677⟩) 0 1)
         ⟨f, 664, 730⟩,
       exitWith "1" ⟨f, 695, 726⟩ [1],
       exitWith "0" ⟨f, 733, 764⟩] ⟨f, 93, 766⟩)])

/-! ## TYPE-5 -/

-- tests/conformance/cases/type5-neg-constructor-call-boundary-1.wf
def constructorCallBoundary : Probe :=
  let f := caseFile "type5-neg-constructor-call-boundary-1"
  rejects "type5-neg-constructor-call-boundary-1" "TYPE-5" (caseAliases
      ⟨f, 0, 44⟩ ⟨f, 45, 91⟩ ++
    [.decl { kind := .struct, name := "Empty", site := ⟨f, 93, 109⟩ },
     .decl (mainView
      [stmt (.letE "value" (.call (callW (here "Empty") ⟨f, 164, 178⟩ [] [tyP "u64"])))
         ⟨f, 152, 179⟩,
       exitWith "0" ⟨f, 182, 213⟩] ⟨f, 111, 215⟩)])

/-! ## TYPE-7 -/

-- tests/conformance/cases/type7-neg-deref-nonref.wf
def derefNonReference : Probe :=
  let f := caseFile "type7-neg-deref-nonref"
  rejects "type7-neg-deref-nonref" "TYPE-7" (caseAliases ⟨f, 0, 44⟩
      ⟨f, 45, 91⟩ ++
    [.decl (mainView
      [stmt (.letE "a" (.atom (lit "42" "i32" ⟨f, 381, 387⟩))) ⟨f, 373, 388⟩,
       stmt (.letE "v" (.atom (rd "a" ⟨f, 399, 401⟩ [.referent]))) ⟨f, 391, 402⟩,
       exitWith "0" ⟨f, 405, 436⟩] ⟨f, 93, 438⟩)])

/-! ## SET-1 -/

-- tests/conformance/cases/set1-neg-counted-binder-write.wf
def countedBinderWrite : Probe :=
  let f := caseFile "set1-neg-counted-binder-write"
  rejects "set1-neg-counted-binder-write" "SET-1" (caseAliases ⟨f, 0, 44⟩
      ⟨f, 45, 91⟩ ++
    [.decl (mainView
      [stmt (.forLoop (some "items") "i" (lit "0" "u64" ⟨f, 253, 258⟩) (lit "1" "u64" ⟨f, 260, 265⟩) 0)
         ⟨f, 236, 291⟩,
       stmt (.assign (place "i" ⟨f, 277, 278⟩) (.atom (lit "1" "u64" ⟨f, 281, 286⟩)) true) ⟨f, 273, 287⟩ [0],
       exitWith "0" ⟨f, 294, 325⟩] ⟨f, 93, 327⟩)])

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
       stmt (.ifS (.infix "==" (rd "n" ⟨f, 402, 403⟩) (lit "0" "u64" ⟨f, 407, 412⟩) ⟨f, 402, 412⟩) 0 1)
         ⟨f, 399, 465⟩,
       exitWith "1" ⟨f, 430, 461⟩ [1],
       exitWith "0" ⟨f, 468, 499⟩] ⟨f, 93, 501⟩)])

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
      ⟨f, 93, 274⟩),
     .decl (mainView
      [stmt (.letE "cells" (.call (callW (here "doubled") ⟨f, 557, 601⟩
         [("count", lit "7" "u64" ⟨f, 595, 600⟩)] [[.const { left := .num 9223372036854775808 }]])))
         ⟨f, 545, 602⟩,
       exitWith "0" ⟨f, 605, 636⟩] ⟨f, 276, 638⟩)])

-- tests/conformance/cases/share1-neg-frozen-write-inner.wf
def frozenWriteInner : Probe :=
  let f := caseFile "share1-neg-frozen-write-inner"
  rejects "share1-neg-frozen-write-inner" "TYPE-2"
    [.decl (fnView "denied" { results := [{ name := "result", ty := tyP "unit" }], row := [.lit "pure"] }
      [stmt (.letE "observed" (.call (callW (here "frozen_new") ⟨f, 52, 81⟩
         [("value", lit "7" "u8" ⟨f, 76, 80⟩)] [tyP "u8"]))) ⟨f, 37, 82⟩,
       stmt (.assign (place "observed" ⟨f, 89, 103⟩ [.field "inner"]) (.atom (lit "1" "u8" ⟨f, 106, 110⟩)) true)
         ⟨f, 85, 111⟩,
       stmt (.ret [.atom (lit "unit" "" ⟨f, 121, 125⟩)]) ⟨f, 114, 126⟩]
      ⟨f, 0, 128⟩)]

/-! ## TYPE-5 -/

-- tests/conformance/cases/liv2-neg-a-projected-set-target-declares-nothing.wf
def setTargetDeclaresNothing : Probe :=
  let f := caseFile "liv2-neg-a-projected-set-target-declares-nothing"
  rejects "liv2-neg-a-projected-set-target-declares-nothing" "TYPE-5" (caseAliases
      ⟨f, 0, 44⟩ ⟨f, 45, 91⟩ ++
    [.decl { kind := .struct, name := "Frame", site := ⟨f, 93, 123⟩,
             fields := [{ name := "count", ty := tyP "u64", site := ⟨f, 110, 121⟩ }] },
     .decl (mainView
      [stmt (.assign (place "absent" ⟨f, 395, 407⟩ [.field "count"]) (.atom (lit "4" "u64" ⟨f, 410, 415⟩)) true)
         ⟨f, 391, 416⟩,
       exitWith "0" ⟨f, 419, 450⟩] ⟨f, 125, 452⟩)])

-- tests/conformance/cases/type5-neg-body-payload-on-array.wf
def payloadOnArray : Probe :=
  let f := caseFile "type5-neg-body-payload-on-array"
  rejects "type5-neg-body-payload-on-array" "TYPE-5"
    [.decl (fnView "wrong_array"
      { params := [{ name := "cell", kind := "&", ty := tyN "Array" [tyP "u64", [.const { left := .num 1 }]] }],
        results := [{ name := "result", ty := tyP "u64" }], row := [.lit "reads", .binder "cell"] }
      [stmt (.letE "direct" (.atom (rd "cell" ⟨f, 189, 203⟩ [.referent, .payload "Some" "len"])))
         ⟨f, 176, 204⟩,
       stmt (.ret [.atom (rd "direct" ⟨f, 214, 220⟩)]) ⟨f, 207, 221⟩]
      ⟨f, 0, 223⟩),
     .decl (mainView [stdExitWith "0" ⟨f, 280, 325⟩]
      ⟨f, 225, 327⟩ stdMainSig)]

-- tests/conformance/cases/type5-neg-arg-mismatch.wf
def argMismatch : Probe :=
  let f := caseFile "type5-neg-arg-mismatch"
  rejects "type5-neg-arg-mismatch" "TYPE-5" (caseAliases ⟨f, 0, 44⟩
      ⟨f, 45, 91⟩ ++
    [.decl (fnView "takes_i32"
      { params := [{ name := "x", ty := tyP "i32" }], results := [{ name := "function_result", ty := tyP "unit" }],
        row := [.lit "pure"] }
      [stmt (.ret [.atom (lit "unit" "" ⟨f, 155, 159⟩)]) ⟨f, 148, 160⟩]
      ⟨f, 93, 162⟩),
     .decl (mainView
      [stmt (.letE "u" (.atom (lit "unit" "" ⟨f, 301, 305⟩))) ⟨f, 293, 306⟩,
       stmt (.letE "r" (.call (callW (here "takes_i32") ⟨f, 317, 332⟩ [("x", rd "u" ⟨f, 330, 331⟩)])))
         ⟨f, 309, 333⟩,
       exitWith "0" ⟨f, 336, 367⟩] ⟨f, 164, 369⟩)])

-- tests/conformance/cases/type5-neg-constructor-call-boundary-6.wf
def constructionStatement : Probe :=
  let f := caseFile "type5-neg-constructor-call-boundary-6"
  rejects "type5-neg-constructor-call-boundary-6" "TYPE-5" (caseAliases
      ⟨f, 0, 44⟩ ⟨f, 45, 91⟩ ++
    [.decl { kind := .struct, name := "Empty", site := ⟨f, 93, 109⟩ },
     .decl (mainView
      [stmt (.call (callW (here "Empty") ⟨f, 152, 159⟩)) ⟨f, 152, 160⟩,
       exitWith "0" ⟨f, 163, 194⟩] ⟨f, 111, 196⟩)])

/-! ## TYPE-6, the prelude -/

-- tests/conformance/cases/prov1-neg-a-source-nominal-collides-with-a-container.wf
def nominalBesidePrelude : Probe :=
  let f := caseFile "prov1-neg-a-source-nominal-collides-with-a-container"
  rejects "prov1-neg-a-source-nominal-collides-with-a-container" "TYPE-6" (caseAliases
      ⟨f, 0, 44⟩ ⟨f, 45, 91⟩ ++
    [.decl { kind := .struct, name := "Slots", site := ⟨f, 93, 119⟩,
             fields := [{ name := "x", ty := tyP "u64", site := ⟨f, 110, 117⟩ }] },
     .decl (mainView [exitWith "0" ⟨f, 244, 275⟩] ⟨f, 121, 277⟩)])

/-! ## TYPE-7 -/

-- tests/conformance/cases/type7-neg-implicit-read.wf
def implicitRead : Probe :=
  let f := caseFile "type7-neg-implicit-read"
  rejects "type7-neg-implicit-read" "TYPE-7" (caseAliases ⟨f, 0, 44⟩
      ⟨f, 45, 91⟩ ++
    [.decl (fnView "takes"
      { params := [{ name := "value", ty := tyP "i32" }],
        results := [{ name := "function_result", ty := tyP "unit" }], row := [.lit "pure"] }
      [stmt (.ret [.atom (lit "unit" "" ⟨f, 155, 159⟩)]) ⟨f, 148, 160⟩]
      ⟨f, 93, 162⟩),
     .decl (mainView
      [stmt (.letE "a" (.atom (lit "1" "i32" ⟨f, 476, 481⟩))) ⟨f, 468, 482⟩,
       stmt (.letE "p" (.atom (.borrow (place "a" ⟨f, 494, 495⟩)))) ⟨f, 485, 496⟩,
       stmt (.call (callW (here "takes") ⟨f, 499, 514⟩ [("value", rd "p" ⟨f, 512, 513⟩)])) ⟨f, 499, 515⟩,
       exitWith "0" ⟨f, 518, 549⟩] ⟨f, 164, 551⟩)])

-- tests/conformance/cases/type7-neg-range-referent-value.wf
def runReferentValue : Probe :=
  let f := caseFile "type7-neg-range-referent-value"
  rejects "type7-neg-range-referent-value" "TYPE-7"
    [.decl (fnView "probe"
      { params := [{ name := "r", kind := "&", ty := [.run, .prim "u64"] }],
        results := [{ name := "result", ty := tyP "unit" }], row := [.lit "reads", .binder "r"] }
      [stmt (.letE "x" (.atom (rd "r" ⟨f, 57, 59⟩ [.referent]))) ⟨f, 49, 60⟩,
       stmt (.ret [.atom (lit "unit" "" ⟨f, 70, 74⟩)]) ⟨f, 63, 75⟩]
      ⟨f, 0, 77⟩),
     .decl (mainView [stdExitWith "0" ⟨f, 134, 179⟩]
      ⟨f, 79, 181⟩ stdMainSig)]

/-! ## TYPE-8 -/

-- tests/conformance/cases/type8-neg-paged-run-field.wf
def pagedRunField : Probe :=
  let f := caseFile "type8-neg-paged-run-field"
  rejects "type8-neg-paged-run-field" "TYPE-8"
    [.decl { kind := .struct, name := "Stored", site := ⟨f, 0, 34⟩,
             fields := [{ name := "run", ty := tyN "Run" [tyP "u64"], site := ⟨f, 18, 32⟩ }] },
     .decl (mainView [stdExitWith "0" ⟨f, 91, 136⟩]
      ⟨f, 36, 138⟩ stdMainSig)]

-- tests/conformance/cases/type8-neg-paged-run-type-argument.wf
def pagedRunTypeArgument : Probe :=
  let f := caseFile "type8-neg-paged-run-type-argument"
  { rejects "type8-neg-paged-run-type-argument" "TYPE-8"
      [.decl (fnView "inspect"
        { generics := [{ name := "T" }], results := [{ name := "result", ty := tyP "unit" }], row := [.lit "pure"] }
        [stmt (.ret [.atom (lit "unit" "" ⟨f, 48, 52⟩)]) ⟨f, 41, 53⟩] ⟨f, 0, 55⟩),
       .decl (mainView
        [stmt (.call (callW (here "inspect") ⟨f, 112, 133⟩ [] [tyN "Run" [tyP "u64"]])) ⟨f, 112, 134⟩,
         stdExitWith "0" ⟨f, 137, 182⟩]
        ⟨f, 57, 184⟩ stdMainSig)] with
    payload := some ["Run<u64>", "type argument"] }

/-! ## SET-1, a reference that does not write -/

-- tests/conformance/cases/x-borrow-write-through-shared-borrow.wf
def writeThroughReading : Probe :=
  let f := caseFile "x-borrow-write-through-shared-borrow"
  rejects "x-borrow-write-through-shared-borrow" "SET-1" (caseAliases
      ⟨f, 0, 44⟩ ⟨f, 45, 91⟩ ++
    [.decl (fnView "store"
      { params := [{ name := "cell", kind := "&", ty := tyN "Box" [tyP "i32"] }],
        results := [{ name := "function_result", ty := tyP "unit" }], row := [.lit "reads", .binder "cell"] }
      [stmt (.assign (place "cell" ⟨f, 243, 254⟩ [.referent, .field "inner"]) (.atom (lit "9" "i32" ⟨f, 257, 262⟩)) true)
         ⟨f, 239, 263⟩,
       stmt (.ret [.atom (lit "unit" "" ⟨f, 273, 277⟩)]) ⟨f, 266, 278⟩]
      ⟨f, 93, 280⟩),
     .decl (mainView
      [stmt (.letE "a" (.call (callW (here "box_new") ⟨f, 634, 662⟩
         [("value", lit "1" "i32" ⟨f, 656, 661⟩)] [tyP "i32"]))) ⟨f, 626, 663⟩,
       stmt (.call (callW (here "store") ⟨f, 666, 681⟩ [("cell", .borrow (place "a" ⟨f, 679, 680⟩))])) ⟨f, 666, 682⟩,
       exitWith "0" ⟨f, 685, 716⟩] ⟨f, 282, 718⟩)])

/-! ## CONST-1, a mode word and a name's type -/

-- tests/conformance/cases/const1-neg-runtime-arithmetic-mode.wf
def constModeWord : Probe :=
  let f := caseFile "const1-neg-runtime-arithmetic-mode"
  let twice : ConstW := { left := .name "n", op := some ("*", "wrap", .num 2) }
  rejects "const1-neg-runtime-arithmetic-mode" "CONST-1" (caseAliases
      ⟨f, 0, 44⟩ ⟨f, 45, 91⟩ ++
    [.decl (fnView "doubled"
      { generics := [{ name := "n", kind := "const", ty := tyP "u64" }],
        params := [{ name := "count", ty := tyP "u64" }],
        results := [{ name := "result", ty := tyN "Slots" [tyP "u64", [.const twice]] }], row := [.lit "pure"] }
      [stmt (.ret [.call (callW (here "slots_new") ⟨f, 257, 286⟩ [] [tyP "u64", [.const twice]])])
         ⟨f, 250, 287⟩]
      ⟨f, 93, 289⟩),
     .decl (mainView
      [stmt (.letE "cells" (.call (callW (here "doubled") ⟨f, 626, 652⟩
         [("count", lit "7" "u64" ⟨f, 646, 651⟩)] [[.const { left := .num 3 }]])))
         ⟨f, 614, 653⟩,
       exitWith "0" ⟨f, 656, 687⟩] ⟨f, 291, 689⟩)])

-- tests/conformance/cases/const1-neg-noninteger.wf
def constNonInteger : Probe :=
  let f := caseFile "const1-neg-noninteger"
  rejects "const1-neg-noninteger" "CONST-1" (caseAliases ⟨f, 0, 44⟩
      ⟨f, 45, 91⟩ ++
    [.decl { kind := .constDecl, name := "name", constTy := tyP "unit", cvalue := [.unitLit],
             site := ⟨f, 93, 117⟩ },
     .decl (mainView
      [stmt (.letE "xs" (.call (callW (here "slots_new") ⟨f, 320, 344⟩ []
         [tyP "i32", [.const { left := .name "name" }]]))) ⟨f, 311, 345⟩,
       exitWith "0" ⟨f, 348, 379⟩] ⟨f, 119, 381⟩)])

/-! ## FN-2 -/

-- tests/conformance/cases/fn2-neg-trailing-type-argument.wf
def trailingTypeArgument : Probe :=
  let f := caseFile "fn2-neg-trailing-type-argument"
  rejects "fn2-neg-trailing-type-argument" "FN-2" (caseAliases ⟨f, 0, 44⟩
      ⟨f, 45, 91⟩ ++
    [.decl (fnView "generic"
      { generics := [{ name := "T", bound := some "Int" }], params := [{ name := "value", ty := tyN "T" }],
        results := [{ name := "result", ty := tyN "T" }], row := [.lit "pure"],
        clauses := [.ensures [.binder "result", .lit "==", .binder "result"]] }
      [stmt (.ret [.atom (rd "value" ⟨f, 192, 197⟩)]) ⟨f, 185, 198⟩]
      ⟨f, 93, 200⟩),
     .decl (mainView
      [stmt (.letE "bad" (.call (callW (here "generic") ⟨f, 253, 286⟩
         [("value", lit "1" "i32" ⟨f, 280, 285⟩)] [tyP "i32", tyP "i32"]))) ⟨f, 243, 287⟩,
       exitWith "0" ⟨f, 290, 321⟩] ⟨f, 202, 323⟩)])

-- tests/conformance/cases/fn2-neg-eq-bound-float.wf
def eqBoundFloat : Probe :=
  let f := caseFile "fn2-neg-eq-bound-float"
  rejects "fn2-neg-eq-bound-float" "FN-2"
    [.decl { kind := .struct, name := "BoundFloat", site := ⟨f, 0, 52⟩,
             fields := [{ name := "index", ty := tyP "u32", site := ⟨f, 22, 33⟩ },
                        { name := "fraction", ty := tyP "f64", site := ⟨f, 36, 50⟩ }] },
     .decl (fnView "same"
      { generics := [{ name := "T", bound := some "Eq" }],
        params := [{ name := "left", ty := tyN "T" }, { name := "right", ty := tyN "T" }],
        results := [{ name := "result", ty := tyN "Bool" }], row := [.lit "pure"] }
      [stmt (.ret [.infix "==" (rd "left" ⟨f, 120, 124⟩) (rd "right" ⟨f, 128, 133⟩) ⟨f, 120, 133⟩])
         ⟨f, 113, 134⟩]
      ⟨f, 54, 136⟩),
     .decl (fnView "forward"
      { params := [{ name := "value", ty := tyN "BoundFloat" }], results := [{ name := "result", ty := tyN "Bool" }],
        row := [.lit "pure"] }
      [stmt (.ret [.call (callW (here "same") ⟨f, 200, 245⟩
         [("left", rd "value" ⟨f, 225, 230⟩), ("right", rd "value" ⟨f, 239, 244⟩)] [tyN "BoundFloat"])])
         ⟨f, 193, 246⟩]
      ⟨f, 138, 248⟩),
     .decl (mainView [stdExitWith "0" ⟨f, 305, 350⟩]
      ⟨f, 250, 352⟩ stdMainSig)]

/-! ## FN-3 -/

/-- An interface with no header parameters and the given members. -/
def ifaceView (name : String) (members : List MemberView) (s : Site) (generics : List Generic := []) : DeclView :=
  { kind := .interface, name, members, header := { generics }, site := s }

/-- A binding of an interface application and its entries. -/
def bindingView (name : String) (iface : String) (args : List TyW) (entries : List BindEntry) (s : Site) :
    DeclView :=
  { kind := .binding, name, bindsTo := some (here iface, args), entries, site := s }

/-- `fn name() -> result: i32 pure { return v_i32; }`. -/
def constantFn (name v : String) (s r : Site) : DeclView :=
  fnView name { results := [{ name := "result", ty := tyP "i32" }], row := [.lit "pure"] }
    [stmt (.ret [.atom (lit v "i32" r)]) r] s

def i32Member (name : String) (s : Site) : MemberView :=
  { name, sig := { results := [{ name := "result", ty := tyP "i32" }], row := [.lit "pure"] }, site := s }

-- tests/conformance/cases/fn3-neg-source-contract-bound.wf
def sourceBound : Probe :=
  let f := caseFile "fn3-neg-source-contract-bound"
  rejects "fn3-neg-source-contract-bound" "FN-3" (caseAliases ⟨f, 0, 44⟩
      ⟨f, 45, 91⟩ ++
    [.decl (ifaceView "SourceBound" [] ⟨f, 93, 118⟩),
     .decl (fnView "identity"
      { generics := [{ name := "T", bound := some "SourceBound" }], params := [{ name := "value", ty := tyN "T" }],
        results := [{ name := "result", ty := tyN "T" }], row := [.lit "pure"] }
      [stmt (.ret [.atom (rd "value" ⟨f, 187, 192⟩)]) ⟨f, 180, 193⟩]
      ⟨f, 120, 195⟩),
     .decl (mainView [exitWith "0" ⟨f, 238, 269⟩] ⟨f, 197, 271⟩)])

-- tests/conformance/cases/fn3-neg-contract-arguments.wf
def markerApplied : Probe :=
  let f := caseFile "fn3-neg-contract-arguments"
  rejects "fn3-neg-contract-arguments" "FN-3" (caseAliases ⟨f, 0, 44⟩
      ⟨f, 45, 91⟩ ++
    [.decl (ifaceView "Marker" [] ⟨f, 93, 113⟩),
     .decl (bindingView "First" "Marker" [tyP "i32"] [] ⟨f, 115, 146⟩),
     .decl (mainView [exitWith "0" ⟨f, 189, 220⟩] ⟨f, 148, 222⟩)])

-- tests/conformance/cases/fn3-neg-extra-binding.wf
def extraBinding : Probe :=
  let f := caseFile "fn3-neg-extra-binding"
  rejects "fn3-neg-extra-binding" "FN-3" (caseAliases ⟨f, 0, 44⟩
      ⟨f, 45, 91⟩ ++
    [.decl (ifaceView "Single" [i32Member "value" ⟨f, 114, 144⟩] ⟨f, 93, 147⟩),
     .decl (bindingView "First" "Single" []
      [{ member := "value", fn := here "make_value", site := ⟨f, 176, 195⟩ },
       { member := "extra", fn := here "make_extra", site := ⟨f, 198, 217⟩ }] ⟨f, 149, 219⟩),
     .decl (constantFn "make_value" "1" ⟨f, 221, 276⟩ ⟨f, 268, 273⟩),
     .decl (constantFn "make_extra" "2" ⟨f, 278, 333⟩ ⟨f, 325, 330⟩),
     .decl (mainView [exitWith "0" ⟨f, 376, 407⟩] ⟨f, 335, 409⟩)])

-- tests/conformance/cases/fn3-neg-missing-binding.wf
def missingBinding : Probe :=
  let f := caseFile "fn3-neg-missing-binding"
  rejects "fn3-neg-missing-binding" "FN-3" (caseAliases ⟨f, 0, 44⟩
      ⟨f, 45, 91⟩ ++
    [.decl (ifaceView "Pair" [i32Member "first" ⟨f, 112, 142⟩,
       i32Member "second" ⟨f, 146, 177⟩] ⟨f, 93, 180⟩),
     .decl (bindingView "First" "Pair" []
      [{ member := "first", fn := here "make_first", site := ⟨f, 207, 226⟩ }] ⟨f, 182, 228⟩),
     .decl (constantFn "make_first" "1" ⟨f, 230, 285⟩ ⟨f, 277, 282⟩),
     .decl (constantFn "make_second" "2" ⟨f, 287, 343⟩ ⟨f, 335, 340⟩),
     .decl (mainView [exitWith "0" ⟨f, 386, 417⟩] ⟨f, 345, 419⟩)])

-- tests/conformance/cases/fn3-neg-formal-generic-header-2.wf
def formalInHeader : Probe :=
  let f := caseFile "fn3-neg-formal-generic-header-2"
  { rejects "fn3-neg-formal-generic-header-2" "FN-3" (caseAliases ⟨f, 0, 44⟩
        ⟨f, 45, 91⟩ ++
      [.decl (ifaceView "Generic" [] ⟨f, 93, 145⟩
        [{ name := "make", kind := "fn", site := some ⟨f, 111, 140⟩,
           fnSig := some { results := [{ name := "result", ty := tyP "u64" }], row := [.lit "pure"] } }]),
       .decl (mainView [exitWith "0" ⟨f, 188, 219⟩] ⟨f, 147, 221⟩)]) with
    payload := some ["condition 8", "Generic", "make"] }

/-! ## FN-4 -/

-- tests/conformance/cases/fn4-neg-function-signature-mismatch.wf
def signatureMismatch : Probe :=
  let f := caseFile "fn4-neg-function-signature-mismatch"
  rejects "fn4-neg-function-signature-mismatch" "FN-4" (caseAliases
      ⟨f, 0, 44⟩ ⟨f, 45, 91⟩ ++
    [.decl (ifaceView "Select"
      [{ name := "select", site := ⟨f, 114, 155⟩,
         sig := { params := [{ name := "value", ty := tyP "u64" }], results := [{ name := "result", ty := tyP "u64" }],
                  row := [.lit "pure"] } }] ⟨f, 93, 158⟩),
     .decl (fnView "choose"
      { params := [{ name := "value", ty := tyN "Bool" }], results := [{ name := "result", ty := tyN "Bool" }],
        row := [.lit "pure"] }
      [stmt (.ret [.atom (rd "value" ⟨f, 215, 220⟩)]) ⟨f, 208, 221⟩]
      ⟨f, 160, 223⟩),
     .decl (bindingView "Wrong" "Select" [] [{ member := "select", fn := here "choose", site := ⟨f, 252, 268⟩ }]
      ⟨f, 225, 270⟩),
     .decl (mainView [exitWith "0" ⟨f, 313, 344⟩] ⟨f, 272, 346⟩)])

-- tests/conformance/cases/fn4-neg-formal-region-position.wf
def formalRegionPosition : Probe :=
  let f := caseFile "fn4-neg-formal-region-position"
  let cellRef (x : String) : Param := { name := x, kind := "&", ty := tyN "Cell" }
  rejects "fn4-neg-formal-region-position" "FN-4" (caseAliases ⟨f, 0, 44⟩
      ⟨f, 45, 91⟩ ++
    [.decl { kind := .struct, name := "Cell", site := ⟨f, 93, 121⟩,
             fields := [{ name := "value", ty := tyP "u8", site := ⟨f, 109, 119⟩ }] },
     .decl (ifaceView "FirstValue"
      [{ name := "read", site := ⟨f, 148, 204⟩,
         sig := { params := [cellRef "x", cellRef "y"], results := [{ name := "result", ty := tyP "u8" }],
                  row := [.lit "reads", .binder "x", .lit ".value"] } }] ⟨f, 123, 207⟩),
     .decl (fnView "second_value"
      { params := [cellRef "first", cellRef "second"], results := [{ name := "result", ty := tyP "u8" }],
        row := [.lit "reads", .binder "second", .lit ".value"] }
      [stmt (.ret [.atom (rd "second" ⟨f, 385, 398⟩ [.referent, .field "value"])]) ⟨f, 378, 399⟩]
      ⟨f, 209, 401⟩),
     .decl (bindingView "Wrong" "FirstValue" []
      [{ member := "read", fn := here "second_value", site := ⟨f, 434, 454⟩ }] ⟨f, 403, 456⟩),
     .decl (mainView [exitWith "0" ⟨f, 499, 530⟩] ⟨f, 458, 532⟩)])

-- tests/conformance/cases/fn4-neg-waiting-actual-for-plain-formal.wf
def waitingActual : Probe :=
  let f := caseFile "fn4-neg-waiting-actual-for-plain-formal"
  let factory : Param := { name := "factory", kind := "&", ty := [.name (stdP ["io", "HandleFactory"]) 0] }
  let directory : Param := { name := "directory", ty := [.name (stdP ["fs", "DirectoryRead"]) 0] }
  let unitResult : Param := { name := "result", ty := tyP "unit" }
  let row : List STok := [.lit "writes", .binder "factory"]
  { id := "fn4-neg-waiting-actual-for-plain-formal", kind := .reject, rule := some "FN-4",
    program := some (bundleProgram f
      { items := [
          .decl (ifaceView "Closer"
            [{ name := "close", sig := { params := [factory, directory], results := [unitResult], row },
               site := ⟨f, 21, 130⟩ }]
            ⟨f, 0, 133⟩),
          .decl (bindingView "Direct" "Closer" [] [{ member := "close", fn := here "close_it", site := ⟨f, 163, 180⟩ }]
            ⟨f, 135, 182⟩),
          .decl (fnView "close_it" { params := [factory, directory], results := [unitResult], row, waits := true }
            [stmt (.call (callW (stdP ["fs", "close_directory"])
               ⟨f, 307, 376⟩
               [("factory", rd "factory" ⟨f, 341, 348⟩), ("directory", mv "directory" ⟨f, 366, 375⟩)]))
               ⟨f, 307, 377⟩,
             stmt (.ret [.atom (lit "unit" "" ⟨f, 387, 391⟩)]) ⟨f, 380, 392⟩]
            ⟨f, 184, 394⟩),
          .decl (mainView [stdExitWith "0" ⟨f, 451, 496⟩]
            ⟨f, 396, 498⟩ stdMainSig)]
        uses := [sigUse f (stdP ["io", "HandleFactory"]) 40 62,
                 sigUse f (stdP ["fs", "DirectoryRead"]) 75 97,
                 sigUse f (stdP ["io", "HandleFactory"]) 206 228,
                 sigUse f (stdP ["fs", "DirectoryRead"]) 241 263,
                 useAt f (.path .callable (stdP ["fs", "close_directory"])) 307 331,
                 sigUse f (stdP ["process", "ExitStatus"]) 417 441,
                 useAt f (.path .callable (stdP ["process", "exit_status"])) 458 483] }
      [(ioFile, ioInterface), (fsFile, fsInterface)]) }

/-! ## FN-5 -/

-- tests/conformance/cases/fn5-neg-ambiguous-formal-member.wf
def ambiguousMember : Probe :=
  let f := caseFile "fn5-neg-ambiguous-formal-member"
  rejects "fn5-neg-ambiguous-formal-member" "FN-5" (caseAliases ⟨f, 0, 44⟩
      ⟨f, 45, 91⟩ ++
    [.decl (ifaceView "Reader"
      [{ name := "read", site := ⟨f, 123, 160⟩,
         sig := { params := [{ name := "value", ty := tyN "T" }], results := [{ name := "result", ty := tyP "u64" }],
                  row := [.lit "pure"] } }] ⟨f, 93, 163⟩ [{ name := "T", bound := some "copy" }]),
     .decl (fnView "select"
      { generics := [{ name := "Reader", kind := "interface", group := some (here "Reader"), binders := ["A"] },
                     { name := "Reader", kind := "interface", group := some (here "Reader"), binders := ["B"] }],
        params := [{ name := "first", ty := tyN "A" }, { name := "second", ty := tyN "B" }],
        results := [{ name := "result", ty := tyP "u64" }], row := [.lit "pure"] }
      [stmt (.ret [.call (callW (here "Reader") ⟨f, 269, 295⟩ [("value", rd "first" ⟨f, 289, 294⟩)]
         (member := some "read"))]) ⟨f, 262, 296⟩]
      ⟨f, 165, 298⟩),
     .decl (mainView [exitWith "0" ⟨f, 341, 372⟩] ⟨f, 300, 374⟩)])

/-! ## FN-6 -/

-- tests/conformance/cases/fn6-neg-growing-function-argument.wf
def growingFunctionArgument : Probe :=
  let f := caseFile "fn6-neg-growing-function-argument"
  let unitSig : FnSigW := { results := [{ name := "result", ty := tyP "unit" }], row := [.lit "pure"] }
  rejects "fn6-neg-growing-function-argument" "FN-6" (caseAliases ⟨f, 0, 44⟩
      ⟨f, 45, 91⟩ ++
    [.decl (fnView "nested"
      { generics := [{ name := "work", kind := "fn", fnSig := some unitSig }],
        results := [{ name := "result", ty := tyP "unit" }], row := [.lit "pure"] }
      [stmt (.ret [.call (callW (here "nested") ⟨f, 169, 201⟩ []
         [[.fnArg (here "nested") 1, .fnArg (here "work") 0]])]) ⟨f, 162, 202⟩]
      ⟨f, 93, 204⟩),
     .decl (mainView [exitWith "0" ⟨f, 247, 278⟩] ⟨f, 206, 280⟩)])

/-! ## Accepted cases -/

-- tests/conformance/cases/fn6-pos-recursion.wf
def recursion : Probe :=
  let f := caseFile "fn6-pos-recursion"
  accepts "fn6-pos-recursion" (caseAliases ⟨f, 0, 44⟩
      ⟨f, 45, 91⟩ ++
    [.decl (fnView "sumto"
      { params := [{ name := "n", ty := tyP "i32" }], results := [{ name := "result", ty := tyP "i32" }],
        row := [.lit "pure"] }
      [stmt (.ifS (.infix "<=" (rd "n" ⟨f, 335, 336⟩) (lit "0" "i32" ⟨f, 340, 345⟩) ⟨f, 335, 345⟩) 0 1)
         ⟨f, 332, 450⟩,
       stmt (.ret [.atom (lit "0" "i32" ⟨f, 359, 364⟩)]) ⟨f, 352, 365⟩ [0],
       stmt (.letE "m" (.infix "-" (rd "n" ⟨f, 389, 390⟩) (lit "1" "i32" ⟨f, 393, 398⟩) ⟨f, 389, 398⟩))
         ⟨f, 381, 399⟩ [1],
       stmt (.letE "r" (.call (callW (here "sumto") ⟨f, 412, 423⟩ [("n", rd "m" ⟨f, 421, 422⟩)])))
         ⟨f, 404, 424⟩ [1],
       stmt (.ret [.infix "+wrap" (rd "n" ⟨f, 436, 437⟩) (rd "r" ⟨f, 444, 445⟩) ⟨f, 436, 445⟩])
         ⟨f, 429, 446⟩ [1]]
      ⟨f, 93, 452⟩),
     .decl (mainView
      [stmt (.letE "s" (.call (callW (here "sumto") ⟨f, 503, 518⟩ [("n", lit "4" "i32" ⟨f, 512, 517⟩)])))
         ⟨f, 495, 519⟩,
       stmt (.ifS (.infix "==" (rd "s" ⟨f, 525, 526⟩) (lit "10" "i32" ⟨f, 530, 536⟩) ⟨f, 525, 536⟩) 0 1)
         ⟨f, 522, 591⟩,
       exitWith "201" ⟨f, 554, 587⟩ [1],
       exitWith "0" ⟨f, 594, 625⟩] ⟨f, 454, 627⟩)])

-- tests/conformance/cases/fn2-pos-eq-bound.wf
def eqBound : Probe :=
  let f := caseFile "fn2-pos-eq-bound"
  let callOf (x : String) (s : Site) : Site := ⟨f, s.start + 7 + x.length, s.stop - 1⟩
  let pairAt (x : String) (a b : String) (s : Site) : StmtW :=
    let c := callOf x s
    stmt (.letE x (.call (callW (here "BoundPair") c [("x", lit a "u32" ⟨f, c.start + 13, c.start + 17 + a.length⟩),
      ("y", lit b "u32" ⟨f, c.stop - 5 - b.length, c.stop - 1⟩)]))) s
  let same (x : String) (t : TyW) (l r : AtomW) (s : Site) : StmtW :=
    stmt (.letE x (.call (callW (here "same") (callOf x s) [("left", l), ("right", r)] [t]))) s
  accepts "fn2-pos-eq-bound"
    [.decl { kind := .struct, name := "BoundPair", site := ⟨f, 0, 40⟩,
             fields := [{ name := "x", ty := tyP "u32", site := ⟨f, 21, 28⟩ },
                        { name := "y", ty := tyP "u32", site := ⟨f, 31, 38⟩ }] },
     .decl (fnView "same"
      { generics := [{ name := "T", bound := some "Eq" }],
        params := [{ name := "left", ty := tyN "T" }, { name := "right", ty := tyN "T" }],
        results := [{ name := "result", ty := tyN "Bool" }], row := [.lit "pure"] }
      [stmt (.ret [.infix "==" (rd "left" ⟨f, 108, 112⟩) (rd "right" ⟨f, 116, 121⟩) ⟨f, 108, 121⟩])
         ⟨f, 101, 122⟩]
      ⟨f, 42, 124⟩),
     .decl (mainView
      [pairAt "first" "7" "9" ⟨f, 181, 223⟩,
       pairAt "second" "7" "10" ⟨f, 226, 270⟩,
       same "equal" (tyN "BoundPair") (rd "first" ⟨f, 309, 314⟩)
         (rd "first" ⟨f, 323, 328⟩) ⟨f, 273, 330⟩,
       same "unequal" (tyN "BoundPair") (rd "first" ⟨f, 371, 376⟩)
         (rd "second" ⟨f, 385, 391⟩)
         ⟨f, 333, 393⟩,
       same "integers" (tyP "i32") (lit "-3" "i32" ⟨f, 429, 435⟩) (lit "-3" "i32" ⟨f, 444, 450⟩)
         ⟨f, 396, 452⟩,
       stmt (.ifS (.atom (rd "equal" ⟨f, 458, 463⟩)) 0 1) ⟨f, 455, 530⟩,
       stdExitWith "1" ⟨f, 481, 526⟩ [1],
       stmt (.ifS (.atom (rd "unequal" ⟨f, 536, 543⟩)) 2 3) ⟨f, 533, 599⟩,
       stdExitWith "2" ⟨f, 550, 595⟩ [2],
       stmt (.ifS (.atom (rd "integers" ⟨f, 605, 613⟩)) 4 5) ⟨f, 602, 680⟩,
       stdExitWith "3" ⟨f, 631, 676⟩ [5],
       stdExitWith "0" ⟨f, 683, 728⟩]
      ⟨f, 126, 730⟩ stdMainSig)]

-- tests/conformance/cases/fn3-pos-distinct-actual-names.wf
def distinctActualNames : Probe :=
  let f := caseFile "fn3-pos-distinct-actual-names"
  accepts "fn3-pos-distinct-actual-names" (caseAliases ⟨f, 0, 44⟩
      ⟨f, 45, 91⟩ ++
    [.decl (ifaceView "Marker" [] ⟨f, 93, 122⟩ [{ name := "T", bound := some "copy" }]),
     .decl (bindingView "First" "Marker" [tyP "i32"] [] ⟨f, 124, 155⟩),
     .decl (bindingView "Second" "Marker" [tyP "i32"] [] ⟨f, 157, 189⟩),
     .decl (mainView [exitWith "0" ⟨f, 232, 263⟩] ⟨f, 191, 265⟩)])

-- tests/conformance/cases/fn3-pos-empty-marker-conformance.wf
def emptyMarker : Probe :=
  let f := caseFile "fn3-pos-empty-marker-conformance"
  accepts "fn3-pos-empty-marker-conformance" (caseAliases ⟨f, 0, 44⟩
      ⟨f, 45, 91⟩ ++
    [.decl (ifaceView "Marker" [] ⟨f, 93, 113⟩),
     .decl (bindingView "First" "Marker" [] [] ⟨f, 115, 141⟩),
     .decl (mainView [exitWith "0" ⟨f, 184, 215⟩] ⟨f, 143, 217⟩)])

-- tests/conformance/cases/fn3-pos-formal-generic-header-1.wf
def typeInHeader : Probe :=
  let f := caseFile "fn3-pos-formal-generic-header-1"
  accepts "fn3-pos-formal-generic-header-1" (caseAliases ⟨f, 0, 44⟩
      ⟨f, 45, 91⟩ ++
    [.decl (ifaceView "Generic" [] ⟨f, 93, 123⟩ [{ name := "T", bound := some "drop" }]),
     .decl (mainView [exitWith "0" ⟨f, 166, 197⟩] ⟨f, 125, 199⟩)])

/-! ## The probes -/

def chapter6Probes : List Probe :=
  [type6Shadow, type6DupVariant, type6LocalBesideConst, continueOutsideLoop, continueUnknownLabel,
   continueNonEnclosing, matchForeignVariant, boxConstructorCall, boxDestructuring, constructorCallBoundary,
   derefNonReference, countedBinderWrite, windowPartWrite, constEvalOverflow, frozenWriteInner,
   setTargetDeclaresNothing, payloadOnArray, argMismatch, constructionStatement, nominalBesidePrelude, implicitRead,
   runReferentValue, pagedRunField, pagedRunTypeArgument, writeThroughReading, constModeWord, constNonInteger,
   trailingTypeArgument, eqBoundFloat, sourceBound, markerApplied, extraBinding, missingBinding, formalInHeader,
   signatureMismatch, formalRegionPosition, waitingActual, ambiguousMember, growingFunctionArgument, recursion,
   eqBound, distinctActualNames, emptyMarker, typeInHeader]

/-- A probe's verdict as one line: its rule, site and payload. -/
def verdictLine (pr : Probe) : String :=
  match pr.program.map runProbe with
  | some (.reject r) => s!"{pr.id}: {r.rule} at {r.site.start}-{r.site.stop} {r.payload} {r.repair}"
  | some .accept => s!"{pr.id}: accept"
  | some (.input _) => s!"{pr.id}: input"
  | some .unfinished => s!"{pr.id}: unfinished"
  | none => s!"{pr.id}: no program"

#eval show IO Unit from do
  let bad := (chapter6Probes.filter fun p => !p.agrees).map verdictLine
  unless bad.isEmpty do throw (IO.userError ("disagreeing: " ++ " | ".intercalate bad))

#guard chapter6Probes.all Probe.agrees

/-! ## CONST-2

The cases of CONST-2, transcribed as programs whose const items TYPE-6's
lookup and CONST-2's evaluation read. -/

/-- A probe of a case with the two aliases, its declarations and a `main`
that returns 0 after `body`. -/
def aliasedCase (id : String) (kind : ProbeKind) (rule : Option String) (a b : Site) (decls : List DeclView)
    (body : List StmtW) (mainSite ret : Site) : Probe :=
  caseProbe id kind rule (caseAliases a b ++ decls.map ItemView.decl ++ [.decl (mainView (body ++ [exitWith "0" ret]) mainSite)])

/-- A STRING's text: `"caf\u{e9}\u{1f600}\u{0}"`. -/
def cafeText : String := "café😀" ++ String.singleton (Char.ofNat 0)

def constItem (name : String) (ty : TyW) (value : List CVTok) (s : Site) : DeclView :=
  { kind := .constDecl, name, constTy := ty, cvalue := value, site := s }

-- tests/conformance/cases/const2-neg-a-cell-is-not-const-eligible.wf
def constBox : Probe :=
  let f := caseFile "const2-neg-a-cell-is-not-const-eligible"
  aliasedCase "const2-neg-a-cell-is-not-const-eligible" .reject (some "CONST-2")
    ⟨f, 0, 44⟩ ⟨f, 45, 91⟩
    [constItem "bad" (tyN "Box" [tyP "i32"]) [.num 3 "i32"] ⟨f, 93, 121⟩] []
    ⟨f, 123, 356⟩ ⟨f, 323, 354⟩

-- tests/conformance/cases/const2-neg-generic-struct-window.wf
def constGenericWindow : Probe :=
  let f := caseFile "const2-neg-generic-struct-window"
  let slots := tyN "Slots" [tyP "u64", [.const { left := .num 2 }]]
  aliasedCase "const2-neg-generic-struct-window" .reject (some "CONST-2")
    ⟨f, 0, 44⟩ ⟨f, 45, 91⟩
    [{ kind := .struct, name := "Cell", header := { generics := [{ name := "T" }] },
       fields := [{ name := "value", ty := tyN "T", site := ⟨f, 112, 121⟩ }], site := ⟨f, 93, 123⟩ },
     constItem "cell" (tyN "Cell" [slots])
       [.construct (here "Cell") [slots] none ["value"], .list 2, .num 3 "u64", .num 5 "u64"]
       ⟨f, 125, 201⟩] []
    ⟨f, 203, 444⟩ ⟨f, 411, 442⟩

/-- A const of an opaque struct's empty array. A `cvalue` list has an element
[CONST-2], so no text derives this record: the case
`const2-neg-fielded-opaque-zero-array` fails before its type is read. -/
def constOpaqueZeroArray : Probe :=
  let f := caseFile "constructed"
  { rejects "constructed" "CONST-2"
    [.decl { kind := .struct, name := "Hidden", isOpaque := true, site := ⟨f, 0, 22⟩,
             fields := [{ name := "value", ty := tyP "u64", site := ⟨f, 25, 36⟩ }] },
     .decl (constItem "empty" (tyN "Array" [tyN "Hidden", [.const { left := .num 0 }]]) [.list 0]
       ⟨f, 40, 74⟩),
     .decl (mainView [stdExitWith "0" ⟨f, 131, 176⟩]
      ⟨f, 76, 126⟩ stdMainSig)] with
    id := "constructed: a const of an opaque struct's empty array", inManifest := false }

-- tests/conformance/cases/const2-neg-a-fixed-vector-const-short-of-its-capacity.wf
def constShortVector : Probe :=
  let f := caseFile "const2-neg-a-fixed-vector-const-short-of-its-capacity"
  aliasedCase "const2-neg-a-fixed-vector-const-short-of-its-capacity" .reject (some "CONST-2")
    ⟨f, 0, 44⟩ ⟨f, 45, 91⟩
    [constItem "table" (tyN "Array" [tyP "u8", [.const { left := .num 4 }]]) [.list 2, .num 10 "u8", .num 20 "u8"]
       ⟨f, 93, 135⟩]
    [stmt (.letE "v" (.atom (rd "table" ⟨f, 375, 387⟩ [.index (lit "0" "u64" ⟨f, 381, 386⟩)]))) ⟨f, 367, 388⟩]
    ⟨f, 137, 424⟩ ⟨f, 391, 422⟩

-- tests/conformance/cases/const2-neg-string-utf8-length.wf
def constUtf8Length : Probe :=
  let f := caseFile "const2-neg-string-utf8-length"
  aliasedCase "const2-neg-string-utf8-length" .reject (some "CONST-2")
    ⟨f, 0, 44⟩ ⟨f, 45, 91⟩
    [constItem "word" (tyN "Array" [tyP "u8", [.const { left := .num 4 }]]) [.str "café"]
       ⟨f, 93, 132⟩] []
    ⟨f, 134, 315⟩ ⟨f, 282, 313⟩

-- tests/conformance/cases/const2-neg-string-for-u32-array.wf
def constStringU32 : Probe :=
  let f := caseFile "const2-neg-string-for-u32-array"
  aliasedCase "const2-neg-string-for-u32-array" .reject (some "CONST-2")
    ⟨f, 0, 44⟩ ⟨f, 45, 91⟩
    [constItem "text" (tyN "Array" [tyP "u32", [.const { left := .num 4 }]]) [.str "text"]
       ⟨f, 93, 128⟩] []
    ⟨f, 130, 262⟩ ⟨f, 229, 260⟩

-- tests/conformance/cases/const2-neg-generic-struct-instance.wf
def constGenericInstance : Probe :=
  let f := caseFile "const2-neg-generic-struct-instance"
  aliasedCase "const2-neg-generic-struct-instance" .reject (some "CONST-2")
    ⟨f, 0, 44⟩ ⟨f, 45, 91⟩
    [{ kind := .struct, name := "Marker",
       header := { generics := [{ name := "T" }, { name := "n", kind := "const", ty := tyP "u64" }] },
       site := ⟨f, 93, 127⟩ },
     constItem "marker" (tyN "Marker" [tyP "u8", [.const { left := .num 2 }]])
       [.construct (here "Marker") [tyP "u64", [.const { left := .num 2 }]] none []]
       ⟨f, 129, 176⟩] []
    ⟨f, 178, 441⟩ ⟨f, 408, 439⟩

-- tests/conformance/cases/const2-neg-set-target.wf
def constSetTarget : Probe :=
  let f := caseFile "const2-neg-set-target"
  aliasedCase "const2-neg-set-target" .reject (some "CONST-2")
    ⟨f, 0, 44⟩ ⟨f, 45, 91⟩
    [constItem "answer" (tyP "i32") [.num 1 "i32"] ⟨f, 93, 119⟩]
    [stmt (.assign (place "answer" ⟨f, 166, 172⟩ ) (.atom (lit "2" "i32" ⟨f, 175, 180⟩)) true) ⟨f, 162, 181⟩]
    ⟨f, 121, 217⟩ ⟨f, 184, 215⟩

-- tests/conformance/cases/const2-pos-struct-const.wf
def constStruct : Probe :=
  let f := caseFile "const2-pos-struct-const"
  accepts "const2-pos-struct-const" (caseAliases ⟨f, 0, 44⟩
      ⟨f, 45, 91⟩ ++
    [.decl { kind := .struct, name := "Window", site := ⟨f, 93, 139⟩,
             fields := [{ name := "width", ty := tyP "u64", site := ⟨f, 111, 122⟩ },
                        { name := "height", ty := tyP "u64", site := ⟨f, 125, 137⟩ }] },
     .decl (constItem "frame" (tyN "Window") [.construct (here "Window") [] none ["width", "height"], .num 3 "u64",
       .num 2 "u64"] ⟨f, 141, 199⟩),
     .decl (mainView
      [stmt (.letE "width" (.atom (rd "frame" ⟨f, 749, 760⟩ [.field "width"]))) ⟨f, 737, 761⟩,
       stmt (.letE "height" (.atom (rd "frame" ⟨f, 777, 789⟩ [.field "height"]))) ⟨f, 764, 790⟩,
       stmt (.letE "tens" (.infix "*" (rd "width" ⟨f, 804, 809⟩) (lit "10" "u64" ⟨f, 812, 818⟩) ⟨f, 804, 818⟩))
         ⟨f, 793, 819⟩,
       stmt (.letE "combined" (.infix "+" (rd "tens" ⟨f, 837, 841⟩) (rd "height" ⟨f, 844, 850⟩) ⟨f, 837, 850⟩))
         ⟨f, 822, 851⟩,
       stmt (.letE "code" (.call (callW (here "cvt") ⟨f, 865, 889⟩ [("", rd "combined" ⟨f, 880, 888⟩)]
         [tyP "u64", tyP "u8"]))) ⟨f, 854, 890⟩,
       stmt (.ret [.call (callW (here "exit_status") ⟨f, 900, 923⟩ [("code", rd "code" ⟨f, 918, 922⟩)])])
         ⟨f, 893, 924⟩] ⟨f, 201, 926⟩)])

-- tests/conformance/next/cases/const2-pos-string-utf8-encoding-test-undecided.wf
def constUtf8Encoding : Probe :=
  let f := caseFile "const2-pos-string-utf8-encoding-test-undecided"
  let check (n : Nat) (x : String) (k : Nat) (byte : String) (word read is tested call seen cond ret : Site) : List StmtW :=
    let at_ (a b : Nat) : Site := ⟨f, a, b⟩
    let bit := s!"tested_{n}"
    let outcome := s!"outcome_{n}"
    [stmt (.letE x (.atom (rd "word" word [.index (lit (toString k) "u64" (at_ (word.start + 5) (word.stop - 1)))]))) read,
     stmt (.letE bit (.infix "==" (rd x (at_ is.start (is.start + x.length)))
       (lit byte "u8" (at_ (is.stop - byte.length - 3) is.stop)) is)) tested,
     stmt (.letE outcome (.call (callW (here "seen_at_run") call
       [("value", rd bit (at_ (call.stop - 1 - bit.length) (call.stop - 1)))]))) seen,
     stmt (.ifS (.atom (rd outcome (at_ (cond.start + 3) (cond.start + 3 + outcome.length)))) (2 * n - 2) (2 * n - 1)) cond,
     exitWith (toString n) ret [2 * n - 1]]
  aliasedCase "const2-pos-string-utf8-encoding-test-undecided" .accept none
    ⟨f, 0, 44⟩ ⟨f, 45, 91⟩
    [constItem "word" (tyN "Array" [tyP "u8", [.const { left := .num 10 }]]) [.str cafeText]
       ⟨f, 93, 147⟩,
     fnView "seen_at_run"
       { params := [{ name := "value", ty := tyN "Bool" }], results := [{ name := "result", ty := tyN "Bool" }],
         row := [.lit "pure"] }
       [stmt (.ret [.atom (rd "value" ⟨f, 264, 269⟩)]) ⟨f, 257, 270⟩]
       ⟨f, 149, 272⟩]
    (check 1 "lead" 3 "195"
       ⟨f, 477, 488⟩ ⟨f, 466, 489⟩ ⟨f, 507, 521⟩ ⟨f, 492, 522⟩
       ⟨f, 541, 569⟩ ⟨f, 525, 570⟩ ⟨f, 573, 638⟩ ⟨f, 603, 634⟩ ++
     check 2 "trail" 4 "169"
       ⟨f, 653, 664⟩ ⟨f, 641, 665⟩ ⟨f, 683, 698⟩ ⟨f, 668, 699⟩
       ⟨f, 718, 746⟩ ⟨f, 702, 747⟩ ⟨f, 750, 815⟩ ⟨f, 780, 811⟩ ++
     check 3 "four" 5 "240"
       ⟨f, 829, 840⟩ ⟨f, 818, 841⟩ ⟨f, 859, 873⟩ ⟨f, 844, 874⟩
       ⟨f, 893, 921⟩ ⟨f, 877, 922⟩ ⟨f, 925, 990⟩ ⟨f, 955, 986⟩ ++
     check 4 "end" 8 "128"
       ⟨f, 1003, 1014⟩ ⟨f, 993, 1015⟩ ⟨f, 1033, 1046⟩ ⟨f, 1018, 1047⟩
       ⟨f, 1066, 1094⟩ ⟨f, 1050, 1095⟩ ⟨f, 1098, 1163⟩ ⟨f, 1128, 1159⟩ ++
     check 5 "zero" 9 "0"
       ⟨f, 1177, 1188⟩ ⟨f, 1166, 1189⟩ ⟨f, 1207, 1219⟩ ⟨f, 1192, 1220⟩
       ⟨f, 1239, 1267⟩ ⟨f, 1223, 1268⟩ ⟨f, 1271, 1336⟩ ⟨f, 1301, 1332⟩)
    ⟨f, 274, 1372⟩ ⟨f, 1339, 1370⟩

-- tests/conformance/cases/const2-pos-linear-struct-field-read.wf
def constNodropField : Probe :=
  let f := caseFile "const2-pos-linear-struct-field-read"
  aliasedCase "const2-pos-linear-struct-field-read" .accept none
    ⟨f, 0, 44⟩ ⟨f, 45, 91⟩
    [{ kind := .struct, name := "Token", modifier := .nodrop, site := ⟨f, 93, 127⟩,
       fields := [{ name := "id", ty := tyP "u64", site := ⟨f, 117, 125⟩ }] },
     constItem "token" (tyN "Token") [.construct (here "Token") [] none ["id"], .num 3 "u64"]
       ⟨f, 129, 167⟩]
    [stmt (.letE "id" (.atom (rd "token" ⟨f, 364, 372⟩ [.field "id"]))) ⟨f, 355, 373⟩]
    ⟨f, 169, 409⟩ ⟨f, 376, 407⟩

def const2Programs : List Probe :=
  [constBox, constGenericWindow, constOpaqueZeroArray, constShortVector, constUtf8Length, constStringU32,
   constGenericInstance, constSetTarget, constStruct, constUtf8Encoding, constNodropField]

#eval show IO Unit from do
  let bad := (const2Programs.filter fun p => !p.agrees).map verdictLine
  unless bad.isEmpty do throw (IO.userError ("disagreeing: " ++ " | ".intercalate bad))

#guard const2Programs.all Probe.agrees

/-! ## TYPE-9 and MSR-1

The cases of TYPE-9 and MSR-1 are transcribed as programs. Their signatures
and typed bodies give the places, including each exchange operand. -/

def stdMain (body : List StmtW) (s ret : Site) : ItemView :=
  .decl (mainView (body ++ [stdExitWith "0" ret]) s stdMainSig)

def unitResult : Param := { name := "result", ty := tyP "unit" }

def returnUnit (s : Site) : StmtW := stmt (.ret [.atom (lit "unit" "" s)]) s

def boxSlotsNew (x elem cap : String) (call s c : Site) : StmtW :=
  stmt (.letE x (.call (callW (here "box_slots_new") call [("capacity", lit cap "u64" c)] [tyP elem]))) s

-- tests/conformance/cases/type9-neg-segments-parameter.wf
def segmentsParameter : Probe :=
  let f := caseFile "type9-neg-segments-parameter"
  aliasedCase "type9-neg-segments-parameter" .reject (some "TYPE-9")
    ⟨f, 0, 44⟩ ⟨f, 45, 91⟩
    [fnView "count"
      { params := [{ name := "segments", ty := tyN "Segments" [tyP "u64"] }],
        results := [{ name := "result", ty := tyP "u64" }], row := [.lit "pure"] }
      [stmt (.ret [.atom (lit "0" "u64" ⟨f, 307, 312⟩)]) ⟨f, 300, 313⟩]
      ⟨f, 93, 315⟩] []
    ⟨f, 317, 447⟩ ⟨f, 414, 445⟩

-- tests/conformance/cases/type9-neg-paged-field.wf
def pagedField : Probe :=
  let f := caseFile "type9-neg-paged-field"
  rejects "type9-neg-paged-field" "TYPE-9"
    [.decl { kind := .struct, name := "Inline", site := ⟨f, 0, 41⟩,
             fields := [{ name := "elements", ty := tyN "Paged" [tyP "u64"], site := ⟨f, 18, 39⟩ }] },
     stdMain [] ⟨f, 43, 145⟩ ⟨f, 98, 143⟩]

-- tests/conformance/cases/stor5-neg-zero-extent-array-cannot-hide-provider.wf
def zeroExtentArray : Probe :=
  let f := caseFile "stor5-neg-zero-extent-array-cannot-hide-provider"
  aliasedCase "stor5-neg-zero-extent-array-cannot-hide-provider" .reject (some "TYPE-9")
    ⟨f, 0, 44⟩ ⟨f, 45, 91⟩
    [{ kind := .struct, name := "Hidden", site := ⟨f, 93, 144⟩,
       fields := [{ name := "providers", ty := tyN "Array" [tyN "Slots" [tyP "u8"], [.const { left := .num 0 }]],
                    site := ⟨f, 111, 142⟩ }] }] []
    ⟨f, 146, 454⟩ ⟨f, 421, 452⟩

-- tests/conformance/cases/type9-neg-runtime-capacity-type-argument-value.wf
def typeArgumentValue : Probe :=
  let f := caseFile "type9-neg-runtime-capacity-type-argument-value"
  rejects "type9-neg-runtime-capacity-type-argument-value" "TYPE-9"
    [.decl (fnView "consume"
      { generics := [{ name := "T", bound := some "drop" }], params := [{ name := "x", ty := tyN "T" }],
        results := [unitResult], row := [.lit "pure"] }
      [returnUnit ⟨f, 58, 62⟩] ⟨f, 0, 65⟩),
     stdMain
      [boxSlotsNew "cell" "u8" "4" ⟨f, 133, 169⟩ ⟨f, 122, 170⟩
         ⟨f, 163, 168⟩,
       stmt (.call (callW (here "consume") ⟨f, 173, 213⟩
         [("x", mv "cell" ⟨f, 202, 212⟩ [.field "inner"])] [tyN "Slots" [tyP "u8"]]))
         ⟨f, 173, 214⟩]
      ⟨f, 67, 264⟩ ⟨f, 217, 262⟩]

-- tests/conformance/cases/type9-pos-runtime-capacity-type-argument-reference.wf
def typeArgumentReference : Probe :=
  let f := caseFile "type9-pos-runtime-capacity-type-argument-reference"
  accepts "type9-pos-runtime-capacity-type-argument-reference"
    [.decl (fnView "id"
      { generics := [{ name := "T", bound := some "drop" }], params := [{ name := "x", kind := "&", ty := tyN "T" }],
        results := [unitResult], row := [.lit "pure"] }
      [returnUnit ⟨f, 54, 58⟩] ⟨f, 0, 61⟩),
     stdMain
      [boxSlotsNew "cell" "u8" "4" ⟨f, 129, 165⟩ ⟨f, 118, 166⟩
         ⟨f, 159, 164⟩,
       stmt (.call (callW (here "id") ⟨f, 169, 200⟩
         [("x", .borrow (place "cell" ⟨f, 189, 199⟩ [.field "inner"]))] [tyN "Slots" [tyP "u8"]]))
         ⟨f, 169, 201⟩]
      ⟨f, 63, 251⟩ ⟨f, 204, 249⟩]

-- tests/conformance/cases/type9-neg-move-runtime-capacity-content.wf
def moveCellContent : Probe :=
  let f := caseFile "type9-neg-move-runtime-capacity-content"
  aliasedCase "type9-neg-move-runtime-capacity-content" .reject (some "TYPE-9")
    ⟨f, 0, 44⟩ ⟨f, 45, 91⟩ []
    [boxSlotsNew "b" "u64" "4" ⟨f, 399, 436⟩ ⟨f, 391, 437⟩
       ⟨f, 430, 435⟩,
     stmt (.letE "n" (.atom (mv "b" ⟨f, 453, 460⟩ [.field "inner"]))) ⟨f, 440, 461⟩]
    ⟨f, 93, 497⟩ ⟨f, 464, 495⟩

-- tests/conformance/cases/type9-pos-constant-and-runtime-capacity-placement.wf
def capacityPlacement : Probe :=
  let f := caseFile "type9-pos-constant-and-runtime-capacity-placement"
  let lenOf (fn x : String) (param : Param) (row : List STok) (steps : List PStep) (head stmtSite readSite ret : Site) :
      DeclView :=
    fnView fn { params := [param], results := [{ name := "result", ty := tyP "u64" }], row }
      [stmt (.letE "n" (.atom (rd x readSite steps))) stmtSite, stmt (.ret [.atom (rd "n" ret)]) ret] head
  aliasedCase "type9-pos-constant-and-runtime-capacity-placement" .accept none
    ⟨f, 0, 44⟩ ⟨f, 45, 91⟩
    [lenOf "window_length" "window" { name := "window", kind := "&", ty := tyN "Slots" [tyP "u64", [.const { left := .num 4 }]] }
       [.lit "reads", .binder "window", .lit ".len"] [.referent, .field "len"]
       ⟨f, 93, 372⟩ ⟨f, 338, 358⟩
       ⟨f, 346, 357⟩ ⟨f, 368, 369⟩,
     lenOf "boxed_length" "cell" { name := "cell", kind := "&", ty := tyN "Box" [tyN "Slots" [tyP "u64"]] }
       [.lit "reads", .binder "cell", .lit ".inner", .lit ".len"] [.referent, .field "inner", .field "len"]
       ⟨f, 374, 657⟩ ⟨f, 619, 643⟩
       ⟨f, 627, 642⟩ ⟨f, 653, 654⟩]
    [stmt (.letE "s" (.call (callW (here "slots_new") ⟨f, 909, 930⟩ [] [tyP "u64", [.const { left := .num 4 }]])))
       ⟨f, 901, 931⟩,
     boxSlotsNew "bs" "u64" "4" ⟨f, 943, 980⟩ ⟨f, 934, 981⟩
       ⟨f, 974, 979⟩,
     stmt (.letE "inline_len" (.call (callW (here "window_length") ⟨f, 1001, 1026⟩
       [("window", .borrow (place "s" ⟨f, 1024, 1025⟩))]))) ⟨f, 984, 1027⟩,
     stmt (.letE "boxed_len" (.call (callW (here "boxed_length") ⟨f, 1046, 1069⟩
       [("cell", .borrow (place "bs" ⟨f, 1066, 1068⟩))]))) ⟨f, 1030, 1070⟩,
     stmt (.ifS (.infix "==" (rd "inline_len" ⟨f, 1076, 1086⟩) (lit "0" "u64" ⟨f, 1090, 1095⟩)
       ⟨f, 1076, 1095⟩) 0 1) ⟨f, 1073, 1148⟩,
     exitWith "1" ⟨f, 1113, 1144⟩ [1],
     stmt (.ifS (.infix "==" (rd "boxed_len" ⟨f, 1154, 1163⟩) (lit "0" "u64" ⟨f, 1167, 1172⟩)
       ⟨f, 1154, 1172⟩) 2 3) ⟨f, 1151, 1225⟩,
     exitWith "2" ⟨f, 1190, 1221⟩ [3]]
    ⟨f, 659, 1261⟩ ⟨f, 1228, 1259⟩

-- tests/conformance/cases/msr1-neg-run-reference-length-borrow.wf
def runLengthBorrow : Probe :=
  let f := caseFile "msr1-neg-run-reference-length-borrow"
  rejects "msr1-neg-run-reference-length-borrow" "MSR-1"
    [.decl (fnView "length_of"
      { params := [{ name := "bytes", kind := "&", ty := tyN "Run" [tyP "u8"] }],
        results := [{ name := "result", ty := tyP "u64" }], row := [.lit "reads", .binder "bytes", .lit ".len"] }
      [stmt (.letE "n" (.atom (.borrow (place "bytes" ⟨f, 75, 85⟩ [.referent, .field "len"])))) ⟨f, 66, 86⟩,
       stmt (.ret [.atom (rd "n" ⟨f, 96, 98⟩ [.referent])]) ⟨f, 89, 99⟩]
      ⟨f, 0, 101⟩),
     stdMain [] ⟨f, 103, 205⟩ ⟨f, 158, 203⟩]

-- tests/conformance/cases/type10-neg-page-count-reference.wf
def pageCountReference : Probe :=
  let f := caseFile "type10-neg-page-count-reference"
  rejects "type10-neg-page-count-reference" "MSR-1"
    [stdMain
      [stmt (.letE "pages" (.call (callW (here "box_paged_new") ⟨f, 67, 103⟩
         [("capacity", lit "4" "u64" ⟨f, 97, 102⟩)] [tyP "u8"]))) ⟨f, 55, 104⟩,
       stmt (.letE "count" (.atom (.borrow (place "pages" ⟨f, 120, 141⟩
         [.field "inner", .field "pages", .field "len"])))) ⟨f, 107, 142⟩,
       stmt (.letE "observed" (.atom (rd "count" ⟨f, 160, 166⟩ [.referent]))) ⟨f, 145, 167⟩]
      ⟨f, 0, 217⟩ ⟨f, 170, 215⟩]

-- tests/conformance/next/cases/msr1-pos-declared-ring-measure-borrows-in-order.wf
def ringMeasureBorrows : Probe :=
  let f := caseFile "msr1-pos-declared-ring-measure-borrows-in-order"
  let ringRef : Param := { name := "window", kind := "&", ty := tyN "Ring" [tyP "u8", [.const { left := .num 2 }]] }
  let u64Result (n : String) : Param := { name := n, ty := tyP "u64" }
  let borrowOf (x m : String) (s b : Site) : StmtW :=
    stmt (.letE x (.atom (.borrow (place "window" b [.referent, .field m])))) s
  let differs (x v code : String) (b : Nat) (whole ret : Site) : List StmtW :=
    let left := whole.start + 3
    let right := left + x.length + 4
    let stop := right + v.length + 4
    [stmt (.ifS (.infix "!=" (rd x ⟨f, left, left + x.length⟩) (lit v "u64" ⟨f, right, stop⟩) ⟨f, left, stop⟩) b (b + 1)) whole,
     stdExitWith code ret [b]]
  accepts "msr1-pos-declared-ring-measure-borrows-in-order"
    [.decl (fnView "measures"
      { params := [ringRef], results := [u64Result "length", u64Result "capacity", u64Result "origin"],
        row := [.lit "reads", .binder "window", .lit ".cap", .lit "reads", .binder "window", .lit ".head",
                .lit "reads", .binder "window", .lit ".len"] }
      [borrowOf "length_ref" "len" ⟨f, 140, 170⟩ ⟨f, 158, 169⟩,
       borrowOf "capacity_ref" "cap" ⟨f, 173, 205⟩ ⟨f, 193, 204⟩,
       borrowOf "origin_ref" "head" ⟨f, 208, 239⟩ ⟨f, 226, 238⟩,
       stmt (.ret [.atom (rd "length_ref" ⟨f, 249, 260⟩ [.referent]), .atom (rd "capacity_ref" ⟨f, 262, 275⟩ [.referent]),
         .atom (rd "origin_ref" ⟨f, 277, 288⟩ [.referent])]) ⟨f, 242, 289⟩]
      ⟨f, 0, 291⟩),
     stdMain
      ([stmt (.letE "ring" (.call (callW (here "ring_new") ⟨f, 359, 378⟩ [] [tyP "u8", [.const { left := .num 2 }]])))
         ⟨f, 348, 379⟩,
        stmt (.letList ["length", "capacity", "origin"] (callW (here "measures") ⟨f, 415, 438⟩
          [("window", .borrow (place "ring" ⟨f, 433, 437⟩))])) ⟨f, 382, 439⟩] ++
       differs "length" "0" "1" 0 ⟨f, 442, 516⟩ ⟨f, 467, 512⟩ ++
       differs "capacity" "2" "2" 2 ⟨f, 519, 595⟩ ⟨f, 546, 591⟩ ++
       differs "origin" "0" "3" 4 ⟨f, 598, 672⟩ ⟨f, 623, 668⟩)
      ⟨f, 293, 722⟩ ⟨f, 675, 720⟩]

-- tests/conformance/cases/type9-neg-runtime-slots-content-swap.wf
def slotsContentSwap : Probe :=
  let f := caseFile "type9-neg-runtime-slots-content-swap"
  let inner (x : String) (s : Site) : PlaceW := place x s [.field "inner"]
  rejects "type9-neg-runtime-slots-content-swap" "TYPE-9"
    [stdMain
      [boxSlotsNew "small" "u64" "1" ⟨f, 182, 219⟩ ⟨f, 170, 220⟩ ⟨f, 213, 218⟩,
       boxSlotsNew "large" "u64" "64" ⟨f, 235, 273⟩ ⟨f, 223, 274⟩ ⟨f, 266, 272⟩,
       stmt (.call (callW (here "swap") ⟨f, 277, 324⟩
         [("first", .borrow (inner "small" ⟨f, 290, 301⟩)), ("second", .borrow (inner "large" ⟨f, 312, 323⟩))]))
         ⟨f, 277, 325⟩,
       stmt (.forLoop none "i" (lit "0" "u64" ⟨f, 338, 343⟩) (lit "60" "u64" ⟨f, 345, 351⟩) 0) ⟨f, 328, 457⟩,
       stmt (.ifS (.infix "<" (rd "small" ⟨f, 362, 377⟩ [.field "inner", .field "len"])
           (rd "small" ⟨f, 380, 395⟩ [.field "inner", .field "cap"]) ⟨f, 362, 395⟩) 1 2) ⟨f, 359, 453⟩ [0],
       stmt (.call (callW (here "place_back") ⟨f, 404, 446⟩
         [("window", .borrow (inner "small" ⟨f, 424, 435⟩)), ("value", rd "i" ⟨f, 444, 445⟩)]))
         ⟨f, 404, 447⟩ [0, 1]]
      ⟨f, 0, 507⟩ ⟨f, 460, 505⟩]

-- tests/conformance/cases/type9-neg-function-actual-runtime-content-swap.wf
def functionActualSwap : Probe :=
  let f := caseFile "type9-neg-function-actual-runtime-content-swap"
  let slotsRef (x : String) : Param := { name := x, kind := "&", ty := tyN "Slots" [tyP "u64"] }
  let writesBoth : List STok := [.lit "writes", .binder "first", .lit "writes", .binder "second"]
  let inner (x : String) (s : Site) : PlaceW := place x s [.field "inner"]
  rejects "type9-neg-function-actual-runtime-content-swap" "TYPE-9"
    [.decl (fnView "apply"
      { generics := [{ name := "exchange", kind := "fn",
                       fnSig := some { params := [slotsRef "first", slotsRef "second"], results := [unitResult],
                                       row := writesBoth } }],
        params := [slotsRef "first", slotsRef "second"], results := [unitResult], row := writesBoth }
      [stmt (.call (callW (here "exchange") ⟨f, 290, 328⟩
         [("first", rd "first" ⟨f, 306, 311⟩), ("second", rd "second" ⟨f, 321, 327⟩)])) ⟨f, 290, 329⟩,
       returnUnit ⟨f, 339, 343⟩]
      ⟨f, 0, 346⟩),
     stdMain
      [boxSlotsNew "small" "u64" "1" ⟨f, 522, 559⟩ ⟨f, 510, 560⟩ ⟨f, 553, 558⟩,
       boxSlotsNew "large" "u64" "64" ⟨f, 575, 613⟩ ⟨f, 563, 614⟩ ⟨f, 606, 612⟩,
       stmt (.call (callW (here "apply") ⟨f, 617, 690⟩
         [("first", .borrow (inner "small" ⟨f, 656, 667⟩)), ("second", .borrow (inner "large" ⟨f, 678, 689⟩))]
         [.fnArg (here "swap") 1 :: tyN "Slots" [tyP "u64"]])) ⟨f, 617, 691⟩]
      ⟨f, 348, 741⟩ ⟨f, 694, 739⟩]

def type9Programs : List Probe :=
  [segmentsParameter, pagedField, zeroExtentArray, typeArgumentValue, typeArgumentReference, moveCellContent,
   capacityPlacement, runLengthBorrow, pageCountReference, ringMeasureBorrows, slotsContentSwap,
   functionActualSwap]

#eval show IO Unit from do
  let bad := (type9Programs.filter fun p => !p.agrees).map verdictLine
  unless bad.isEmpty do throw (IO.userError ("disagreeing: " ++ " | ".intercalate bad))

#guard type9Programs.all Probe.agrees

/-! ## OP-16

An `==` or a `!=` whose operands' type is not an equality type has no row
[OP-16], refused by the operation table's agreement [OP-7, part L5]. -/

/-- `fn main() -> return_value: ExitStatus pure`. -/
def returnValueSig : Sig := { mainSig with results := mainSig.results.map ({ · with name := "return_value" }) }

/-- `fn name(left: T, right: T) -> result: Bool pure { return left op right; }`,
the expression at `e` and the declaration's head at `head`. -/
def comparing (f : FileId) (name : String) (t : TyW) (op : String) (e head : Site) (generics : List Generic := [])
    (result : String := "result") : ItemView :=
  .decl (fnView name
    { generics, params := [{ name := "left", ty := t }, { name := "right", ty := t }],
      results := [{ name := result, ty := tyN "Bool" }], row := [.lit "pure"] }
    [stmt (.ret [.infix op (rd "left" ⟨f, e.start, e.start + 4⟩) (rd "right" ⟨f, e.stop - 5, e.stop⟩) e])
      ⟨f, e.start - 7, e.stop + 1⟩]
    head)

-- tests/conformance/cases/op16-neg-float-field.wf
def eqFloatField : Probe :=
  let f := caseFile "op16-neg-float-field"
  rejects "op16-neg-float-field" "OP-7"
    [.decl { kind := .struct, name := "EqFloat", site := ⟨f, 0, 46⟩,
             fields := [{ name := "count", ty := tyP "u32", site := ⟨f, 19, 30⟩ },
                        { name := "value", ty := tyP "f64", site := ⟨f, 33, 44⟩ }] },
     comparing f "compare" (tyN "EqFloat") "==" ⟨f, 122, 135⟩ ⟨f, 48, 138⟩,
     stdMain [] ⟨f, 140, 242⟩ ⟨f, 195, 240⟩]

-- tests/conformance/cases/op16-neg-box.wf
def eqBox : Probe :=
  let f := caseFile "op16-neg-box"
  rejects "op16-neg-box" "OP-7"
    [comparing f "compare" (tyN "Box" [tyP "u32"]) "==" ⟨f, 76, 89⟩ ⟨f, 0, 92⟩,
     stdMain [] ⟨f, 94, 196⟩ ⟨f, 149, 194⟩]

-- tests/conformance/cases/op16-neg-nocopy-struct.wf
def eqNocopyStruct : Probe :=
  let f := caseFile "op16-neg-nocopy-struct"
  rejects "op16-neg-nocopy-struct" "OP-7"
    [.decl { kind := .struct, name := "EqOwned", modifier := .nocopy, site := ⟨f, 0, 39⟩,
             fields := [{ name := "value", ty := tyP "u32", site := ⟨f, 26, 37⟩ }] },
     comparing f "compare" (tyN "EqOwned") "==" ⟨f, 115, 128⟩ ⟨f, 41, 131⟩,
     stdMain [] ⟨f, 133, 235⟩ ⟨f, 188, 233⟩]

-- tests/conformance/cases/op16-neg-nocopy-enum.wf
def eqNocopyEnum : Probe :=
  let f := caseFile "op16-neg-nocopy-enum"
  rejects "op16-neg-nocopy-enum" "OP-7" (caseAliases ⟨f, 0, 44⟩ ⟨f, 45, 91⟩ ++
    [.decl { kind := .enum, name := "PayloadEq", modifier := .nocopy, site := ⟨f, 93, 116⟩,
             variants := ["PayloadEmpty", "PayloadValue"],
             fields := [{ name := "value", ty := tyP "u32", variant := some "PayloadValue", site := ⟨f, 150, 160⟩ }] },
     comparing f "compare" (tyN "PayloadEq") "==" ⟨f, 371, 384⟩ ⟨f, 166, 240⟩ (result := "return_value"),
     .decl (mainView [exitWith "0" ⟨f, 436, 467⟩] ⟨f, 389, 433⟩ returnValueSig)])

-- tests/conformance/cases/op16-neg-generic-copy-bound.wf
def eqGenericCopy : Probe :=
  let f := caseFile "op16-neg-generic-copy-bound"
  rejects "op16-neg-generic-copy-bound" "OP-7"
    [comparing f "same" (tyN "T") "==" ⟨f, 68, 81⟩ ⟨f, 0, 84⟩ [{ name := "T", bound := some "copy" }],
     stdMain [] ⟨f, 86, 188⟩ ⟨f, 141, 186⟩]

-- tests/conformance/cases/op16-pos-equality-bool-parameters.wf
def eqBoolParameters : Probe :=
  let f := caseFile "op16-pos-equality-bool-parameters"
  accepts "op16-pos-equality-bool-parameters" (caseAliases ⟨f, 0, 44⟩ ⟨f, 45, 91⟩ ++
    [comparing f "compare" (tyN "Bool") "==" ⟨f, 167, 180⟩ ⟨f, 93, 157⟩ (result := "return_value"),
     .decl (mainView [exitWith "0" ⟨f, 232, 263⟩] ⟨f, 185, 229⟩ returnValueSig)])

-- tests/conformance/cases/op16-pos-opaque-struct.wf
def eqOpaqueStruct : Probe :=
  let f := caseFile "op16-pos-opaque-struct"
  accepts "op16-pos-opaque-struct"
    [.decl { kind := .struct, name := "EqHidden", isOpaque := true, site := ⟨f, 0, 40⟩,
             fields := [{ name := "value", ty := tyP "u32", site := ⟨f, 27, 38⟩ }] },
     comparing f "compare" (tyN "EqHidden") "==" ⟨f, 118, 131⟩ ⟨f, 42, 134⟩,
     stdMain [] ⟨f, 136, 238⟩ ⟨f, 191, 236⟩]

-- tests/conformance/cases/op16-pos-fieldless-opaque-struct.wf
def eqFieldlessOpaque : Probe :=
  let f := caseFile "op16-pos-fieldless-opaque-struct"
  accepts "op16-pos-fieldless-opaque-struct"
    [.decl { kind := .struct, name := "EqEmpty", isOpaque := true, site := ⟨f, 0, 25⟩ },
     comparing f "same" (tyN "EqEmpty") "==" ⟨f, 98, 111⟩ ⟨f, 27, 114⟩,
     comparing f "different" (tyN "EqEmpty") "!=" ⟨f, 192, 205⟩ ⟨f, 116, 208⟩,
     stdMain [] ⟨f, 210, 312⟩ ⟨f, 265, 310⟩]

def op16Programs : List Probe :=
  [eqFloatField, eqBox, eqNocopyStruct, eqNocopyEnum, eqGenericCopy, eqBoolParameters, eqOpaqueStruct,
   eqFieldlessOpaque]

#eval show IO Unit from do
  let bad := (op16Programs.filter fun p => !p.agrees).map verdictLine
  unless bad.isEmpty do throw (IO.userError ("disagreeing: " ++ " | ".intercalate bad))

#guard op16Programs.all Probe.agrees

/-- The rejection a probe's program gets, if it gets one. -/
def rejectionOf (pr : Probe) : Option Rejection :=
  match pr.program.map runProbe with
  | some (.reject r) => some r
  | _ => none

-- TYPE-9 names the refused part below the field's type: the element of a
-- zero-capacity array, its cell admitting only a cell's content.
#guard (rejectionOf zeroExtentArray).any fun r => r.rule == "TYPE-9" &&
  r.payload == ["type", reprStr (Kernel.Payload.placement (Kernel.Ty.prelude "Slots" [.int 8 false]) .element
    [.cellContent])] && r.repair == some (reprStr Kernel.Repair.given)
-- TYPE-9 rejects the caller's move at the consumed place before entry
-- checks. The callee's own inspection still refuses T at a value parameter.
#guard
  let t := Kernel.Ty.prelude "Slots" [Kernel.Ty.u8]
  let payload := reprStr (Kernel.Payload.placement t .valueParam [.cellContent])
  let site : Site := ⟨caseFile typeArgumentValue.id, 202, 212⟩
  let caller : Rejection :=
    { rule := "TYPE-9", site, payload := ["place", payload], repair := some (reprStr Kernel.Repair.given) }
  rejectionOf typeArgumentValue == some caller &&
    typeArgumentValue.program.any fun p =>
      let key : Inst := ⟨.decl Kernel.bundleModule "consume", [t.toTyRef 0], []⟩
      match Kernel.chapter6InstanceCheck fixtureParams l3Fixture (p.typed fixtureParams l3Fixture) key with
      | [r] => r.rule == "TYPE-9" && r.payload == ["targ", payload] && r.repair == some (reprStr Kernel.Repair.given)
      | _ => false
#guard (rejectionOf moveCellContent).any fun r =>
  r.rule == "TYPE-9" && r.site == ⟨caseFile moveCellContent.id, 453, 460⟩ &&
  r.payload == ["place", reprStr (Kernel.Payload.placement (Kernel.Ty.prelude "Slots" [Kernel.Ty.u64])
    .binding [.cellContent])]
-- MSR-1 names the measure.
#guard (rejectionOf runLengthBorrow).any fun r =>
  r.rule == "MSR-1" && r.payload == ["place", reprStr (Kernel.Payload.measure "len")]
-- The page count is the measure `pages.len` of the place `pages` follows.
#guard (rejectionOf pageCountReference).any fun r =>
  r.rule == "MSR-1" && r.payload == ["place", reprStr (Kernel.Payload.measure "pages.len")]
-- An exchange's operand supplies its type argument, refused at the call; a
-- function-kind actual writes it, refused at the written argument.
#guard (rejectionOf slotsContentSwap).any fun r => r.rule == "TYPE-9" &&
  r.payload == ["call", reprStr (Kernel.Payload.placement (Kernel.Ty.prelude "Slots" [.int 64 false]) .exchangeOperand
    [.cellContent])]
#guard (rejectionOf functionActualSwap).any fun r => r.rule == "TYPE-9" &&
  r.payload == ["targ", reprStr (Kernel.Payload.placement (Kernel.Ty.prelude "Slots" [.int 64 false]) .exchangeOperand
    [.cellContent])]
-- OP-16's repair names the first field that is not an equality type, `f64`,
-- and the type itself where its declaration removes copy.
#guard (rejectionOf eqFloatField).any fun r => r.rule == "OP-7" &&
  r.repair == some (reprStr (Kernel.Repair.eqPart (.float 64)))
#guard (rejectionOf eqNocopyStruct).any fun r => r.rule == "OP-7" &&
  r.repair == some (reprStr (Kernel.Repair.eqPart (.named (.program Kernel.bundleModule "EqOwned") [] [] [])))
-- CONST-2: a STRING of another byte length is repaired with its byte length,
-- five for `café`; a STRING for `u32` elements has no byte length to state.
#guard (rejectionOf constUtf8Length).any fun r =>
  r.rule == "CONST-2" && r.repair == some (reprStr (Kernel.Repair.stringLength 5))
#guard (rejectionOf constStringU32).any fun r => r.rule == "CONST-2" && r.repair == some (reprStr Kernel.Repair.given)
-- A const item is no assignment's target: the payload names the const.
#guard (rejectionOf constSetTarget).any fun r =>
  r.rule == "CONST-2" && r.payload == ["target", reprStr (Kernel.Payload.constCondition (.written "answer"))]

/-! ## Whole rejections

Selected whole rejections: the rule, site and payload. -/

-- tests/conformance/cases/type2-neg-box-constructor-call.wf
def type2Whole : Rejection :=
  let f := caseFile "type2-neg-box-constructor-call"
  { rule := "TYPE-2", site := ⟨f, 526, 550⟩, payload := ["condition 1", "Box"] }

-- TYPE-2 condition 2 points at the statement, including the binding.
def type2DestructuringWhole : Rejection :=
  let f := caseFile "type2-neg-box-destructuring-let"
  { rule := "TYPE-2", site := ⟨f, 634, 661⟩, payload := ["condition 2", "Box"] }

-- tests/conformance/cases/type5-neg-constructor-call-boundary-1.wf
def type5Whole : Rejection :=
  let f := caseFile "type5-neg-constructor-call-boundary-1"
  { rule := "TYPE-5", site := ⟨f, 164, 178⟩,
    payload := ["condition 6", (Kernel.DeclId.program Kernel.bundleModule "Empty").text, "0 arguments after the name",
      "1 after `::`"] }

-- tests/conformance/cases/type6-neg-shadow.wf
def type6Whole : Rejection :=
  let f := caseFile "type6-neg-shadow"
  { rule := "TYPE-6", site := ⟨f, 218, 232⟩, payload := ["condition 4", "a", "lexical name", "value", "a"] }

-- tests/conformance/cases/type7-neg-deref-nonref.wf
def type7Whole : Rejection :=
  let f := caseFile "type7-neg-deref-nonref"
  { rule := "TYPE-7", site := ⟨f, 399, 401⟩, payload := ["condition 3", "i32", "no reference"] }

-- tests/conformance/cases/type8-neg-paged-run-field.wf
def type8Whole : Rejection :=
  let f := caseFile "type8-neg-paged-run-field"
  { rule := "TYPE-8", site := ⟨f, 18, 32⟩, payload := ["Run<u64>", "field"] }

-- tests/conformance/cases/win2-neg-window-part-write-target.wf
def type10Whole : Rejection :=
  let f := caseFile "win2-neg-window-part-write-target"
  { rule := "TYPE-10", site := ⟨f, 364, 370⟩, payload := ["next", "write"] }

-- tests/conformance/cases/set1-neg-counted-binder-write.wf
def set1Whole : Rejection :=
  let f := caseFile "set1-neg-counted-binder-write"
  { rule := "SET-1", site := ⟨f, 277, 278⟩,
    payload := ["condition 1", "counted-loop binder", "owned value binding",
      "referent of a reference parameter whose row writes it",
      "referent of a local reference variable whose path is writable-rooted"] }

-- tests/conformance/cases/const1-neg-eval-overflow.wf
def const1Whole : Rejection :=
  let f := caseFile "const1-neg-eval-overflow"
  { rule := "CONST-1", site := ⟨f, 93, 274⟩,
    payload := ["condition 4", "n * 2", "18446744073709551616", "u64"] }

-- tests/conformance/cases/fn2-neg-trailing-type-argument.wf
def fn2Whole : Rejection :=
  let f := caseFile "fn2-neg-trailing-type-argument"
  { rule := "FN-2", site := ⟨f, 253, 286⟩,
    payload := ["condition 1", "generic", "[type]", "[type, type]"] }

-- tests/conformance/cases/fn3-neg-missing-binding.wf
def fn3Whole : Rejection :=
  let f := caseFile "fn3-neg-missing-binding"
  { rule := "FN-3", site := ⟨f, 182, 228⟩, payload := ["condition 5", "second"] }

-- tests/conformance/cases/fn3-neg-formal-generic-header-2.wf
def fn3HeaderFormalWhole : Rejection :=
  let f := caseFile "fn3-neg-formal-generic-header-2"
  Kernel.condRej "FN-3" 8 ⟨f, 111, 140⟩ ["Generic", "make"]

-- tests/conformance/cases/fn4-neg-function-signature-mismatch.wf
def fn4Whole : Rejection :=
  let f := caseFile "fn4-neg-function-signature-mismatch"
  { rule := "FN-4", site := ⟨f, 252, 268⟩, payload := ["condition 1", "select", "parameter 0"] }

-- tests/conformance/cases/fn5-neg-ambiguous-formal-member.wf
def fn5Whole : Rejection :=
  let f := caseFile "fn5-neg-ambiguous-formal-member"
  { rule := "FN-5", site := ⟨f, 269, 295⟩, payload := ["condition 2", "Reader", "2 applications in scope"] }

-- tests/conformance/cases/fn6-neg-growing-function-argument.wf
def fn6Whole : Rejection :=
  let f := caseFile "fn6-neg-growing-function-argument"
  let nested := DeclRef.decl Kernel.bundleModule "nested"
  { rule := "FN-6", site := ⟨f, 169, 201⟩
    payload := [nested.text, nested.text, L3.ArgumentTable.render (.function nested [.fnParam 0])]
    repair := some "At this use, replace expanded argument 1 with a closed argument of the required kind satisfying the callee's bounds." }

def wholeRejections : List (Probe × Rejection) :=
  [(boxConstructorCall, type2Whole), (boxDestructuring, type2DestructuringWhole),
   (constructorCallBoundary, type5Whole), (type6Shadow, type6Whole),
   (derefNonReference, type7Whole), (pagedRunField, type8Whole), (windowPartWrite, type10Whole),
   (countedBinderWrite, set1Whole), (constEvalOverflow, const1Whole), (trailingTypeArgument, fn2Whole),
   (missingBinding, fn3Whole), (formalInHeader, fn3HeaderFormalWhole), (signatureMismatch, fn4Whole),
   (ambiguousMember, fn5Whole), (growingFunctionArgument, fn6Whole)]

#eval show IO Unit from do
  let bad := wholeRejections.filterMap fun (pr, r) =>
    match pr.program.map runProbe with
    | some (.reject r') => if r' == r then none else some (verdictLine pr)
    | _ => some (verdictLine pr)
  unless bad.isEmpty do throw (IO.userError ("whole rejections differ: " ++ " | ".intercalate bad))

#guard wholeRejections.all fun (pr, r) => pr.program.map runProbe == some (.reject r)

/-! ## Conditions no case rejects for

Each rejecting condition of chapter 6's rules that no single-record case of
the manifest rejects for, with the reason it has no probe. -/

def notProbed : List (String × String) :=
  [("TYPE-2 condition 4", "no case declares a type that is a proper part of itself (#484)"),
   ("TYPE-5 condition 1", "no case writes a type name whose lookup fails"),
   ("TYPE-5 condition 5", "no case binds a list of another length than the call's results"),
   ("TYPE-6 condition 1", "no case declares a reserved name"),
   ("TYPE-6 condition 2", "no case binds a field binder that is not fresh"),
   ("TYPE-6 condition 6", "no case looks up a candidate that is admissible but not visible"),
   ("TYPE-7 condition 4", "no case assigns a reference variable a right side that forms no reference"),
   ("SET-1 condition 3", "no case writes through a dead root other than the complete owned binding"),
   ("CONST-1 condition 1", "no case writes a const argument name whose lookup fails"),
   ("FN-2 condition 3", "no case writes a literal at a type parameter with no numeric bound"),
   ("FN-3 condition 2", "no case repeats an interface member"),
   ("FN-3 condition 6", "no case writes a raw function argument that denotes nothing"),
   ("FN-3 condition 7", "no case writes a cycle of binding expansions"),
   ("FN-5 condition 1", "no case calls a member its interface does not declare")]

/-! ## Constructed programs

Programs no manifest case writes, each for one property of the judgments:
their sites are spans of no file. -/

def constructedFile : FileId := ([], "constructed.wf")

def cat (a b : Nat) : Site := ⟨constructedFile, a, b⟩

def constructed (items : List ItemView) : Program :=
  bundleProgram constructedFile { items := caseAliases (cat 0 1) (cat 1 2) ++ items }

def rejectsBy (p : Program) (rule : String) : Bool :=
  match runProbe p with
  | .reject r => r.rule == rule
  | _ => false

/-- `enum A { Dup(); Dup(); }` beside `main`, whose body writes `a^` of an
`i32` binding when `bad` holds: an inventory-stage fault of TYPE-6 and a
semantic-stage fault of TYPE-7. -/
def stageOrder (dup bad : Bool) : Program :=
  constructed
    [.decl { kind := .enum, name := "A", variants := if dup then ["Dup", "Dup"] else ["Dup"], site := cat 10 20 },
     .decl (mainView
      ([stmt (.letE "a" (.atom (lit "42" "i32" (cat 30 36)))) (cat 30 37)] ++
       (if bad then [stmt (.letE "v" (.atom (rd "a" (cat 40 42) [.referent]))) (cat 38 43)] else []) ++
       [exitWith "0" (cat 50 80)]) (cat 21 29))]

-- The inventory stage comes before the semantic stage [DIAG-4]: with both
-- faults the verdict is TYPE-6's, and each alone gives its own rule.
#guard rejectsBy (stageOrder true true) "TYPE-6"
#guard rejectsBy (stageOrder true false) "TYPE-6"
#guard rejectsBy (stageOrder false true) "TYPE-7"
#guard runProbe (stageOrder false false) == .accept

/-- A root module that declares `struct Point { x: u64; }` and a module
`data` whose interface declares a public struct of the same spelling;
`main` constructs one of each. -/
def twoPoints : Program :=
  let pointIn (f : FileId) (pub : Bool) (a : Nat) : ItemView :=
    .decl { kind := .struct, name := "Point", isPublic := pub, site := ⟨f, a, a + 14⟩,
            fields := [{ name := "x", isPublic := pub, ty := tyP "u64", site := ⟨f, a + 15, a + 22⟩ }] }
  moduleProgram [[], ["data"]] [rootMain, rootIface, graphFile, dataIface] (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := [pointIn dataIface true 0] }),
     (rootMain, { items := caseAliases ⟨rootMain, 0, 1⟩ ⟨rootMain, 1, 2⟩ ++
        [pathAlias "data" false ["data"] rootMain 2 3, pointIn rootMain false 10,
         .decl (mainView
          [stmt (.letE "a" (.call (callW (here "Point") ⟨rootMain, 40, 50⟩ [("x", lit "1" "u64" ⟨rootMain, 45, 50⟩)])))
             ⟨rootMain, 36, 51⟩,
           stmt (.letE "b" (.call (callW ⟨.ident "data", ["Point"]⟩ ⟨rootMain, 60, 76⟩
             [("x", lit "2" "u64" ⟨rootMain, 70, 75⟩)]))) ⟨rootMain, 52, 77⟩,
           exitWith "0" ⟨rootMain, 80, 110⟩] ⟨rootMain, 33, 35⟩)] }),
     (rootIface, rootInterface rootIface)]

-- Two modules' same-spelled structs are two types: the program is accepted,
-- their identities differ, and `main`'s two bindings have distinct types.
#guard runProbe twoPoints == .accept
#guard ((Kernel.Inventory.ofProgram fixtureParams l3Fixture twoPoints).decls.map (·.1)).filter
    (fun d => d == .program rootMod "Point" || d == .program dataMod "Point") ==
  [.program rootMod "Point", .program dataMod "Point"] ||
  ((Kernel.Inventory.ofProgram fixtureParams l3Fixture twoPoints).decls.map (·.1)).filter
    (fun d => d == .program rootMod "Point" || d == .program dataMod "Point") ==
  [.program dataMod "Point", .program rootMod "Point"]
#guard [[.head (DeclRef.decl rootMod "Point").text 0], [.head (DeclRef.decl dataMod "Point").text 0]].all
  (derivedTypes twoPoints rootMod rootMain "main").contains

/-- `struct P<T> { x: T; }` and `struct S { p: P<S>; }`: `S` holds `P<S>`,
which holds `S`. -/
def layoutCycle : Program :=
  constructed
    [.decl { kind := .struct, name := "P", header := { generics := [{ name := "T" }] },
             site := cat 10 20, fields := [{ name := "x", ty := tyN "T", site := cat 21 26 }] },
     .decl { kind := .struct, name := "S", site := cat 30 40,
             fields := [{ name := "p", ty := tyN "P" [tyN "S"], site := cat 41 49 }] },
     .decl (mainView [exitWith "0" (cat 60 90)] (cat 50 59))]

-- TYPE-2's condition 4 reports a layout cycle at the field `p` that closes it.
#guard match runProbe layoutCycle with
  | .reject r => r.rule == "TYPE-2" && r.site == cat 41 49
  | _ => false

/-- A recursive function called at `u8` whose recursive call wraps its
type parameter in `Option`. -/
def growingAs (name : String) : Program :=
  constructed
    [.decl (fnView name
      { generics := [{ name := "T" }], results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }
      [stmt (.ret [.call (callW (here name) (cat 20 40) [] [tyN "Option" [tyN "T"]])]) (cat 13 41)] (cat 10 12)),
     .decl (mainView
      [stmt (.call (callW (here name) (cat 60 75) [] [tyP "u8"])) (cat 60 76), exitWith "0" (cat 80 110)]
      (cat 50 59))]

-- The old probe's name competes with the PRE-1 window function. Keep that
-- collision and reach FN-6 with the very same recursion under a fresh name.
#guard match runProbe (growingAs "grow") with
  | .reject r => r.rule == "TYPE-6" && r.site == cat 10 12 && r.payload.contains "prelude::grow"
  | _ => false
#guard match runProbe (growingAs "wrap_again") with
  | .reject r => r.rule == "FN-6" && r.site == cat 20 40
  | _ => false

-- A source struct also adds a constructor. A bare prelude variant of
-- the same spelling competes with it in that domain.
#guard match runProbe (constructed
    [.decl { kind := .struct, name := "Open", site := cat 10 20 },
     .decl (mainView [exitWith "0" (cat 30 60)] (cat 21 29))]) with
  | .reject r => r.rule == "TYPE-6" && r.site == cat 10 20 && r.payload.contains "prelude::Open"
  | _ => false

-- The same constructor lookup must recover the generic payload's owner.
-- Only the literal suffix changes in the second program.
private def preludeVariants (suffix : String) : Program :=
  constructed [.decl (mainView
    [letCall "d" (callW (here "Open") (cat 30 36)) (cat 22 37),
     letCall "yes" (callW (here "True") (cat 50 56)) (cat 40 57),
     letCall "no" (callW (here "False") (cat 69 76)) (cat 60 77),
     letCall "item" { callW (here "Some") (cat 90 112)
       [("value", lit "1" suffix (cat 106 111))] with bare := [tyP "u8"] } (cat 80 113),
     exitWith "0" (cat 120 150)] (cat 10 19))]

#guard runProbe (preludeVariants "u8") == .accept
#guard match runProbe (preludeVariants "u16") with
  | .reject r => r.rule == "TYPE-5" && r.site == cat 106 111
  | _ => false

-- FN-6's table: at position 0, the caller's parameter 0 forwarded unchanged
-- and a closed term are admitted; another parameter, or a term over one, is not.
private def slotZero (a : L3.Argument) : Bool :=
  L3.admitted [a.kind, a.kind] [a.kind] 0 a

#guard [L3.Argument.typeParam 0, .int 64 false, .nominal (.prelude "Option") [.int 64 false],
    .constant (.lit 3), .constant (.param 0)].all slotZero
#guard ![L3.Argument.typeParam 1, .nominal (.prelude "Option") [.typeParam 0], .constant (.param 1),
    .constant (.op "*" (.param 0) (.lit 2))].any slotZero

-- CONST-1: a symbolic argument is identified by its operation and ordered
-- terms, so `n * 2` and `2 * n` are two arguments and two instances.
#guard (Kernel.CArg.op "*" (.param 0) (.lit 2)).toTyRef 1 != (Kernel.CArg.op "*" (.lit 2) (.param 0)).toTyRef 1
#guard Kernel.CArg.op "*" (.param 0) (.lit 2) != Kernel.CArg.op "*" (.lit 2) (.param 0)

/-- `interface G<U: copy> {}` and `fn f<T, interface G<T>>() -> r: unit`,
whose generic list declares `T` twice. -/
def paramBesideGroup : Program :=
  constructed
    [.decl { kind := .interface, name := "G", header := { generics := [{ name := "U", bound := some "copy" }] },
             site := cat 10 20 },
     .decl (fnView "f"
      { generics := [{ name := "T" }, { name := "G", kind := "interface", group := some (here "G"), binders := ["T"] }],
        results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }
      [stmt (.ret [.atom (lit "unit" "" (cat 40 44))]) (cat 33 45)] (cat 21 32)),
     .decl (mainView [exitWith "0" (cat 60 90)] (cat 50 59))]

-- A type parameter and a group's binder compete in one generic list [TYPE-6].
#guard rejectsBy paramBesideGroup "TYPE-6"

/-- The name Box is an alias for the interface G. The constructor entry
for Box must not supply a second nominal target
for the field spelling Box<T> alongside the group forwarding T. -/
private def groupFieldScope : NameScope :=
  let group := ifaceView "G" [] ⟨rootMain, 10, 20⟩ [{ name := "U" }]
  let holder : DeclView :=
    { kind := .struct, name := "Holder", site := ⟨rootMain, 21, 60⟩,
      header := { generics := [{ name := "G", kind := "interface", group := some (here "G"), binders := ["T"] }] },
      fields := [{ name := "x", ty := tyN "Box" [tyN "T"], site := ⟨rootMain, 40, 50⟩ }] }
  let p := moduleProgram [[]] [rootMain, rootIface, graphFile] (mainGraph "main" false)
    [(rootMain, { items := [pathAlias "Box" true ["G"] rootMain 0 9, .decl group, .decl holder] }),
     (rootIface, {})]
  NameScope.of fixtureParams l3Fixture p rootMod rootMain holder

#guard match expandArgs groupFieldScope none default [tyN "Box" [tyN "T"]] with
  | (some [.ty (.param 0)], []) => true
  | _ => false
#guard match elabTy groupFieldScope none default (tyN "Box" [tyN "T"]) with
  | .error (some r) => r.rule == "TYPE-5" &&
      r.payload == ["condition 1", "Box", "type name", "generic type", "nominal type", "interface"]
  | _ => false

/-- An unlabeled loop, then `loop @outer { loop { break @label; } }`, before
`main`'s return. -/
def labeled (label : String) : Program :=
  constructed
    [.decl (mainView
      [stmt (.loop none 9) (cat 10 13),
       stmt (.brk none) (cat 14 20) [9],
       stmt (.loop (some "outer") 0) (cat 21 34),
       stmt (.loop none 1) (cat 35 41) [0],
       stmt (.brk (some label)) (cat 42 56) [0, 1],
       exitWith "0" (cat 60 90)] (cat 2 9))]

-- A labeled lookup passes the inner unlabeled loop to the enclosing loop
-- that carries the label, and a label no loop carries is TYPE-6's.
#guard runProbe (labeled "outer") == .accept
#guard rejectsBy (labeled "missing") "TYPE-6"

/-- TYPE-6's lookup of `a` in type6-neg-shadow's `main` at statement `j`. A
program with two visible candidates is refused by the inventory stage's
condition 4 before any lookup's failure is selected, so no verdict shows
which of them a lookup takes. -/
def shadowLookup (j : Nat) : Option (Except Miss Found) :=
  let f := caseFile "type6-neg-shadow"
  type6Shadow.program.bind fun p =>
    (p.unitModules.head?.bind fun m => ((p.view f).decls.find? (·.name == "main")).map fun d =>
      Kernel.lookup (Kernel.NameScope.of fixtureParams l3Fixture p m f d)
        { path := here "a", domain := .lexical, admits := [.value], role := "value", point := some j,
          site := ⟨f, 0, 0⟩ })

-- The lookup succeeds only with exactly one visible candidate: at the second
-- `let a` only the first is visible and is found; after it both are, and the
-- lookup fails.
#guard match shadowLookup 1 with
  | some (.ok (.local l)) => l.point == some 0
  | _ => false
#guard match shadowLookup 2 with
  | some (.error (.absent _)) => true
  | _ => false

/-- `const f: f64 = 1.5_suffix;` beside `main`. -/
def floatConst (suffix : String) : Program :=
  constructed
    [.decl { kind := .constDecl, name := "f", constTy := tyP "f64", cvalue := [.float "1.5" suffix],
             site := cat 10 30 },
     .decl (mainView [exitWith "0" (cat 60 90)] (cat 50 59))]

-- A float const's `cvalue` is read with its suffix's width, and CONST-2 judges
-- it with part L5's float values: a literal of its type's width defines a
-- value, and one of another width defines none, refused at the const.
#guard runProbe (floatConst "f64") == .accept
#guard match runProbe (floatConst "f32") with
  | .reject r => r.rule == "CONST-2" && r.site == cat 10 30
  | _ => false

/-! ## CONST-2: another module's const

An IDENT resolves when its lookup finds a const, whatever that const's value,
and another module's const has the type and value CONST-2 gives it in its
module's interface record, which no implementation record of that module
changes [MOD-8]. -/

def dataConsts : FileId := (["data"], "consts.wf")

/-- `const name: ty = cvalue;` in record `f`, public when `pub`. -/
def constIn (f : FileId) (pub : Bool) (name : String) (ty : TyW) (cv : List CVTok) (a : Nat) : ItemView :=
  .decl { kind := .constDecl, name, isPublic := pub, constTy := ty, cvalue := cv, site := ⟨f, a, a + 20⟩ }

/-- A module `data` whose interface declares `iface` and whose implementation
record `consts.wf`, written when `impl` is not empty, declares `impl`, and a
root module whose `main.wf` writes `alias x = data::x;` and
`const t: tTy = x;` beside `main`. -/
def otherConst (iface impl : List ItemView) (x : String) (tTy : TyW) : Program :=
  let implFiles := if impl.isEmpty then [] else [dataConsts]
  moduleProgram [[], ["data"]] ([rootMain, rootIface, graphFile, dataIface] ++ implFiles)
    (dataGraph [pkgP ["data"], stdP ["process"]])
    ([(dataIface, { items := iface })] ++ implFiles.map (fun f => (f, { items := impl })) ++
     [(rootMain, { items := caseAliases ⟨rootMain, 0, 1⟩ ⟨rootMain, 1, 2⟩ ++
        [pathAlias x false ["data", x] rootMain 2 3,
         .decl { kind := .constDecl, name := "t", constTy := tTy, cvalue := [.ident x], site := ⟨rootMain, 10, 30⟩ },
         .decl (mainView [exitWith "0" ⟨rootMain, 60, 90⟩] ⟨rootMain, 50, 59⟩)] }),
      (rootIface, rootInterface rootIface)])

/-- `public const pi: f64 = 3.0_f64;` in `data`'s interface. -/
def piConst : ItemView := constIn dataIface true "pi" (tyP "f64") [.float "3.0" "f64"] 0

-- Another module's float const read through an alias defines a value of its
-- type, and so does one defined by an IDENT naming a const of its interface.
#guard runProbe (otherConst [piConst] [] "pi" (tyP "f64")) == .accept
#guard runProbe (otherConst [constIn dataIface true "pi" (tyP "f64") [.ident "q"] 0,
    constIn dataIface true "q" (tyP "f64") [.float "3.0" "f64"] 30] [] "pi" (tyP "f64")) == .accept
-- A `u8` const naming another module's `f64` const defines no value: CONST-2
-- refuses it in the semantic stage at the const, its lookup having resolved.
#guard match runProbe (otherConst [piConst] [] "pi" (tyP "u8")) with
  | .reject r => r.rule == "CONST-2" && r.site == ⟨rootMain, 10, 30⟩ && r.payload.head? == some "cvalue"
  | _ => false
-- An IDENT naming another module's const that has no value there resolves:
-- the program is refused for no value, in the semantic stage, never as an
-- unresolved IDENT, which the resolution stage would report first.
#guard match runProbe (otherConst [constIn dataIface true "c" (tyP "u8") [.num 1 "u16"] 0] [] "c" (tyP "u8")) with
  | .reject r => r.rule == "CONST-2" && r.payload.head? == some "cvalue"
  | _ => false

def moreIface : FileId := (["more"], "module.wfm")
def rootConsts : FileId := ([], "consts.wf")

/-- Modules `data` and `more`, whose interfaces declare `public const lim:
u8 = 1_u8;` and `public const lim: u64 = 2_u64;`, and a root module whose
`main.wf` writes `alias lim = data::lim; const p: u8 = lim;` and whose
`consts.wf` writes `alias lim = more::lim; const q: u64 = lim;`: an alias
binds its spelling in its own record alone [MOD-4]. -/
def oneSpellingTwoRecords : Program :=
  moduleProgram [[], ["data"], ["more"]] [rootMain, rootIface, graphFile, dataIface, moreIface, rootConsts]
    { rows := [row ["data"] [], row ["more"] [], row [] [pkgP ["data"], pkgP ["more"], stdP ["process"]]],
      entries := [entryOf "main" ["main"] false] }
    [(dataIface, { items := [constIn dataIface true "lim" (tyP "u8") [.num 1 "u8"] 0] }),
     (moreIface, { items := [constIn moreIface true "lim" (tyP "u64") [.num 2 "u64"] 0] }),
     (rootMain, { items := caseAliases ⟨rootMain, 0, 1⟩ ⟨rootMain, 1, 2⟩ ++
        [pathAlias "lim" false ["data", "lim"] rootMain 2 3,
         .decl { kind := .constDecl, name := "p", constTy := tyP "u8", cvalue := [.ident "lim"], site := ⟨rootMain, 10, 30⟩ },
         .decl (mainView [exitWith "0" ⟨rootMain, 60, 90⟩] ⟨rootMain, 50, 59⟩)] }),
     (rootConsts, { items := [pathAlias "lim" false ["more", "lim"] rootConsts 0 1,
         .decl { kind := .constDecl, name := "q", constTy := tyP "u64", cvalue := [.ident "lim"],
                 site := ⟨rootConsts, 10, 30⟩ }] }),
     (rootIface, rootInterface rootIface)]

-- Each IDENT reads the const its own record's lookup finds: `p` reads
-- `data`'s `u8` const and `q` `more`'s `u64` const, and both define values.
#guard runProbe oneSpellingTwoRecords == .accept

/-- A root module whose `main.wf` writes `alias w = pkg::target;` and the consts
`items` beside `main`: a record may name its own module [MOD-4]. -/
def ownAlias (target : String) (items : List ItemView) : Program :=
  moduleProgram [[]] [rootMain, rootIface, graphFile] (mainGraph "main" false)
    [(rootMain, { items := caseAliases ⟨rootMain, 0, 1⟩ ⟨rootMain, 1, 2⟩ ++
        [pathAlias "w" false [target] rootMain 2 3] ++ items ++
        [.decl (mainView [exitWith "0" ⟨rootMain, 80, 110⟩] ⟨rootMain, 70, 79⟩)] }),
     (rootIface, rootInterface rootIface)]

-- An IDENT that reads its own module's const through an alias reads that
-- const: `const width: u8 = 4_u8; const t: u8 = w;` is accepted, and
-- `const a: u8 = w; const b: u8 = a;` with `w` bound to `b` is a dependency
-- cycle, refused at `a`, the first const on it.
#guard runProbe (ownAlias "width" [constIn rootMain false "width" (tyP "u8") [.num 4 "u8"] 10,
    constIn rootMain false "t" (tyP "u8") [.ident "w"] 40]) == .accept
#guard match runProbe (ownAlias "b" [constIn rootMain false "a" (tyP "u8") [.ident "w"] 10,
    constIn rootMain false "b" (tyP "u8") [.ident "a"] 40]) with
  | .reject r => r.rule == "CONST-2" && r.site == ⟨rootMain, 10, 30⟩ && r.payload.head? == some "const item"
  | _ => false

/-- `data`'s interface writes `public const pi: f64 = q;` and declares no `q`;
its implementation record declares `const q: f64 = 3.0_f64;` when `withQ`. -/
def interfaceOnly (withQ : Bool) : Program :=
  otherConst [constIn dataIface true "pi" (tyP "f64") [.ident "q"] 0]
    (if withQ then [constIn dataConsts false "q" (tyP "f64") [.float "3.0" "f64"] 0] else []) "pi" (tyP "f64")

/-- A module's verdict with chapter 6's judgments and the fixture choice. -/
def verdict6Of (p : Program) (m : ModId) : Option Rejection :=
  moduleVerdict fixtureParams (selectFor p) (Kernel.chapter6Judgments fixtureParams l3Fixture)
    (p.typed fixtureParams l3Fixture) m

-- The root module's verdict reads no implementation record of `data`: with
-- `q` or without it, `pi` has no value in `data`'s interface, and `t` is
-- refused for no value.
#guard verdict6Of (interfaceOnly true) rootMod == verdict6Of (interfaceOnly false) rootMod
#guard match verdict6Of (interfaceOnly false) rootMod with
  | some r => r.rule == "CONST-2" && r.payload.head? == some "cvalue"
  | none => false
-- The interface record sees none of its module's implementation records
-- [MOD-3]: `pi`'s IDENT `q` resolves to nothing there, which CONST-2 refuses
-- in the resolution stage, though `q` is a const of the module's inventory.
#guard match verdict6Of (interfaceOnly true) dataMod with
  | some r => r.rule == "CONST-2" && r.payload.head? == some "IDENT"
  | none => false

/-! ## MOD-4: an alias beside a local name

An alias collides with a local declaration that would shadow it [MOD-4], and
a local shadows only a competing declaration: one of its spelling and
domain [TYPE-6]. Each program below aliases `std::process::exit_status`, a
function, and, where it says so, `std::time::limit`, a named const, beside
one local name of the alias's spelling. -/

def timeFile : FileId := (Reader.stdDir ++ ["time"], "module.wfm")

/-- `std::time`'s interface with one public named const, `limit`. -/
def timeInterface : RecordView :=
  { items := [.decl { kind := .constDecl, name := "limit", isPublic := true, constTy := tyP "u64",
                       cvalue := [.num 4 "u64"], site := ⟨timeFile, 0, 0⟩ }] }

/-- The aliases of `ExitStatus` and `exit_status`, `alias limit =
std::time::limit;` when `limit` holds, the declarations `ds`, and `main` with
the statements `body` before its return. -/
def aliasBeside (limit : Bool) (ds : List ItemView) (body : List StmtW := []) : Program :=
  bundleProgram constructedFile
    { items := caseAliases (cat 0 1) (cat 1 2) ++
        (if limit then [.aliasItem { name := "limit", upper := false, path := stdP ["time", "limit"], site := cat 3 4 }]
         else []) ++
        ds ++ [.decl (mainView (body ++ [exitWith "0" (cat 60 90)]) (cat 50 59))] }
    [(timeFile, timeInterface)]

/-- A function `name` with the header `header` whose body returns `unit`. -/
def unitFn (name : String) (header : Sig) : ItemView :=
  .decl (fnView name { header with results := header.results ++ (if header.results.isEmpty then
      [{ name := "r", ty := tyP "unit" }] else []), row := [.lit "pure"] }
    [stmt (.ret [.atom (lit "unit" "" (cat 30 34))]) (cat 25 35)] (cat 20 24))

/-- Whether MOD-4 rejects a program because a local declaration would shadow
an alias. -/
def localShadowsAlias (p : Program) : Bool :=
  match runProbe p with
  | .reject r => r.rule == "MOD-4" && r.payload.contains "a local declaration would shadow the alias"
  | _ => false

-- A function's alias beside a local value of its spelling: a callable and a
-- value do not compete.
#guard runProbe (aliasBeside false []
  [stmt (.letE "exit_status" (.atom (lit "0" "u8" (cat 40 45)))) (cat 36 46)]) == .accept
-- A named const's alias beside a generic list's function parameter of its
-- spelling: a value and a callable.
#guard runProbe (aliasBeside true [unitFn "apply" { generics := [{ name := "limit", kind := "fn" }] }]) == .accept
-- A named const's alias beside a result binder, a local binding, a contract
-- definition or a group introduction's const binder of its spelling: each is a
-- value.
#guard localShadowsAlias (aliasBeside true
  [.decl (fnView "give" { results := [{ name := "limit", ty := tyP "u64" }], row := [.lit "pure"] }
    [stmt (.ret [.atom (lit "1" "u64" (cat 30 35))]) (cat 25 36)] (cat 20 24))])
#guard localShadowsAlias (aliasBeside true []
  [stmt (.letE "limit" (.atom (lit "1" "u64" (cat 40 45)))) (cat 36 46)])
#guard localShadowsAlias (aliasBeside true
  [unitFn "check" { params := [{ name := "value", ty := tyP "u64" }], clauses := [.define "limit" [.lit "10_u64"]] }])
#guard localShadowsAlias (aliasBeside true
  [.decl { kind := .interface, name := "G", header := { generics := [{ name := "n", kind := "const", ty := tyP "u64" }] },
           site := cat 10 19 },
   unitFn "apply" { generics := [{ name := "G", kind := "interface", group := some (here "G"), binders := ["limit"] }] }])

/-- A function whose generic list has a function parameter `pick` with the
signature `fn pick(item: u64) -> r: u64`. -/
def sigParamDecl : DeclView :=
  fnView "apply"
    { generics := [{ name := "pick", kind := "fn",
                     fnSig := some { params := [{ name := "item", ty := tyP "u64" }],
                                     results := [{ name := "r", ty := tyP "u64" }] } }],
      results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] } [] (cat 20 24)

-- A parameter of a function parameter's signature is a local name of the
-- declaration for TYPE-6 and for MOD-4 alike.
#guard ({ items := [.decl sigParamDecl] } : RecordView).locals.contains ("item", .value) &&
  (Kernel.localsOf sigParamDecl).any (·.name == "item")

-- The two forms of a type agree: a type read back from its prefix order is
-- the type, primitives, prelude and program nominals, parameters and const
-- arguments included.
#guard
  let inv := Kernel.Inventory.ofProgram fixtureParams l3Fixture twoPoints
  [Kernel.Ty.u64, Kernel.Ty.option (.param 0), .named (.prelude "Box") [Kernel.Ty.option Kernel.Ty.u64] [] [],
   .named (.prelude "Slots") [Kernel.Ty.u64] [.lit 4] [], .named (.program rootMod "Point") [] [] [],
   .named (.program dataMod "Point") [] [] []].all fun t =>
    ((Kernel.Ty.ofTyRef inv 1 64 (t.toTyRef 1)).map (·.1)) == some t

-- A type's symbolic const argument, an operation over a const parameter or a
-- named const, reads back whole, as it does alone (#1057).
#guard
  let inv := Kernel.Inventory.ofProgram fixtureParams l3Fixture twoPoints
  [Kernel.Ty.prelude "Array" [Kernel.Ty.u8] [.op "-" (.param 0) (.lit 1)],
   Kernel.Ty.prelude "Array" [Kernel.Ty.option (.param 0)] [.named "LIMIT"]].all fun t =>
    ((Kernel.Ty.ofTyRef inv 1 64 (t.toTyRef 1)).map (·.1)) == some t

/-! ## Groups expanded at their uses, and the places, writes and deliveries typing gives

Each program below is accepted or refused for one property of chapter 6's
judgments, and each guard was seen failing under a fault of that property. -/

/-- `interface Key<K: copy> { fn hash(value: K) -> r: u64 pure; }`, a binding
`SeedKey` of `Key<u64>` that selects `seed_hash`, and
`find<interface Key<K>>(item: K) -> r: u64`, whose body returns
`Key::hash(value: item)`; `main` calls `find` with the written arguments
`targs`. -/
def groupCall (targs : List TyW) : Program :=
  let u64Result : List Param := [{ name := "r", ty := tyP "u64" }]
  constructed
    [.decl (ifaceView "Key"
      [{ name := "hash", site := cat 10 20,
         sig := { params := [{ name := "value", ty := tyN "K" }], results := u64Result, row := [.lit "pure"] } }]
      (cat 5 9) [{ name := "K", bound := some "copy" }]),
     .decl (bindingView "SeedKey" "Key" [tyP "u64"] [{ member := "hash", fn := here "seed_hash", site := cat 22 30 }]
      (cat 21 31)),
     .decl (fnView "seed_hash" { params := [{ name := "value", ty := tyP "u64" }], results := u64Result, row := [.lit "pure"] }
      [stmt (.ret [.atom (rd "value" (cat 33 38))]) (cat 32 39)] (cat 31 32)),
     .decl (fnView "find"
      { generics := [{ name := "Key", kind := "interface", group := some (here "Key"), binders := ["K"] }],
        params := [{ name := "item", ty := tyN "K" }], results := u64Result, row := [.lit "pure"] }
      [stmt (.ret [.call (callW (here "Key") (cat 42 60) [("value", rd "item" (cat 50 54))] (member := some "hash"))])
         (cat 41 61)]
      (cat 40 41)),
     .decl (mainView
      [stmt (.letE "h" (.call (callW (here "find") (cat 70 80) [("item", lit "7" "u64" (cat 75 79))] targs))) (cat 66 81),
       exitWith "0" (cat 82 100)] (cat 62 65))]

-- A binding's name in a call's written arguments stands for its complete
-- argument list, `u64` and `seed_hash`, which agrees with `find`'s expanded
-- generic list in count and kind, and the member call names the one
-- introduction of `Key` [FN-2, FN-3, FN-5].
#guard runProbe (groupCall [tyN "SeedKey"]) == .accept
-- FN-2's condition 1 judges a callee with a group as any other, on the
-- expanded lists: `u64` alone supplies no function argument for `hash`.
#guard rejectsBy (groupCall [tyP "u64"]) "FN-2"

/-- `interface Sized<const n: u64, T: copy> { fn get(value: &Slots<T, n>) -> r: u64 pure; }`,
`g<V: copy>`, `h<const k: kTy>`, and
`f<const z: u8, interface Sized<m, U>>(x: &Slots<U, m>) -> r: u64`, whose
body calls `g::<U>()` and `h::<m>()` and returns `Sized::get(value: x)`. -/
def sized (kTy : String) : Program :=
  let unitWith (name : String) (g : Generic) (a : Nat) : ItemView :=
    .decl (fnView name { generics := [g], results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }
      [stmt (.ret [.atom (lit "unit" "" (cat (a + 2) (a + 6)))]) (cat (a + 1) (a + 7))] (cat a (a + 1)))
  let slotsOf (t c : String) : TyW := tyN "Slots" [tyN t, [.const { left := .name c }]]
  constructed
    [.decl (ifaceView "Sized"
      [{ name := "get", site := cat 10 20,
         sig := { params := [{ name := "value", kind := "&", ty := slotsOf "T" "n" }],
                  results := [{ name := "r", ty := tyP "u64" }], row := [.lit "pure"] } }]
      (cat 5 9) [{ name := "n", kind := "const", ty := tyP "u64" }, { name := "T", bound := some "copy" }]),
     unitWith "g" { name := "V", bound := some "copy" } 20,
     unitWith "h" { name := "k", kind := "const", ty := tyP kTy } 30,
     .decl (fnView "f"
      { generics := [{ name := "z", kind := "const", ty := tyP "u8" },
                     { name := "Sized", kind := "interface", group := some (here "Sized"), binders := ["m", "U"] }],
        params := [{ name := "x", kind := "&", ty := slotsOf "U" "m" }], results := [{ name := "r", ty := tyP "u64" }],
        row := [.lit "pure"] }
      [stmt (.call (callW (here "g") (cat 42 48) [] [tyN "U"])) (cat 41 49),
       stmt (.call (callW (here "h") (cat 50 56) [] [[.const { left := .name "m" }]])) (cat 49 57),
       stmt (.ret [.call (callW (here "Sized") (cat 58 70) [("value", rd "x" (cat 65 66))] (member := some "get"))])
         (cat 57 71)]
      (cat 40 41)),
     .decl (mainView [exitWith "0" (cat 80 100)] (cat 72 79))]

-- An introduction's binders take their header parameters' kinds: `U` is
-- `f`'s type parameter 0 with `T`'s bound copy, which `g`'s bound admits, and
-- `m` its const parameter 1 of `n`'s type `u64`, which `h`'s parameter has;
-- the member's signature takes `U` for `T` and `m` for `n`, so `x` agrees
-- with its formal [FN-3, FN-2, FN-5].
#guard runProbe (sized "u64") == .accept
-- `m` is declared `u64`, and a const argument's name has its parameter's
-- type [CONST-1 condition 3].
#guard rejectsBy (sized "u8") "CONST-1"

/-- `interface Reader<T: copy> { fn read(value: T) -> r: u64 pure; }` and
`select<interface Reader<A>, interface Reader<B>>(first: A, second: B)`,
whose body returns `Reader<B>::read(value: arg)`. -/
def secondReader (arg : String) : Program :=
  constructed
    [.decl (ifaceView "Reader"
      [{ name := "read", site := cat 10 20,
         sig := { params := [{ name := "value", ty := tyN "T" }], results := [{ name := "r", ty := tyP "u64" }],
                  row := [.lit "pure"] } }] (cat 5 9) [{ name := "T", bound := some "copy" }]),
     .decl (fnView "select"
      { generics := [{ name := "Reader", kind := "interface", group := some (here "Reader"), binders := ["A"] },
                     { name := "Reader", kind := "interface", group := some (here "Reader"), binders := ["B"] }],
        params := [{ name := "first", ty := tyN "A" }, { name := "second", ty := tyN "B" }],
        results := [{ name := "r", ty := tyP "u64" }], row := [.lit "pure"] }
      [stmt (.ret [.call { callee := here "Reader", bare := [tyN "B"], member := some "read",
                           args := [("value", rd arg (cat 30 36))], site := cat 25 40 }]) (cat 24 41)]
      (cat 21 23)),
     .decl (mainView [exitWith "0" (cat 60 90)] (cat 50 59))]

-- With two applications of `Reader` in scope, a call that writes the full
-- application `Reader<B>` names the second introduction's member, whose
-- formal takes `B`: `second` agrees with it and `first` does not [FN-5].
#guard runProbe (secondReader "second") == .accept
#guard rejectsBy (secondReader "first") "TYPE-5"

/-- `h<fn p() -> r: unit>`, `f<T>`, whose body calls `h::<fn g::<arg>>()`, and
`g<U>`, whose body calls `f::<U>()`. -/
def fnArgCycle (arg : TyW) : Program :=
  let unitResults : List Param := [{ name := "r", ty := tyP "unit" }]
  let unitSig : FnSigW := { results := unitResults, row := [.lit "pure"] }
  let unitBody (a : Nat) (call : List StmtW) : List StmtW :=
    call ++ [stmt (.ret [.atom (lit "unit" "" (cat (a + 5) (a + 9)))]) (cat (a + 4) (a + 10))]
  constructed
    [.decl (fnView "h" { generics := [{ name := "p", kind := "fn", fnSig := some unitSig }], results := unitResults,
                         row := [.lit "pure"] } (unitBody 10 []) (cat 9 10)),
     .decl (fnView "f" { generics := [{ name := "T" }], results := unitResults, row := [.lit "pure"] }
      (unitBody 30 [stmt (.call (callW (here "h") (cat 21 29) [] [.fnArg (here "g") 1 :: arg])) (cat 20 30)])
      (cat 19 20)),
     .decl (fnView "g" { generics := [{ name := "U" }], results := unitResults, row := [.lit "pure"] }
      (unitBody 50 [stmt (.call (callW (here "f") (cat 41 49) [] [tyN "U"])) (cat 40 50)]) (cat 39 40)),
     .decl (mainView [exitWith "0" (cat 70 90)] (cat 60 69))]

-- A function argument's edge keeps its own argument list: on the cycle
-- through `f` and `g`, the argument `Option<T>` that `f` supplies to `g` is
-- built from `T` and is refused at the call that writes it, and `T`
-- forwarded at its position is admitted [FN-6].
#guard match runProbe (fnArgCycle (tyN "Option" [tyN "T"])) with
  | .reject r => r.rule == "FN-6" && r.site == cat 21 29
  | _ => false
#guard runProbe (fnArgCycle (tyN "T")) == .accept

-- MOD-8 on raw records. Only the body in data/sign.wf varies. Even a
-- stale call span naming main.wf cannot move the rejection to that module.
private def foreignBody (bad : Bool) : Program :=
  let s : Site := ⟨rootMain, 20, 40⟩
  let arg := if bad then tyN "Option" [tyN "T"] else tyN "T"
  let d := fnView "grow" { generics := [{ name := "T" }] }
    [stmt (.call (callW (here "grow") s [] [arg])) ⟨dataSign, 16, 45⟩] ⟨dataSign, 10, 50⟩
  moduleProgram signFiles.1 signFiles.2 (dataGraph [])
    [(rootMain, {}), (rootIface, {}), (dataIface, {}), (dataSign, { items := [.decl d] })]

private def foreignFault (m : ModId) (bad : Bool) : Bool :=
  (moduleReports fixtureParams l3Fixture (foreignBody bad) m).any (·.2.rule == "FN-6")

#guard ScopeView.of closureScope (foreignBody false) rootMod == ScopeView.of closureScope (foreignBody true) rootMod
#guard !foreignFault rootMod false && !foreignFault rootMod true
#guard !foreignFault dataMod false && foreignFault dataMod true

/-- `give<T: drop>(x: &T)`, which returns `x^` of type `T` when `ret` holds
and `unit` otherwise, and `main`, which calls it at a runtime-capacity
`Slots<u8>` through a reference to a boxed one. -/
def resultPlace (ret : Bool) : Program :=
  constructed
    [.decl (fnView "give"
      { generics := [{ name := "T", bound := some "drop" }], params := [{ name := "x", kind := "&", ty := tyN "T" }],
        results := [if ret then { name := "r", ty := tyN "T" } else unitResult], row := [.lit "pure"] }
      [stmt (.ret [.atom (if ret then rd "x" (cat 30 34) [.referent] else lit "unit" "" (cat 30 34))]) (cat 25 35)]
      (cat 10 20)),
     .decl (mainView
      [boxSlotsNew "cell" "u8" "4" (cat 40 50) (cat 40 51) (cat 45 49),
       stmt (.call (callW (here "give") (cat 52 60) [("x", .borrow (place "cell" (cat 55 59) [.field "inner"]))]
         [tyN "Slots" [tyP "u8"]])) (cat 52 61),
       exitWith "0" (cat 62 90)] (cat 36 39))]

-- A type argument takes, at each instance, the result places its parameter
-- takes: a runtime-capacity `Slots<u8>`, which only a cell holds, is refused
-- as `give`'s result, and accepted where `T` is only a referent [TYPE-9].
#guard rejectsBy (resultPlace true) "TYPE-9"
#guard runProbe (resultPlace false) == .accept

/-- `const limit: u64 = 4_u64;`, `bump(x: &u64) -> r: unit writes x`, and
`main`, which calls `bump(x: &limit)`. -/
def constArgument : Program :=
  constructed
    [.decl { kind := .constDecl, name := "limit", constTy := tyP "u64", cvalue := [.num 4 "u64"], site := cat 10 20 },
     .decl (fnView "bump" { params := [{ name := "x", kind := "&", ty := tyP "u64" }], results := [unitResult],
                            row := [.lit "writes", .binder "x"] }
      [stmt (.ret [.atom (lit "unit" "" (cat 30 34))]) (cat 29 35)] (cat 21 28)),
     .decl (mainView
      [stmt (.call (callW (here "bump") (cat 40 52) [("x", .borrow (place "limit" (cat 45 51)))])) (cat 40 53),
       exitWith "0" (cat 60 90)] (cat 36 39))]

-- An argument at a reference parameter whose row writes it writes a const
-- item, which CONST-2 refuses at that argument.
#guard match runProbe constArgument with
  | .reject r => r.rule == "CONST-2" && r.site == cat 45 51
  | _ => false

/-- `const a: u64 = 1_u64;` and `const b` of the written type `bTy`. -/
def secondConst (bTy : TyW) : Program :=
  constructed
    [.decl { kind := .constDecl, name := "a", constTy := tyP "u64", cvalue := [.num 1 "u64"], site := cat 10 20 },
     .decl { kind := .constDecl, name := "b", constTy := bTy, cvalue := [.num 0 "u8"], site := cat 21 30 },
     .decl (mainView [exitWith "0" (cat 60 90)] (cat 50 59))]

-- CONST-2 refuses a const item whose type it does not admit at that item,
-- not at the module's first const.
#guard match runProbe (secondConst (tyN "Slots" [tyP "u8", [.const { left := .num 4 }]])) with
  | .reject r => r.rule == "CONST-2" && r.site == cat 21 30
  | _ => false

/-- `main`, whose body binds `v` to `value { let a = 3_u16; give a; }` and
then `w` to `v`. -/
def valueBlock : Program :=
  constructed
    [.decl (mainView
      [stmt (.letValue "v" 0) (cat 10 20),
       stmt (.letE "a" (.atom (lit "3" "u16" (cat 22 28)))) (cat 21 29) [0],
       stmt (.give (.atom (rd "a" (cat 35 36)))) (cat 30 37) [0],
       stmt (.letE "w" (.atom (rd "v" (cat 45 46)))) (cat 40 47),
       exitWith "0" (cat 60 90)] (cat 2 9))]

-- A delivery is typed at its own statement, where its block's locals are
-- visible, and the value initializer's binder takes its pair.
#guard runProbe valueBlock == .accept
#guard
  match valueBlock.unitModules.head?, (valueBlock.view constructedFile).decls.find? (·.name == "main") with
  | some m, some d =>
    let inv := Kernel.Inventory.ofProgram fixtureParams l3Fixture valueBlock
    ((Kernel.typeDecl (Kernel.NameScope.of fixtureParams l3Fixture valueBlock m constructedFile d) inv).2.locals.lookup
      ("v", some 0, Kernel.ScopeKey.block [])).any fun lt =>
        match lt.mt with
        | .owned t => some t == Kernel.primTy "u16"
        | _ => false
  | _, _ => false

-- An instance's actuals are read back whole, however long, and none is
-- dropped: a type of more tokens than a fixed depth reads back, and an actual
-- that reads back as nothing gives no actuals, never shifted ones.
#guard
  let inv := Kernel.Inventory.ofProgram fixtureParams l3Fixture valueBlock
  let deep : Kernel.Ty := (List.range 80).foldl (fun t _ => Kernel.Ty.option t) Kernel.Ty.u64
  Kernel.instanceArgs inv 2 [Kernel.Ty.toTyRef 0 deep, Kernel.Ty.toTyRef 0 Kernel.Ty.u64] == some ([deep, Kernel.Ty.u64], [])
#guard
  let inv := Kernel.Inventory.ofProgram fixtureParams l3Fixture valueBlock
  Kernel.instanceArgs inv 2 [[.head "Unknown" 0], Kernel.Ty.toTyRef 0 Kernel.Ty.u64] == none

-- A const actual of an operation reads back, alone and nested in a type
-- actual, and an actual followed by tokens it does not read gives no actuals
-- (#1057).
#guard
  let a := Kernel.CArg.op "-" (.lit 2) (.lit 1)
  Kernel.instanceArgs (Kernel.Inventory.of []) 0 [a.toTyRef 0] == some ([], [a])
#guard
  let t := Kernel.Ty.prelude "Array" [Kernel.Ty.u8] [.op "-" (.lit 2) (.lit 1)]
  Kernel.instanceArgs (Kernel.Inventory.of []) 1 [t.toTyRef 0] == some ([t], [])
#guard Kernel.instanceArgs (Kernel.Inventory.of []) 1 [[.param 0, .param 0]] == none
#guard Kernel.instanceArgs (Kernel.Inventory.of []) 0 [[.const 1, .const 2]] == none

-- The type and const groups each retain their order. A trailing token in
-- the second argument of either group invalidates the whole instance.
#guard Kernel.instanceArgs (Kernel.Inventory.of []) 2
  [[.head "u8" 0], [.head "u64" 0], [.const 3], [.const 5]] ==
  some ([Kernel.Ty.u8, Kernel.Ty.u64], [.lit 3, .lit 5])
#guard Kernel.instanceArgs (Kernel.Inventory.of []) 2
  [[.head "u8" 0], [.head "u64" 0, .const 9], [.const 3], [.const 5]] == none
#guard Kernel.instanceArgs (Kernel.Inventory.of []) 2
  [[.head "u8" 0], [.head "u64" 0], [.const 3], [.const 5, .const 9]] == none


/-! ## CONST-1: a named const at the value CONST-2 gives it

A name in a const argument may be a top-level named const [CONST-1], whose
value CONST-2 fixes: a literal, or an IDENT naming a const of that exact type,
evaluated along the dependencies (spec/next/kernel-spec.md:1094, 1096). -/

/-- `const name: ty = cvalue;` in the constructed record at `a`. -/
def constNamed (name ty : String) (cv : List CVTok) (a : Nat) : ItemView :=
  .decl { kind := .constDecl, name, constTy := tyP ty, cvalue := cv, site := cat a (a + 9) }

/-- `consts`, `fn h<const k: kTy>() -> r: unit` and `main`, whose statement 0
calls `h::<arg>()` at 820. -/
def namedArg (consts : List ItemView) (kTy : String) (arg : ConstW) : Program :=
  let sig : Sig :=
    { generics := [{ name := "k", kind := "const", ty := tyP kTy }],
      results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }
  constructed (consts ++
    [.decl (fnView "h" sig [stmt (.ret [.atom (lit "unit" "" (cat 102 106))]) (cat 101 107)] (cat 100 101)),
     .decl (mainView [stmt (.call (callW (here "h") (cat 820 826) [] [[.const arg]])) (cat 819 827),
       exitWith "0" (cat 900 930)] (cat 780 790))])

/-- The scope of `main` in a program's first module and record `f`. -/
def mainScope (p : Program) (m : ModId) (f : FileId) : Option Kernel.NameScope :=
  ((p.view f).decls.find? (·.name == "main")).map fun d => Kernel.NameScope.of fixtureParams l3Fixture p m f d

/-- Whether `arg`, elaborated in `main`'s scope, is the literal argument `n`. -/
def elabsTo (sc : Option Kernel.NameScope) (arg : ConstW) (n : Nat) : Bool :=
  match sc.map fun sc => Kernel.elabConst sc (some 0) (cat 820 826) arg with
  | some (.ok (.lit k)) => k == n
  | _ => false

/-- `const a: u64 = 4_u64;` and `const b: u64 = a;`. -/
def chainOf4 : List ItemView := [constNamed "a" "u64" [.num 4 "u64"] 10, constNamed "b" "u64" [.ident "a"] 30]

-- A named const defined by another is read at its value, so `h::<b>` and
-- `h::<4>` write one argument, and so one instance [FN-3, CONST-1].
#guard let p := namedArg chainOf4 "u64" { left := .name "b" }
  elabsTo (p.unitModules.head?.bind fun m => mainScope p m constructedFile) { left := .name "b" } 4
-- The same through an alias of another module's const that its interface
-- defines by an IDENT: CONST-2 gives it its value in that interface.
#guard let p := otherConst [constIn dataIface true "n" (tyP "u64") [.ident "q"] 0,
    constIn dataIface true "q" (tyP "u64") [.num 4 "u64"] 30] [] "n" (tyP "u64")
  elabsTo (mainScope p rootMod rootMain) { left := .name "n" } 4
-- A named const below zero, `const neg: i8 = -1_i8;` for a parameter of type
-- `i8`, is a term whose value leaves the range of `u64` [CONST-1 condition 4];
-- the payload is the condition, the spelling, the value and the range it
-- leaves [CONST-1 line 1084].
#guard match runProbe (namedArg [constNamed "neg" "i8" [.num (-1) "i8"] 10] "i8" { left := .name "neg" }) with
  | .reject r => r.rule == "CONST-1" && r.payload == ["condition 4", "neg", "-1", "u64"]
  | _ => false
-- A zero divisor gives no value, so its payload is the condition and the
-- spelling alone [CONST-1 line 1084].
#guard match runProbe (namedArg [] "u64" { left := .num 4, op := some ("/", "", .num 0) }) with
  | .reject r => r.rule == "CONST-1" && r.payload == ["condition 4", "4 / 0"]
  | _ => false

/-- `const b: u64 = c;` and `const c: u8 = 1_u8;`: `b` has no value. -/
def noValueConsts : List ItemView := [constNamed "b" "u64" [.ident "c"] 10, constNamed "c" "u8" [.num 1 "u8"] 30]

/-- The const argument `b + 1`. -/
def bPlus1 : ConstW := { left := .name "b", op := some ("+", "", .num 1) }

-- A named const that CONST-2 gives no value, `const b: u64 = c;` with `c` a
-- `u8`, gives the argument `b + 1` none: CONST-1 reports nothing of it, and
-- CONST-2 refuses `b`.
#guard let p := namedArg noValueConsts "u64" bPlus1
  (p.unitModules.head?.bind fun m => mainScope p m constructedFile).any fun sc =>
    (Kernel.const1Faults sc bPlus1 (Kernel.primTy "u64") (some 0) (cat 820 826)).isEmpty
#guard rejectsBy (namedArg noValueConsts "u64" bPlus1) "CONST-2"

/-- `const a: u64 = b;` and `const b: u64 = a;`: a dependency cycle. -/
def cycleConsts : List ItemView := [constNamed "a" "u64" [.ident "b"] 10, constNamed "b" "u64" [.ident "a"] 30]

-- A const on a dependency cycle has no value [CONST-2 line 1096]: its chain
-- of consts ends at no literal, so `a` stays a name, and CONST-1 reports
-- nothing of the argument `a + 1`, which reads it.
#guard let p := namedArg cycleConsts "u64" { left := .name "a", op := some ("+", "", .num 1) }
  (p.unitModules.head?.bind fun m => mainScope p m constructedFile).any fun sc =>
    (match Kernel.elabConst sc (some 0) (cat 820 826) { left := .name "a" } with
      | .ok (.named "a") => true
      | _ => false) &&
    (Kernel.const1Faults sc { left := .name "a", op := some ("+", "", .num 1) } (Kernel.primTy "u64")
      (some 0) (cat 820 826)).isEmpty

/-! ## Interface headers, binding entries and type arguments

Each program below writes one form that FN-3 or TYPE-8 refuses beside an
accepted one: a group or a function parameter in an interface's header (FN-3
condition 8), a binding named in its own entry's arguments (condition 7), and
a form whose Placement cell is `none` written as a type argument in each kind
of item a declaration writes. Each refusing guard was seen failing on the model
before its judgment. -/

/-- `fn() -> r: unit pure`. -/
def unitSigW : FnSigW := { results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }

/-- `fn name<generics>() -> r: unit pure { return unit; }`, at `cat a (a + 4)`. -/
def unitFnAt (name : String) (a : Nat) (generics : List Generic := []) : DeclView :=
  fnView name { generics, results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }
    [stmt (.ret [.atom (lit "unit" "" (cat (a + 1) (a + 2)))]) (cat (a + 1) (a + 3))] (cat a (a + 4))

/-- The statement `callee::<targs>();`, the call at `cat a (a + 5)`. -/
def unitCallAt (callee : String) (targs : List TyW) (a : Nat) : StmtW :=
  stmt (.call (callW (here callee) (cat a (a + 5)) [] targs)) (cat a (a + 6))

/-- `main`, which runs `stmts` and returns 0. -/
def mainCalling (stmts : List StmtW) : DeclView :=
  mainView (stmts ++ [exitWith "0" (cat 300 330)]) (cat 290 299)

/-- What chapter 6's argument judgments give in the declaration `d` of the
constructed program `p`, each with its stage: `L3.argumentFaults`, which the
statements' `ArgumentsPass` reads. -/
def argumentFaultsOf (p : Program) (d : DeclView) : List Kernel.Staged :=
  let sc := Kernel.NameScope.of fixtureParams l3Fixture p Kernel.bundleModule constructedFile d
  let inv := Kernel.Inventory.ofProgram fixtureParams l3Fixture p
  Kernel.argumentReports sc inv (Kernel.typeDecl sc inv).1

-- FN-4 applies equally to a selected PRE-1 entry and a raw function
-- argument. The raw spelling has a smaller span than its enclosing call.
private def suppliedArgument (binding : Bool) (name : String) (args : List TyW)
    (formal : FnSigW) : List (String × Site) :=
  let atFn := cat 62 64
  let (header, use) := if binding then
      (ifaceView "Service" [{ name := "run", sig := formal, site := cat 21 29 }] (cat 10 20),
       bindingView "Client" "Service" [] [{ member := "run", fn := here name, targs := args, site := atFn }]
         (cat 55 66))
    else
      (unitFnAt "apply" 10 [{ name := "work", kind := "fn", fnSig := some formal }],
       { mainCalling [unitCallAt "apply" [.fnArg (here name) args.length :: args.flatten] 60] with
           rawArgSites := [(0, atFn)] })
  let p := constructed [.decl header, .decl use,
    .decl { kind := .struct, name := "Token", modifier := .nodrop, site := cat 100 110 }]
  (argumentFaultsOf p use).map fun (_, r) => (r.rule, r.site)

private def closeFormal : FnSigW :=
  { params := [{ name := "h", ty := tyN "Shared" [tyP "u8"] }],
    results := [{ name := "state", ty := tyN "Option" [tyP "u8"] }], row := [.lit "pure"], waits := true }

private def bytesFormal : FnSigW :=
  { params := [{ name := "s", kind := "&", ty := tyN "KeySet" }],
    results := [{ name := "size", ty := tyP "u64" }], row := [.lit "reads", .binder "s"] }

#guard suppliedArgument true "shared_close" [tyP "u8"] closeFormal == []
#guard suppliedArgument true "shared_close" [tyP "u8"] { closeFormal with waits := false } ==
  [("FN-4", cat 62 64)]
#guard suppliedArgument true "shared_close" [tyP "u16"] closeFormal == [("FN-4", cat 62 64)]
#guard suppliedArgument false "key_set_bytes" [] bytesFormal == []
#guard suppliedArgument false "key_set_bytes" [] { bytesFormal with row := [.lit "pure"] } ==
  [("FN-4", cat 62 64)]
#guard suppliedArgument false "release" [tyN "Token"]
  { unitSigW with params := [{ name := "x", ty := tyN "Token" }] } == [("FN-2", cat 62 64)]
#guard suppliedArgument true "release" [tyN "Token"]
  { unitSigW with params := [{ name := "x", ty := tyN "Token" }] } == [("FN-2", cat 62 64)]

-- The shape argument must denote a window. In clear the element
-- parameter occurs only in the generic list, yet is fixed by W.
private def fixedSlots := tyN "Slots" [tyP "u8", [.const { left := .num 2 }]]
private def clearFormal : FnSigW :=
  { unitSigW with
    params := [{ name := "w", kind := "&", ty := fixedSlots }]
    row := [.lit "writes", .binder "w", .lit ".filled", .lit "writes", .binder "w", .lit ".len"],
    clauses := [.ensures [.binder "w", .lit "^", .lit ".cap", .lit "==", .lit "entry", .lit "(", .binder "w",
      .lit ")", .lit "^", .lit ".cap"]] }

#guard suppliedArgument true "clear" [fixedSlots, tyP "u8"] clearFormal == []
#guard suppliedArgument true "clear" [fixedSlots, tyP "u64"] clearFormal == [("OP-10", cat 62 64)]
-- clear's contract reads the capacity, so a formal that does not name it is
-- refused at condition 4.
#guard suppliedArgument true "clear" [fixedSlots, tyP "u8"] { clearFormal with clauses := [] } ==
  [("FN-4", cat 62 64)]
#guard suppliedArgument false "free_empty" [tyP "u8"]
  { unitSigW with params := [{ name := "x", ty := tyP "u8" }] } == [("OP-14", cat 62 64)]

/-- Whether those hold TYPE-8 at `s` for a form written as a type argument. -/
def type8At (p : Program) (d : DeclView) (s : Site) : Bool :=
  (argumentFaultsOf p d).any fun (st, r) =>
    st == Stage.semantic && r.rule == "TYPE-8" && r.site == s && r.payload.getLast? == some "type argument"

/-- `interface J {}`, `interface I<interface J> {}`, a binding `C` of `J`, a
binding `B` of `I<C>`, and `take<interface I>`, which `main` calls at `B`. -/
def groupInHeader (site : Option Site) : Program :=
  let j := ifaceView "J" [] (cat 1 4)
  let i := ifaceView "I" [] (cat 5 33)
    [{ name := "J", kind := "interface", group := some (here "J"), site }]
  let c := bindingView "C" "J" [] [] (cat 34 38)
  let b := bindingView "B" "I" [tyN "C"] [] (cat 39 44)
  let take := unitFnAt "take" 45 [{ name := "I", kind := "interface", group := some (here "I") }]
  constructed [.decl j, .decl i, .decl c, .decl b, .decl take, .decl (mainCalling [unitCallAt "take" [tyN "B"] 60])]

-- FN-3 condition 8 points to `interface J` in the header. Before the
-- condition, `B` published no list and its use was accepted.
#guard (moduleReports fixtureParams l3Fixture (groupInHeader (some (cat 17 28))) Kernel.bundleModule).contains
  (Stage.semantic, Kernel.condRej "FN-3" 8 (cat 17 28) ["I", "J"])

-- A record without the parameter's span still rejects at the interface.
#guard runProbe (groupInHeader none) == .reject (Kernel.condRej "FN-3" 8 (cat 5 33) ["I", "J"])

/-- `interface I<T> { fn run() -> r: unit pure; }`, `pick<T, fn g>`, `leaf`, a
binding `A` of `I<u8>` that selects `leaf`, and a binding `B` of `I<u8>` that
selects `pick::<arg>`. -/
def entryCycle (arg : String) : Program :=
  let i := ifaceView "I" [{ name := "run", sig := unitSigW, site := cat 2 5 }] (cat 1 6) [{ name := "T" }]
  let pick := unitFnAt "pick" 10 [{ name := "T" }, { name := "g", kind := "fn", fnSig := some unitSigW }]
  let a := bindingView "A" "I" [tyP "u8"] [{ member := "run", fn := here "leaf", site := cat 47 50 }] (cat 45 52)
  let b := bindingView "B" "I" [tyP "u8"]
    [{ member := "run", fn := here "pick", site := cat 22 30, targs := [tyN arg] }] (cat 20 32)
  constructed [.decl i, .decl pick, .decl (unitFnAt "leaf" 40), .decl a, .decl b, .decl (mainCalling [])]

-- `B` names itself in its entry's arguments, so its expansion has no end:
-- FN-3 condition 7 at `B`. An entry that names `A`, which names nothing back,
-- is accepted.
#guard (moduleReports fixtureParams l3Fixture (entryCycle "B") Kernel.bundleModule).contains
  (Stage.semantic, Kernel.condRej "FN-3" 7 (cat 20 32) ["B"])
#guard runProbe (entryCycle "A") == .accept &&
  !(moduleReports fixtureParams l3Fixture (entryCycle "A") Kernel.bundleModule).any (·.2.rule == "FN-3")

/-- `struct S<T> {}`. -/
def sStruct : ItemView :=
  .decl { kind := .struct, name := "S", site := cat 1 6, header := { generics := [{ name := "T" }] } }

/-- `S<Run<u8>>`. -/
def sOfRun : TyW := tyN "S" [tyN "Run" [tyP "u8"]]

/-- `main`, which calls `f::<arg>()`. -/
def runArgumentMain (arg : TyW) : DeclView := mainCalling [unitCallAt "f" [arg] 60]

/-- `S`, `f<T>`, and `main`, which calls `f::<arg>()`. -/
def runArgument (arg : TyW) : Program :=
  constructed [sStruct, .decl (unitFnAt "f" 10 [{ name := "T" }]), .decl (runArgumentMain arg)]

-- A form whose Placement cell is `none` written as a type argument, at any
-- depth, is refused at the call [TYPE-8]; `S<u8>` there is accepted.
#guard rejectsBy (runArgument sOfRun) "TYPE-8"
#guard type8At (runArgument sOfRun) (runArgumentMain sOfRun) (cat 60 65)
#guard runProbe (runArgument (tyN "S" [tyP "u8"])) == .accept

/-- `g<fn h(x: S<Run<u8>>) -> r: unit pure>`. -/
def runInSignature : DeclView :=
  unitFnAt "g" 10 [{ name := "h", kind := "fn", fnSig := some { unitSigW with params := [{ name := "x", ty := sOfRun }] } }]

/-- `interface K { fn get() -> r: S<Run<u8>> pure; }`. -/
def runInMember : DeclView :=
  ifaceView "K"
    [{ name := "get", site := cat 20 25,
       sig := { results := [{ name := "r", ty := sOfRun }], row := [.lit "pure"] } }]
    (cat 18 19)

/-- `const c: S<Run<u8>> = unit;`. -/
def runInConst : DeclView := constItem "c" sOfRun [.unitLit] (cat 30 40)

/-- `binding B : I<S<Run<u8>>> {}` of `interface I<T> {}`. -/
def runInBinding : DeclView := bindingView "B" "I" [sOfRun] [] (cat 45 50)

/-- `binding E : R { run = pick::<S<Run<u8>>>; }` of `interface R { fn run() -> r: unit pure; }`. -/
def runInEntry : DeclView :=
  bindingView "E" "R" [] [{ member := "run", fn := here "pick", site := cat 56 60, targs := [sOfRun] }] (cat 55 62)

/-- `fn d(x: S<S<u8>>) -> r: unit pure { let S<S<Run<u8>>> { .. } = x; return unit; }`. -/
def runInDestructuring : DeclView :=
  fnView "d" { params := [{ name := "x", ty := tyN "S" [tyN "S" [tyP "u8"]] }],
               results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }
    [stmt (.letDestr (here "S") [sOfRun] [] true (place "x" (cat 78 79)) false) (cat 72 80),
     stmt (.ret [.atom (lit "unit" "" (cat 82 86))]) (cat 81 87)] (cat 70 71)

/-- `const k: S<u8> = S<S<Run<u8>>> {};`, the construction at `cat 92 97`. -/
def runInInitializer : DeclView :=
  { constItem "k" (tyN "S" [tyP "u8"]) [.construct (here "S") [sOfRun] none []] (cat 90 99) with
    argumentSites := [((1, 0), { argument := cat 92 97 })] }

/-- `main`, which calls `h::<fn f::<S<Run<u8>>>>()`, the raw argument at `cat 62 64`. -/
def runInRaw : DeclView :=
  { mainCalling [unitCallAt "h" [.fnArg (here "f") 1 :: sOfRun] 60] with rawArgSites := [(0, cat 62 64)] }

-- The same form written in a function parameter's signature, a member's
-- signature, a const item's type, a binding's application, an entry's
-- arguments, a destructuring's arguments, a construction in a const value and
-- a raw function argument's arguments is refused in each at that item [TYPE-8].
#guard type8At (constructed [sStruct, .decl runInSignature]) runInSignature (cat 10 14)
#guard type8At (constructed [sStruct, .decl runInMember]) runInMember (cat 20 25)
#guard type8At (constructed [sStruct, .decl runInConst]) runInConst (cat 30 40)
#guard type8At (constructed [sStruct, .decl (ifaceView "I" [] (cat 41 44) [{ name := "T" }]), .decl runInBinding])
  runInBinding (cat 45 50)
#guard type8At (constructed [sStruct, .decl (ifaceView "R" [{ name := "run", sig := unitSigW, site := cat 51 53 }] (cat 50 54)),
    .decl (unitFnAt "pick" 63 [{ name := "T" }]), .decl runInEntry]) runInEntry (cat 56 60)
#guard type8At (constructed [sStruct, .decl runInDestructuring]) runInDestructuring (cat 72 80)
#guard type8At (constructed [sStruct, .decl runInInitializer]) runInInitializer (cat 92 97)
#guard type8At (constructed [sStruct, .decl (unitFnAt "f" 10 [{ name := "T" }]),
    .decl (unitFnAt "h" 20 [{ name := "p", kind := "fn", fnSig := some unitSigW }]), .decl runInRaw]) runInRaw (cat 62 64)

/-- `g<fn visit(run: &Run<u64>) -> result: u64 reads(run)>`. -/
def referenceFormal : DeclView :=
  unitFnAt "g" 10 [{ name := "visit", kind := "fn", fnSig := some {
    params := [{ name := "run", kind := "&", ty := tyN "Run" [tyP "u64"] }],
    results := [{ name := "result", ty := tyP "u64" }], row := [.lit "reads", .binder "run"] } }]

-- The form is a reference parameter's referent in a function parameter's
-- signature, which TYPE-8 admits.
#guard
  let p := constructed [.decl referenceFormal, .decl (mainCalling [])]
  runProbe p == .accept && !(argumentFaultsOf p referenceFormal).any (·.2.rule == "TYPE-8")

end Kernel.Modules.Fixtures
