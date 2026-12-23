import Whitefoot.TypeProof.Interface
import Fixtures.Chapter6Testing

/-! # Placement of intermediate values and signatures without bodies -/

namespace Kernel.Modules.Fixtures.Roots

open Kernel.Modules
open Kernel.Modules.Fixtures.Chapter6Testing
open Kernel.L3

private def arrayU8 := Ty.prelude "Array" [Ty.u8]
private def arrayW := tyN "Array" [tyP "u8"]
private def boxedW := tyN "Box" [arrayW]
private def boxed := Ty.prelude "Box" [arrayU8]
private def mainInst : Inst := ⟨.decl bundleModule "main", [], []⟩
private def checkAt := chapter6InstanceCheck fixtureParams l3Fixture

private def refused (s : Site) (place : ValuePlace) (where_ : String := "targ") : Rejection :=
  { rule := "TYPE-9", site := s,
    payload := [where_, reprStr (Kernel.Payload.placement arrayU8 place [.cellContent])],
    repair := some (reprStr Kernel.Repair.given) }

-- TYPE-9 applies to a payload even when the constructed variant is empty,
-- and to an element even when the window is empty. Neither value is bound.
private def noneOf (t : TyW) (binds : List (String × String)) : Program :=
  let c := { callW (here "None") (cat 802 830) with bare := [t] }
  let m := stmt (.matchS (.call c)
    [{ head := .variant "None" [] false, inner := 0, site := cat 832 840 },
     { head := .variant "Some" binds false, inner := 1, site := cat 841 850 }]) (cat 800 851)
  constructed [.decl { mainView [m, exitWith "0" (cat 900 930)] (cat 780 790) with
    argumentSites := [((1, 1), { argument := cat 807 816 })] }]

private def noneArray := noneOf arrayW []

private def slots (t : TyW) (bound : Bool := false) : Program :=
  let c := callW (here "slots_new") (cat 800 838) [] [t, cTerm (.num 4)]
  let k := if bound then StmtKind.letE "xs" (.call c) else .call c
  let s := stmt k (cat (if bound then 791 else 800) 839)
  constructed [.decl { mainView [s, exitWith "0" (cat 900 930)] (cat 780 790) with
    argumentSites := [((1, 1), { argument := cat 812 827 }), ((1, 1 + t.length), { argument := cat 829 830 })] }]

private def moduleErrors (p : Program) :=
  moduleReports fixtureParams l3Fixture (p.typed fixtureParams l3Fixture) bundleModule

private def instanceErrors (p : Program) := checkAt (p.typed fixtureParams l3Fixture) mainInst
private def retained (p : Program) (t : Ty) :=
  (typesOf (p.typed fixtureParams l3Fixture) mainInst).contains (t.toTyRef 0)

private def payloadError := refused (cat 807 816) .payloadField
private def elementError := refused (cat 812 827) .element

#guard retained noneArray (Ty.option arrayU8)
#guard moduleErrors noneArray == [(.semantic, payloadError)]
#guard instanceErrors noneArray == [payloadError]
#guard runProbe noneArray == .reject payloadError

-- A match arm binds the payload at the argument of the scrutinee
-- even when the call constructed the other variant [TYPE-9].
private def someBinder := noneOf arrayW [("value", "v")]
private def someError := refused (cat 807 816) .binding
#guard retained someBinder arrayU8
#guard moduleErrors someBinder == [(.semantic, someError)]
#guard instanceErrors someBinder == [someError]
#guard runProbe someBinder == .reject someError
#guard runProbe (noneOf boxedW [("value", "v")]) == .accept

#guard retained (slots arrayW) (Ty.prelude "Slots" [arrayU8] [.lit 4])
#guard moduleErrors (slots arrayW) == [(.semantic, elementError)]
#guard instanceErrors (slots arrayW) == [elementError]
#guard runProbe (slots arrayW) == .reject elementError

#guard retained (slots boxedW) (Ty.prelude "Slots" [boxed] [.lit 4])
#guard moduleErrors (slots boxedW) == [] && instanceErrors (slots boxedW) == []
#guard runProbe (slots boxedW) == .accept

-- Binding the same result must preserve the complete written targ
-- as the site of the refusal [TYPE-9, DIAG-1].
#guard retained (slots arrayW true) (Ty.prelude "Slots" [arrayU8] [.lit 4])
#guard moduleErrors (slots arrayW true) == [(.semantic, elementError)]
#guard instanceErrors (slots arrayW true) == [elementError]
#guard runProbe (slots arrayW true) == .reject elementError
#guard retained (slots boxedW true) (Ty.prelude "Slots" [boxed] [.lit 4])
#guard moduleErrors (slots boxedW true) == [] && instanceErrors (slots boxedW true) == []
#guard runProbe (slots boxedW true) == .accept

-- Substitution alone makes the unbound window's element inadmissible.
-- A type argument with no placement and a referent take no place [TYPE-8, TYPE-9].
private def genericSlots (used : Bool) : Program :=
  let body := if used then [callStmt "slots_new" [tyN "T", cTerm (.num 4)] 102] else []
  constructed [unitGeneric "f" [{ name := "T" }] 100 body, mainWith [callStmt "f" [arrayW] 800]]

private def specialized : Inst := ⟨.decl bundleModule "f", [arrayU8.toTyRef 0], []⟩
#guard moduleErrors (genericSlots true) == []
#guard checkAt ((genericSlots true).typed fixtureParams l3Fixture) specialized ==
  [refused (cat 102 107) .element]
#guard rejectsBy (genericSlots true) "TYPE-9"
#guard checkAt ((genericSlots false).typed fixtureParams l3Fixture) specialized == []
#guard runProbe (genericSlots false) == .accept
#guard runProbe (resultPlace false) == .accept

-- The destination of a move into box_new is its value parameter.
-- Its result would have a perfectly legal cell content.
private def rebox (generic : Bool) : Program :=
  let t := if generic then tyN "T" else arrayW
  let c := callW (here "box_new") (cat 102 118)
    [("value", mv "b" (cat 110 117) [.field "inner"])] [t]
  constructed [unitGeneric "f" (if generic then [{ name := "T" }] else []) 100
    [stmt (.call c) (cat 102 119)] [{ name := "b", ty := tyN "Box" [t] }], mainWith []]

private def checkF (p : Program) (args : List TyRef := []) :=
  checkAt (p.typed fixtureParams l3Fixture) ⟨.decl bundleModule "f", args, []⟩

private def consumed := refused (cat 110 117) .valueParam "place"
#guard moduleErrors (rebox false) == [(.semantic, consumed)]
#guard checkF (rebox false) == [consumed]
#guard moduleErrors (rebox true) == []
#guard checkF (rebox true) [arrayU8.toTyRef 0] == [consumed]
#guard checkF (rebox true) [Ty.u8.toTyRef 0] == []

-- The binding is entered at letValue, before either give is visited.
-- Only a move blames the consumed place. An ordinary delivery still
-- has to admit the type at a binding.
private def delivered (moving generic : Bool) : Program :=
  let t := if generic then tyN "T" else arrayW
  let deliver := fun (k a : Nat) =>
    let p := place "b" (cat a (a + 7)) [.field "inner"]
    stmt (.give (.atom (if moving then .move p else .read p))) (cat (a - 10) (a + 8)) [0, k]
  let sig : Sig :=
    { generics := if generic then [{ name := "T" }] else []
      params := [{ name := "b", ty := tyN "Box" [t] }, { name := "flag", ty := tyN "Bool" }]
      results := [unitResult], row := [.lit "pure"] }
  let body := [stmt (.letValue "x" 0) (cat 101 108),
    stmt (.ifS (.atom (rd "flag" (cat 113 117))) 1 2) (cat 110 118) [0],
    deliver 1 130, deliver 2 155, returnUnit (cat 170 182)]
  constructed [.decl (fnView "f" sig body (cat 50 100)), mainWith []]

private def deliveredMove := refused (cat 130 137) .binding "place"
#guard moduleErrors (delivered true false) == [(.semantic, deliveredMove)]
#guard checkF (delivered true false) == [deliveredMove]
#guard moduleErrors (delivered true true) == []
#guard checkF (delivered true true) [arrayU8.toTyRef 0] == [deliveredMove]
#guard checkF (delivered true true) [Ty.u8.toTyRef 0] == []
#guard moduleErrors (delivered false false) == [(.semantic, refused (cat 50 100) .binding "type")]
#guard checkF (delivered false false) == [refused (cat 50 100) .binding]

-- The first argument contains Array in a cell. Only the second argument
-- supplies the refused Err payload, even while constructing Ok.
private def matchResult (bind : Bool) : Program :=
  let c := { callW (here "Ok") (cat 102 150) [("value", mv "b" (cat 147 148))] with
             bare := [boxedW, arrayW] }
  let m := stmt (.matchS (.call c)
    [{ head := .variant "Ok" [] true, inner := 0, site := cat 151 154 },
     { head := .variant "Err" (if bind then [("error", "e")] else []) (!bind),
       inner := 1, site := cat 155 159 }]) (cat 101 160)
  let sig : Sig := { params := [{ name := "b", ty := boxedW }], results := [unitResult], row := [.lit "pure"] }
  let f := fnView "f" sig [m, returnUnit (cat 161 173)] (cat 80 100)
  constructed [.decl { f with
    argumentSites := [((2, 1), { argument := cat 105 119 }), ((2, 4), { argument := cat 121 130 })] },
    mainWith []]

private def resultPayload := matchResult false
private def errField := refused (cat 121 130) .payloadField
#guard moduleErrors resultPayload == [(.semantic, errField)]
#guard checkF resultPayload == [errField]
#guard moduleErrors (matchResult true) == [(.semantic, refused (cat 121 130) .binding)]
#guard checkF (matchResult true) == [refused (cat 121 130) .binding]

-- The entire Result is supplied as T. Projecting the success field
-- must retain T's argument, including for a bare parameter template.
private def propagateResult (t : TyW) : Program :=
  let result := fun x => tyN "Result" [x, tyP "u8"]
  let sig : Sig :=
    { generics := [{ name := "T" }], results := [{ name := "r", ty := tyN "T" }] }
  let make := fnView "make" sig [] (cat 10 38)
  let call := callW (here "make") (cat 108 150) [] [result t]
  let body := [stmt (.letProp "x" (.call call)) (cat 90 151)]
  let f := fnView "f" { results := [{ name := "r", ty := result (tyP "unit") }] } body (cat 40 86)
  constructed [.decl make, .decl { f with
    argumentSites := [((1, 1), { argument := cat 115 147 })] }, mainWith []]

#guard moduleErrors (propagateResult arrayW) == [(.semantic, refused (cat 115 147) .binding)]
#guard checkF (propagateResult arrayW) == [refused (cat 115 147) .binding]
#guard moduleErrors (propagateResult boxedW) == [] && checkF (propagateResult boxedW) == []

-- The same ambiguity through a function returning Slots<B, 4>.
private def secondElement : Program :=
  let sig : Sig := { generics := [{ name := "A" }, { name := "B" }],
                     results := [{ name := "s", ty := tyN "Slots" [tyN "B", cTerm (.num 4)] }] }
  let c := callW (here "get") (cat 102 150) [] [boxedW, arrayW]
  let f := fnView "f" { results := [unitResult] }
    [stmt (.call c) (cat 102 151), returnUnit (cat 161 173)] (cat 85 100)
  let make := callW (here "slots_new") (cat 40 68) [] [tyN "B", cTerm (.num 4)]
  constructed [.decl (fnView "get" sig [stmt (.ret [.call make]) (cat 35 69)] (cat 20 34)),
    .decl { f with argumentSites := [((1, 1), { argument := cat 105 119 }), ((1, 4), { argument := cat 121 130 })] },
    mainWith []]

#guard moduleErrors secondElement == [(.semantic, refused (cat 121 130) .element)]
#guard checkF secondElement == [refused (cat 121 130) .element]

-- Direct and function-argument exchanges share the declaration's
-- first placement refusal with all other applications. The function
-- parameter declares the exchange's row, so the raw `swap` refines it
-- [FN-4].
private def withExchanges (body : List StmtW) (results : List Param := [unitResult]) : Program :=
  let refs : List Param := ["first", "second"].map fun x => { name := x, kind := "&", ty := arrayW }
  let sig : FnSigW :=
    { params := refs, results := [unitResult]
      row := [.lit "writes", .binder "first", .lit "writes", .binder "second"] }
  constructed [unitGeneric "apply" [{ name := "exchange", kind := "fn", fnSig := some sig }] 40 [] refs,
    .decl (fnView "f" { params := refs, results, row := [.lit "pure"] } body (cat 80 100)), mainWith []]

private def exchangeCall (raw : Bool) (a : Nat) : CallW :=
  let args := [("first", rd "first" (cat (a+10) (a+15))), ("second", rd "second" (cat (a+16) (a+22)))]
  if raw then callW (here "apply") (cat a (a+23)) args [.fnArg (here "swap") 1 :: arrayW]
  else callW (here "swap") (cat a (a+23)) args

private def firstExchangeFault (earlier raw : Bool) : Bool :=
  let expected := if earlier then refused (cat 103 108) .element
                  else refused (cat 120 143) .exchangeOperand (if raw then "targ" else "call")
  let s := stmt (.call (exchangeCall raw 120)) (cat 120 144)
  let invalid := callStmt "slots_new" [arrayW, cTerm (.num 4)] (if earlier then 103 else 150)
  let p := withExchanges ((if earlier then [invalid, s] else [s, invalid]) ++ [returnUnit (cat 160 172)])
  moduleErrors p == [(.semantic, expected)] && checkF p == [expected]

#guard firstExchangeFault true false
#guard firstExchangeFault false false
#guard firstExchangeFault true true
#guard firstExchangeFault false true

-- A later raw function argument can share the first call's statement.
#guard
  let ret := stmt (.ret [.call (exchangeCall false 120), .call (exchangeCall true 150)]) (cat 110 174)
  let p := withExchanges [ret] [unitResult, { name := "other", ty := tyP "unit" }]
  let expected := refused (cat 120 143) .exchangeOperand "call"
  moduleErrors p == [(.semantic, expected)] && checkF p == [expected]

-- The first refusal may be a raw exchange inside a reference parameter
-- or a field, ahead of a later result or field that takes a place.
private def holderFor (t : TyW) (params : List Generic) : ItemView :=
  let refs : List Param := ["first", "second"].map fun x => { name := x, kind := "&", ty := t }
  let sig : FnSigW :=
    { params := refs, results := [unitResult]
      row := [.lit "writes", .binder "first", .lit "writes", .binder "second"] }
  let g : Generic := { name := "exchange", kind := "fn", fnSig := some sig }
  .decl { kind := .struct, name := "Holder", generic := true, header := { generics := params ++ [g] }, site := cat 5 75 }

private def holder := holderFor arrayW []
private def holding := tyN "Holder" [.fnArg (here "swap") 1 :: arrayW]

private def headerExchange : Program :=
  let sig : Sig :=
    { params := [{ name := "x", kind := "&", ty := holding }], results := [{ name := "r", ty := arrayW }] }
  let d := fnView "f" sig [] (cat 100 180)
  constructed [holder, .decl { d with
    argumentSites := [((0, 0), { argument := cat 108 148 }), ((1, 0), { argument := cat 160 169 })]
    rawArgSites := [(0, cat 117 145)] }, mainWith []]

private def headerSwap := refused (cat 117 145) .exchangeOperand
#guard moduleErrors headerExchange == [(.semantic, headerSwap)]
#guard checkF headerExchange == [headerSwap]

private def fieldExchange (first : Bool) : Program :=
  let early := cat 108 148
  let late := cat 160 200
  let h : FieldView := { name := "h", ty := holding, site := if first then early else late }
  let a : FieldView := { name := "a", ty := arrayW, site := if first then late else early }
  let d : DeclView :=
    { kind := .struct, name := "Pair", site := cat 100 201
      fields := if first then [h, a] else [a, h]
      rawArgSites := [(0, if first then cat 117 145 else cat 169 197)] }
  constructed [holder, .decl d, mainWith []]

#guard moduleErrors (fieldExchange true) == [(.semantic, headerSwap)]
#guard moduleErrors (fieldExchange false) == [(.semantic, refused (cat 108 148) .field "type")]

-- FN-2 and TYPE-9. Holder stores nothing. Only the written swap in
-- Pair's field gives T a placement after substituting the request.
private def pairDecl : DeclView :=
  let t := tyN "T"
  let field := tyN "Holder" [t, .fnArg (here "swap") 1 :: t]
  { kind := .struct, name := "Pair", generic := true, site := cat 100 201
    header := { generics := [{ name := "T" }] }
    fields := [{ name := "h", ty := field, site := cat 108 148 }]
    rawArgSites := [(0, cat 117 145)] }

private def pairRequest := cat 800 860

private def pairProgram (cell : Bool) : Program :=
  let t := tyN "Pair" [if cell then boxedW else arrayW]
  let c := callW (here "slots_new") pairRequest [] [t, cTerm (.num 4)]
  constructed [holderFor (tyN "A") [{ name := "A" }], .decl pairDecl,
    mainWith [stmt (.call c) (cat 800 861)]]

private def pairDemand (p : Program) (cell : Bool) : NominalDemand :=
  let sc := NameScope.of fixtureParams l3Fixture p bundleModule constructedFile pairDecl
  let a := Argument.nominal (.prelude "Array") [.int 8 false]
  ⟨sc, [if cell then .nominal (.prelude "Box") [a] else a], pairRequest⟩

private def pairFaults (cell : Bool) :=
  let p := pairProgram cell
  nominalFaults (Inventory.ofProgram fixtureParams l3Fixture p) (pairDemand p cell)

private def pairInspection (cell : Bool) (expected : List Rejection) : Bool :=
  let p := pairProgram cell
  let typed := p.typed fixtureParams l3Fixture
  let visit : NominalVisits := fun _ _ _ src _ => (#[[pairDemand src cell]], true)
  let checks := entryChecks visit fixtureParams l3Fixture p
  let run := runEntry fixtureParams probeFuel checks typed mainInst.fn
  let key := Ty.named (.program bundleModule "Pair") [if cell then boxed else arrayU8] [] []
  match run.checked.head?, boundUnit typed, namedEntries typed with
  | some (fn, [(task, reports)]), .ok u, [e] =>
    retained p (Ty.prelude "Slots" [key] [.lit 4]) &&
      fn.isEmpty && task.request == pairRequest && typePart task.term == some key &&
      reports == expected && run.reports == expected &&
      entryConditions fixtureParams probeFuel checks fixtureSupplied typed u e ==
        expected.map (fun r => (Stage.semantic, r))
  | _, _, _ => false

#guard moduleErrors (pairProgram false) == [] && instanceErrors (pairProgram false) == []
#guard moduleErrors (pairProgram true) == [] && instanceErrors (pairProgram true) == []
#guard pairFaults false == [headerSwap]
#guard pairFaults true == []
#guard pairInspection false [{ headerSwap with payload := headerSwap.payload ++
  [bundleModule.text, "Pair", mainInst.fn.text, reprStr pairRequest] }]
#guard pairInspection true []

-- FN-3. Each introduction of I contributes the member signature's
-- exchanges, with its own type and const binders. W and z precede both.
private def memberParams : List Generic :=
  [{ name := "T" }, { name := "n", kind := "const", ty := tyP "u64" }]

private def memberSig : FnSigW :=
  let held (t : TyW) := tyN "Holder" [t, .fnArg (here "swap") 1 :: t]
  let slot := tyN "Slots" [tyP "u8", cTerm (.name "n")]
  { params := [{ name := "h", kind := "&", ty := held (tyN "T") },
               { name := "other", kind := "&", ty := held slot }]
    results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }

private def memberGroups : List Generic :=
  let introGroup (a n : String) : Generic :=
    { name := "I", kind := "interface", group := some (here "I"), binders := [a, n] }
  [{ name := "W" }, { name := "z", kind := "const", ty := tyP "u64" },
   introGroup "U" "m", introGroup "V" "k"]

private def memberHost : DeclView :=
  { kind := .struct, name := "Hosted", generic := true, site := cat 260 295
    header := { generics := memberGroups } }

private def memberProgram : Program :=
  let iface := ifaceView "I" [{ name := "inspect", site := cat 98 200, sig := memberSig }]
    (cat 80 95) memberParams
  constructed [holderFor (tyN "A") [{ name := "A" }],
    .decl { iface with rawArgSites := [(0, cat 117 145), (1, cat 155 192)] },
    unitGeneric "supply" memberParams 210 [] memberSig.params, .decl memberHost,
    unitGeneric "f" memberGroups 400, mainWith []]

private def memberScope :=
  NameScope.of fixtureParams l3Fixture memberProgram bundleModule constructedFile memberHost

private def arrArg := Argument.nominal (.prelude "Array") [.int 8 false]
private def boxArg := Argument.nominal (.prelude "Box") [arrArg]

private def memberArgs (w u v : Argument) : List Argument :=
  let supplied (t : Argument) (n : Nat) :=
    Argument.function (.decl bundleModule "supply") [t, .constant (.lit n)]
  [w, .constant (.lit 2), u, .constant (.lit 4), supplied u 4,
   v, .constant (.lit 6), supplied v 6]

private def memberFunction (xs : List Argument) :=
  checkAt (memberProgram.typed fixtureParams l3Fixture) (encoding.pack ⟨.decl bundleModule "f", xs⟩)

private def memberNominal (xs : List Argument) :=
  nominalFaults (Inventory.ofProgram fixtureParams l3Fixture memberProgram) ⟨memberScope, xs, pairRequest⟩

#guard moduleErrors memberProgram == []
#guard memberFunction (memberArgs boxArg arrArg boxArg) == [headerSwap]
#guard memberFunction (memberArgs boxArg boxArg arrArg) == [headerSwap]
#guard memberFunction (memberArgs arrArg boxArg boxArg) == []
#guard memberNominal (memberArgs boxArg arrArg boxArg) == [headerSwap]
#guard memberNominal (memberArgs boxArg boxArg arrArg) == [headerSwap]
#guard memberNominal (memberArgs arrArg boxArg boxArg) == []
#guard
  let xs := memberArgs arrArg (.int 8 false) boxArg
  let qs := nominalPlacementQuestions memberScope (typeParts xs) (constants xs) (fnParts xs)
  let ts := qs.filterMap fun (q, s) =>
    match q.placed with | .value t => some (t, s) | _ => none
  ts == [(Ty.u8, cat 117 145), (Ty.prelude "Slots" [Ty.u8] [.lit 4], cat 155 192),
         (boxed, cat 117 145), (Ty.prelude "Slots" [Ty.u8] [.lit 6], cat 155 192)]

-- The first I carries its span. The second has a separate path use,
-- after a function parameter whose signature also exchanges a value.
-- Both introductions report the same written swap in I [FN-3, TYPE-9].
private def memberOrder (nominal : Bool) (t u v : Ty) (forward : Bool := false) : List Rejection :=
  let intro (a n : String) (s : Option Site) : Generic :=
    { name := "I", kind := "interface", group := some (here "I"), binders := [a, n], groupSite := s }
  let pack : DeclView :=
    { kind := .struct, name := "Pack", generic := true, site := cat 435 490
      header := { generics := [intro "X" "y" (some (cat 459 460))] } }
  let forwarded := tyN "Pack" [tyN "I" [tyN "U", cTerm (.name "m")]]
  let between :=
    if forward then
      { memberSig with params := { name := "pack", kind := "&", ty := forwarded } :: memberSig.params }
    else memberSig
  let gs := memberParams ++ [intro "U" "m" (some (cat 540 541)),
    { name := "between", kind := "fn", fnSig := some between }, intro "V" "k" none]
  let later := sigUse constructedFile (here "I") 680 681
  let paths := if forward then [sigUse constructedFile (here "I") 560 561, later] else [later]
  -- Ordinary parameters follow the generic list in source, but their
  -- raw function arguments occupy the first two rawArgSites indices.
  let params := if forward && !nominal then memberSig.params else []
  let rawSites := if params.isEmpty then [(0, cat 571 599), (1, cat 610 647)]
    else [(0, cat 712 735), (1, cat 745 767), (2, cat 571 599), (3, cat 610 647)]
  let d : DeclView :=
    { kind := if nominal then .struct else .func, name := if nominal then "Ordered" else "ordered"
      generic := true, header := { generics := gs, params }, site := cat 500 775
      rawArgSites := rawSites
      clientNames := if nominal then paths.map (·, none) else [] }
  let r := memberProgram.view constructedFile
  let items : List ItemView := r.items ++ (if forward then [.decl pack] else []) ++ [.decl d]
  let p := bundleProgram constructedFile
    { r with items, uses := if nominal then [] else paths }
  let sc := NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d
  let inv := Inventory.ofProgram fixtureParams l3Fixture p
  let σ := [t, u, v]
  let ρ := [CArg.lit 2, .lit 4, .lit 6]
  placementReports inv (if nominal then nominalPlacementQuestions sc σ ρ []
    else functionQuestions (typeDecl sc inv).2 (some (σ, ρ, [])))

private def otherArray := Ty.prelude "Array" [.int 16 false]
#guard memberOrder false boxed arrayU8 otherArray == [headerSwap]
#guard memberOrder true boxed arrayU8 otherArray == [headerSwap]
#guard memberOrder false arrayU8 boxed otherArray == [refused (cat 571 599) .exchangeOperand]
#guard memberOrder true arrayU8 boxed otherArray == [refused (cat 571 599) .exchangeOperand]
#guard memberOrder false boxed boxed arrayU8 == [headerSwap]
#guard memberOrder true boxed boxed arrayU8 == [headerSwap]

-- I<U, m> in &Pack<I<U, m>> forwards the first group. Its path use
-- precedes the exchange in between, but the second introduction follows it.
#guard memberOrder false arrayU8 Ty.u8 otherArray true == [refused (cat 571 599) .exchangeOperand]
#guard memberOrder true arrayU8 Ty.u8 otherArray true == [refused (cat 571 599) .exchangeOperand]
#guard memberOrder false boxed Ty.u8 arrayU8 true == [headerSwap]
#guard memberOrder true boxed Ty.u8 arrayU8 true == [headerSwap]

/-! MOD-8 still requires a definition. Inspect the reached instance
independently, including the caller and call site on the reported error. -/

private def makeDecl (g : Generic) (t : TyW) : DeclView :=
  { kind := .func, name := "make", isPublic := true, doc := true, generic := true,
    site := ⟨dataIface, 141, 216⟩,
    header := { generics := [g], results := [{ name := "result", ty := t }], row := [.lit "pure"] } }

private def caller (d : DeclView) (arg : TyW) : Program :=
  let c := callW (pkgP ["data", "make"]) (mainAt 146 176) [] [arg]
  moduleProgram signFiles.1 signFiles.2 (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := signItems ++ [.decl d] }),
     (dataSign, { items := [.decl signOfDef] }),
     (rootMain, { items := [exitAlias rootMain 0 44, exitFnAlias rootMain 45 91,
        .decl (mainDef rootMain 93 131
          [stmt (.call c) (mainAt 146 177), exitWith "0" (mainAt 180 211)])],
                  uses := [useAt rootMain (.path .callable (pkgP ["data", "make"])) 146 161] }),
     (rootIface, rootInterface rootIface)]

private def pending (p : Program) (d : DeclView) (arg : TyRef) (result : Ty) : Bool :=
  let typed := p.typed fixtureParams l3Fixture
  let maker : Inst := ⟨.decl dataMod "make", [arg], []⟩
  (definitionOf typed maker.fn).isNone &&
    pendingDecls typed fixtureSupplied dataMod == [rej "MOD-8" d.site [dataMod.text]] &&
    (closure fixtureParams probeFuel typed mainInst.fn).any (fun x => x.1 == maker) &&
    retained p result && rejectsBy p "MOD-8"

private def inspect (p : Program) (arg : TyRef) (expected : List Rejection) : Bool :=
  let typed := p.typed fixtureParams l3Fixture
  let maker : Inst := ⟨.decl dataMod "make", [arg], []⟩
  let checks := entryChecks (fun _ _ _ _ _ => (#[], true)) fixtureParams l3Fixture p
  let run := runEntry fixtureParams probeFuel checks typed mainInst.fn
  let reports := expected.map fun r =>
    { r with payload := r.payload ++ [mainInst.fn.text, reprStr (mainAt 146 176)] }
  checkAt typed maker == expected && run.reports == reports &&
    (run.functions.zip run.checked).any fun ((i, _), fn, visits) =>
      i == maker && fn == reports && visits.isEmpty

private def pendingMaker := makeDecl { name := "n", kind := "const", ty := tyP "u64" }
  (tyN "Slots" [tyP "u8", cOp (.name "n") "-" (.num 1)])
private def usesMaker (n : Nat) := caller pendingMaker (cTerm (.num n))

-- CONST-1 evaluates n - 1 at the receiver. Zero underflows, one gives zero.
#guard pending (usesMaker 0) pendingMaker [.const 0] (Ty.prelude "Slots" [Ty.u8] [.op "-" (.lit 0) (.lit 1)])
#guard pending (usesMaker 1) pendingMaker [.const 1] (Ty.prelude "Slots" [Ty.u8] [.lit 0])
#guard inspect (usesMaker 0) [.const 0] [condRej "CONST-1" 4 pendingMaker.site ["n - 1", "-1", "u64"]]
#guard inspect (usesMaker 1) [.const 1] []

private def makeT := makeDecl { name := "T" } (tyN "T")
#guard pending (caller makeT arrayW) makeT (arrayU8.toTyRef 0) arrayU8
#guard pending (caller makeT boxedW) makeT (boxed.toTyRef 0) boxed
#guard inspect (caller makeT arrayW) (arrayU8.toTyRef 0) [refused makeT.site .result]
#guard inspect (caller makeT boxedW) (boxed.toTyRef 0) []

/-! OP-17 is an input to typing, and PRE-1 is the prelude's one record.
Change only the supplier of an operation's result. The template cannot
mention Hidden, even below a fixed head. The caller can supply it for T. -/

private def hidden : ItemView :=
  .decl { kind := .struct, name := "Hidden", site := cat 10 20,
          fields := [{ name := "x", ty := tyP "u8", site := cat 21 25 }] }

private def hiddenTy := Ty.named (.program bundleModule "Hidden") [] [] []
private def inputs := externalResults fixtureParams
private def scalar (infixForm : Bool) : Program :=
  let a := lit "1" "u8" (cat 807 811)
  let b := lit "2" "u8" (cat 813 817)
  let s := cat 800 825
  let k := if infixForm then StmtKind.letE "x" (.infix "+" a b s)
           else .call (callW (here "imin") s [("", a), ("", b)])
  constructed [hidden, mainWith [stmt k (cat 800 826)]]

private def opGiving (t : Ty) : L3Params :=
  { l3Fixture with opResult := fun _ _ _ => some t }

#guard inputs l3Fixture (scalar false) && inputs l3Fixture (scalar true)
#guard !(inputs (opGiving Ty.u64) (scalar true))
#guard !(inputs (opGiving (.param 0)) (scalar false))
#guard !(inputs (opGiving hiddenTy) (scalar false))
#guard !(inputs (opGiving (.run false Ty.u8)) (scalar false))
#guard !(inputs (opGiving (Ty.prelude "Slots" [Ty.u8] [.op "/" (.lit 1) (.lit 0)])) (scalar true))

private def slotsProgram (t : TyW) :=
  constructed [hidden, mainWith [callStmt "slots_new" [t, cTerm (.num 4)] 800]]

#guard inputs l3Fixture (slotsProgram (tyP "u8"))
#guard inputs l3Fixture (slotsProgram (tyN "Hidden"))
#guard retained (slotsProgram (tyN "Hidden")) (Ty.prelude "Slots" [hiddenTy] [.lit 4])
#guard runProbe (slotsProgram (tyN "Hidden")) == .accept

/-- The result check of main's call of slots_new, on the record's
signature with its result written as `t`. No program selects another
prelude, so a wrong result goes to the check itself. -/
private def slotsResults (t : Option TyW) : Bool :=
  let p := slotsProgram (tyP "u8")
  let inv := Inventory.ofProgram fixtureParams l3Fixture p
  ((moduleDecls p bundleModule).filter (·.2.name == "main")).any fun (f, d) =>
    let cx := (typeDecl (NameScope.of fixtureParams l3Fixture p bundleModule f d) inv).2
    (l3Fixture.prelSig "slots_new").any fun sig =>
      let sig := match t with
        | some t => { sig with results := [{ name := "result", ty := t }] }
        | none => sig
      preludeResults cx "slots_new" sig

#guard slotsResults none
#guard !(slotsResults (some (tyN "Hidden")))
#guard !(slotsResults (some (tyN "Option" [tyN "Hidden"])))

-- CONST-1 reads the receiver of the written 4 from slots_new's record,
-- whose const parameter is a u64.
#guard
  let p := slotsProgram (tyP "u8")
  (moduleDecls p bundleModule).any fun (f, d) =>
    let sc := NameScope.of fixtureParams l3Fixture p bundleModule f d
    (d.constSlots sc).any fun a => a.receiver == some Ty.u64 && a.value.spelling == "4"

-- PRE-1 reads a prelude signature in its own scope, as callTy does. The
-- caller's struct T is not the signature's binder T, so the result of
-- box_new::<u8> keeps its template Box<T> and its input check.
private def boxCall : CallW :=
  callW (here "box_new") (cat 810 830) [("value", lit "1" "u8" (cat 821 824))] [tyP "u8"]

private def boxCaller (name : String) : Program :=
  constructed [structOf name [("a", tyP "u8")] 10, mainWith [stmt (.letE "x" (.call boxCall)) (cat 802 831)]]

private def templatesOf (p : Program) : List (List Ty) :=
  let inv := Inventory.ofProgram fixtureParams l3Fixture p
  (moduleDecls p bundleModule).filterMap fun (f, d) =>
    if d.name != "main" then none else
    let cx := (typeDecl (NameScope.of fixtureParams l3Fixture p bundleModule f d) inv).2
    some (resultTemplates cx (some (.prelude "box_new")))

#guard inputs l3Fixture (boxCaller "S")
#guard inputs l3Fixture (boxCaller "T")
#guard templatesOf (boxCaller "S") == [[Ty.prelude "Box" [.param 0]]]
#guard templatesOf (boxCaller "T") == [[Ty.prelude "Box" [.param 0]]]

example : resultTemplate (Inventory.of []) 1 1 (Ty.prelude "Slots" [.param 0] [.param 0]) = true := by decide
example : resultTemplate (Inventory.of []) 0 1 (Ty.prelude "Slots" [.param 0] [.param 0]) = false := by decide
example : resultTemplate (Inventory.of []) 1 0 (Ty.prelude "Slots" [.param 0] [.param 0]) = false := by decide

end Kernel.Modules.Fixtures.Roots
