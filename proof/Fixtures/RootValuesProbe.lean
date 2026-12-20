import Whitefoot.Front
import Whitefoot.TypeProof.Interface
import Whitefoot.OpTable
import Fixtures.Chapter6Testing

/-! # Operation results at every operand, and value binders after their block (#1320)

`bodyTy` types each statement with the locals bound so far, while
`ExternalResults` checks the supplied operation results with the final
context. An operation call therefore asks the table only when every
written operand types as an owned value, the list OP-7 selects a row by;
then both read the same list. A value initializer's binder is visible
only after its complete statement, block included [TYPE-6].
-/

namespace Kernel.Modules.Fixtures.RootValuesProbe

open Kernel.Modules
open Kernel.Modules.Fixtures.Chapter6Testing
open Kernel.L3

def key : Inst := ⟨.decl bundleModule "main", [], []⟩

def acceptedWith (l3 : Kernel.L3Params) (p : Program) : Bool :=
  check fixtureParams probeFuel (selectFor p) (Kernel.chapter6Judgments fixtureParams l3)
    (perFunction (Kernel.chapter6InstanceCheck fixtureParams l3)) fixtureSupplied
    (p.typed fixtureParams l3) == .accept

def moduleClean (l3 : Kernel.L3Params) (p : Program) : Bool :=
  (Kernel.moduleStaged fixtureParams l3 (p.typed fixtureParams l3) bundleModule).isEmpty

def mainScope (l3 : Kernel.L3Params) (p : Program) : Option Kernel.NameScope :=
  (definitionOf p key.fn).map fun (m, f, d) => Kernel.NameScope.of fixtureParams l3 p m f d

def hasValue (l3 : Kernel.L3Params) (p : Program) (t : Kernel.Ty) : Bool :=
  match mainScope l3 p with
  | none => false
  | some sc =>
    let cx := (Kernel.typeDecl sc (Kernel.Inventory.ofProgram fixtureParams l3 p)).2
    (Kernel.valueTypes cx).contains t &&
      (typesOf (p.typed fixtureParams l3) key).contains (t.toTyRef 0)

def boundTo (l3 : Kernel.L3Params) (p : Program) (k : String × Kernel.Point × Kernel.ScopeKey)
    (t : Kernel.Ty) : Bool :=
  match mainScope l3 p with
  | none => false
  | some sc =>
    ((Kernel.typeDecl sc (Kernel.Inventory.ofProgram fixtureParams l3 p)).2.locals.lookup k).any fun lt =>
      match lt.mt with
      | .owned u => u == t
      | _ => false

def visibleAt (p : Program) (x : String) (i : Nat) : Bool :=
  match mainScope l3Fixture p with
  | none => false
  | some sc =>
    match Kernel.lookup sc (Kernel.placeBaseUse (place x (cat 1 2)) (some i)) with
    | .ok (.local _) => true
    | _ => false

def unbound (p : Program) (k : String × Kernel.Point × Kernel.ScopeKey) : Bool :=
  match mainScope l3Fixture p with
  | none => false
  | some sc =>
    ((Kernel.typeDecl sc (Kernel.Inventory.ofProgram fixtureParams l3Fixture p)).2.locals.lookup k).isNone

/-- The operand list of a call at statement `i`, with no local bound yet. -/
def operandsFirst (p : Program) (i : Nat) (c : CallW) : Option (Option (List Kernel.Ty)) :=
  (mainScope l3Fixture p).map fun sc =>
    Kernel.operandTypes (Kernel.TCtx.of sc (Kernel.Inventory.ofProgram fixtureParams l3Fixture p)) (some i) c

/-- The operand list of a call at statement `i`, in the final context. -/
def operandsLast (p : Program) (i : Nat) (c : CallW) : Option (Option (List Kernel.Ty)) :=
  (mainScope l3Fixture p).map fun sc =>
    Kernel.operandTypes (Kernel.typeDecl sc (Kernel.Inventory.ofProgram fixtureParams l3Fixture p)).2 (some i) c

def imin (s : Site) (x : AtomW) : CallW :=
  callW (here "imin") s [("", x), ("", lit "1" "u8" (cat (s.start + 8) (s.start + 12)))]

/-- `let v = value { give imin(v, 1_u8); };` -/
def selfDelivery : Program :=
  constructed [mainWith
    [stmt (.letValue "v" 0) (cat 800 805),
     stmt (.give (.call (imin (cat 810 830) (rd "v" (cat 815 816))))) (cat 808 831) [0]]]

def loopCall : CallW := imin (cat 802 820) (rd "x" (cat 806 807))

/-- A loop's body statement recorded before the loop that opens its block. -/
def loopFirst : Program :=
  constructed [mainWith
    [stmt (.letE "z" (.call loopCall)) (cat 800 821) [0],
     stmt (.forLoop none "x" (lit "0" "u64" (cat 832 837)) (lit "3" "u64" (cat 839 844)) 0) (cat 825 850)]]

def refCall : CallW := imin (cat 818 840) (.borrow (place "a" (cat 823 824)))

/-- `let a = 1_u8; let z = imin(&a, 1_u8);` -/
def refOperand : Program :=
  constructed [mainWith
    [stmt (.letE "a" (.atom (lit "1" "u8" (cat 804 808)))) (cat 800 809),
     stmt (.letE "z" (.call refCall)) (cat 810 841)]]

/-- Agree with the operation table at the two-operand lists the final
context gives. Supply `t` only for a one-operand list. -/
def badAt (t : Kernel.Ty) : Kernel.L3Params :=
  { l3Fixture with opResult := fun op targs tys =>
    if op == "imin" then
      if tys == [Kernel.Ty.u8] then some t
      else if tys == [Kernel.Ty.u8, Kernel.Ty.u8] then some Kernel.Ty.u8
      else none
    else l3Fixture.opResult op targs tys }

def unscoped : Kernel.Ty := .param 0
def folded : Kernel.Ty := Kernel.Ty.prelude "Slots" [Kernel.Ty.u8] [.op "/" (.lit 1) (.lit 0)]

-- The table has no row for a one-operand list of `imin`.
#guard Kernel.opRowType (Kernel.Inventory.ofProgram fixtureParams l3Fixture selfDelivery) []
  "imin" [] [Kernel.Ty.u8] == none
#guard Kernel.opRowType (Kernel.Inventory.ofProgram fixtureParams l3Fixture selfDelivery) []
  "imin" [] [Kernel.Ty.u8, Kernel.Ty.u8] == some Kernel.Ty.u8

-- TYPE-6 (spec/next/kernel-spec.md, the visibility table after line 994):
-- a local binding is visible after the complete statement that declares
-- it, so `v` is not visible in its own value initializer. The place
-- base's failed lookup is TYPE-5's condition 2, with TYPE-6's payload.
#guard !visibleAt selfDelivery "v" 1
#guard match runProbe selfDelivery with
  | .reject r => r.rule == "TYPE-5" && r.site == cat 815 816 &&
      r.payload.take 3 == ["condition 2", "v", "place base"]
  | _ => false
#guard unbound selfDelivery ("v", some 0, .block [])
#guard !hasValue (badAt unscoped) selfDelivery unscoped
#guard !hasValue (badAt folded) selfDelivery folded

-- An arm's or a loop's block is covered by its binder's region whatever
-- its position in the record. When the statement that reads `x` is typed
-- the loop has not bound it, so the call has no operand list and no
-- result, and the bad table is never asked.
#guard visibleAt loopFirst "x" 0
#guard runProbe loopFirst == .accept
#guard boundTo l3Fixture loopFirst ("x", some 1, .loopHeader 1) Kernel.Ty.u64
#guard operandsFirst loopFirst 0 loopCall == some none
#guard unbound loopFirst ("z", some 0, .block [0])
#guard externalResults fixtureParams (badAt unscoped) loopFirst
#guard acceptedWith (badAt unscoped) loopFirst
#guard !hasValue (badAt unscoped) loopFirst unscoped
#guard externalResults fixtureParams (badAt folded) loopFirst
#guard acceptedWith (badAt folded) loopFirst
#guard !hasValue (badAt folded) loopFirst folded

-- A borrowed operand types as a reference, so the call has no operand
-- list and no result.
#guard operandsLast refOperand 1 refCall == some none
#guard unbound refOperand ("z", some 1, .block [])
#guard !boundTo l3Fixture refOperand ("z", some 1, .block []) Kernel.Ty.u8
#guard externalResults fixtureParams (badAt unscoped) refOperand
#guard !hasValue (badAt unscoped) refOperand unscoped

-- Controls: with every operand an owned value, the call has its list and
-- the table's result, and a supplier wrong at that list fails ExternalResults.
def valueCall : CallW := imin (cat 818 840) (rd "a" (cat 823 824))

def valueOperand : Program :=
  constructed [mainWith
    [stmt (.letE "a" (.atom (lit "1" "u8" (cat 804 808)))) (cat 800 809),
     stmt (.letE "z" (.call valueCall)) (cat 810 841)]]

#guard operandsLast valueOperand 1 valueCall == some (some [Kernel.Ty.u8, Kernel.Ty.u8])
#guard boundTo l3Fixture valueOperand ("z", some 1, .block []) Kernel.Ty.u8
#guard externalResults fixtureParams l3Fixture valueOperand
#guard !externalResults fixtureParams
  { l3Fixture with opResult := fun op targs tys =>
    if op == "imin" then some unscoped else l3Fixture.opResult op targs tys } valueOperand

/-! ## Reading a named constant as a whole value

CONST-2 allows the bare read of a copy struct. CONST-1 evaluates the
closed argument at instantiation. TYPE-5 compares the argument with the
parameter and takes the type of an unannotated binder from its initializer.
Check the source spelling separately from the chapter 6 record view. -/

private def markerSource (arg body : String) (generic : Bool := false) : String :=
  "alias ExitStatus = std::process::ExitStatus;\nalias exit_status = std::process::exit_status;\n" ++
  "struct Marker<const n: u64> { size: u8; }\n" ++
  "const item: Marker<" ++ arg ++ "> = Marker<" ++ arg ++ ">(size: 1_u8);\n" ++
  (if generic then "fn inspect<const k: u64>(v: Marker<k>)" else "fn inspect(v: Marker<4>)") ++
  " -> r: unit pure { return unit; }\n" ++
  "fn main() -> status: ExitStatus pure { " ++ body ++ " return exit_status(code: 0_u8); }\n"

#guard ["2 + 2", "4", "5"].all fun arg =>
  ["inspect(v: item);", "let x = item;"].all fun body =>
    match Kernel.judgeRecord .source (Kernel.bytesOf (markerSource arg body)) with
    | .derived .. => true
    | _ => false

#guard [("2 + 2", "2 + 2"), ("4", "2 + 2"), ("4", "5")].all fun (arg, k) =>
  match Kernel.judgeRecord .source (Kernel.bytesOf (markerSource arg ("inspect::<" ++ k ++ ">(v: item);") true)) with
  | .derived .. => true
  | _ => false

private def sumArg := cOp (.num 2) "+" (.num 2)
private def fourArg := cTerm (.num 4)
private def fiveArg := cTerm (.num 5)
private def itemSite := cat 811 815
private def inspectCall (args : List TyW) :=
  callW (here "inspect") (cat 800 816) [("v", rd "item" itemSite)] args

private def whole (arg : TyW) (bind : Bool := false) (args : List TyW := []) : Program :=
  let gs : List Generic := if args.isEmpty then [] else [{ name := "k", kind := "const", ty := tyP "u64" }]
  let formal := if args.isEmpty then fourArg else cTerm (.name "k")
  constructed
    [.decl { kind := .struct, name := "Marker", generic := true,
             header := { generics := [{ name := "n", kind := "const", ty := tyP "u64" }] },
             fields := [{ name := "size", ty := tyP "u8", site := cat 16 20 }], site := cat 10 15 },
     .decl (constItem "item" (tyN "Marker" [arg])
       [.construct (here "Marker") [arg] none ["size"], .num 1 "u8"] (cat 30 60)),
     unitGeneric "inspect" gs 100 [] [{ name := "v", ty := tyN "Marker" [formal] }],
     mainWith [stmt (if bind then .letE "x" (.atom (rd "item" itemSite)) else .call (inspectCall args))
       (cat 800 817)]]

private def markerTy (a : Kernel.CArg) : Kernel.Ty := .named (.program bundleModule "Marker") [] [a]
private def sumTy := markerTy (.op "+" (.lit 2) (.lit 2))
private def fourTy := markerTy (.lit 4)

-- Check the same comparison at checkArgs and at the program verdict.
private def mismatch (arg : TyW) (actual : Kernel.Ty) (args : List TyW := [])
    (expected : Kernel.Ty := fourTy) : Bool :=
  let p := whole arg false args
  let c := inspectCall args
  let matchesFault := fun (r : Rejection) =>
    r.rule == "TYPE-5" && r.site == itemSite &&
      r.payload == ["condition 4", expected.text, actual.text]
  match mainScope l3Fixture p, runProbe p with
  | some sc, .reject r =>
    let cx := (Kernel.typeDecl sc (Kernel.Inventory.ofProgram fixtureParams l3Fixture p)).2
    match (Id.run ((Kernel.resolveCallee cx (some 0) c).run {})).1,
        Kernel.writtenCallArgs cx (some 0) c.site c.targs with
    | some (.source m f d), some (ts, cs) =>
      let sig := Kernel.sourceSig cx m f d ts cs
      let check := Kernel.checkArgs cx (some 0) sig.params sig.row c.args
      match (Id.run (check.run {})).2.staged with
      | [(.semantic, fault)] => matchesFault fault && matchesFault r
      | _ => false
    | _, _ => false
  | _, _ => false

#guard runProbe (whole fourArg) == .accept
#guard mismatch fiveArg (markerTy (.lit 5))
#guard runProbe (whole sumArg) == .accept

-- The explicit argument supplies the formal's capacity [FN-2, CONST-1].
#guard runProbe (whole sumArg false [sumArg]) == .accept
#guard mismatch fourArg fourTy [sumArg] sumTy
#guard runProbe (whole fourArg false [sumArg]) == .accept
#guard mismatch fourArg fourTy [fiveArg] (markerTy (.lit 5))

-- Exercise the TYPE-5 judgment on the actual pair from inspect::<2 + 2>.
#guard
  let p := whole sumArg false [sumArg]
  let c := inspectCall [sumArg]
  match mainScope l3Fixture p with
  | none => false
  | some sc =>
    let cx := (Kernel.typeDecl sc (Kernel.Inventory.ofProgram fixtureParams l3Fixture p)).2
    match (Id.run ((Kernel.resolveCallee cx (some 0) c).run {})).1,
        Kernel.writtenCallArgs cx (some 0) c.site c.targs, c.args with
    | some (.source m f d), some (ts, cs), [(_, a)] =>
      match (Kernel.sourceSig cx m f d ts cs).params, (Id.run ((Kernel.atomTy cx (some 0) a).run {})).1 with
      | [(_, formal)], some actual =>
        let check := fun x y => (Id.run ((Kernel.expect a.site x y).run {})).2.staged
        let value := actual.subst [] []
        formal.ownedTy? == some sumTy && actual.ownedTy? == some sumTy &&
          value.ownedTy? == some fourTy && (check formal actual).isEmpty &&
          (check (formal.subst [] []) value).isEmpty &&
          match check formal value with
          | [(.semantic, r)] => r.rule == "TYPE-5" && r.site == itemSite &&
              r.payload == ["condition 4", sumTy.text, fourTy.text]
          | _ => false
      | _, _ => false
    | _, _, _ => false

-- valueType_iff identifies the values here. TypeRoot takes AtInstance
-- of each of those types at the definition of main.
#guard
  let p := whole sumArg true
  match mainScope l3Fixture p with
  | none => false
  | some sc =>
    let cx := (Kernel.typeDecl sc (Kernel.Inventory.ofProgram fixtureParams l3Fixture p)).2
    let vs := Kernel.valueTypes cx
    let roots := vs.map (AtInstance (root key.fn))
    runProbe p == .accept && externalResults fixtureParams l3Fixture p &&
      (Kernel.constantScope sc bundleModule "item").any (fun src =>
        Kernel.elabTy! src none src.d.constTy == sumTy) &&
      roots.contains fourTy && !roots.contains sumTy

-- The declaration has no generic parameters. Its value is read at the
-- empty substitution, including when no formal type constrains the read.
#guard
  let p := whole sumArg true
  boundTo l3Fixture p ("x", some 0, .block []) fourTy && hasValue l3Fixture p fourTy &&
    !hasValue l3Fixture p sumTy

end Kernel.Modules.Fixtures.RootValuesProbe
