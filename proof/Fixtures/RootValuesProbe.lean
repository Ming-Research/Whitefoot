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

-- A loop's binder is visible only after the statement that opens its
-- block [TYPE-6], wherever the record places the block's statements, so
-- a body statement recorded before the loop does not find `x`. The read
-- is TYPE-5's condition 2, a failed lookup, and the call has no operand
-- list in either context. The program is rejected for that lookup, so
-- neither bad table is judged by acceptance here: the call takes no
-- result from either, and ExternalResults asks neither.
#guard !visibleAt loopFirst "x" 0
#guard match runProbe loopFirst with
  | .reject r => r.rule == "TYPE-5" && r.site == cat 806 807 &&
      r.payload.take 3 == ["condition 2", "x", "place base"]
  | _ => false
#guard boundTo l3Fixture loopFirst ("x", some 1, .loopHeader 1) Kernel.Ty.u64
#guard operandsFirst loopFirst 0 loopCall == some none
#guard operandsLast loopFirst 0 loopCall == some none
#guard unbound loopFirst ("z", some 0, .block [0])
#guard externalResults fixtureParams (badAt unscoped) loopFirst
#guard !hasValue (badAt unscoped) loopFirst unscoped
#guard externalResults fixtureParams (badAt folded) loopFirst
#guard !hasValue (badAt folded) loopFirst folded

-- A borrowed operand types as a reference, so the call has no operand
-- list and no result, although `a` is visible: no result comes from an
-- incomplete operand list, apart from any failed lookup.
#guard visibleAt refOperand "a" 1
#guard operandsLast refOperand 1 refCall == some none
#guard unbound refOperand ("z", some 1, .block [])
#guard !boundTo l3Fixture refOperand ("z", some 1, .block []) Kernel.Ty.u8
#guard externalResults fixtureParams (badAt unscoped) refOperand
#guard !hasValue (badAt unscoped) refOperand unscoped
#guard externalResults fixtureParams (badAt folded) refOperand
#guard !hasValue (badAt folded) refOperand folded

-- Controls: with every operand an owned value, the call has its list and
-- the table's result, and a supplier giving either bad result at that list
-- fails ExternalResults.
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
#guard !externalResults fixtureParams
  { l3Fixture with opResult := fun op targs tys =>
    if op == "imin" then some folded else l3Fixture.opResult op targs tys } valueOperand

end Kernel.Modules.Fixtures.RootValuesProbe
