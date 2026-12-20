import Whitefoot.TypeProof.Interface
import Whitefoot.OpTable
import Fixtures.Chapter6Testing

/-! # Operation results typed before an operand's binder (#1320)

These probes describe the current model. `bodyTy` types each statement
with the locals bound so far, while `ExternalResults` checks the supplied
operation results with the final context. An operation call whose operand
names a local not yet bound takes a result for the remaining operands.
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

def imin (s : Site) (x : AtomW) : CallW :=
  callW (here "imin") s [("", x), ("", lit "1" "u8" (cat (s.start + 8) (s.start + 12)))]

/-- `let v = value { give imin(v, 1_u8); };` -/
def selfDelivery : Program :=
  constructed [mainWith
    [stmt (.letValue "v" 0) (cat 800 805),
     stmt (.give (.call (imin (cat 810 830) (rd "v" (cat 815 816))))) (cat 808 831) [0]]]

/-- A loop's body statement recorded before the loop that opens its block. -/
def loopFirst : Program :=
  constructed [mainWith
    [stmt (.letE "z" (.call (imin (cat 802 820) (rd "x" (cat 806 807))))) (cat 800 821) [0],
     stmt (.forLoop none "x" (lit "0" "u64" (cat 832 837)) (lit "3" "u64" (cat 839 844)) 0) (cat 825 850)]]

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

-- TYPE-6 (spec/next/kernel-spec.md, the table after line 994): a local
-- binding is visible after the complete statement that declares it. The
-- model makes `v` visible inside its own value initializer.
#guard visibleAt selfDelivery "v" 1
#guard runProbe selfDelivery == .accept
-- The walk types the delivery with one operand. The table has no row
-- for that list; the fixture supplies its first operand's type.
#guard Kernel.opRowType (Kernel.Inventory.ofProgram fixtureParams l3Fixture selfDelivery) []
  "imin" [] [Kernel.Ty.u8] == none
#guard Kernel.opRowType (Kernel.Inventory.ofProgram fixtureParams l3Fixture selfDelivery) []
  "imin" [] [Kernel.Ty.u8, Kernel.Ty.u8] == some Kernel.Ty.u8
#guard boundTo l3Fixture selfDelivery ("v", some 0, .block []) Kernel.Ty.u8

-- The supplied results agree with the table at every list the final
-- context gives, yet a value type is not concrete.
#guard externalResults fixtureParams (badAt unscoped) selfDelivery
#guard moduleClean (badAt unscoped) selfDelivery
#guard acceptedWith (badAt unscoped) selfDelivery
#guard hasValue (badAt unscoped) selfDelivery unscoped
#guard !hasValue l3Fixture selfDelivery unscoped

#guard externalResults fixtureParams (badAt folded) selfDelivery
#guard moduleClean (badAt folded) selfDelivery
#guard acceptedWith (badAt folded) selfDelivery
#guard hasValue (badAt folded) selfDelivery folded

-- An arm's or a loop's block is covered by its binder's region whatever
-- its position in the record. The loop binds `x` after the statement
-- that reads it has been typed.
#guard visibleAt loopFirst "x" 0
#guard runProbe loopFirst == .accept
#guard boundTo l3Fixture loopFirst ("x", some 1, .loopHeader 1) Kernel.Ty.u64
#guard externalResults fixtureParams (badAt unscoped) loopFirst
#guard acceptedWith (badAt unscoped) loopFirst
#guard hasValue (badAt unscoped) loopFirst unscoped
#guard externalResults fixtureParams (badAt folded) loopFirst
#guard acceptedWith (badAt folded) loopFirst
#guard hasValue (badAt folded) loopFirst folded

/-- `let a = 1_u8; let z = imin(&a, 1_u8);` -/
def refOperand : Program :=
  constructed [mainWith
    [stmt (.letE "a" (.atom (lit "1" "u8" (cat 804 808)))) (cat 800 809),
     stmt (.letE "z" (.call (imin (cat 818 840) (.borrow (place "a" (cat 823 824)))))) (cat 810 841)]]

-- The borrowed operand types as a reference and is dropped from the
-- list. The fixture table answers the one-operand list `[u8]`.
#guard boundTo l3Fixture refOperand ("z", some 1, .block []) Kernel.Ty.u8
#guard hasValue (badAt unscoped) refOperand unscoped
-- ExternalResults drops the same operand, so it asks the table at `[u8]`.
#guard !externalResults fixtureParams (badAt unscoped) refOperand

end Kernel.Modules.Fixtures.RootValuesProbe
