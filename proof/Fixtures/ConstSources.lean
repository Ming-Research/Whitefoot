import Fixtures.Chapter6
import Fixtures.VerdictInputs
import Whitefoot.OpTable
import Whitefoot.TypeProof.Sources
import Whitefoot.TypeProof.FullArguments

/-!
# Programs at the edge of where const arguments come from

The coverage claim of `ConstArgumentSources` ranges over arbitrary record
views, including views the parser never forms. Seven examples satisfy
the sufficient conditions for `L3.ArgumentsPass` below. Separate controls
check the effect of extra prelude classes and distinguish the two lookups
of a binding's interface without that premise (#1261).
-/

namespace Kernel.L3.SupplierProbe

open Modules (Program Params Site Inst DeclRef TyRef Rejection)

/-- A PRE-1 result before substitution. Only the signature's own binders
can supply variable parts. Thus a program nominal at any depth must come
from a type actual, and literal substitution leaves no const expression. -/
def resultTemplate (inv : Inventory) (nt nc : Nat) (t : Ty) : Bool :=
  t.withArgs.all fun
    | .param k => decide (k < nt)
    | .run .. | .named (.program ..) .. => false
    | .named id ts cs =>
      (inv.find? id).any fun d =>
        ts.length == d.tparams.length &&
        (cs.length == d.cparams || (cs.isEmpty && hasRuntimeCapacity id)) &&
        cs.all fun
          | .param k => decide (k < nc)
          | .lit n => decide (n < 2 ^ 64)
          | _ => false
    | x => primTy x.text == some x

def preludeResults (cx : TCtx) (n : String) (site : Site) (sig : Modules.Sig) : Bool :=
  let sc := NameScope.of cx.sc.pr cx.sc.l3 cx.sc.p cx.sc.m cx.sc.f
    { kind := .func, name := n, header := sig, site }
  sig.results.all fun x =>
    x.kind != "&" && (elabTy sc none default x.ty).toOption.any
      (resultTemplate cx.inv (typeBinders sig.generics).length (constBinders sig.generics).length)

/-- Check the inputs at the same uses as callTy and exprTy. A table
disagreement is a failed premise about the supplier, never a diagnostic. -/
def externalAt (cx : TCtx) (i : Nat) (e : Modules.ExprW) : Bool :=
  let pt := some i
  let operand := fun a => (Id.run ((atomTy cx pt a).run {})).1.bind MT.ownedTy?
  let agrees := fun name args ts =>
    cx.sc.l3.opResult name args ts == opRowType cx.inv cx.bounds name args ts
  match e with
  | .atom _ => true
  | .infix op l r _ =>
    match operand l, operand r with
    | some x, some y => agrees op [] [x, y]
    | _, _ => true
  | .call c =>
    match (Id.run ((resolveCallee cx pt c).run {})).1 with
    | some (.op n) =>
      let args := c.targs.filterMap fun w => (elabTy cx.sc pt c.site w).toOption
      agrees n args (c.args.filterMap fun x => operand x.2)
    | some (.prelude n) =>
      match cx.sc.l3.prelSig n with
      | some sig => preludeResults cx n c.site sig
      | none => true
    | _ => true

/-- CONST-1 reads the receiving header independently of the result
template. A literal has no name whose type could expose a noninteger
receiver. Include raw function arguments and introduced interfaces. -/
private def integerReceivers (sc : NameScope) : Bool :=
  (sc.d.constSlots sc).all fun slot =>
    match slot.receiver with
    | some ty => ty.intRange?.isSome
    | none => true

def externalResults (pr : Modules.Params) (l3 : L3Params) (p : Program) : Bool :=
  let inv := Inventory.ofProgram pr l3 p
  p.unitModules.all fun m => (moduleDecls p m).all fun (f, d) =>
    let sc := NameScope.of pr l3 p m f d
    let cx := (typeDecl sc inv).2
    integerReceivers sc && (d.header.generics.all fun g =>
      g.kind != "interface" || (groupScope sc g).toList.all fun (_, src) => integerReceivers src) &&
    (Modules.indexed d.stmts).all fun (i, s) => s.exprs.all (externalAt cx i)

end Kernel.L3.SupplierProbe

namespace Kernel.Modules.Fixtures.ConstSources

open Kernel.Modules
open Kernel.Modules.Fixtures

private def noQualifiedMiss : Except Kernel.Miss Kernel.Found → Bool
  | .error .qualified => false
  | _ => true

/-- These records have no initializers, bindings or raw function arguments.
Check the qualified-name premise at every type name, including the heads. -/
private def simpleNames (sc : Kernel.NameScope) : Bool :=
  sc.d.initializerCalls.isEmpty && sc.d.bindsTo.isNone &&
  (Kernel.L3.rawTokens sc.d).isEmpty && sc.d.entries.isEmpty &&
  sc.d.constRoots.all fun (pt, w, s) => w.all fun
    | .name q _ => noQualifiedMiss (Kernel.lookup sc (Kernel.typeNameUse q pt s))
    | _ => true

private def argumentsPass (pr : Params) (l3 : Kernel.L3Params) (p : Program) : Bool :=
  p.unitModules.all fun m =>
    (Kernel.type6Inventory pr l3 p m).isEmpty &&
    (Kernel.L3.bindingCycleFaults pr l3 p m).isEmpty &&
    (Kernel.moduleDecls p m).all fun (f, d) =>
      let sc := Kernel.NameScope.of pr l3 p m f d
      simpleNames sc && (Kernel.L3.argumentFaults sc).isEmpty

private theorem simpleNames_resolved (sc : Kernel.NameScope) (h : simpleNames sc = true) :
    Kernel.L3.InitializersResolved sc ∧ Kernel.L3.ArgumentNamesResolved sc := by
  simp only [simpleNames, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨init, binds⟩, raw⟩, entries⟩, roots⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Kernel.L3.InitializersResolved, init]
  · simp [binds]
  · intro root j pt w s q k hw ht _ _ miss
    have names := List.all_eq_true.mp roots (pt, w, s) (List.mem_of_getElem? hw)
    have ok := List.all_eq_true.mp names (.name q k) (List.mem_of_getElem? ht)
    change noQualifiedMiss (Kernel.lookup sc (Kernel.typeNameUse q pt s)) = true at ok
    rw [miss] at ok
    contradiction
  · simp [raw]
  · simp [entries]

example (pr : Params) (l3 : Kernel.L3Params) (p : Program) (h : argumentsPass pr l3 p = true) :
    Kernel.L3.ArgumentsPass pr l3 p := by
  intro m hm
  have checks := List.all_eq_true.mp h m hm
  simp only [Bool.and_eq_true, List.isEmpty_iff] at checks
  obtain ⟨⟨inv, cycles⟩, decls⟩ := checks
  refine ⟨inv, cycles, ?_⟩
  intro f d hd
  have checked := List.all_eq_true.mp decls (f, d) hd
  simp only [Bool.and_eq_true, List.isEmpty_iff] at checked
  obtain ⟨names, faults⟩ := checked
  obtain ⟨init, args⟩ := simpleNames_resolved (Kernel.NameScope.of pr l3 p m f d) names
  exact ⟨init, args, faults⟩

/-- The const slots of the declaration `name`, each read in its own scope. -/
def slotsOf (pr : Params) (l3 : Kernel.L3Params) (p : Program) (name : String) : List Kernel.ConstSlot :=
  p.unitModules.flatMap fun m => (Kernel.moduleDecls p m).flatMap fun (f, d) =>
    if d.name == name then d.constSlots (Kernel.NameScope.of pr l3 p m f d) else []

/-- The const tokens of the roots of the declaration `name`, each as its
root and its offset in that root. -/
def constTokensOf (p : Program) (name : String) : List (Nat × Nat) :=
  p.unitModules.flatMap fun m => (Kernel.moduleDecls p m).flatMap fun (_, d) =>
    if d.name == name then
      (indexed d.constRoots).flatMap fun (root, _, w, _) =>
        (indexed w).filterMap fun (i, tok) =>
          match tok with
          | .const _ => some (root, i)
          | _ => none
    else []

def one : ConstW := { left := .num 1 }
def three : ConstW := { left := .num 3 }

/-! ## A const token in no application -/

def holder (ty : TyW) : Program :=
  constructed
    [.decl { kind := .struct, name := "Holder", site := cat 10 40,
             fields := [{ name := "x", ty, site := cat 20 30 }] },
     .decl (mainView [exitWith "0" (cat 60 90)] (cat 50 59))]

-- Slots counts two items and the view holds one. The const at offset 1
-- lies in no complete application. The same holds for a const at the root.
def shortField := holder [.name (here "Slots") 2, .const one]
def bareField := holder [.const one]

#guard argumentsPass fixtureParams l3Fixture shortField
#guard constTokensOf shortField "Holder" == [(0, 1)]
#guard (slotsOf fixtureParams l3Fixture shortField "Holder").isEmpty
#guard argumentsPass fixtureParams l3Fixture bareField
#guard constTokensOf bareField "Holder" == [(0, 0)]
#guard (slotsOf fixtureParams l3Fixture bareField "Holder").isEmpty

/-! ## A const in an application of a nominal that takes a type -/

/-- `struct Foo<T> {}` and `fn f<const N: Foo<3>>() -> r: unit pure`: a
const parameter whose written type applies `Foo` to a const. -/
def constOfNominal : Program :=
  constructed
    [.decl { kind := .struct, name := "Foo", generic := true, header := { generics := [{ name := "T" }] },
             site := cat 10 20 },
     .decl (fnView "f"
       { generics := [{ name := "N", kind := "const", ty := tyN "Foo" [[.const three]] }],
         results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }
       [stmt (.ret [.atom (lit "unit" "" (cat 32 36))]) (cat 31 37)] (cat 30 31)),
     .decl (mainView [exitWith "0" (cat 60 90)] (cat 50 59))]

-- Chapter 6's argument checks pass, and the slot of `3` has no receiving
-- const parameter: `Foo`'s one parameter is a type.
#guard argumentsPass fixtureParams l3Fixture constOfNominal
#guard (slotsOf fixtureParams l3Fixture constOfNominal "f").any fun a =>
  a.value == three && a.position == 0 && a.receiver.isNone

/-! ## A const type argument of an operation family -/

/-- `main`, which binds `v` to `cvt::<u64, u8, 3>(1_u64)`: an operation
family's call with a third, const, type argument. -/
def opWithConst : Program :=
  constructed
    [.decl (mainView
      [stmt (.letE "v" (.call (callW (here "cvt") (cat 30 50) [("", lit "1" "u64" (cat 44 49))]
         [tyP "u64", tyP "u8", [.const three]]))) (cat 29 51),
       exitWith "0" (cat 60 90)] (cat 20 28))]

-- Chapter 6's argument checks pass, and the slot of `3` has no receiving
-- const parameter: an operation family is no function a function argument's
-- lookup admits.
#guard argumentsPass fixtureParams l3Fixture opWithConst
#guard (slotsOf fixtureParams l3Fixture opWithConst "main").any fun a =>
  a.value == three && a.position == 2 && a.receiver.isNone

/-! ## Extra prelude classes and the final receiver -/

/-- Parameters whose prelude declares no `Slots`, and part L3's parameters
whose extra prelude names give `Slots` as a nominal type. -/
def prelNoSlots : Params := { fixtureParams with prel := fixtureParams.prel.filter (·.1 != "Slots") }
def l3SlotsExtra : Kernel.L3Params := { l3Fixture with prelExtra := ("Slots", .nominalType) :: l3Fixture.prelExtra }

/-- `struct Holder { x: Slots<u8, 3> }`. -/
def slotsField := holder (tyN "Slots" [tyP "u8", [.const three]])

-- An extra nominal class alone cannot introduce a target (#1278).
#guard !(argumentsPass prelNoSlots l3SlotsExtra slotsField)
#guard slotsField.unitModules.all fun m => (Kernel.moduleDecls slotsField m).all fun (f, _) =>
  (Kernel.Modules.resolvePath prelNoSlots slotsField m f .typeName (here "Slots")).isNone

#guard (slotsOf prelNoSlots l3SlotsExtra slotsField "Holder").map
  (fun a => (a.token, a.value, a.receiver)) == [(2, three, none)]
#guard (Kernel.moduleDecls slotsField Kernel.bundleModule).any fun (f, d) =>
  let sc := Kernel.NameScope.of prelNoSlots l3SlotsExtra slotsField Kernel.bundleModule f d
  d.name == "Holder" && (Kernel.L3.argumentFaults sc).any (fun (_, r) => r.rule == "TYPE-5")

-- The same signature is available in both cases. Only the callable
-- declaration gives apply a function class, even with the extra entry (#1269).
private def valueOnly : Params := { fixtureParams with prel := ("apply", .value) :: fixtureParams.prel }
private def extraFunction : Kernel.L3Params :=
  { l3Fixture with
    prelExtra := ("apply", .function) :: l3Fixture.prelExtra
    prelSig := fun n => if n == "apply" then
      some { generics := [{ name := "k", kind := "const", ty := tyP "u64" }] }
      else l3Fixture.prelSig n }

private def valueCall : Program :=
  constructed [.decl (mainView
    [stmt (.call (callW (here "apply") (cat 30 40) [] [[.const three]])) (cat 29 41),
     exitWith "0" (cat 60 90)] (cat 20 28))]

#guard !(argumentsPass valueOnly extraFunction valueCall)
#guard (Kernel.prelClasses valueOnly extraFunction "apply") == [.namedConst]
#guard (Kernel.Modules.resolvePath valueOnly valueCall Kernel.bundleModule constructedFile
  .callable (here "apply")).isNone
#guard (slotsOf valueOnly extraFunction valueCall "main").map
  (fun a => (a.position, a.value, a.receiver)) == [(0, three, none)]
#guard (Kernel.moduleDecls valueCall Kernel.bundleModule).any fun (f, d) =>
  let sc := Kernel.NameScope.of valueOnly extraFunction valueCall Kernel.bundleModule f d
  d.name == "main" && (Kernel.L3.argumentFaults sc).any fun (stage, r) =>
    stage == .resolution && r.rule == "OP-7" && r.site == cat 30 40

private def callableOnly : Params := { fixtureParams with prel := ("apply", .callable) :: fixtureParams.prel }

#guard argumentsPass callableOnly extraFunction valueCall
#guard (slotsOf callableOnly extraFunction valueCall "main").map
  (fun a => (a.position, a.value, a.receiver)) == [(0, three, some Kernel.Ty.u64)]
#guard match resolvePath callableOnly valueCall Kernel.bundleModule constructedFile .callable (here "apply") with
  | some (.prelude "apply" .callable) => true
  | _ => false

/-! ## A type parameter and an interface alias at the receiving head -/

namespace AliasHead

open Kernel.L3

private def iface := ifaceView "I" [] (cat 6 9) [{ name := "n", kind := "const", ty := tyP "u8" }]
private def arg : ConstW := { left := .name "m" }
private def items : List TyW := [[.const arg]]
private def owner : DeclView :=
  { kind := .struct, name := "Holder", generic := true, site := cat 10 40,
    header := { generics := [{ name := "A" },
      { name := "I", kind := "interface", group := some (here "I"), binders := ["m"] }] },
    fields := [{ name := "x", ty := tyN "A" items, site := cat 20 30 }] }

private def program : Program :=
  { host := stdHost, stdRoot := Kernel.Modules.Reader.stdDir, graphs := [], main := .bundle [constructedFile],
    records := [(constructedFile, { items := [pathAlias "A" true ["I"] constructedFile 0 5,
      .decl iface, .decl owner] })] }

private def scope (d : DeclView) :=
  Kernel.NameScope.of fixtureParams l3Fixture program Kernel.bundleModule constructedFile d

-- MOD-4 rejects the alias collision independently of the argument checks.
-- L13 follows A to I. The collector also sees the type parameter A, so
-- it cannot choose a receiver even though the actual expands completely.
#guard argumentsPass fixtureParams l3Fixture program
#guard (mod4 fixtureParams program Kernel.bundleModule).any fun r =>
  r.rule == "MOD-4" && r.site == cat 0 5
#guard ((scope owner).candidates (constNominalUse (here "A") none)).length == 2
#guard (slotsOf fixtureParams l3Fixture program "Holder").map
  (fun a => (a.root, a.head, a.position, a.token, a.value, a.receiver)) == [(0, 0, 0, 1, arg, none)]

example : ConstApplication (scope owner) 0 0 none (cat 20 30) .typeName (here "A") items :=
  ⟨_, [], items.flatten, [], rfl, rfl, rfl, .inr ⟨rfl, rfl, .inl rfl⟩⟩

example : ConstSourceInputs (scope owner) none (constDeclarations program) items :=
  .ordinary (by intro q k ts eq; cases eq) .nil

example : Expands (scope owner) none (cat 20 30) items [.constant (.param 0)] :=
  .const _ _ _ arg _ rfl

example : ReceivesConst (scope owner) .typeName (here "A") 0 Kernel.Ty.u8 := by
  have resolved : resolvePath (scope owner).pr (scope owner).p (scope owner).m (scope owner).f .typeName (here "A") =
      some (.decl (.decl Kernel.bundleModule "I") iface) := rfl
  unfold ReceivesConst
  rw [resolved]
  exact ⟨scope iface, "n", rfl, rfl⟩

end AliasHead

/-! ## A sibling that elaborates to nothing -/

/-- `struct Holder` whose field's written type is `Slots<[1], 3>`: its type
argument is a run whose element is a const. -/
def runOfConst := holder (tyN "Slots" [[.run, .const one], [.const three]])

-- Chapter 6's argument checks pass and the slot of `3`, at offset 3, receives
-- a `u64`, while its sibling, the run of a const, elaborates to nothing, so no
-- expansion of the application places `3`.
#guard argumentsPass fixtureParams l3Fixture runOfConst
#guard constTokensOf runOfConst "Holder" == [(0, 2), (0, 3)]
#guard (slotsOf fixtureParams l3Fixture runOfConst "Holder").map (fun a => (a.token, a.receiver)) ==
  [(3, some Kernel.Ty.u64)]
#guard runOfConst.unitModules.all fun m => (Kernel.moduleDecls runOfConst m).all fun (f, d) =>
  d.name != "Holder" ||
    (Kernel.elabTy (Kernel.NameScope.of fixtureParams l3Fixture runOfConst m f d) none (cat 20 30)
      [.run, .const one]).toOption.isNone

/-! ## A forwarded const without a const token -/

-- This view spells the const binder m with a name token. The nominal m
-- makes that token resolve when applicationFaults checks it as a type.
-- introductionOf reads either spelling of the binder through itemName.
def namedBinder : Program :=
  constructed
    [.decl { kind := .struct, name := "m", site := cat 3 5 },
     .decl (ifaceView "G" [] (cat 6 9) [{ name := "n", kind := "const", ty := tyP "u64" }]),
     .decl { kind := .struct, name := "Holder", generic := true, site := cat 10 40,
             header := { generics := [{ name := "G", kind := "interface", group := some (here "G"),
                                        binders := ["m"] }] },
             fields := [{ name := "x", ty := tyN "Slots" [tyP "u8", tyN "G" [tyN "m"]], site := cat 20 30 }] },
     .decl (mainView [exitWith "0" (cat 60 90)] (cat 50 59))]

#guard argumentsPass fixtureParams l3Fixture namedBinder
#guard namedBinder.unitModules.any fun modId => (Kernel.moduleDecls namedBinder modId).any fun (f, d) =>
  let sc := Kernel.NameScope.of fixtureParams l3Fixture namedBinder modId f d
  d.name == "Holder" && (d.constSlots sc).isEmpty && match d.constRoots[0]? with
    | some (none, [WTok.name slots 2, WTok.prim "u8", WTok.name q 1, t], site) =>
      slots == here "Slots" && match Kernel.groupTarget sc none site q with
        | some (.iface r _) =>
          (Kernel.introductionOf sc r [[t]]).any fun (gi, g) =>
            match Kernel.L3.forwards sc gi g with
            | [.constant (.param 0)] => true
            | _ => false
        | _ => false
    | _ => false

/-! ## A binding expands but the lookup of its interface parameters fails -/

private def boundFieldWith (header : Sig) : Program :=
  constructed
    [.decl (ifaceView "I" [] (cat 3 8) [{ name := "n", kind := "const", ty := tyP "u16" }]),
     .decl { (bindingView "B" "I" [[.const three]] [] (cat 9 14)) with header },
     .decl { kind := .struct, name := "Tag", generic := true, site := cat 15 19,
             header := { generics := [{ name := "k", kind := "const", ty := tyP "u8" }] } },
     .decl { kind := .struct, name := "Holder", site := cat 20 40,
             fields := [{ name := "x", ty := tyN "Tag" [tyN "B"], site := cat 25 35 }] },
     .decl (mainView [exitWith "0" (cat 60 90)] (cat 50 59))]

private def boundField := boundFieldWith {}

private def extraI : Kernel.L3Params :=
  { l3Fixture with prelExtra := ("I", .nominalType) :: l3Fixture.prelExtra }

-- In every case the group lookup selects I and B supplies the literal 3.
-- Count the candidates admitted by the wider lookup and the parameters it reads.
private def bindingWidths (l3 : Kernel.L3Params) (p : Program := boundField) : Option (Nat × Nat) :=
  (Kernel.moduleDecls p Kernel.bundleModule).findSome? fun (f, d) => do
    guard (d.name == "Holder")
    let sc := Kernel.NameScope.of fixtureParams l3 p Kernel.bundleModule f d
    let some (.binding r b) := Kernel.groupTarget sc none (cat 25 35) (here "B") | failure
    let src ← Kernel.scopeOf sc r b
    let (q, _) ← b.bindsTo
    let some (.iface _ i) := Kernel.groupTarget src none (b.sitesAt 0 0 b.site).argument q | failure
    guard (i.name == "I" && i.members.isEmpty && b.entries.isEmpty)
    let (some [Kernel.XArg.c (.lit 3)], []) := Kernel.expandArgs sc none (cat 25 35) [tyN "B"] | failure
    let use := Kernel.typeNameUse q none default
    let candidates := src.candidates { use with admits := .interface :: use.admits }
    return (candidates.length, (Kernel.nominalParams src q none).length)

#guard bindingWidths l3Fixture == some (1, 1)
#guard (slotsOf fixtureParams l3Fixture boundField "Holder").map
  (fun a => (a.position, a.token, a.source.d.name, a.origin, a.value, a.receiver)) ==
  [(0, 1, "B", (0, 1), three, some Kernel.Ty.u8)]
#guard (Kernel.type6Inventory fixtureParams l3Fixture boundField Kernel.bundleModule).isEmpty

-- The extra nominal class supplies neither a second target (#1278)
-- nor a prelude conflict in the inventory (#1269).
#guard bindingWidths extraI == some (1, 1)
#guard (slotsOf fixtureParams extraI boundField "Holder").map
  (fun a => (a.position, a.token, a.source.d.name, a.origin, a.value, a.receiver)) ==
  [(0, 1, "B", (0, 1), three, some Kernel.Ty.u8)]
#guard (Kernel.prelClasses fixtureParams extraI "I").isEmpty
#guard (Kernel.type6Inventory fixtureParams extraI boundField Kernel.bundleModule).isEmpty

-- A local type parameter still competes with the interface. This tests
-- local expansion alone, since the inventory rejects the shadowing.
private def shadowedI := boundFieldWith { generics := [{ name := "I" }] }

#guard bindingWidths l3Fixture shadowedI == some (2, 0)
#guard (slotsOf fixtureParams l3Fixture shadowedI "Holder").isEmpty
#guard (Kernel.type6Inventory fixtureParams l3Fixture shadowedI Kernel.bundleModule).any fun r =>
  r.rule == "TYPE-6" && r.payload.take 2 == ["condition 5", "I"]

/-! ## Direct, forwarded and repeated bound arguments of one application -/

namespace Complete

open Kernel.L3

private def wide : DeclView :=
  ifaceView "I" [] (cat 2 9) [{ name := "n", kind := "const", ty := tyP "u16" }]

private def large : ConstW := { left := .num 256 }
private def bound := bindingView "B" "I" [[.const large]] [] (cat 10 19)

private def pack : DeclView :=
  { kind := .struct, name := "Pack", generic := true, site := cat 20 29,
    header := { generics := ["a", "b", "c", "d"].map fun n =>
      { name := n, kind := "const", ty := tyP "u8" } } }

private def introI : Generic :=
  { name := "I", kind := "interface", group := some (here "I"), binders := ["m"] }

private def forwarded : List TyW := [[.const { left := .name "m" }]]
private def items : List TyW := [[.const one], tyN "I" forwarded, tyN "B", tyN "B"]

private def owner : DeclView :=
  { kind := .struct, name := "Owner", generic := true, site := cat 30 80,
    header := { generics := [introI] },
    fields := [{ name := "x", ty := tyN "Pack" items, site := cat 40 70 }],
    argumentSites := [((0, 3), { argument := cat 50 51 }), ((0, 4), { argument := cat 54 55 }),
                      ((0, 5), { argument := cat 57 58 })] }

private def program : Program :=
  { host := stdHost, stdRoot := Kernel.Modules.Reader.stdDir, graphs := [], main := .bundle [constructedFile],
    records := [(constructedFile, { items := [.decl wide, .decl bound, .decl pack, .decl owner] })] }

private def scope (d : DeclView) :=
  Kernel.NameScope.of fixtureParams l3Fixture program Kernel.bundleModule constructedFile d

private def ref (n : String) : DeclRef := .decl Kernel.bundleModule n

example : ConstApplication (scope owner) 0 0 none (cat 40 70) .typeName (here "Pack") items :=
  ⟨_, [], items.flatten, [], rfl, rfl, rfl, .inr ⟨rfl, rfl, .inl rfl⟩⟩

example : ConstHeadAgrees (scope owner) none (cat 40 70) .typeName (here "Pack") :=
  ⟨.decl (ref "Pack") pack, .nominalType, rfl, rfl⟩

private theorem bindingInput {rest : List TyW}
    (h : ConstSourceInputs (scope owner) none (constDeclarations program) rest) :
    ConstSourceInputs (scope owner) none (constDeclarations program) (tyN "B" :: rest) := by
  exact .binding (r := ref "B") (b := bound) (src := scope bound) (target := here "I")
    (args := [[.const large]]) (before := [(constructedFile, wide)])
    (after := [(constructedFile, pack), (constructedFile, owner)])
    rfl rfl rfl ⟨ref "I", wide, .interface, rfl, rfl⟩ rfl
    (.ordinary (by intro q k ts eq; cases eq) .nil) h

example : ConstSourceInputs (scope owner) none (constDeclarations program) items := by
  refine .ordinary (by intro q k ts eq; cases eq) ?_
  refine .forward (q := here "I") (r := ref "I") (iface := wide) (gi := 0)
    (g := introI) (args := forwarded) rfl rfl rfl ?_
    (bindingInput (bindingInput .nil))
  intro n hn _
  have eq : n = "m" := List.mem_singleton.mp hn
  subst n
  exact ⟨(scope owner).locals.headD default, rfl⟩

private theorem bindingExpansion :
    Expands (scope owner) none (cat 40 70) [tyN "B"] [.constant (.lit 256)] :=
  .binding _ _ _ (here "B") (ref "B") bound (scope bound) (here "I") [[.const large]]
    (scope wide) [.constant (.lit 256)] [] rfl rfl rfl ⟨ref "I", wide, rfl, rfl⟩
    (.const _ _ _ large _ rfl) rfl rfl (.nil _ _ _)

example : Expands (scope owner) none (cat 40 70) items
    [.constant (.lit 1), .constant (.param 0), .constant (.lit 256), .constant (.lit 256)] :=
  .append _ _ _ _ _ [.constant (.lit 1)] [.constant (.param 0), .constant (.lit 256), .constant (.lit 256)]
    (.const _ _ _ one _ rfl)
    (.append _ _ _ _ _ [.constant (.param 0)] [.constant (.lit 256), .constant (.lit 256)]
      (.group _ _ _ (here "I") 1 forwarded.flatten forwarded (ref "I") wide 0 introI rfl rfl rfl)
      (.append _ _ _ _ _ [.constant (.lit 256)] [.constant (.lit 256)] bindingExpansion bindingExpansion))

-- The two uses share the writer and its origin but have different tokens,
-- receiving positions and diagnostic sites. The binding's u16 accepts 256.
#guard (bound.constSlots (scope bound)).map (fun a => (a.receiver, a.faults)) ==
  [(some (Kernel.Ty.int 16 false), [])]
#guard (owner.constSlots (scope owner)).map
    (fun a => (a.position, a.token, a.source.d.name, a.origin, a.receiver)) ==
  [(0, 1, "Owner", (0, 1), some Kernel.Ty.u8), (1, 3, "Owner", (0, 3), some Kernel.Ty.u8),
   (2, 4, "B", (0, 1), some Kernel.Ty.u8), (3, 5, "B", (0, 1), some Kernel.Ty.u8)]
#guard (owner.constSlots (scope owner)).flatMap Kernel.ConstSlot.faults ==
  [(.semantic, Kernel.condRej "CONST-1" 3 (cat 50 51) ["m", "u16", "u8"]),
   (.semantic, Kernel.condRej "CONST-1" 4 (cat 54 55) ["256", "256", "u8"]),
   (.semantic, Kernel.condRej "CONST-1" 4 (cat 57 58) ["256", "256", "u8"])]

end Complete

/-! ## Symbolic arguments at call heads -/

namespace CallHeads

private def pair : DeclView :=
  { kind := .struct, name := "Pair", generic := true, site := cat 1 20,
    header := { generics := [{ name := "T" }, { kind := "const", name := "k", ty := tyP "u64" }] } }

private def symbolic : TyW := [.const { left := .name "n" }]

private def makePair (reversed : Bool) : CallW :=
  { callee := here "Pair", site := cat 50 62,
    bare := if reversed then [symbolic, tyP "u8"] else [tyP "u8", symbolic] }

private def convert (extra : Bool) : CallW :=
  callW (here "cvt") (cat 50 75) [("", lit "1" "u8" (cat 70 74))]
    ([tyP "u8", tyP "u64"] ++ if extra then [symbolic] else [])

private def program (c : CallW) (extra : List Generic := []) (decls : List DeclView := [])
    (params : List Param := []) : Program :=
  let fn := fnView "f"
    { generics := [{ kind := "const", name := "n", ty := tyP "u64" }] ++ extra, params,
      results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }
    [stmt (.letE "x" (.call c)) (cat 42 76),
     stmt (.ret [.atom (lit "unit" "" (cat 85 89))]) (cat 78 90)] (cat 23 41)
  { host := stdHost, stdRoot := Kernel.Modules.Reader.stdDir, graphs := [], main := .bundle [constructedFile],
    records := [(constructedFile, { items := (pair :: decls).map ItemView.decl ++
      [.decl { fn with generic := true }] })] }

private def source (p : Program) : Bool :=
  VerdictInputs.unfilled p && p.records.all fun (f, r) =>
    r.decls.all fun d => Kernel.L3.SourceRecord.paths f r d && Kernel.L3.SourceRecord.shape d

private def positions (p : Program) :=
  (slotsOf fixtureParams l3Fixture p "f").map fun a =>
    (a.position, a.receiver, (Kernel.elabConst a.source a.point a.sites.argument a.value).toOption)

-- The constructor has one type parameter followed by a const [FN-2, CONST-1].
#guard source (program (makePair false))
#guard VerdictInputs.clean fixtureParams l3Fixture (program (makePair false))
#guard positions (program (makePair false)) == [(1, some Kernel.Ty.u64, some (.param 0))]
#guard source (program (makePair true))
#guard positions (program (makePair true)) == [(0, none, some (.param 0))]
#guard !VerdictInputs.clean fixtureParams l3Fixture (program (makePair true))

-- OP-7 admits the source and destination types and no third argument.
#guard source (program (convert false))
#guard VerdictInputs.clean fixtureParams l3Fixture (program (convert false))
#guard Kernel.opRowType (Kernel.Inventory.ofProgram fixtureParams l3Fixture (program (convert true)))
  [] "cvt" [Kernel.Ty.u8, Kernel.Ty.u64] [Kernel.Ty.u8] == some Kernel.Ty.u64
#guard source (program (convert true))
#guard positions (program (convert true)) == [(2, none, some (.param 0))]
#guard Kernel.Modules.resolvePath fixtureParams (program (convert true)) Kernel.bundleModule
  constructedFile .callable (here "cvt") |>.isNone
#guard !VerdictInputs.clean fixtureParams l3Fixture (program (convert true))

private def formalCall (args : List TyW) : Program :=
  program (callW (here "pick") (cat 50 62) [] args)
    [{ kind := "fn", name := "pick", fnSig := some unitSigW }]

private def memberCall (args : List TyW) : Program :=
  program (callW (here "G") (cat 50 65) [] args (some "pick"))
    [{ kind := "interface", name := "G", group := some (here "G") }]
    [ifaceView "G" [{ name := "pick", sig := unitSigW, site := cat 16 21 }] (cat 12 15)]

private def exchangeCall (args : List TyW) : Program :=
  program (callW (here "swap") (cat 50 75)
    [("first", .borrow (place "a" (cat 64 66))), ("second", .borrow (place "b" (cat 71 73)))] args)
    [] [] [{ name := "a", ty := tyP "u8" }, { name := "b", ty := tyP "u8" }]

private def isolatesArgument (build : List TyW → Program) : Bool :=
  source (build []) && VerdictInputs.clean fixtureParams l3Fixture (build []) &&
  source (build [symbolic]) &&
  positions (build [symbolic]) == [(0, none, some (.param 0))]

#guard isolatesArgument formalCall
#guard !VerdictInputs.clean fixtureParams l3Fixture (formalCall [symbolic])
#guard isolatesArgument memberCall
#guard !VerdictInputs.clean fixtureParams l3Fixture (memberCall [symbolic])
#guard isolatesArgument exchangeCall
#guard !VerdictInputs.clean fixtureParams l3Fixture (exchangeCall [symbolic])

private def supplier := Kernel.L3.SupplierProbe.externalResults fixtureParams l3Fixture

#guard supplier (program (makePair true))
#guard supplier (program (convert true))
#guard supplier (formalCall [symbolic])
#guard supplier (memberCall [symbolic])
#guard supplier (exchangeCall [symbolic])

private def withoutSig : Program := program (callW (here "apply") (cat 50 65) [] [symbolic])

private def withHeader : Kernel.L3Params :=
  let sig : Sig := { generics := [{ name := "k", kind := "const", ty := tyP "u64" }],
                     results := unitSigW.results, row := unitSigW.row }
  { l3Fixture with prelSig := fun n => if n == "apply" then some sig else l3Fixture.prelSig n }

#guard source withoutSig
#guard VerdictInputs.clean callableOnly withHeader withoutSig
#guard Kernel.L3.SupplierProbe.externalResults callableOnly withHeader withoutSig
#guard (slotsOf callableOnly withHeader withoutSig "f").map (·.receiver) == [some Kernel.Ty.u64]
#guard (slotsOf callableOnly l3Fixture withoutSig "f").any fun a =>
  a.receiver.isNone && (Kernel.elabConst a.source a.point a.sites.argument a.value).toOption == some (.param 0)
#guard Kernel.L3.SupplierProbe.externalResults callableOnly l3Fixture withoutSig
#guard !VerdictInputs.clean callableOnly l3Fixture withoutSig

private def groupedPair (forward : Bool) : Program :=
  let iface := ifaceView "G" [] (cat 10 13) pair.header.generics
  let introG : Generic :=
    { kind := "interface", name := "G", group := some (here "G"), binders := ["U", "m"] }
  let bound := bindingView "B" "G" [tyP "u8", [.const { left := .num 1 }]] [] (cat 14 19)
  let item := if forward then tyN "G" [tyN "U", [.const { left := .name "m" }]] else tyN "B"
  program { (makePair false) with bare := [item] } [introG] [iface, bound]

#guard source (groupedPair true)
#guard VerdictInputs.clean fixtureParams l3Fixture (groupedPair true)
#guard positions (groupedPair true) == [(1, some Kernel.Ty.u64, some (.param 1))]
#guard source (groupedPair false)
#guard VerdictInputs.clean fixtureParams l3Fixture (groupedPair false)
#guard positions (groupedPair false) == [(1, some Kernel.Ty.u64, some (.lit 1))]

private def ordered (p : Program) : Bool :=
  p.unitModules.any fun m => (Kernel.moduleDecls p m).any fun (f, d) =>
    let sc := Kernel.NameScope.of fixtureParams l3Fixture p m f d
    d.writtenCalls.any fun (i, c) =>
      (Kernel.expandArgs sc (some i) c.site c.bare).1.any
        (Kernel.kindsAgree (Kernel.nominalParams sc c.callee (some i)))

#guard ordered (program (makePair false))
#guard !ordered (program (makePair true))
#guard ordered (groupedPair true)
#guard ordered (groupedPair false)

private def allTypes (p : Program) : Bool :=
  p.unitModules.any fun m => (Kernel.moduleDecls p m).any fun (f, d) =>
    let sc := Kernel.NameScope.of fixtureParams l3Fixture p m f d
    d.writtenCalls.any fun (i, c) =>
      (c.targs.mapM fun w => (Kernel.elabTy sc (some i) c.site w).toOption).isSome

#guard allTypes (program (convert false))
#guard !allTypes (program (convert true))

private def insertedFunction : Program :=
  program { (makePair false) with bare := [[.fnArg (here "pick") 0], tyP "u8", symbolic] }
    [] [unitFnAt "pick" 16]

#guard source insertedFunction
#guard supplier insertedFunction
#guard positions insertedFunction == [(2, none, some (.param 0))]
#guard !ordered insertedFunction
#guard !VerdictInputs.clean fixtureParams l3Fixture insertedFunction

private def absentOwner := program { callee := here "BoxSlots", bare := [symbolic], site := cat 50 62 }

#guard source absentOwner
#guard supplier absentOwner
#guard ((Kernel.Inventory.ofProgram fixtureParams l3Fixture absentOwner).find? (.prelude "BoxSlots")).isNone
#guard positions absentOwner == [(0, none, some (.param 0))]
#guard !VerdictInputs.clean fixtureParams l3Fixture absentOwner

private def readKinds (p : Program) (pr : Params := fixtureParams) :=
  p.unitModules.flatMap fun m => (Kernel.moduleDecls p m).flatMap fun (f, d) =>
    let sc := Kernel.NameScope.of pr l3Fixture p m f d
    d.writtenCalls.map fun (i, c) =>
      (Kernel.L3.FullArguments.read sc (some i) c.site (c.bare ++ c.targs)).map
        (List.map Kernel.L3.Argument.kind)

#guard readKinds (program (makePair true)) == [some [.const, .ty]]
#guard readKinds insertedFunction == [some [.fn, .ty, .const]]
#guard readKinds (groupedPair true) == [some [.ty, .const]]
#guard readKinds (groupedPair false) == [some [.ty, .const]]
#guard readKinds (program (convert true)) == [some [.ty, .ty, .const]]
#guard readKinds (formalCall [symbolic]) == [some [.const]]
#guard readKinds (memberCall [symbolic]) == [some [.const]]
#guard readKinds (exchangeCall [symbolic]) == [some [.const]]
#guard readKinds withoutSig callableOnly == [some [.const]]
#guard readKinds absentOwner == [some [.const]]
#guard argumentsPass fixtureParams l3Fixture (program (makePair true))
#guard argumentsPass fixtureParams l3Fixture (exchangeCall [symbolic])

end CallHeads
end Kernel.Modules.Fixtures.ConstSources
