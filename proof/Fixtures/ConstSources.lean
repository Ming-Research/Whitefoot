import Fixtures.Chapter6
import Fixtures.VerdictInputs
import Whitefoot.OpTable
import Whitefoot.TypeProof.ConstSources
import Whitefoot.TypeProof.EntryRequests
import Whitefoot.TypeProof.FullArguments
import Whitefoot.TypeProof.ModuleResolution

/-!
# Programs at the edge of where const arguments come from

The coverage claim of `ConstArgumentSources` ranges over arbitrary record
views, including views the parser never forms. The examples distinguish
slot collection from the conditions for `L3.ArgumentsPass`. Separate controls
check the effect of extra prelude classes and distinguish the two lookups
of a binding's interface without that premise (#1261).
-/

namespace Kernel.Modules.Fixtures.ConstSources

open Kernel.Modules
open Kernel.Modules.Fixtures

-- Even a partial record locates the application that produced a slot.
example (sc : Kernel.NameScope) (slot : Kernel.ConstSlot) (mem : slot ∈ sc.d.constSlots sc) :
    ∃ pt s dom q items, Kernel.L3.ConstApplication sc slot.root slot.head pt s dom q items :=
  Kernel.L3.constApplication_of_mem mem

-- The declaration evidence comes from the same program as the verdict.
example (sources : Kernel.ConstApplicationSources) {pr : Params} {l3 : Kernel.L3Params}
    {sel : Select} {p : Program} {u : BoundUnit} (passed : Kernel.L3.ModulesPass pr l3 sel p u)
    {m : ModId} (hm : m ∈ p.unitModules) {f : FileId} {d : DeclView}
    (hd : (f, d) ∈ Kernel.moduleDecls p m) :
    Kernel.L3.ConstApplicationFacts (Kernel.NameScope.of pr l3 p m f d) :=
  sources pr l3 sel p u passed m hm f d hd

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

-- OP-7 rejects the written argument. Its token still has a slot with
-- no receiver because the operation family is not a generic function.
#guard !argumentsPass fixtureParams l3Fixture opWithConst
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
    (params : List Param := []) (head : Option Site := none) : Program :=
  let fn := fnView "f"
    { generics := [{ kind := "const", name := "n", ty := tyP "u64" }] ++ extra, params,
      results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }
    [stmt (.letE "x" (.call c)) (cat 42 76),
     stmt (.ret [.atom (lit "unit" "" (cat 85 89))]) (cat 78 90)] (cat 23 41)
  { host := stdHost, stdRoot := Kernel.Modules.Reader.stdDir, graphs := [], main := .bundle [constructedFile],
    records := [(constructedFile, { items := (pair :: decls).map ItemView.decl ++
      [.decl { fn with
        generic := true, argumentSites := head.toList.map fun site => ((1, 0), { argument := site }) }] })] }

private def source (p : Program) : Bool :=
  VerdictInputs.sourceRecords p

private def reportsAt (p : Program) (r : Rejection) : Bool :=
  (VerdictInputs.reports fixtureParams l3Fixture p).any fun rs => rs.contains (.semantic, r)

private def mismatch (p : Program) (s : Site) (id : Kernel.DeclId)
    (expected actual : List String) : Bool :=
  reportsAt p (Kernel.condRej "TYPE-5" 6 s [id.text, s!"{expected}", s!"{actual}"])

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
#guard mismatch (program (makePair true)) (cat 50 62) (.program Kernel.bundleModule "Pair")
  ["type", "const"] ["const", "type"]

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

private def refusesConversion (p : Program) (s : Site) : Bool :=
  reportsAt p (Kernel.plainRej "OP-7" s ["node", reprStr (Kernel.Payload.resolution "cvt" .writtenArg)])

#guard refusesConversion (program (convert true)) (cat 50 75)
#guard refusesConversion opWithConst (cat 30 50)
#guard refusesConversion (program { (convert false) with targs := [tyP "u8"] }) (cat 50 75)
#guard refusesConversion (program { (convert false) with targs := [tyP "u8", tyP "u64", tyP "u8"] }) (cat 50 75)
#guard refusesConversion (program { (convert false) with targs := [tyP "u8", [.fnArg (here "pick") 0]] }
  [] [unitFnAt "pick" 16]) (cat 50 75)

-- Empty expansion leaves the type pair intact. A failed child has a
-- resolution report, even when the remaining types would fit the row.
private def convertThrough (name : String) : Program :=
  program { (convert false) with targs := [tyP "u8", tyN name, tyP "u64"] } []
    [ifaceView "Empty" [] (cat 10 13), bindingView "B" "Empty" [] [] (cat 14 19)]

#guard VerdictInputs.clean fixtureParams l3Fixture (convertThrough "B")
#guard (VerdictInputs.atUse fixtureParams l3Fixture (convertThrough "Missing") (cat 50 75)).contains "TYPE-5"
#guard
  let p := convertThrough "Missing"
  (Kernel.moduleDecls p Kernel.bundleModule).any fun (f, d) =>
    let sc := Kernel.NameScope.of fixtureParams l3Fixture p Kernel.bundleModule f d
    let cx := Kernel.TCtx.of sc (Kernel.Inventory.ofProgram sc.pr sc.l3 p)
    d.name == "f" && d.writtenCalls.any fun (i, c) =>
      (Id.run ((Kernel.callTy cx (some i) c).run {})).1.1.isNone

-- These calls add arguments after the selected callee. The interface
-- qualifier that selects an introduction is a separate application.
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
#guard reportsAt (formalCall [symbolic]) (Kernel.condRej "FN-5" 3 (cat 50 62) ["pick", "n"])
#guard reportsAt (memberCall [symbolic]) (Kernel.condRej "FN-5" 3 (cat 50 65) ["G::pick", "n"])

-- The return type occupies root zero. The next root marks only the
-- callee. An independent argument error still belongs to its own use.
private def markedFormal : Program :=
  program (callW (here "pick") (cat 50 78) [] [tyN "Option" [tyP "u8"], [.const { left := .name "missing" }]])
    [{ kind := "fn", name := "pick", fnSig := some unitSigW }] (head := some (cat 50 54))

#guard reportsAt markedFormal (Kernel.condRej "FN-5" 3 (cat 50 54) ["pick", "Option<u8>", "missing"])
#guard (VerdictInputs.atUse fixtureParams l3Fixture markedFormal (cat 50 78)).contains "CONST-1"

private def qualifiedMember (args : List TyW) : Program :=
  let c := callW (here "G") (cat 50 68) [] args (some "pick")
  program { c with bare := [tyN "U"] }
    [{ kind := "interface", name := "G", group := some (here "G"), binders := ["U"] }]
    [ifaceView "G" [{ name := "pick", sig := unitSigW, site := cat 16 21 }] (cat 12 15) [{ name := "T" }]]

#guard VerdictInputs.clean fixtureParams l3Fixture (qualifiedMember [])
#guard reportsAt (qualifiedMember [symbolic]) (Kernel.condRej "FN-5" 3 (cat 50 68) ["G<U>::pick", "n"])

-- Both suppliers must enforce the same direct-call restriction. A raw
-- function argument uses the explicit header (TypeInterface.lean).
private def exchangeReports (l3 : Kernel.L3Params) : Bool :=
  (VerdictInputs.reports fixtureParams l3 (exchangeCall [symbolic])).any fun rs =>
    rs.any fun (stage, r) => stage == .semantic && r.rule == "OP-10" && r.site == cat 50 75 &&
      r.payload == ["swap", "n", "no written arguments"] && r.repair.isSome

#guard exchangeReports l3Fixture
#guard exchangeReports { l3Fixture with
  prelSig := fun n =>
    if n == "swap" then some { generics := [{ name := "T" }] } else l3Fixture.prelSig n }

-- One written group fills two positions. The introduced const follows
-- n in the caller, while the binding supplies a literal at its own site.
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

-- A binding may hide the order even when the written list and both
-- nominal projections are identical. Reverse its interface along with
-- its arguments so the binding remains valid in both programs.
private def pairGroup (rev : Bool) : List DeclView :=
  let ps := pair.header.generics
  let args := [tyP "u8", [.const one]]
  [ifaceView "I" [] (cat 3 8) (if rev then ps.reverse else ps),
   bindingView "B" "I" (if rev then args.reverse else args) [] (cat 10 20)]

private def pairUse (rev : Bool) : Program :=
  program { (makePair false) with bare := [tyN "B"] } [] (pairGroup rev)

private def declarationsPass (decls : List DeclView) : Bool :=
  let p := bundleProgram constructedFile { items := decls.map ItemView.decl }
  source p && VerdictInputs.clean fixtureParams l3Fixture p

private def selected (p : Program) : Option Rejection :=
  let q := p.typed fixtureParams l3Fixture
  match boundUnit q with
  | .ok u => unitVerdicts fixtureParams (selectFor p) (Kernel.chapter6Judgments fixtureParams l3Fixture) q u.modules []
  | _ => none

private def constructionReport (site : Site) (r : Rejection) : Bool :=
  r.rule == "TYPE-5" && r.site == site && r.payload.head? == some "condition 6"

private def rejectedConstruction (p : Program) (site : Site) : Bool :=
  match selected p with
  | some r => constructionReport site r && reportsAt p r
  | none => false

private def pairOrder (rev : Bool) : Bool :=
  let p := pairUse rev
  source p && (Kernel.moduleDecls p Kernel.bundleModule).any fun (f, d) =>
    let sc := Kernel.NameScope.of fixtureParams l3Fixture p Kernel.bundleModule f d
    d.name == "f" && d.writtenCalls.any fun (i, c) =>
      let expected : List Kernel.L3.Kind := [.ty, .const]
      let actual := if rev then expected.reverse else expected
      c.callee == here "Pair" && c.bare == [tyN "B"] &&
        Kernel.L3.nominalHeader sc (.program Kernel.bundleModule "Pair") == some expected &&
        match Kernel.expandArgs sc (some i) c.site c.bare,
            Kernel.L3.FullArguments.read sc (some i) c.site c.bare with
        | (some xs, []), some ys =>
          xs.map Kernel.XArg.kind == (if rev then ["const", "type"] else ["type", "const"]) &&
            ys.map Kernel.L3.Argument.kind == actual
        | _, _ => false

#guard declarationsPass (pairGroup false) && declarationsPass (pairGroup true)
#guard pairOrder false && pairOrder true
#guard VerdictInputs.clean fixtureParams l3Fixture (pairUse false)
#guard !VerdictInputs.clean fixtureParams l3Fixture (pairUse true)
#guard rejectedConstruction (pairUse true) (cat 50 62)

-- Projecting to types and consts would drop this extra function and
-- still leave one of each. The actual const occupies position two.
private def insertedFunction : Program :=
  program { (makePair false) with bare := [[.fnArg (here "pick") 0], tyP "u8", symbolic] }
    [] [unitFnAt "pick" 16]

#guard source insertedFunction
#guard positions insertedFunction == [(2, none, some (.param 0))]
#guard !VerdictInputs.clean fixtureParams l3Fixture insertedFunction
#guard mismatch insertedFunction (cat 50 62) (.program Kernel.bundleModule "Pair")
  ["type", "const"] ["fn", "type", "const"]

-- The declared function takes a position even though Ty.named erases it.
private def withFunction (supply : Bool) : Program :=
  let tagged : DeclView :=
    { kind := .struct, name := "Tagged", generic := true, site := cat 12 15,
      header := { generics := [{ kind := "fn", name := "run", fnSig := some unitSigW }] } }
  program { callee := here "Tagged", site := cat 50 62,
            bare := if supply then [[.fnArg (here "pick") 0]] else [] }
    [] [tagged, unitFnAt "pick" 16]

#guard VerdictInputs.clean fixtureParams l3Fixture (withFunction true)
#guard mismatch (withFunction false) (cat 50 62) (.program Kernel.bundleModule "Tagged") ["fn"] []

-- TYPE-6 spells the prelude variant alone. In both an expression and
-- a const initializer the one type argument belongs to Option.
private def noneCall (args : List TyW) : CallW :=
  { callee := here "None", bare := args, site := cat 50 60 }

private def noneScope (args : List TyW) : Kernel.NameScope :=
  let d := constItem "absent" (tyN "Option" [tyP "u8"])
    [.construct (here "None") args none []] (cat 1 38)
  let p : Program :=
    { host := stdHost, stdRoot := Kernel.Modules.Reader.stdDir, graphs := [], main := .bundle [constructedFile],
      records := [(constructedFile, { items := [.decl d] })] }
  Kernel.NameScope.of fixtureParams l3Fixture p Kernel.bundleModule constructedFile d

private def noneChecks (args : List TyW) :=
  let sc := noneScope args
  Kernel.initializerArgumentFaults sc (Kernel.Inventory.ofProgram sc.pr sc.l3 sc.p)

#guard VerdictInputs.clean fixtureParams l3Fixture (program (noneCall [tyP "u8"]))
#guard !VerdictInputs.clean fixtureParams l3Fixture (program (noneCall []))
#guard source (noneScope [tyP "u8"]).p && source (noneScope []).p
#guard
  let sc := noneScope [tyP "u8"]
  let cx := Kernel.TCtx.of sc (Kernel.Inventory.ofProgram sc.pr sc.l3 sc.p)
  match sc.d.initializerCalls with
  | [c] =>
    match (Id.run ((Kernel.resolveCallee cx none c).run {})).1 with
    | some (.construct id (some "None")) =>
      id == .prelude "Option" && Kernel.L3.nominalHeader sc id == some [.ty]
    | _ => false
  | _ => false
#guard (noneChecks [tyP "u8"]).isEmpty
#guard (noneChecks []).any fun (stage, r) =>
  stage == .semantic && r.rule == "TYPE-5" && r.site == cat 1 38
#guard mismatch (noneScope []).p (cat 1 38) (.prelude "Option") ["type"] []

-- A file-local alias and the qualified path name the same public struct.
-- Inspect the constructor judgment alone, independently of CONST-2.
private def pairHeader (viaAlias complete : Bool) (privateType := "u8") : Bool :=
  let path := pkgP ["data", "Pair"]
  let q := if viaAlias then here "Imported" else path
  let args : List TyW := [tyP "u8", [.const { left := .num 1 }]]
  let s := mainAt 35 68
  let d := constItem "item" (.name q 2 :: args.flatten)
    [.construct q (if complete then args else [tyP "u8"]) none []] s
  let localDecl : DeclView :=
    { kind := .struct, name := "Local", site := ⟨dataSign, 1, 24⟩,
      fields := [{ name := "item", ty := tyP privateType, site := ⟨dataSign, 10, 18⟩ }] }
  let p := moduleProgram [[], ["data"]] [rootMain, rootIface, graphFile, dataIface, dataSign]
    { rows := [row ["data"] [], row [] [pkgP ["data"]]] }
    [(dataIface, { items := [.decl { pair with isPublic := true, site := ⟨dataIface, 0, 30⟩ }] }),
     (dataSign, { items := [.decl localDecl] }),
     (rootIface, {}), (rootMain, { items := [pathAlias "Imported" true ["data", "Pair"] rootMain 0 32, .decl d] })]
  let sc := Kernel.NameScope.of fixtureParams l3Fixture p rootMod rootMain d
  let inv := Kernel.Inventory.ofProgram sc.pr sc.l3 p
  let faults := Kernel.initializerArgumentFaults sc inv
  match d.initializerCalls with
  | [c] =>
    match (Id.run ((Kernel.resolveCallee (Kernel.TCtx.of sc inv) none c).run {})).1 with
    | some (.construct id none) =>
      id == .program dataMod "Pair" && Kernel.L3.nominalHeader sc id == some [.ty, .const] &&
      (if complete then faults.isEmpty else faults.any fun (stage, r) =>
        stage == .semantic && r.rule == "TYPE-5" && r.site == s)
    | _ => false
  | _ => false

#guard pairHeader false true && pairHeader false false
#guard pairHeader true true && pairHeader true false
#guard [true, false].all fun viaAlias => [true, false].all fun complete =>
  pairHeader viaAlias complete "u64"

-- Check CONST-2 separately from the argument judgment.
#guard
  let sc := noneScope [tyP "u8"]
  match Kernel.cvalueOf sc sc.d.cvalue 2 with
  | some (.construct t (some "None") [] [], []) => t == Kernel.Ty.option Kernel.Ty.u8
  | _ => false

private def evaluated (sc : Kernel.NameScope) (ty : Kernel.Ty) (value : Kernel.Owned) : Bool :=
  let inv := Kernel.Inventory.ofProgram sc.pr sc.l3 sc.p
  let cp := Kernel.constProgramOf sc.pr sc.l3 sc.p inv sc.m []
  (Kernel.judgeConst2 inv cp).accepts &&
    (Kernel.evalConsts inv cp.visible cp.items).contains (sc.d.name, ty, value)

private def initScope (ty : TyW) (ts : List CVTok) (extra : List DeclView := []) : Kernel.NameScope :=
  let item := constItem "item" ty ts (cat 30 90)
  let d := { item with argumentSites := [((1, 0), { argument := cat 50 85 }),
    ((1, 1), { argument := cat 55 74 })] }
  let p := bundleProgram constructedFile { items := (extra ++ [d]).map ItemView.decl }
  Kernel.NameScope.of fixtureParams l3Fixture p Kernel.bundleModule constructedFile d

private def accepted (sc : Kernel.NameScope) (ty : Kernel.Ty) (value : Kernel.Owned) : Bool :=
  source sc.p && VerdictInputs.clean sc.pr sc.l3 sc.p && evaluated sc ty value

-- const2-pos-prelude-enum-consts.wf and the empty variant of Option.
#guard accepted (noneScope [tyP "u8"]) (.option .u8) (.agg false 0 .nil)
#guard accepted (initScope (tyN "Bool") [.construct (here "True") [] none []])
  .bool (.agg false 0 .nil)

private def someScope (label : String) : Kernel.NameScope :=
  initScope (tyN "Option" [tyP "u8"])
    [.construct (here "Some") [tyP "u8"] none [label], .num 9 "u8"]

#guard accepted (someScope "value") (.option .u8) (.agg false 1 (.full (.int 8 false 9) .nil))
#guard match VerdictInputs.reports fixtureParams l3Fixture (someScope "wrong").p with
  | some [(.semantic, r)] => r.rule == "CONST-2"
  | _ => false

-- The selected enum and variant, their value and the entire module
-- agree for both spellings, even with a spurious extra prelude entry.
private def signal (l3 : Kernel.L3Params) (viaAlias : Bool) : Bool :=
  let sc := VerdictInputs.signalScope l3 viaAlias
  let ty := Kernel.Ty.named (.program rootMod "Signal") [] []
  VerdictInputs.constructsReady l3 viaAlias && accepted sc ty (.agg false 0 .nil) &&
    match Kernel.cvalueOf sc sc.d.cvalue 2 with
    | some (.construct t (some "Ready") [] [], []) => t == ty
    | _ => false

#guard signal l3Fixture false && signal VerdictInputs.extraVariant false
#guard signal l3Fixture true
#guard signal VerdictInputs.extraVariant true

private def chosen (args : List TyW) (generic := false) : Program :=
  let c : CallW := { callee := here "Chosen", bare := args, site := mainAt 70 83 }
  let fn := fnView "f"
    { generics := [{ kind := "const", name := "n", ty := tyP "u64" }],
      results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }
    [stmt (.letE "x" (.call c)) (mainAt 62 84),
     stmt (.ret [.atom (lit "unit" "" (mainAt 92 96))]) (mainAt 85 97)] (mainAt 51 61)
  moduleProgram [[]] [rootMain, rootIface, graphFile] { rows := [row [] []] }
    [(rootIface, {}), (rootMain, { items := [
      pathAlias "Chosen" true ["Signal", "Ready"] rootMain 0 26,
      .decl {
        kind := .enum, name := "Signal", variants := ["Ready"], generic, site := mainAt 27 49,
        header := { generics := if generic then [{ name := "T" }] else [] } },
      .decl { fn with generic := true }] })]

#guard
  let p := chosen []
  source p && VerdictInputs.clean fixtureParams l3Fixture p &&
    (Kernel.moduleDecls p rootMod).any fun (f, d) =>
      let sc := Kernel.NameScope.of fixtureParams l3Fixture p rootMod f d
      match Kernel.L3.Discovery.constructions Kernel.L3.FullArguments.read sc with
      | [(s, .nominal (.program m "Signal") [])] => s == mainAt 70 83 && m == rootMod
      | _ => false
#guard source (chosen [symbolic]) && positions (chosen [symbolic]) == [(0, none, some (.param 0))]
#guard mismatch (chosen [symbolic]) (mainAt 70 83) (.program rootMod "Signal") [] ["const"]
#guard (VerdictInputs.reports fixtureParams l3Fixture (chosen [] true)).any fun rs =>
  rs.any fun (stage, r) => stage == .inventory && r.rule == "MOD-4"

-- No unresolved constructor, or constructor whose arguments failed,
-- may disappear with its children when assembling the const program.
private def retainedFailure (sc : Kernel.NameScope) : Bool :=
  let inv := Kernel.Inventory.ofProgram sc.pr sc.l3 sc.p
  let cp := Kernel.constProgramOf sc.pr sc.l3 sc.p inv sc.m []
  source sc.p && !VerdictInputs.clean sc.pr sc.l3 sc.p &&
    (cp.items.any fun i => i.name == sc.d.name && i.value.idents == ["seed"] &&
      (i.value.renameIdents ("local." ++ ·)).idents == ["local.seed"]) &&
    !(Kernel.judgeConst2 inv cp).accepts && !(Kernel.evalConsts inv cp.visible cp.items).any (·.1 == sc.d.name)

private def failed (name : String) (args : List TyW) : Kernel.NameScope :=
  initScope (tyN "Option" [tyP "u8"])
    [.construct (here name) args none ["value"], .ident "seed"]
    [constItem "seed" (tyP "u8") [.num 9 "u8"] (cat 1 25)]

#guard retainedFailure (failed "Missing" [])
#guard retainedFailure (failed "Some" [tyN "Missing"])
#guard
  let path := pkgP ["data", "Hidden"]
  let d := constItem "item" (tyP "unit") [.construct path [] none []] (mainAt 1 45)
  let p := moduleProgram [[], ["data"]] [rootMain, rootIface, graphFile, dataIface, dataSign]
    { rows := [row ["data"] [], row [] [pkgP ["data"]]] }
    [(dataIface, {}), (dataSign, { items := [.decl {
        kind := .struct, name := "Hidden", site := ⟨dataSign, 1, 18⟩ }] }),
     (rootIface, {}), (rootMain, { items := [.decl d], uses := [sigUse rootMain path 20 37] })]
  source p && (VerdictInputs.atUse fixtureParams l3Fixture p (mainAt 20 37)).contains "MOD-5"
#guard
  let sc := failed "Missing" []
  let tok := CVTok.construct (here "Missing") [] none ["value"]
  (Kernel.cvalueOf sc [tok] 2).isNone &&
    match Kernel.cvalueOf sc [tok, .list 1, .ident "seed", .unitLit] 4 with
    | some (v, [.unitLit]) => v.idents == ["seed"]
    | _ => false

-- The raw stream retains the constructor for paths and token numbering.
-- Only the declared type and the initializer's actual are written types.
open Kernel.L3

-- The old reconstructed root has no expansion. The actual type does,
-- and the constructor supplying the outer nominal is Option's None.
example : ¬ ∃ xs, Expands (noneScope [tyP "u8"]) none (cat 1 38)
    [tyN "None" [tyP "u8"]] xs :=
  FullArguments.absent.mp rfl

example : Construction (noneScope [tyP "u8"]) (cat 1 38) (.prelude "Option") [.int 8 false] :=
  ⟨none, { callee := here "None", bare := [tyP "u8"], site := cat 1 38 },
    .inr ⟨rfl, List.mem_cons_self⟩, rfl, ⟨some "None", rfl⟩,
    FullArguments.reads.1 _ _ _ _ _ rfl⟩

private def nestedNone (actual : TyW) : Kernel.NameScope :=
  initScope (tyN "Option" [tyN "Pair" [tyP "u8", [.const one]]])
    [.construct (here "None") [actual] none []] [pair]

private def expandedNone (sc : Kernel.NameScope) : Bool :=
  let read := FullArguments.read
  match sc.d.initializerCalls with
  | [c] =>
    let head := WTok.name c.callee c.bare.length :: c.bare.flatten
    (rawItems sc.d).contains (none, head, c.site) &&
    (read sc none c.site [head]).isNone && (read sc none c.site c.bare).isSome &&
    (Discovery.written read sc).map Prod.fst == [sc.d.site, c.site] &&
    match Discovery.constructions read sc with
    | [(s, .nominal (.prelude "Option") [_])] => s == c.site
    | _ => false
  | _ => false

#guard expandedNone (noneScope [tyP "u8"])
#guard expandedNone (initScope (tyN "Option" [tyN "Option" [tyP "u8"]])
  [.construct (here "None") [tyN "Option" [tyP "u8"]] none []])
#guard
  let sc := nestedNone (tyN "Pair" [tyP "u8", [.const one]])
  expandedNone sc && VerdictInputs.clean sc.pr sc.l3 sc.p
#guard
  let sc := nestedNone (tyN "Pair" [tyP "u8", [.const one]])
  constTokensOf sc.p "item" == [(0, 3), (1, 3)] &&
    (sc.d.constSlots sc).map (fun a => (a.root, a.token, a.position, a.receiver)) ==
      [(0, 3, 1, some Kernel.Ty.u64), (1, 3, 1, some Kernel.Ty.u64)]
#guard
  let sc := nestedNone (tyN "Pair" [tyP "u8"])
  (Kernel.L3.argumentFaults sc).any fun (stage, r) =>
    stage == .semantic && r.rule == "FN-2" && r.site == cat 55 74 && r.payload.head? == some "condition 1"
#guard
  let sc := initScope (tyN "Option" [tyP "u8"]) [.construct (here "None") [tyN "Empty"] none []]
    [ifaceView "Empty" [] (cat 1 12)]
  (Kernel.L3.argumentFaults sc).any fun (stage, r) =>
    stage == .semantic && r.rule == "FN-3" && r.site == cat 50 85 && r.payload.head? == some "condition 3"
#guard
  let args : List TyW := [[.fnArg (here "outer") 1, .fnArg (here "inner") 0], [.const one]]
  let d := constItem "item" (tyP "unit") [.construct (here "Missing") args none []] (cat 1 54)
  let marked := { d with rawArgSites := [(0, cat 16 38), (1, cat 26 37)] }
  (rawTokens marked).map (fun (_, s, q, k, _) => (s, q, k)) ==
    [(cat 16 38, here "outer", 1), (cat 26 37, here "inner", 0)] &&
    constTokensOf (bundleProgram constructedFile { items := [.decl marked] }) "item" == [(1, 3)]

-- Both qualified names are unique to the initializer. Losing either
-- use makes its record incomplete, even if the other use remains.
#guard
  let q := pkgP ["data", "Outer"]
  let child := pkgP ["data", "Inner"]
  let d := constItem "item" (tyP "unit") [.construct q [[.name child 0]] none []] (mainAt 1 60)
  let covers := fun us => SourceRecord.paths rootMain { items := [.decl d], uses := us } d
  let outer := sigUse rootMain q 20 35
  let inner := sigUse rootMain child 36 51
  covers [outer, inner] && !covers [inner] && !covers [outer]

example : Kernel.InventoryConditionsGiveOnce → Kernel.ModuleResolutionSources :=
  Kernel.moduleResolutionSources_of_inventory

end CallHeads
end Kernel.Modules.Fixtures.ConstSources
