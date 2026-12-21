import Whitefoot.TypeProof.EntryRequests
import Whitefoot.TypeProof.FullArguments
import Fixtures.Chapter6Testing

/-! # A closed const that a member's forwarding folds

`ConstsTraced` (#1553) names a source for every const of a use, a member
signature's included. A member signature is read in its interface's scope
and then substituted by the introduction's forwarding (`MemberUse`), and
`CArg.subst` folds an operation over two literals. A binding named in the
member's signature supplies its own consts, which are closed, so the
forwarding folds them: here `2 + 2` reaches `g`'s use as the literal 4,
which is a const of no slot of the program. -/

namespace Kernel.Modules.Fixtures.ConstsTraced

open Kernel.Modules
open Kernel.Modules.Fixtures
open Kernel.Modules.Fixtures.Chapter6Testing

/-- `Marker<2 + 2>`. -/
private def marker : TyW := tyN "Marker" [cOp (.num 2) "+" (.num 2)]

/-- `fn run(x: Foo<B>) -> r: unit pure`. -/
private def runMember : MemberView :=
  { name := "run", site := cat 42 50,
    sig := { params := [{ name := "x", ty := tyN "Foo" [tyN "B"] }],
             results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] } }

private def iGroup : Generic := { name := "I", kind := "interface", group := some (here "I") }

/-- `struct Marker<const n: u64> { size: u8 }`, `interface J<T> {}`,
`struct Foo<interface J<T>> {}`, `binding B : J<Marker<2 + 2>> {}`,
`interface I { fn run(x: Foo<B>) -> r: unit pure; }`, `fn g<interface I>()`
and `main`. -/
def memberProgram : Program :=
  constructed
    [.decl { kind := .struct, name := "Marker", generic := true,
             header := { generics := [{ name := "n", kind := "const", ty := tyP "u64" }] },
             fields := [{ name := "size", ty := tyP "u8", site := cat 16 20 }], site := cat 10 15 },
     .decl (ifaceView "J" [] (cat 21 25) [{ name := "T" }]),
     .decl { kind := .struct, name := "Foo", generic := true, site := cat 26 30,
             header := { generics := [{ name := "J", kind := "interface", group := some (here "J"),
                                        binders := ["T"] }] } },
     .decl (bindingView "B" "J" [marker] [] (cat 31 40)),
     .decl (ifaceView "I" [runMember] (cat 41 51)),
     .decl (unitFnAt "g" 60 [iGroup]),
     .decl (mainCalling [])]

private def decls : List DeclView := (memberProgram.view constructedFile).decls

private def scopeOf (d : DeclView) : Kernel.NameScope :=
  Kernel.NameScope.of fixtureParams l3Fixture memberProgram bundleModule constructedFile d

private def gScope : Option Kernel.NameScope := (decls.find? (·.name == "g")).map scopeOf

private def nominalAt (n : String) (xs : List Kernel.L3.Argument) : Kernel.L3.Argument :=
  .nominal (.program bundleModule n) xs

private def sum : Kernel.CArg := .op "+" (.lit 2) (.lit 2)

/-- The items of `run`'s signature read in `I`'s own scope. -/
private def interfaceItems : List Kernel.L3.Argument :=
  match gScope.bind fun sc => Kernel.groupScope sc iGroup with
  | some (_, isc) => (Kernel.L3.signatureTypes runMember.sig).flatMap fun w =>
      Kernel.L3.Discovery.items Kernel.L3.FullArguments.read isc none runMember.site w
  | none => []

/-- `g`'s member uses: those items substituted by `g`'s forwarding. -/
private def memberItems : List Kernel.L3.Argument :=
  match gScope with
  | some sc => Kernel.L3.Discovery.members Kernel.L3.FullArguments.read sc
  | none => []

-- The program is accepted, and every record has the shape the source
-- format requires.
#eval reprStr (runProbe memberProgram)
#eval interfaceItems.map reprStr
#eval memberItems.map reprStr
#guard runProbe memberProgram == .accept
#guard decls.all Kernel.L3.SourceRecord.shape

-- Read in `I`, the binding's const keeps its operation; substituted by
-- `g`'s forwarding it is the literal 4.
#guard interfaceItems.any fun x => reprStr x == reprStr (nominalAt "Foo" [nominalAt "Marker" [.constant sum]])
#guard memberItems.any fun x =>
  reprStr x == reprStr (nominalAt "Foo" [nominalAt "Marker" [.constant (.lit 4)]])

/-- Each const token of each root of each declaration, by declaration name,
root and offset. -/
private def constTokens : List (String × Nat × Nat) :=
  decls.flatMap fun d =>
    (indexed d.constRoots).flatMap fun (root, _, w, _) =>
      (indexed w).filterMap fun (i, tok) =>
        match tok with
        | .const _ => some (d.name, root, i)
        | _ => none

/-- Each const slot of each declaration, with the text of its elaboration. -/
private def slots : List (String × String) :=
  decls.flatMap fun d => (d.constSlots (scopeOf d)).map fun a =>
    (d.name, match Kernel.elabConst a.source a.point a.sites.argument a.value with
      | .ok c => reprStr c
      | .error _ => "error")

-- The program writes one const, `2 + 2` in `B`'s application of `Marker`,
-- and has one slot, `B`'s, elaborating to the operation. Every written,
-- forwarded or closed source is the elaboration of a written const token,
-- so none is the literal 4: `I` and `g` have no slot to substitute.
#eval constTokens
#eval slots
#guard constTokens == [("B", 0, 2)]
#guard slots == [("B", reprStr sum)]

/-! ## A qualified entry

A binding has no parameters, so a qualifier in one of its entries names
no introduction and FN-3 refuses it (`Traced.entry_unqualified`). -/

/-- `fn run() -> r: unit pure` as `K`'s member. -/
private def unitMember : MemberView := { name := "run", sig := unitSigW, site := cat 72 80 }

private def plainEntry : BindEntry := { member := "run", fn := here "plain", site := cat 92 99 }

/-- `run = A<5>.run`: the binding `A` as the group, `5` as its qualifier. -/
private def qualifiedEntry : BindEntry :=
  { member := "run", fn := ⟨.here, ["A", "run"]⟩, qualifier := [[.const { left := .num 5 }]],
    qualifierSite := some (cat 103 108), site := cat 102 112 }

/-- `interface K { fn run() -> r: unit pure; }`, `fn plain() -> r: unit pure`,
`binding A : K { run = plain; }`, `binding C : K { run = A<5>.run; }` and
`main`. -/
def qualifiedProgram : Program :=
  constructed
    [.decl (ifaceView "K" [unitMember] (cat 70 71)),
     .decl (unitFnAt "plain" 80),
     .decl (bindingView "A" "K" [] [plainEntry] (cat 90 91)),
     .decl (bindingView "C" "K" [] [qualifiedEntry] (cat 100 101)),
     .decl (mainCalling [])]

private def qualifiedDecls : List DeclView := (qualifiedProgram.view constructedFile).decls

private def qualifiedScope (d : DeclView) : Kernel.NameScope :=
  Kernel.NameScope.of fixtureParams l3Fixture qualifiedProgram bundleModule constructedFile d

/-- The items `C`'s qualifier item `5` expands to in `C`. -/
private def qualifierItems : List Kernel.L3.Argument :=
  match qualifiedDecls.find? (·.name == "C") with
  | some d => Kernel.L3.Discovery.items Kernel.L3.FullArguments.read (qualifiedScope d) none
      qualifiedEntry.site [.const { left := .num 5 }]
  | none => []

private def qualifiedSlots : List (String × Nat) :=
  qualifiedDecls.flatMap fun d => (d.constSlots (qualifiedScope d)).map fun a => (d.name, a.root)

private def qualifiedTokens : List (String × Nat × Nat) :=
  qualifiedDecls.flatMap fun d =>
    (indexed d.constRoots).flatMap fun (root, _, w, _) =>
      (indexed w).filterMap fun (i, tok) =>
        match tok with
        | .const _ => some (d.name, root, i)
        | _ => none

-- The qualifier's `5` expands to a const of no slot, and FN-3 refuses the
-- program.
/-- info: "FN-3 [\"condition 3\", \"A<5>\", \"a binding name takes no arguments\"]" -/
#guard_msgs in #eval match runProbe qualifiedProgram with
  | .accept => "accept"
  | .reject r => s!"{r.rule} {reprStr r.payload}"
  | _ => "other"
#guard qualifiedDecls.all Kernel.L3.SourceRecord.shape
/-- info: [Kernel.L3.Argument.constant (Kernel.CArg.lit 5)] -/
#guard_msgs in #eval qualifierItems
/-- info: [] -/
#guard_msgs in #eval qualifiedSlots
/-- info: [("C", 1, 1)] -/
#guard_msgs in #eval qualifiedTokens

/-! ## A qualified entry outside a binding

The source grammar writes entries only in a binding, but a record of the
model can carry them elsewhere. A function with an interface parameter
selects the formal member a qualified entry names [FN-3], so its qualifier's
const item is a binder's name, which no slot covers. Written as an IDENT,
the binder is a const parameter, and the item expands to that parameter
(`Traced.binder_param`). A TYPEID const item, which would read a module
constant of the same name, is outside the source format. -/

/-- `fn run() -> r: unit pure` as `L`'s member. -/
private def lMember : MemberView := { name := "run", sig := unitSigW, site := cat 122 128 }

/-- `run = L<x>.run`, the qualifier written as the const name `x`. -/
private def formalEntry (x : String) : BindEntry :=
  { member := "run", fn := ⟨.here, ["L", "run"]⟩, qualifier := [[.const { left := .name x }]],
    qualifierSite := some (cat 141 144), site := cat 140 150 }

/-- `const N: u64 = 4` when `withConst`, `interface L<p>` with the generic
`p`, `fn h<interface L<x>>()` whose record carries the entry
`run = L<x>.run`, and `main`. -/
def entryProgram (x : String) (p : Generic) (withConst : Bool) : Program :=
  constructed
    ((if withConst then [constU64 "N" [.num 4 "u64"] 110] else []) ++
     [.decl (ifaceView "L" [lMember] (cat 120 129) [p]),
      .decl { unitFnAt "h" 130 [{ name := "L", kind := "interface", group := some (here "L"), binders := [x] }]
              with entries := [formalEntry x] },
      .decl (mainCalling [])])

/-- What a probe of `entryProgram` reads: its verdict, whether every record
has the source format's shape, the items `h`'s qualifier item expands to in
`h`, the program's const slots, and its const tokens by record and offset. -/
private def entryFacts (x : String) (p : Generic) (withConst : Bool) :
    String × Bool × List Kernel.L3.Argument × List (String × Nat) × List (String × Nat) :=
  let prog := entryProgram x p withConst
  let decls := (prog.view constructedFile).decls
  let scope (d : DeclView) := Kernel.NameScope.of fixtureParams l3Fixture prog bundleModule constructedFile d
  let verdict := match runProbe prog with
    | .accept => "accept"
    | .reject r => s!"{r.rule} {reprStr r.payload}"
    | _ => "other"
  let items := match decls.find? (·.name == "h") with
    | some d => Kernel.L3.Discovery.items Kernel.L3.FullArguments.read (scope d) none
        (formalEntry x).site [.const { left := .name x }]
    | none => []
  let slots := decls.flatMap fun d => (d.constSlots (scope d)).map fun a => (d.name, a.root)
  let tokens := decls.flatMap fun d =>
    (indexed d.constRoots).flatMap fun (_, _, w, _) =>
      (indexed w).filterMap fun (i, tok) =>
        match tok with
        | .const _ => some (d.name, i)
        | _ => none
  (verdict, decls.all Kernel.L3.SourceRecord.shape, items, slots, tokens)

-- The binder `N` of a type parameter `T`, and the module's `const N`: the
-- probe accepts the program and the qualifier's `N` expands to the literal
-- 4, a const of no slot, but `N` is no IDENT, so the record is outside the
-- source format and the module check `ModulesPass` reads does not hold.
/-- info: ("accept", false, [Kernel.L3.Argument.constant (Kernel.CArg.lit 4)], [], [("h", 1)]) -/
#guard_msgs in #eval entryFacts "N" { name := "T" } true

-- The binder `n` of a const parameter `m`: the program has the source
-- format, the probe accepts it, and the qualifier's `n` expands to `h`'s
-- const parameter.
/-- info: ("accept", true, [Kernel.L3.Argument.constant (Kernel.CArg.param 0)], [], [("h", 1)]) -/
#guard_msgs in #eval entryFacts "n" { name := "m", kind := "const", ty := tyP "u64" } false

end Kernel.Modules.Fixtures.ConstsTraced
