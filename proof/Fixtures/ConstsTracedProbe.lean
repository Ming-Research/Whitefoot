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

end Kernel.Modules.Fixtures.ConstsTraced
