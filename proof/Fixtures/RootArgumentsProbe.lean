import Whitefoot.TypeProof.EntryRequests
import Whitefoot.TypeProof.FullArguments
import Fixtures.Chapter6Testing

/-! # Const arguments in the type of a constant

A constant's scope has no parameters, so the type written on it is
requested at the empty substitution, as every other source of a request is
requested at the arguments of its use. `CArg.subst` folds an operation over
two literals, so the request for the constant's type carries the value the
operation gives. `Discovery.direct` and `Discovery.inferred` enumerate
exactly `DirectRequest` and `Inferred` (`mem_direct`, `mem_inferred`, with
the reader of `fullArgumentsRead`). -/

namespace Kernel.Modules.Fixtures.RootArguments

open Kernel.Modules
open Kernel.Modules.Fixtures
open Kernel.Modules.Fixtures.Chapter6Testing

private def marker (arg : TyW) : TyW := tyN "Marker" [arg]

/-- `struct Marker<const n: u64> { size: u8 }`,
`const item: Marker<arg> = Marker::<arg>(size: 1_u8);` and a `main` that
reads `item.size`. -/
private def markerProgram (arg : TyW) : Program :=
  constructed
    [.decl { kind := .struct, name := "Marker", generic := true,
             header := { generics := [{ name := "n", kind := "const", ty := tyP "u64" }] },
             fields := [{ name := "size", ty := tyP "u8", site := cat 16 20 }], site := cat 10 15 },
     .decl (constItem "item" (marker arg) [.construct (here "Marker") [arg] none ["size"], .num 1 "u8"]
       (cat 30 60)),
     mainWith [stmt (.letE "s" (.atom (rd "item" (cat 802 806) [.field "size"]))) (cat 800 810)]]

private def sum : TyW := cOp (.num 2) "+" (.num 2)
private def four : TyW := cTerm (.num 4)
private def mainRef : DeclRef := .decl bundleModule "main"

private def requests (arg : TyW) : List Kernel.L3.NominalDemand :=
  Kernel.L3.Discovery.direct Kernel.L3.FullArguments.read fixtureParams l3Fixture (markerProgram arg)
    (Kernel.L3.root mainRef)

private def inferred (arg : TyW) : List (Site × Kernel.L3.Argument) :=
  Kernel.L3.Discovery.inferred Kernel.L3.FullArguments.read fixtureParams l3Fixture (markerProgram arg)
    (Kernel.L3.root mainRef)

private def requestArgs (arg : TyW) : List String := (requests arg).map fun d => reprStr d.args

private def opArgs : List Kernel.L3.Argument := [.constant (.op "+" (.lit 2) (.lit 2))]
private def fourArgs : List Kernel.L3.Argument := [.constant (.lit 4)]
private def markerAt (xs : List Kernel.L3.Argument) : Kernel.L3.Argument :=
  .nominal (.program bundleModule "Marker") xs

-- Both programs are accepted, and the supplied results are those of the table.
#guard runProbe (markerProgram sum) == .accept
#guard runProbe (markerProgram four) == .accept
#guard Kernel.L3.externalResults fixtureParams l3Fixture (markerProgram sum)

-- The constant's type is inferred at `main` with the operation evaluated,
-- and the request for `Marker` carries the value 4: none carries `2 + 2`.
#guard (inferred sum).any fun x => reprStr x.2 == reprStr (markerAt fourArgs)
#guard (requestArgs sum).contains (reprStr fourArgs)
#guard !(requestArgs sum).contains (reprStr opArgs)
#guard (requestArgs four).contains (reprStr fourArgs)

-- The request passes the checks `EntrySuccess` and `RootChecks` read, and
-- the term is full at `main`'s boundary scope, as `ViewOf` requires.
#guard (requests sum).all fun d =>
  (Kernel.L3.nominalFaults (Kernel.Inventory.ofProgram fixtureParams l3Fixture (markerProgram sum)) d).isEmpty
#guard (requests sum).all fun d => (Kernel.L3.constQuestions d.scope (Kernel.L3.constants d.args)).isEmpty
#guard match Kernel.L3.boundaryScope fixtureParams l3Fixture (markerProgram sum) mainRef with
  | some sc => (inferred sum).all fun x => Kernel.L3.fullArgument sc [] x.2
  | none => false

-- Substituting the empty vector, as a use of a declaration with no
-- parameters is substituted, gives the instance the type names.
#guard (inferred sum).any fun x =>
  ((Kernel.L3.substitute [] x.2).map reprStr) == some (reprStr (markerAt fourArgs))

end Kernel.Modules.Fixtures.RootArguments
