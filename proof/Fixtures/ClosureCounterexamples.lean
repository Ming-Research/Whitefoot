import Fixtures.Modules

/-!
# Short walks of part L13 (#1062)

A fuel too short for the execution-closure walk or for the walk of a type's
parts must not make the model accept a program the draft rejects. The two
programs are `stor8-neg-entry-closure-allocates` and
`stor8-neg-entry-closure-holds-heap-layout` with `wipe`'s value four
`Option`s deep; at fuel 64 each is rejected by MOD-17.
-/

namespace Kernel.Modules.Fixtures.ClosureCounterexamples

open Kernel.Modules
open Kernel.Modules.Fixtures

def paramsAt (n : Nat) : Params := { fixtureParams with fuel := n }

/-- `runProbe` at another fuel. -/
def runAt (n : Nat) (p : Program) : Verdict :=
  check (paramsAt n) (selectFor p) (Kernel.chapter6Judgments (paramsAt n) l3Fixture)
    (perFunction (Kernel.chapter6InstanceCheck (paramsAt n) l3Fixture)) fixtureSupplied
    (p.typed (paramsAt n) l3Fixture)

def deep : TyRef := optionOf (optionOf (optionOf (optionOf (boxOf (prim "u8")))))

/-- `stor8-neg-entry-closure-holds-heap-layout` with `wipe`'s value four
`Option`s deep. -/
def deepLayout : Program :=
  moduleProgram [[]] [rootMain, rootIface, graphFile] (mainGraph "small" true)
    [(rootMain, { items := [exitAlias rootMain 0 44, exitFnAlias rootMain 45 91,
        .decl (fnDef "wipe" rootMain 93 123 [call rootMain (.op .construction (optionOf [.param 0])) 291 307]
          [deep, prim "u8"]),
        .decl (mainDef rootMain 326 364 [fnCall "wipe" rootMain 378 384, exitCall rootMain 395 419])] }),
     (rootIface, rootInterface rootIface)]

#guard runAt 0 closureAllocates != .accept
#guard runAt 3 deepLayout != .accept

end Kernel.Modules.Fixtures.ClosureCounterexamples
