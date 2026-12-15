import Fixtures.Modules

/-!
# The two walks of part L13 at a short fuel (#1062, temporary)

A comparison for `research/investigations/spec-redesign/LEAN-L3.md`. Each
guard asserts the answer the model gives at this commit, the observed
fault included; a regression test for a repair asserts the required
answer instead. The file is removed after its run.

`Params.fuel` bounds both the execution-closure walk (`closureLoop`) and the
walk of a type's parts (`partsLoop`), and no module judgment reads it. At
fuel 0 the closure holds only the entry; at fuel 3 the closure of a
three-function program ends, while the parts walk of a type four `Option`s
deep stops before the `Box`.
-/

namespace Kernel.Modules.Fixtures.FuelProbe

open Kernel.Modules
open Kernel.Modules.Fixtures

def paramsAt (n : Nat) : Params := { fixtureParams with fuel := n }

/-- `runProbe` at another fuel. -/
def runAt (n : Nat) (p : Program) : Verdict :=
  check (paramsAt n) (selectFor p) (Kernel.chapter6Judgments (paramsAt n) l3Fixture)
    (perFunction (Kernel.chapter6InstanceCheck (paramsAt n) l3Fixture)) fixtureSupplied
    (p.typed (paramsAt n) l3Fixture)

def mainRef : DeclRef := .decl rootMod "main"

def isMod17 : Verdict → Bool
  | .reject r => r.rule == "MOD-17"
  | _ => false

/-! ## The closure walk: `stor8-neg-entry-closure-allocates` -/

#guard closureEnds (paramsAt 0) (closureAllocates.typed (paramsAt 0) l3Fixture) mainRef == false
#guard (closure (paramsAt 0) (closureAllocates.typed (paramsAt 0) l3Fixture) mainRef).length == 1
-- The fault: at fuel 0 the model accepts the case the draft rejects.
#guard runAt 0 closureAllocates == .accept
#guard isMod17 (runAt 64 closureAllocates)

/-! ## The parts walk -/

#guard holdsHeap (paramsAt 0) (boxOf (prim "u8")) == false
#guard holdsHeap (paramsAt 64) (boxOf (prim "u8")) == true

def deep : TyRef := optionOf (optionOf (optionOf (optionOf (boxOf (prim "u8")))))

#guard holdsHeap (paramsAt 3) deep == false
#guard holdsHeap (paramsAt 5) deep == true

/-- `stor8-neg-entry-closure-holds-heap-layout` with `wipe`'s value four
`Option`s deep. -/
def deepLayout : Program :=
  moduleProgram [[]] [rootMain, rootIface, graphFile] (mainGraph "small" true)
    [(rootMain, { items := [exitAlias rootMain 0 44, exitFnAlias rootMain 45 91,
        .decl (fnDef "wipe" rootMain 93 123 [call rootMain (.op .construction (optionOf [.param 0])) 291 307]
          [deep, prim "u8"]),
        .decl (mainDef rootMain 326 364 [fnCall "wipe" rootMain 378 384, exitCall rootMain 395 419])] }),
     (rootIface, rootInterface rootIface)]

#guard closureEnds (paramsAt 3) (deepLayout.typed (paramsAt 3) l3Fixture) mainRef == true
-- The fault: the closure walk ended, the parts walk did not, and the model
-- accepts.
#guard runAt 3 deepLayout == .accept
#guard isMod17 (runAt 64 deepLayout)

end Kernel.Modules.Fixtures.FuelProbe
