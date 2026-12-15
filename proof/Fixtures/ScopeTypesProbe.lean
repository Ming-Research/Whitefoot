import Fixtures.Chapter6Testing

/-!
# Research probe for #1270 (`ScopeTypeSources`), to be reverted

Each guard passes exactly when the model gives an accepted program a value
type outside `ArgumentType`'s domain: a counterexample to `ScopeTypes`.
-/

namespace Kernel.Modules.Fixtures.ScopeTypesProbe

open Kernel
open Kernel.Modules
open Kernel.Modules.Fixtures
open Kernel.Modules.Fixtures.Chapter6Testing

/-- `struct Pair<T> { a: T; }`. -/
def pairDecl : DeclView :=
  { kind := .struct, name := "Pair", site := cat 10 15,
    header := { generics := [{ name := "T" }] },
    fields := [{ name := "a", ty := tyN "T", site := cat 16 18 }] }

/-- The construction `Pair<u8>(a: 1u8)`. -/
def pairCall : CallW :=
  { callW (here "Pair") (cat 800 820) [("a", lit "1" "u8" (cat 805 810))] with bare := [tyP "u8"] }

/-- `let p = Pair<u8>(a: 1u8); let Pair(a: x) = move p;` in `main`. -/
def pairMain : DeclView :=
  mainView
    [stmt (.letE "p" (.call pairCall)) (cat 800 821),
     stmt (.letDestr (here "Pair") [] [("a", "x")] false (place "p" (cat 840 841)) true) (cat 830 842),
     exitWith "0" (cat 900 930)] (cat 780 790)

def pairProgram : Program := constructed [.decl pairDecl, .decl pairMain]

def typedMain (l3 : L3Params) (p : Program) (d : DeclView) : TCtx :=
  let sc := NameScope.of fixtureParams l3 p Kernel.bundleModule constructedFile d
  (typeDecl sc (Inventory.ofProgram fixtureParams l3 p)).2

-- The program is accepted, `main` has no type parameter, and the
-- destructuring's binder takes the field's unsubstituted `T`.
#guard accepted pairProgram
#guard (boundsOf (NameScope.of fixtureParams l3Fixture pairProgram Kernel.bundleModule constructedFile pairMain)
  pairMain).length == 0
#guard (((typedMain l3Fixture pairProgram pairMain).locals.lookup ("x", some 1, .block [])).bind
  (·.mt.ownedTy?)) == some (Ty.param 0)
#guard (valueTypes (typedMain l3Fixture pairProgram pairMain)).contains (Ty.param 0)

/-- An operation table whose rows give a parameter no declaration has. -/
def opL3 : L3Params := { l3Fixture with opResult := fun _ _ _ => some (Ty.param 5) }

/-- `if 1u8 + 1u8 { } else { }` in `main`. -/
def opMain : DeclView :=
  mainView
    [stmt (.ifS (.infix "+" (lit "1" "u8" (cat 803 806)) (lit "1" "u8" (cat 808 811)) (cat 803 811)) 0 1)
       (cat 800 812),
     exitWith "0" (cat 900 930)] (cat 780 790)

def opProgram : Program := constructed [.decl opMain]

def verdictWith (l3 : L3Params) (p : Program) : Kernel.Modules.Verdict :=
  Kernel.Modules.check fixtureParams (selectFor p) (chapter6Judgments fixtureParams l3)
    (perFunction (chapter6InstanceCheck fixtureParams l3)) fixtureSupplied (p.typed fixtureParams l3)

#guard verdictWith opL3 opProgram == .accept
#guard (valueTypes (typedMain opL3 opProgram opMain)).contains (Ty.param 5)

end Kernel.Modules.Fixtures.ScopeTypesProbe
