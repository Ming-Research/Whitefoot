import Fixtures.Chapter6Testing
import Whitefoot.ModuleInputs

/-!
# FN-6 on a module's restricted input

Each program compares, for every module of its unit, the FN-6 reports of
the module's judgment on its restricted input (`L3.ModuleInput.read`)
with those of the judgment on the whole program. A report belongs to the
module whose declarations write the changing argument, whatever file its
recorded site names.
-/

namespace Kernel.Modules.Fixtures.RecursionInputs

open Kernel.Modules
open Kernel.Modules.Fixtures
open Kernel.Modules.Fixtures.Chapter6Testing

def originalFN6 (p : Program) (m : ModId) : List Staged :=
  (moduleChecks fixtureParams l3Fixture p m (Inventory.ofProgram fixtureParams l3Fixture p)
    p.nominals p.unitOrdinal).recursion

def inputFN6 (p : Program) (m : ModId) : List Staged :=
  ((L3.ModuleInput.read p m).checks fixtureParams l3Fixture).recursion

/-- Both judgments of every unit module give the same ordered reports. -/
def agrees (p : Program) : Bool :=
  !p.unitModules.isEmpty && p.unitModules.all fun m => inputFN6 p m == originalFN6 p m

def probe (name : String) (p : Program) : IO Unit := do
  IO.println s!"{name}: units {repr p.unitModules}"
  for m in p.unitModules do
    IO.println s!"{name}: {repr m} original {repr (originalFN6 p m)}"
    IO.println s!"{name}: {repr m} input {repr (inputFN6 p m)}"

open BundleSelection

/-! ## A library module that a source bundle selects

The restricted input of x lacks the bundle's records, so it cannot form
the bound unit that selects x. -/

/-- `struct P<T> { rest: Box<P<Option<T>>>; }` in x's interface. -/
def growsInX : Program :=
  let d : DeclView :=
    { kind := .struct, name := "P", isPublic := true, generic := true,
      site := ⟨x.interfaceFile, 40, 47⟩, header := { generics := [{ name := "T" }] },
      fields := [{ name := "rest", ty := tyN "Box" [tyN "P" [tyN "Option" [tyN "T"]]],
                   site := ⟨x.interfaceFile, 48, 72⟩ }] }
  let p : Program := BundleSelection.direct
  { p with records := p.records.map fun (f, r) =>
      (f, if f == x.interfaceFile then { r with items := r.items ++ [.decl d] } else r) }

#eval probe "growsInX" growsInX

/-- x's implementation record holds `nh<fn work>` and `nk<fn work>`, each
returning `work()`, and `nf<fn w>`, whose body returns
`nh::<fn nk::<fn nf::<fn w>>>()`. On nf → nk the argument `fn nf::<fn w>`
contains w, and nk calls its formal, closing nf → nk → nf. The sites lie
in `main.wf`, a file of the bundle. -/
def xImpl : FileId := (x.dir, "a.wf")

def forwardsInX : Program :=
  let ds := [applyDef "nh" 200, applyDef "nk" 220,
    returnsCall "nf" [u8Formal "w"]
      (callW (here "nh") (mainAt 263 268) []
        [[.fnArg (here "nk") 1, .fnArg (here "nf") 1, .fnArg (here "w") 0]]) 260]
  let p : Program := BundleSelection.direct
  { p with
    host := { p.host with files := p.host.files ++ [xImpl] }
    records := p.records ++ [(xImpl, { items := ds.map .decl })] }

#eval probe "forwardsInX" forwardsInX

/-! ## Two modules

The root module writes `g<T>`, whose body returns `g::<Option<T>>()`, and
passes its own `plain` to data's generic `apply<fn work>`. Only the root
module writes the growing argument. -/

def twoModules : Program :=
  let apply : DeclView := { applyDef "apply" 200 with isPublic := true, site := ⟨dataIface, 0, 10⟩ }
  let g := returnsCall "g" [{ name := "T" }]
    (callW (here "g") (mainAt 103 108) [] [tyN "Option" [tyN "T"]]) 100
  let useA := returnsCall "useA" []
    (callW (pkgP ["data", "apply"]) (mainAt 123 128) [] [[.fnArg (here "plain") 0]]) 120
  moduleProgram signFiles.1 signFiles.2 { rows := [row ["data"] [], row [] [pkgP ["data"]]] }
    [(dataIface, { items := [.decl apply] }), (dataSign, {}), (rootIface, {}),
     (rootMain, { items := [.decl plainDef, .decl g, .decl useA] })]

#eval probe "twoModules" twoModules

end Kernel.Modules.Fixtures.RecursionInputs
