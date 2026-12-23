import Fixtures.VerdictInputs

/-! # The integer a const argument's name reads (CONST-1, CONST-2, #1551)

A const argument's name is read along its chain of consts, each IDENT
looked up in the record that declares the const (`namedConstValue`). The
module's CONST-2 check evaluates the same consts in one pass. These cases
compare the two: a direct read, a chain within a module, an alias read of
another module's const, a chain that continues in another module through an
alias, and the reads that give no value. -/

namespace Kernel.Modules.Fixtures.ConstNames

open Kernel.Modules
open Kernel.Modules.Reader (stdDir)
open Kernel.Modules.Fixtures.VerdictInputs (clean sourceRecords)
open Kernel.L3.SourceRecord (interfaceRecorded)

/-- A program whose records meet the source format and whose modules all
pass their checks. -/
def accepted (p : Program) : Bool :=
  sourceRecords p && p.unitModules.all (interfaceRecorded p) && clean fixtureParams l3Fixture p

/-- What CONST-2 gives module `m`'s consts. -/
def moduleEnv (p : Program) (m : ModId) : ConstEnv :=
  let inv := Inventory.ofProgram fixtureParams l3Fixture p
  let cp := constProgramOf fixtureParams l3Fixture p inv m []
  evalConsts inv cp.visible cp.items

/-- What a const argument written in declaration `d` of record `f` of
module `m` reads for the name `s`. -/
def readAt (p : Program) (m : ModId) (f : FileId) (d : DeclView) (s : String) : Option Int :=
  constNameInt (NameScope.of fixtureParams l3Fixture p m f d) none d.site s

def u64 : TyW := tyP "u64"

def publicConst (name : String) (ty : TyW) (value : List CVTok) (s : Site) : DeclView :=
  { constItem name ty value s with isPublic := true }

/-- One root module whose interface declares `ds`. -/
def rootConsts (ds : List DeclView) : Program :=
  moduleProgram [[]] [graphFile, rootIface] { rows := [row [] []] }
    [(rootIface, { items := ds.map .decl })]

def ifaceAt (a b : Nat) : Site := ⟨rootIface, a, b⟩

/-! ## A direct read -/

def three := publicConst "c" u64 [.num 3 "u64"] (ifaceAt 0 25)
def direct := rootConsts [three]

#guard accepted direct
#guard (moduleEnv direct rootMod).contains ("c", Ty.u64, .int 64 false 3)
#guard readAt direct rootMod rootIface three "c" == some 3

/-! ## A chain within one module -/

def chainA := publicConst "a" u64 [.ident "b"] (ifaceAt 0 20)
def chainB := publicConst "b" u64 [.num 5 "u64"] (ifaceAt 21 41)
def chain := rootConsts [chainA, chainB]

#guard accepted chain
#guard (moduleEnv chain rootMod).contains ("a", Ty.u64, .int 64 false 5)
#guard readAt chain rootMod rootIface chainA "a" == some 5

/-! ## Reads that give no value -/

-- A cycle of consts: CONST-2 refuses the module, and the reader finds no
-- literal at any length of the chain.
def cycleA := publicConst "a" u64 [.ident "b"] (ifaceAt 0 20)
def cycleB := publicConst "b" u64 [.ident "a"] (ifaceAt 21 41)
def cycle := rootConsts [cycleA, cycleB]

#guard !clean fixtureParams l3Fixture cycle
#guard (VerdictInputs.reports fixtureParams l3Fixture cycle).any (·.any (·.2.rule == "CONST-2"))
#guard readAt cycle rootMod rootIface cycleA "a" == none

-- An IDENT that names no const.
def unresolved := publicConst "a" u64 [.ident "missing"] (ifaceAt 0 26)
def unresolvedProgram := rootConsts [unresolved]

#guard !clean fixtureParams l3Fixture unresolvedProgram
#guard (VerdictInputs.reports fixtureParams l3Fixture unresolvedProgram).any (·.any (·.2.rule == "CONST-2"))
#guard readAt unresolvedProgram rootMod rootIface unresolved "a" == none

-- A const of a type that is no integer: its declared type is read, and no
-- receiver's integer type equals it, so ConstNameValues asks nothing of it.
def half := publicConst "h" (tyP "f64") [.float "0.5" "f64"] (ifaceAt 0 22)
def halfProgram := rootConsts [half]

#guard accepted halfProgram
#guard (ctermTy (NameScope.of fixtureParams l3Fixture halfProgram rootMod rootIface half) none half.site
  (.name "h")).map Ty.intRange? == some none
#guard readAt halfProgram rootMod rootIface half "h" == none

-- Two values written for one const: CONST-2 reads the first, while the
-- reader takes only a one-token value. The source format refuses the record
-- (`values 1`), so no accepted program has it.
def twoValues := publicConst "c" u64 [.num 3 "u64", .num 4 "u64"] (ifaceAt 0 28)
def twoValuesProgram := rootConsts [twoValues]

#guard !sourceRecords twoValuesProgram
#guard (moduleEnv twoValuesProgram rootMod).contains ("c", Ty.u64, .int 64 false 3)
#guard readAt twoValuesProgram rootMod rootIface twoValues "c" == none

/-! ## One record in three modules

The directory `b` is both module `b` of the root package and the root
module of the package at `b`, which the root package binds as `x`. The
package at `b` binds `x` to the package at `b/z`. One interface record

    use x::k1 as z;
    public const k1: u64 = k2;
    public const k2: u64 = z;

is read by both modules. In `b` of the root package the alias names the
`k1` of the package at `b`, in the package at `b` the `k1` of the package
at `b/z`, which is `7`. Reading `k1` in the first module follows five
consts, `k1`, `k2`, `k1`, `k2`, `k1`, over three declarations. -/

def outerB : ModId := ⟨[], ["b"]⟩
def innerB : ModId := ⟨["b"], []⟩
def leaf : ModId := ⟨["b", "z"], []⟩

def shared : FileId := outerB.interfaceFile
def leafFile : FileId := leaf.interfaceFile

def sharedAt (a b : Nat) : Site := ⟨shared, a, b⟩

def k1 := publicConst "k1" u64 [.ident "k2"] (sharedAt 16 42)
def k2 := publicConst "k2" u64 [.ident "z"] (sharedAt 43 68)
def leafK1 := publicConst "k1" u64 [.num 7 "u64"] ⟨leafFile, 0, 28⟩

def threeModules : Program :=
  let bind (n loc : String) : Binding := { name := n, location := loc, site := default }
  { main := .graph [], stdRoot := stdDir,
    host := { dirs := [[], ["b"], ["b", "z"]],
              files := [graphFile, (["b"], "modules.wfg"), (["b", "z"], "modules.wfg"), shared, leafFile] },
    graphs := [([], { bindings := [bind "x" "b"], rows := [row ["b"] [⟨.ident "x", []⟩]] }),
               (["b"], { bindings := [bind "x" "z"], rows := [row [] [⟨.ident "x", []⟩]] }),
               (["b", "z"], { rows := [row [] []] })],
    records := [(shared, { items := [.aliasItem { name := "z", upper := false, path := ⟨.ident "x", ["k1"]⟩,
                                                  site := sharedAt 0 15 },
                                     .decl k1, .decl k2] }),
                (leafFile, { items := [.decl leafK1] })] }

#guard threeModules.unitModules == [outerB, innerB, leaf]
#guard accepted threeModules
#guard (threeModules.records.map (·.2.decls.length)).sum == 3
#guard [outerB, innerB].all fun m => (moduleEnv threeModules m).contains ("k1", Ty.u64, .int 64 false 7)

-- The reader's chain from `k1` in the first module: five consts.
#guard
  let sc := NameScope.of fixtureParams l3Fixture threeModules outerB shared k1
  (namedConstValue sc 4 (.decl outerB "k1") k1).isNone &&
    namedConstValue sc 5 (.decl outerB "k1") k1 == some (.int 64 false 7)

-- Each module reads the value its CONST-2 check gives.
#guard (moduleEnv threeModules leaf).contains ("k1", Ty.u64, .int 64 false 7)
#guard readAt threeModules leaf leafFile leafK1 "k1" == some 7
-- The alias read directly: in the package at `b` it names the `k1` of the
-- package at `b/z`.
#guard readAt threeModules innerB shared k1 "z" == some 7
#guard readAt threeModules innerB shared k1 "k1" == some 7
#guard readAt threeModules outerB shared k1 "k1" == some 7

end Kernel.Modules.Fixtures.ConstNames
