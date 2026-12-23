import Fixtures.Chapter6Testing
import Whitefoot.ExpansionLimitStatements

/-!
# The limit on generic expansion

The first part gives the search a graph of applications. The second reads
programs, whose applications the judgments collect. The last runs the limit
among chapter 6's judgments.
-/

namespace Kernel.Modules.Fixtures.ExpansionLimit

open Kernel.Modules
open Kernel.Modules.Fixtures
open Kernel.Modules.Fixtures.Chapter6Testing
open Kernel.L3.ExpansionLimit
open Kernel.L3 (Argument)

/-! ## Graphs -/

def node (n : String) : DeclRef := .decl rootMod n
def level (i : Nat) : DeclRef := node s!"f{i}"
def T : Argument := .typeParam 0
def over (c : String) (xs : List Argument) : Argument := .nominal (.prelude c) xs

/-- `f0<T>` leads to `f1`, and so on for `n` applications, each `fi`
applying `f(i+1)` to every argument in `args`. -/
def chain (n : Nat) (args : List Argument) : List Application :=
  (List.range n).flatMap fun i => args.map fun a => ⟨level i, level (i + 1), [a]⟩

inductive Outcome where
  | within (vectors : Nat) (cost : Cost)
  | beyond (target : DeclRef) (allowance vectors : Nat) (cost : Cost)
  deriving Repr, DecidableEq

def outcome (es : List Application) (g : DeclRef := level 0) (start : List Argument := [T]) : Outcome :=
  match search es g start with
  | .ok s => .within s.found.length s.cost
  | .error b => .beyond b.target b.allowance b.found.length b.cost

def accepts (es : List Application) (g : DeclRef := level 0) (start : List Argument := [T]) : Bool :=
  match search es g start with
  | .ok _ => true
  | .error _ => false

def two : List Argument := [over "Option" [T], over "Box" [T]]

-- Two constructors at each of eight levels: 256 vectors arrive at `f8`,
-- which 16 applications lead to. The allowance is 256.
#guard outcome (chain 8 two) == .within 510 ⟨511, 510, 1020, 130305, 129795⟩
-- At nine levels 512 would arrive at `f9`, whose allowance is 288. The
-- search stops at the 289th vector there.
#guard outcome (chain 9 two) == .beyond (level 9) 288 289 ⟨400, 799, 1598, 319600, 318801⟩
-- 87 more levels do not add to the search.
#guard outcome (chain 96 two) == .beyond (level 9) 288 289 ⟨400, 799, 1598, 319600, 318801⟩
-- Every order of the applications gives one verdict, and a repeat of an
-- application is the same application.
#guard outcome (chain 9 two).reverse == .beyond (level 9) 288 289 ⟨400, 799, 1598, 319600, 318801⟩
#guard accepts (chain 8 two).reverse && accepts (chain 8 two ++ chain 8 two)
#guard !accepts (chain 9 two ++ chain 9 two)

/-- The chain with source types as its two constructors, each of which is
a target too. -/
def sourceTypes (n : Nat) : List Application :=
  (List.range n).flatMap fun i => ["A", "B"].flatMap fun c =>
    [⟨level i, node c, [T]⟩, ⟨level i, level (i + 1), [.nominal (.program rootMod c) [T]]⟩]

#guard accepts (sourceTypes 8)
#guard match outcome (sourceTypes 9) with
  | .beyond d 288 289 _ => d == level 9
  | _ => false

-- One application at each level stays one vector at each target. The repeat
-- is the same application, so each level tries one.
#guard outcome (chain 96 [over "Option" [T], over "Option" [T]]) == .within 96 ⟨97, 96, 192, 4656, 4560⟩
-- `Pair<T, T>` doubles the text at each level. Each application visits its
-- three written nodes and makes one lookup.
#guard outcome (chain 96 [over "Pair" [T, T]]) == .within 96 ⟨97, 96, 288, 4656, 4560⟩

/-- `g` leads to `a0` and to `b0`, each of which starts a chain of `n`
applications of `step`. Both chains end at `k`. -/
def twins (n : Nat) (start step : Argument) : List Application :=
  ["a", "b"].map (fun c => ⟨node "g", node s!"{c}0", [start]⟩) ++
    ["a", "b"].flatMap fun c =>
      ((List.range n).map fun i => ⟨node s!"{c}{i}", node s!"{c}{i + 1}", [step]⟩) ++
        [⟨node s!"{c}{n}", node "k", [start]⟩]

/-- A parameter of each kind, and a term that holds it twice. -/
def doubled : List (Argument × Argument) :=
  [(T, over "Pair" [T, T]),
    (.fnParam 0, .function (node "twice") [.fnParam 0, .fnParam 0]),
    (.constant (.param 0), .constant (.op "+" (.param 0) (.param 0)))]

-- Each chain builds the vector at `k` apart, a term of `2^n` parameters. The
-- second is found to repeat the first by its number, so doubling `n` about
-- doubles the nodes visited and multiplies the comparisons by about four.
#guard doubled.all fun (start, step) =>
  outcome (twins 10 start step) (node "g") [start] == .within 23 ⟨24, 24, 64, 120, 276⟩ &&
  outcome (twins 20 start step) (node "g") [start] == .within 43 ⟨44, 44, 124, 440, 946⟩ &&
  outcome (twins 40 start step) (node "g") [start] == .within 83 ⟨84, 84, 244, 1680, 3486⟩

/-- `f<T0, .., Tn>` applies itself once for each parameter, with that
parameter replaced by `u8`. -/
def resets (n : Nat) : List Application :=
  (List.range n).map fun i =>
    ⟨node "f", node "f", (List.range n).map fun j => if i = j then .int 8 false else .typeParam j⟩

def resetStart (n : Nat) : List Argument := (List.range n).map .typeParam

-- The vectors that arrive are the choices of one or more parameters to
-- replace: 63 against 96, then 127 against 112.
#guard match outcome (resets 6) (node "f") (resetStart 6) with
  | .within 63 _ => true
  | _ => false
#guard match outcome (resets 7) (node "f") (resetStart 7) with
  | .beyond d 112 113 _ => d == node "f"
  | _ => false

-- The vector a declaration starts from does not count as an arrival.
#guard outcome [] == .within 0 ⟨1, 0, 0, 0, 0⟩

/-- Applications of declarations `f0` does not reach. -/
def elsewhere : List Application :=
  [⟨node "other", node "other", two.take 1⟩, ⟨node "other", level 0, [T]⟩]

#guard outcome (elsewhere ++ chain 8 two) == outcome (chain 8 two)
#guard outcome (elsewhere ++ chain 9 two) == outcome (chain 9 two)

/-! ## Programs -/

/-- `fn name<gs>() -> result: u8 pure`, whose body calls each of `calls`. -/
def caller (name : String) (gs : List Generic) (calls : List (Path × List TyW)) (a : Nat)
    (f : FileId := rootMain) : DeclView :=
  fnDef name f a (a + 1)
    ((Modules.indexed calls).map fun (i, (q, xs)) =>
      stmt (.call (callW q ⟨f, a + 10 * i + 3, a + 10 * i + 8⟩ [] xs)) ⟨f, a + 10 * i + 2, a + 10 * i + 9⟩)
    { u8Sig with generics := gs }

def oneType : List Generic := [{ name := "T" }]

def single (ds : List DeclView) : Program :=
  moduleProgram [[]] [rootMain, rootIface, graphFile] { rows := [row [] []] }
    [(rootMain, { items := ds.map .decl }), (rootIface, {})]

def brief (r : Report) : DeclRef × DeclRef × Nat × Nat := (r.origin, r.target, r.allowance, r.routes.length)

/-- The module's own verdict. -/
def inModule (p : Program) (m : ModId := rootMod) : Option (DeclRef × DeclRef × Nat × Nat) :=
  (moduleRefusal fixtureParams l3Fixture p m).map brief

/-- The check of the interfaces the module reads. -/
def inReads (p : Program) (m : ModId := rootMod) : Option (DeclRef × DeclRef × Nat × Nat) :=
  (readsRefusal fixtureParams l3Fixture p m).map brief

/-- What the module's input holds. -/
def input (p : Program) (m : ModId := rootMod) := moduleTemplates fixtureParams l3Fixture p m

/-- The open applications that `writer` writes. -/
def open_ (p : Program) (writer : String) : List (DeclRef × List Argument) :=
  let own := (applications (ownTemplates fixtureParams l3Fixture p rootMod)).filter (·.src == node writer)
  (L3.WrittenGraph.distinct own).map fun e => (e.dst, e.args)

/-- `fi<T>` calls `f(i+1)::<Option<T>>` and `f(i+1)::<second>`. -/
def levels (n : Nat) (second : TyW := tyN "Box" [tyN "T"]) : Program :=
  single <| (List.range (n + 1)).map fun i =>
    let next := here s!"f{i + 1}"
    caller s!"f{i}" oneType
      (if i = n then [] else [(next, [tyN "Option" [tyN "T"]]), (next, [second])]) (100 * i)

#guard open_ (levels 8) "f0" == [(level 1, [over "Option" [T]]), (level 1, [over "Box" [T]])]
#guard inModule (levels 8) == none
#guard inModule (levels 9) == some (level 0, level 9, 288, 289)
-- Closing one of the two calls leaves one open application at each level.
#guard inModule (levels 9 (tyN "Box" [tyP "u8"])) == none

-- The report names each vector's applications in order, each with a site
-- that writes it.
#guard match moduleRefusal fixtureParams l3Fixture (levels 9) rootMod with
  | some r => r.routes.all (fun (_, es) => es.length == 9) &&
      match r.routes.head? with
      | some (_, es) => es.map (·.2) == (List.range 9).map fun i => mainAt (100 * i + 3) (100 * i + 8)
      | none => false
  | none => false

-- A recursion whose argument grows has no last vector, and the search stops
-- at the 17th. A check judges FN-6 first, which reports this program.
#guard inModule (single [caller "grow" oneType [(here "grow", [tyN "Option" [tyN "T"]])] 0]) ==
  some (node "grow", node "grow", 16, 17)

/-- `g<T>` calls `pick::<T, k>` for 17 values of `k`. -/
def records : Program :=
  single [caller "g" oneType ((List.range 17).map fun k => (here "pick", [tyN "T", cTerm (.num k)])) 0,
    caller "pick" (oneType ++ [{ name := "k", kind := "const", ty := tyP "u64" }]) [] 300]

#guard (open_ records "g").length == 17
#guard inModule records == none

/-- `g<T>` calls `h::<u8>`, and `h<T>` calls `leaf::<T>`. -/
def behindClosed : Program :=
  single [caller "g" oneType [(here "h", [tyP "u8"])] 0, caller "h" oneType [(here "leaf", [tyN "T"])] 100,
    caller "leaf" oneType [] 200]

-- A closed application is no edge, so nothing behind it is on a path from `g`.
#guard open_ behindClosed "g" == [] && open_ behindClosed "h" == [(node "leaf", [T])]
#guard searched (applications (ownTemplates fixtureParams l3Fixture behindClosed rootMod)) (node "g") == []

/-- `g<T>` calls prelude functions at 40 different arguments. -/
def preludeCalls : Program :=
  single [caller "g" oneType ((List.range 40).map fun k =>
    (here "frozen_new", [tyN "Array" [tyN "T", cTerm (.num k)]])) 0]

-- A prelude function is no node, so its instances have no allowance. Each
-- is one of the applications the program writes.
#guard inModule preludeCalls == none
#guard open_ preludeCalls "g" == []

/-- `g<T>` calls `outer::<fn inner::<fn leaf::<T>>>`. -/
def nestedActual : Program :=
  single [caller "g" oneType [(here "outer",
      [[.fnArg (here "inner") 1, .fnArg (here "leaf") 1, .name (here "T") 0]])] 0,
    applyDef "outer" 100, applyDef "inner" 120, caller "leaf" oneType [] 140]

-- Each supplied function is an application of the caller. The calls that
-- `outer` and `inner` make through their parameters are none.
#guard
  let leaf := Argument.function (node "leaf") [T]
  let inner := Argument.function (node "inner") [leaf]
  let own := open_ nestedActual "g"
  own.length == 3 && [(node "outer", [inner]), (node "inner", [leaf]), (node "leaf", [T])].all own.contains
#guard open_ nestedActual "outer" == [] && open_ nestedActual "inner" == []

/-! ## Modules -/

def linkMod (i : Nat) : ModId := ⟨[], [s!"m{i}"]⟩
def linkIface (i : Nat) : FileId := ([s!"m{i}"], "module.wfm")
def linkBody (i : Nat) : FileId := ([s!"m{i}"], "body.wf")

/-- Modules `m0` to `mn`, each depending on the next, and the root module,
which depends on `m0`. -/
def links (n : Nat) (iface body : Nat → List DeclView) (root : List DeclView := []) : Program :=
  let is := List.range (n + 1)
  let items (ds : List DeclView) : RecordView := { items := ds.map .decl }
  moduleProgram ([] :: is.map fun i => [s!"m{i}"])
    ([rootMain, rootIface, graphFile] ++ is.flatMap fun i => [linkIface i, linkBody i])
    { rows := is.reverse.map (fun i => row [s!"m{i}"] (if i = n then [] else [pkgP [s!"m{i + 1}"]])) ++
        [row [] [pkgP ["m0"]]] }
    (is.flatMap (fun i => [(linkIface i, items (iface i)), (linkBody i, items (body i))]) ++
      [(rootMain, items root), (rootIface, items [])])

/-- The two arguments `Option<T>` and `Box<T>` for the name `n` of the
module after `mi`. -/
def nextTwice (i : Nat) (n : String) : List TyW :=
  ["Option", "Box"].map fun c => [.name (pkgP [s!"m{i + 1}", n]) 1, .name (here c) 1, .name (here "T") 0]

/-- `public struct name<T>` with one field of each type in `tys`. -/
def structOf (name : String) (f : FileId) (a : Nat) (tys : List TyW) : DeclView :=
  { kind := .struct, name, isPublic := true, generic := true, header := { generics := oneType },
    site := ⟨f, a, a + 5⟩
    fields := (Modules.indexed tys).map fun (j, t) =>
      { name := s!"x{j}", isPublic := true, ty := t, site := ⟨f, a + 10 * j + 10, a + 10 * j + 18⟩ } }

/-- `mi` declares `public struct S<T>` with two fields of the next `S`. -/
def structLinks (n : Nat) (root : List DeclView := []) : Program :=
  links n (fun i => [structOf "S" (linkIface i) 0 (if i = n then [] else nextTwice i "S")]) (fun _ => []) root

def linkDecl (i : Nat) (n : String) : DeclRef := .decl (linkMod i) n

-- A module reads the fields of the interfaces it reaches, so `m0`'s own
-- verdict has both sides of the limit.
#guard inModule (structLinks 8) (linkMod 0) == none
#guard inModule (structLinks 9) (linkMod 0) == some (linkDecl 0 "S", linkDecl 9 "S", 288, 289)
#guard inModule (structLinks 9) (linkMod 1) == none

/-- The root module's `g` calls `h::<m0::S<u8>>`. -/
def usesStruct (n : Nat) : Program :=
  structLinks n [caller "g" [] [(here "h", [.name (pkgP ["m0", "S"]) 1 :: tyP "u8"])] 0, caller "h" oneType [] 100]

-- The root module writes no open application and its own verdict accepts.
-- Its instance of `S` enters `m0`'s declarations, whose instances double at
-- each level, so the check of the interfaces it reads comes before any
-- expansion. That check is also a premise of `ExpansionCoversInstances`.
#guard
  let closed := closedApplications (input (usesStruct 9))
  closed.length == 2 && closed.contains (linkDecl 0 "S", [.int 8 false]) &&
    closed.contains (node "h", [.nominal (.program (linkMod 0) "S") [.int 8 false]])
#guard inModule (usesStruct 9) == none
#guard inReads (usesStruct 9) == some (linkDecl 0 "S", linkDecl 9 "S", 288, 289)
#guard inReads (usesStruct 8) == none

/-- `mi` declares `public fn f<T>()`, whose body calls the next `f` at each
of `args i`. -/
def functionLinks (n : Nat) (args : Nat → List String := fun _ => ["Option", "Box"]) : Program :=
  let header : DeclView → DeclView := fun d => { d with isPublic := true, body := false, stmts := [] }
  links n (fun i => [header (caller "f" oneType [] 0 (linkIface i))]) fun i =>
    [caller "f" oneType (if i = n then [] else
      (args i).map fun c => (pkgP [s!"m{i + 1}", "f"], [tyN c [tyN "T"]])) 0 (linkBody i)]

-- Every module of this chain is accepted, though 512 instances of the last
-- `f` follow from one of the first. This is a known cost of not counting at
-- composition: no module reads another's bodies, so none sees the chain.
#guard (List.range 10).all fun i =>
  inModule (functionLinks 9) (linkMod i) == none && inReads (functionLinks 9) (linkMod i) == none
#guard inModule (functionLinks 9) == none && inReads (functionLinks 9) == none

/-- `m1`'s body calls the next `f` once, and in `functionLinks 9` twice. -/
def once : Program := functionLinks 9 fun i => if i = 1 then ["Option"] else ["Option", "Box"]

-- `m1`'s input changes with its body. `m0`'s input and results do not.
#guard (applications (input once (linkMod 1))).length == 1 &&
  (applications (input (functionLinks 9) (linkMod 1))).length == 2
#guard applications (input once (linkMod 0)) == applications (input (functionLinks 9) (linkMod 0)) &&
  inModule once (linkMod 0) == inModule (functionLinks 9) (linkMod 0) &&
  inReads once (linkMod 0) == inReads (functionLinks 9) (linkMod 0)

/-! ## The interface part -/

/-- The root interface declares a chain of eight levels from `S0` to `S8`,
and `public fn f<T>(a: S0<Option<T>>, b: S0<Box<T>>)` where `withF` holds.
The body of `f` calls `h::<S8<Array<T, k>>>` for 15 values of `k`. -/
def raisedByBody (withF : Bool) : Program :=
  let chain := (List.range 9).map fun i =>
    structOf s!"S{i}" rootIface (100 * i) (if i = 8 then [] else
      ["Option", "Box"].map fun c => tyN s!"S{i + 1}" [tyN c [tyN "T"]])
  let takes : DeclView → DeclView := fun d => { d with
    isPublic := true
    header := { d.header with params :=
      [{ name := "a", ty := tyN "S0" [tyN "Option" [tyN "T"]] }, { name := "b", ty := tyN "S0" [tyN "Box" [tyN "T"]] }] } }
  let calls := (List.range 15).map fun k => (here "h", [tyN "S8" [tyN "Array" [tyN "T", cTerm (.num k)]]])
  let declared := { takes (caller "f" oneType [] 1000 rootIface) with body := false, stmts := [] }
  moduleProgram [[]] [rootMain, rootIface, graphFile] { rows := [row [] []] }
    [(rootMain, { items := (if withF then [takes (caller "f" oneType calls 0), caller "h" oneType [] 500] else []).map .decl }),
     (rootIface, { items := (chain ++ if withF then [declared] else []).map .decl })]

def part (refused : Params → L3Params → Program → ModId → Option Report) (p : Program) :=
  (refused fixtureParams l3Fixture p rootMod).map brief

-- The chain alone carries 256 vectors to `S8` against an allowance of 256.
#guard inModule (raisedByBody false) == none
-- The signature of `f` doubles them to 512, against 288. The body adds 15
-- applications and 15 vectors, 527 against 528. A reader of the interface
-- sees the first count alone, so the module's verdict refuses it too.
#guard part interfaceRefusal (raisedByBody true) == some (node "f", node "S8", 288, 289)
#guard part wholeRefusal (raisedByBody true) == none
#guard inModule (raisedByBody true) == some (node "f", node "S8", 288, 289)
#guard
  let es := applications (input (raisedByBody true))
  match search es (node "f") [T] with
  | .ok s => (vectorsAt (node "S8") s.found).length == 527 &&
      allowance (allowances (searched es (node "f"))) (node "S8") == 528
  | .error _ => false

/-- `data` declares `interface I`, `make<T>` and `binding B : I { run =
make::<u8>; }`. The root module's `g<T>` calls `outer::<B>` and `make::<T>`,
and `outer<interface I>` calls `I::run()`. -/
def boundElsewhere : Program :=
  let run : BindEntry := { member := "run", fn := here "make", targs := [tyP "u8"], site := ⟨dataIface, 42, 58⟩ }
  let make : DeclView := { caller "make" oneType [] 20 dataIface with isPublic := true, body := false }
  let i := ifaceView "I" [{ name := "run", sig := u8FnSig, site := ⟨dataIface, 2, 8⟩ }] ⟨dataIface, 0, 1⟩
  let b := bindingView "B" "I" [] [run] ⟨dataIface, 40, 41⟩
  let g := caller "g" oneType [(here "outer", [[.name (pkgP ["data", "B"]) 0]]),
    (pkgP ["data", "make"], [tyN "T"])] 0
  let outer := returnsCall "outer" [{ name := "I", kind := "interface", group := some (pkgP ["data", "I"]) }]
    (callW (here "I") (mainAt 103 108) (member := some "run")) 100
  moduleProgram signFiles.1 signFiles.2 { rows := [row ["data"] [], row [] [pkgP ["data"]]] }
    [(dataIface, { items := [.decl { i with isPublic := true }, .decl make, .decl { b with isPublic := true }] }),
     (dataSign, { items := [.decl (caller "make" oneType [] 0 dataSign)] }), (rootIface, {}),
     (rootMain, { items := [.decl g, .decl outer] })]

-- The binding supplies `make::<u8>`, a closed application, so `g` is charged
-- with the call that carries its own parameter and with no other.
#guard open_ boundElsewhere "g" == [(.decl dataMod "make", [T])]
#guard inModule boundElsewhere == none && inReads boundElsewhere == none

/-! ## What the instances are counted by -/

-- The condition of `ExpansionCoversInstances` holds of these programs, and
-- fails where an application leaves out an argument.
#guard [levels 8, records, behindClosed, preludeCalls, nestedActual, usesStruct 8, functionLinks 9,
  boundElsewhere, raisedByBody false].all fun p => argumentsFit (input p) []
#guard argumentsFit (input (structLinks 8) (linkMod 0)) [] && argumentsFit (input (functionLinks 9) (linkMod 0)) []
#guard !argumentsFit (input (single [caller "g" oneType [(here "h", [])] 0, caller "h" oneType [] 100])) []

-- `g`'s call of `h` at `u8` is the one closed application, so the instances
-- start at the three declarations and there.
#guard closedApplications (input behindClosed) == [(node "h", [.int 8 false])]
#guard starts (input behindClosed) [] ==
  [(node "g", [T]), (node "h", [T]), (node "leaf", [T]), (node "h", [.int 8 false])]

-- The 40 calls and the 40 types they apply `frozen_new` to.
#guard (preludeApplications (input preludeCalls)).length == 80

/-! ## Constructions and group members -/

/-- `S0<T>` to `S8<T>`, each with a field of the next at `Option<T>` and one at
`Box<T>`, then `ds`. -/
def wrappers (ds : List DeclView) : Program :=
  single ((List.range 9).map (fun i =>
    structOf s!"S{i}" rootMain (100 * i) (if i = 8 then [] else
      ["Option", "Box"].map fun c => tyN s!"S{i + 1}" [tyN c [tyN "T"]])) ++ ds)

def firstAt (c : String) : TyW := tyN "S0" [tyN c [tyN "T"]]

/-- `g<T>` constructs `S0<c<T>>` for each `c` in `cs`. -/
def constructs (cs : List String) : Program :=
  wrappers [fnDef "g" rootMain 1000 1001
    ((Modules.indexed cs).map fun (i, c) =>
      let at_ (x y : Nat) := mainAt (1010 + 10 * i + x) (1010 + 10 * i + y)
      letCall s!"v{i}" { callW (here "S0") (at_ 3 8) with bare := [tyN c [tyN "T"]] } (at_ 2 9))
    { u8Sig with generics := oneType }]

/-- `interface I<T>` has the member `run`, with a parameter of type `S0<c<T>>`
for each `c` in `cs`, and `g<interface I<T>>` introduces it. -/
def introduces (cs : List String) : Program :=
  let run : FnSigW := { u8FnSig with
    params := (Modules.indexed cs).map fun (i, c) => { name := s!"x{i}", ty := firstAt c } }
  wrappers [ifaceView "I" [{ name := "run", sig := run, site := mainAt 1010 1020 }] (mainAt 1000 1001) oneType,
    caller "g" [{ name := "I", kind := "interface", group := some (here "I"), binders := ["T"] }] [] 1100]

-- `g`'s two applications of `S0` add to the 16 below it, and are the only
-- ones it writes: 512 vectors against 288, and with one of them 256 against
-- 272.
#guard [constructs, introduces].all fun p =>
  let own := open_ (p ["Option", "Box"]) "g"
  own.length == 2 && ["Option", "Box"].all (fun c => own.contains (node "S0", [over c [T]])) &&
    inModule (p ["Option", "Box"]) == some (node "g", node "S8", 288, 289) &&
    inModule (p ["Option"]) == none

/-! ## In a module's check -/

/-- What chapter 6's judgments report of FN-12: the stage, the site, and the
target, the allowance and the number of routes. -/
def reported (p : Program) (m : ModId := rootMod) : List (Stage × Site × List String × Nat) :=
  ((moduleReports fixtureParams l3Fixture p m).filter fun x => x.2.rule == "FN-12").map fun x =>
    (x.1, x.2.site, x.2.payload.take 2, x.2.payload.length - 2)

def beyondAt (s : Site) (d : DeclRef) : List (Stage × Site × List String × Nat) :=
  [(.semantic, s, [d.text, "288"], 289)]

#guard reported (levels 8) == []
#guard reported (levels 9) == beyondAt (mainAt 0 1) (level 9)
#guard reported (raisedByBody true) == beyondAt ⟨rootIface, 1000, 1001⟩ (node "S8")
#guard reported (functionLinks 9) == []

-- A module that reads an interface beyond the limit reports it at that
-- interface's declaration, as the module that declares it does.
#guard reported (usesStruct 9) == beyondAt ⟨linkIface 0, 0, 5⟩ (linkDecl 9 "S")
#guard reported (usesStruct 9) (linkMod 0) == reported (usesStruct 9)
#guard reported (usesStruct 9) (linkMod 1) == [] && reported (usesStruct 8) == []

-- FN-6 comes first: it reports the growing recursion, and FN-12 does not.
#guard
  let grow := single [caller "grow" oneType [(here "grow", [tyN "Option" [tyN "T"]])] 0]
  reported grow == [] && (moduleReports fixtureParams l3Fixture grow rootMod).any fun x => x.2.rule == "FN-6"

/-- `levels n` as a source bundle. -/
def bundled (n : Nat) : Program :=
  let level (i : Nat) := caller s!"f{i}" oneType (if i = n then [] else
    ["Option", "Box"].map fun c => (here s!"f{i + 1}", [tyN c [tyN "T"]])) (100 * i)
  bundleProgram rootMain { items := (List.range (n + 1)).map fun i => .decl (level i) }

#guard reported (bundled 8) == [] && reported (bundled 9) == beyondAt (mainAt 0 1) (level 9)

end Kernel.Modules.Fixtures.ExpansionLimit
