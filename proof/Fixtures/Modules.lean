import Fixtures.Select
import Fixtures.GraphReader
import Whitefoot.ModuleInputs

/-!
# Probes of chapter 5's judgments on conformance cases

Each probe is a conformance case transcribed by hand into the view the
module judgments read (`Whitefoot/Modules/View.lean`): its directory tree,
its graph record and, of each record, what chapter 5 reads, each function's
body written as its statements. What typing gives (a field selection's
struct, a call's callee and arguments, the types of a body's values) comes
from those statements (`Program.typed`), never from the probe. The standard
library is a fixture of its graph and of the part of `std::process` the
cases name. A `#guard` checks that `check` gives each probe's expected
verdict; `lake exe runs` checks each probe's expectation against the
conformance manifest and the draft's rule maps, and each directory probe's
graph and record list against what the reader reads from the case.

The sample follows the owner's choice for part L4 (#492): a reject and an
accept for each record-content rule of chapter 5 that has a manifest case.
Constructed probes also check a no-heap entry whose heap use comes only
from a type argument, standard library graph formation and bundle selection.
-/

namespace Kernel.Modules.Fixtures

open Kernel.Modules
open Kernel.Modules.Reader (stdDir)

/-! ## Parameters -/

/-- `count` complete types of a prefix-ordered token list, and the tokens
after them. -/
def takeTypes : Nat → Nat → List TyTok → List TyTok × List TyTok
  | 0, _, ts => ([], ts)
  | _, 0, ts => ([], ts)
  | _, _, [] => ([], [])
  | fuel + 1, n + 1, t :: ts =>
    match t with
    | .param k =>
      let r := takeTypes fuel n ts
      (.param k :: r.1, r.2)
    | .head h a =>
      let r := takeTypes fuel (a + n) ts
      (.head h a :: r.1, r.2)
    | .const c =>
      let r := takeTypes fuel n ts
      (.const c :: r.1, r.2)
    | .constTerm s a =>
      let r := takeTypes fuel (a + n) ts
      (.constTerm s a :: r.1, r.2)
    | .fnParam k =>
      let r := takeTypes fuel n ts
      (.fnParam k :: r.1, r.2)
    | .fn d tys fns =>
      let r := takeTypes fuel (tys + fns + n) ts
      (.fn d tys fns :: r.1, r.2)

def splitTypes : Nat → Nat → List TyTok → List TyRef
  | 0, _, _ => []
  | _, 0, _ => []
  | fuel + 1, n + 1, ts =>
    let r := takeTypes (ts.length + 1) 1 ts
    r.1 :: splitTypes fuel n r.2

/-- A type's arguments: the parts a value of a generic type the probes write
holds, the shape of TYPE-12's Parts cell for them. -/
def typeArgs (t : TyRef) : List TyRef :=
  match t with
  | .head _ a :: rest => splitTypes (a + 1) a rest
  | _ => []

/-- The probes' parameters: the prelude names they use, `Box` and `BoxSlots`
as the types whose own storage is on the heap, and a type's arguments as
its parts. -/
def fixtureParams : Params :=
  { prel := [("Box", .typeName), ("Option", .typeName), ("BoxSlots", .typeName), ("Slots", .typeName),
      ("Bool", .typeName), ("Array", .typeName), ("Run", .typeName), ("Frozen", .typeName), ("Result", .typeName),
      ("Segments", .typeName), ("Paged", .typeName), ("Ring", .typeName),
      ("frozen_new", .callable), ("box_paged_new", .callable), ("ring_new", .callable),
      ("box_new", .callable), ("box_slots_new", .callable), ("slots_new", .callable), ("place_back", .callable),
      ("swap", .callable)],
    ownStorageOnHeap := fun t =>
      (match t.head? with
       | some (.head n _) => n == "Box" || n == "BoxSlots"
       | _ => false),
    partStep := typeArgs }

/-- The fuel of the probes' checks: enough for every walk of every probe,
which `.unfinished` would otherwise show. -/
def probeFuel : Nat := 64

#guard typeArgs [.head "Option" 1, .head "Box" 1, .head "u8" 0] == [[.head "Box" 1, .head "u8" 0]]
#guard typeArgs [.head "Pair" 2, .head "u8" 0, .param 0] == [[.head "u8" 0], [.param 0]]

/-! ## The standard library fixture -/

/-- The standard library's rows, as `lib/std/modules.wfg` writes them. -/
def stdRows : List (List String × List (List String)) :=
  [(["time"], []), (["io"], [["time"]]), (["text"], []), (["fs"], [["io"], ["text"]]),
    (["net"], [["io"], ["time"]]), (["process"], [["io"], ["text"], ["fs"], ["time"]]),
    (["snapshot"], [["time"]]), (["collections", "vector"], []), (["collections", "deque"], []),
    (["collections", "slab"], []), (["collections", "hash_map"], []),
    (["collections", "priority_queue"], []), (["collections", "ordered_map"], [])]

def stdGraph : GraphRecord :=
  { rows := stdRows.map fun r =>
      { path := ⟨.pkg, r.1⟩, deps := r.2.map (fun d => (Path.mk .pkg d, (default : Site))), site := default } }

def stdHost : Host :=
  { dirs := stdDir :: (stdDir ++ ["collections"]) :: stdRows.map (fun r => stdDir ++ r.1),
    files := (stdDir, "modules.wfg") :: stdRows.map (fun r => (stdDir ++ r.1, "module.wfm")) }

def processFile : FileId := (stdDir ++ ["process"], "module.wfm")

/-- The part of `std::process`'s interface the cases name. -/
def processInterface : RecordView :=
  { items := [
      .decl { kind := .struct, name := "ExitStatus", isPublic := true, site := ⟨processFile, 0, 0⟩ },
      .decl { kind := .func, name := "exit_status", isPublic := true, doc := true, site := ⟨processFile, 0, 0⟩,
              header := { params := [{ name := "code", ty := [.prim "u8"] }],
                          results := [{ name := "result", ty := [.name ⟨.here, ["ExitStatus"]⟩ 0] }],
                          row := [.lit "pure"] } }] }

def ioFile : FileId := (stdDir ++ ["io"], "module.wfm")
def fsFile : FileId := (stdDir ++ ["fs"], "module.wfm")

/-- The part of `std::io`'s interface the cases name. -/
def ioInterface : RecordView :=
  { items := [
      .decl { kind := .struct, name := "HandleFactory", isPublic := true, isOpaque := true, modifier := .nocopy,
              site := ⟨ioFile, 0, 0⟩ },
      .decl { kind := .enum, name := "IoError", isPublic := true, site := ⟨ioFile, 0, 0⟩ }] }

/-- The part of `std::fs`'s interface the cases name. -/
def fsInterface : RecordView :=
  { items := [
      .aliasItem { name := "HandleFactory", upper := true, path := ⟨.pkg, ["io", "HandleFactory"]⟩,
                   site := ⟨fsFile, 0, 0⟩ },
      .decl { kind := .struct, name := "DirectoryRead", isPublic := true, isOpaque := true, modifier := .nodrop,
              site := ⟨fsFile, 0, 0⟩ },
      .decl { kind := .func, name := "close_directory", isPublic := true, doc := true, site := ⟨fsFile, 0, 0⟩,
              header := { params := [{ name := "factory", kind := "&", ty := [.name ⟨.here, ["HandleFactory"]⟩ 0] },
                                     { name := "directory", ty := [.name ⟨.here, ["DirectoryRead"]⟩ 0] }],
                          results := [{ name := "result", ty := [.name ⟨.here, ["Result"]⟩ 2, .prim "unit",
                                                                 .name ⟨.pkg, ["io", "IoError"]⟩ 0] }],
                          row := [.lit "writes", .binder "factory"], waits := true } }] }

/-- The build supplies the definitions of the standard library's host
functions. -/
def fixtureSupplied (r : DeclRef) : Bool :=
  match r with
  | .decl n _ => n.pkg == stdDir
  | .prel _ => false

/-! ## Running a probe -/

def ordinalsOf (p : Program) : FileId → Nat :=
  match boundUnit p with
  | .ok u => u.ordinal
  | _ => fun _ => 0

def selectFor (p : Program) : Select := fixtureSelect (ordinalsOf p)

/-- The prelude's function signatures the probes call [PRE-1]. -/
def prelSigs : List (String × Sig) :=
  let t : TyW := [.name ⟨.here, ["T"]⟩ 0]
  let boxNewSig : Sig :=
    { generics := [{ name := "T" }], params := [{ name := "value", ty := t }],
      results := [{ name := "result", ty := .name ⟨.here, ["Box"]⟩ 1 :: t }], row := [.lit "pure"] }
  let slotsNewSig : Sig :=
    { generics := [{ name := "T" }, { name := "N", kind := "const", ty := [.prim "u64"] }],
      results := [{ name := "result", ty := .name ⟨.here, ["Slots"]⟩ 2 :: t ++ [.const { left := .name "N" }] }],
      row := [.lit "pure"] }
  let frozenNewSig : Sig :=
    { generics := [{ name := "T", bound := some "drop" }], params := [{ name := "value", ty := t }],
      results := [{ name := "result", ty := .name ⟨.here, ["Frozen"]⟩ 1 :: t }], row := [.lit "pure"] }
  let boxedSig (form : String) : Sig :=
    { generics := [{ name := "T" }], params := [{ name := "capacity", ty := [.prim "u64"] }],
      results := [{ name := "result", ty := .name ⟨.here, ["Box"]⟩ 1 :: .name ⟨.here, [form]⟩ 1 :: t }],
      row := [.lit "pure"] }
  let ringNewSig : Sig :=
    { generics := [{ name := "T" }, { name := "N", kind := "const", ty := [.prim "u64"] }],
      results := [{ name := "result", ty := .name ⟨.here, ["Ring"]⟩ 2 :: t ++ [.const { left := .name "N" }] }],
      row := [.lit "pure"] }
  [("box_new", boxNewSig), ("slots_new", slotsNewSig), ("frozen_new", frozenNewSig),
   ("box_slots_new", boxedSig "Slots"), ("box_paged_new", boxedSig "Paged"), ("ring_new", ringNewSig)]

/-- What chapter 6 reads from other parts, as the probes need it: the
operation table's dotless names they meet, the prelude's constructors and
built-in bounds, its function signatures, the exchange `swap`, and the result
of an operation row: a comparison gives `Bool`, a conversion its last type
argument, and every other row its first operand's type. -/
def l3Fixture : Kernel.L3Params :=
  { opNames := ["iadd", "isub", "imul", "idiv", "irem", "ineg", "iand", "ior", "ixor", "ishl", "ishr", "imin",
      "imax", "cvt", "reinterpret"],
    prelExtra := [("Box", .structCtor), ("Slots", .structCtor), ("BoxSlots", .structCtor), ("Frozen", .structCtor),
      ("Array", .structCtor), ("Some", .enumVariant), ("Ok", .enumVariant), ("Err", .enumVariant),
      ("None", .enumVariant), ("True", .enumVariant), ("False", .enumVariant), ("Int", .builtinBound),
      ("Float", .builtinBound), ("Eq", .builtinBound)],
    prelSig := fun n => prelSigs.lookup n,
    opKind := fun n =>
      if ["box_new", "slots_new", "box_slots_new", "box_paged_new", "ring_new"].contains n then some .construction
      else if n == "place_back" then some .other else none,
    exchange := (· == "swap"),
    rowSubset := fun a b => (a.filter (· != .lit "pure")).all b.contains,
    opResult := fun op targs tys =>
      if ["==", "!=", "<", "<=", ">", ">="].contains op then some Kernel.Ty.bool
      else if op.startsWith "cvt" then targs.getLast? else tys.head? }

/-- What chapter 6's judgments report of a module, each report with its
stage: the inventory stage's first, then resolution's, then the semantic
stage's. -/
def moduleReports (pr : Params) (l3 : L3Params) (p : Program) (m : ModId) : List (Stage × Rejection) :=
  tagged (Kernel.chapter6Judgments pr l3) p m

/-- Those of FN-3 condition 7, a binding on a cycle. -/
def bindingCycleReports (pr : Params) (l3 : L3Params) (p : Program) (m : ModId) : List (Stage × Rejection) :=
  (moduleReports pr l3 p m).filter fun (_, r) => r.rule == "FN-3" && r.payload.head? == some "condition 7"

/-- A program's verdict: part L13's check with chapter 6's judgments and
instance check, on the program whose typing-given view fields chapter 6
fills. -/
def runProbeAt (fuel : Nat) (p : Program) : Verdict :=
  check fixtureParams fuel (selectFor p) (Kernel.chapter6Judgments fixtureParams l3Fixture)
    (perFunction (Kernel.chapter6InstanceCheck fixtureParams l3Fixture)) fixtureSupplied (p.typed fixtureParams l3Fixture)

def runProbe := runProbeAt probeFuel

inductive ProbeKind where
  | accept
  | reject
  deriving Repr, BEq

/-- A probe: a case's id and expected verdict in the draft's rules, its
transcription, and the payload its rejection must carry when the probe
names one. A graph-formation probe has no transcription: section A of
`lake exe runs` judges it from its directory. -/
structure Probe where
  id : String
  kind : ProbeKind
  rule : Option String := none
  payload : Option (List String) := none
  program : Option Program := none
  inManifest : Bool := true

/-- Whether the model gives a probe's expected verdict. -/
def Probe.agrees (pr : Probe) : Bool :=
  match pr.program with
  | none => true
  | some p =>
    match runProbe p with
    | .accept => pr.kind == .accept
    | .reject r => pr.kind == .reject && pr.rule == some r.rule && pr.payload.all (· == r.payload)
    | .input _ => false
    | .unfinished => false

/-! ## Building transcriptions -/

def here (n : String) : Path := ⟨.here, [n]⟩
def pkgP (cs : List String) : Path := ⟨.pkg, cs⟩
def stdP (cs : List String) : Path := ⟨.std, cs⟩
def prim (n : String) : TyRef := [.head n 0]
def boxOf (t : TyRef) : TyRef := .head "Box" 1 :: t

def row (path : List String) (deps : List Path) : Row :=
  { path := pkgP path, deps := deps.map (fun d => (d, (default : Site))), site := default }

def entryOf (name : String) (fn : List String) (noHeap : Bool) : EntryDecl :=
  { name, path := pkgP fn, noHeap, site := default }

def exitAlias (f : FileId) (a b : Nat) : ItemView :=
  .aliasItem { name := "ExitStatus", upper := true, path := stdP ["process", "ExitStatus"], site := ⟨f, a, b⟩ }

def exitFnAlias (f : FileId) (a b : Nat) : ItemView :=
  .aliasItem { name := "exit_status", upper := false, path := stdP ["process", "exit_status"], site := ⟨f, a, b⟩ }

def pathAlias (name : String) (upper : Bool) (target : List String) (f : FileId) (a b : Nat) : ItemView :=
  .aliasItem { name, upper, path := pkgP target, site := ⟨f, a, b⟩ }

def useAt (f : FileId) (k : UseKind) (a b : Nat) : Use := { kind := k, site := ⟨f, a, b⟩ }

def sigUse (f : FileId) (q : Path) (a b : Nat) : Use :=
  { kind := .path .typeName q, role := .signature, site := ⟨f, a, b⟩ }

def mainSig : Sig :=
  { results := [{ name := "status", ty := [.name (here "ExitStatus") 0] }], row := [.lit "pure"] }

def u8Sig : Sig := { results := [{ name := "result", ty := [.prim "u8"] }], row := [.lit "pure"] }

/-- A written primitive type, and a written type name with its arguments. -/
def tyP (kw : String) : TyW := [.prim kw]
def tyN (n : String) (args : List TyW := []) : TyW := .name (here n) args.length :: args.flatten

/-- A literal with its suffix keyword, none for the unit literal. -/
def lit (text sfx : String) (s : Site) : AtomW := .lit text (if sfx.isEmpty then [] else [.prim sfx]) s

def place (x : String) (s : Site) (steps : List PStep := []) : PlaceW := { base := x, steps, site := s }
def rd (x : String) (s : Site) (steps : List PStep := []) : AtomW := .read (place x s steps)
def mv (x : String) (s : Site) (steps : List PStep := []) : AtomW := .move (place x s steps)

def callW (q : Path) (s : Site) (args : List (String × AtomW) := []) (targs : List TyW := [])
    (member : Option String := none) : CallW :=
  { callee := q, member, targs, args, site := s }

def stmt (k : StmtKind) (s : Site) (scope : List Nat := []) : StmtW := { scope, kind := k, site := s }

/-- `return exit_status(code: c_u8);`, the callee spelled `q`. -/
def exitWith (c : String) (s : Site) (scope : List Nat := []) (q : Path := here "exit_status") : StmtW :=
  stmt (.ret [.call (callW q s [("code", lit c "u8" s)])]) s scope

/-- `return std::process::exit_status(code: c_u8);`. -/
def stdExitWith (c : String) (s : Site) (scope : List Nat := []) : StmtW :=
  exitWith c s scope (stdP ["process", "exit_status"])

/-- `return exit_status(code: x);`, the binder `x` read at `xs`. -/
def exitWithBinder (x : String) (s xs : Site) (scope : List Nat := []) : StmtW :=
  stmt (.ret [.call (callW (here "exit_status") s [("code", rd x xs)])]) s scope

/-- `return a;`. -/
def retAtom (a : AtomW) (s : Site) (scope : List Nat := []) : StmtW := stmt (.ret [.atom a]) s scope

/-- `let x = c;`. -/
def letCall (x : String) (c : CallW) (s : Site) (scope : List Nat := []) : StmtW := stmt (.letE x (.call c)) s scope

/-- `return E::v();`, the construction of a nullary variant of the enum `e`. -/
def retVariant (e v : String) (c s : Site) (scope : List Nat := []) : StmtW :=
  stmt (.ret [.call (callW (here e) c (member := some v))]) s scope

/-- The two aliases most cases open with. -/
def caseAliases (a b : Site) : List ItemView :=
  [.aliasItem { name := "ExitStatus", upper := true, path := stdP ["process", "ExitStatus"], site := a },
   .aliasItem { name := "exit_status", upper := false, path := stdP ["process", "exit_status"], site := b }]

/-- `fn main() -> status: std::process::ExitStatus pure`. -/
def stdMainSig : Sig :=
  { results := [{ name := "status", ty := [.name (stdP ["process", "ExitStatus"]) 0] }], row := [.lit "pure"] }

def fnView (name : String) (header : Sig) (stmts : List StmtW) (s : Site) : DeclView :=
  { kind := .func, name, body := true, header, stmts, site := s }

def mainView (stmts : List StmtW) (s : Site) (header : Sig := mainSig) : DeclView := fnView "main" header stmts s


/-- Each written type the probes' signatures write, with the tokens the
probes wrote for it before the view held written types. MOD-15 compares the
rendered tokens, so its verdicts on the probes do not move. -/
def renderedForms : List (TyW × List STok) :=
  [([.prim "u8"], [.lit "u8"]), ([.prim "i32"], [.lit "i32"]), ([.prim "u64"], [.lit "u64"]),
   ([.prim "unit"], [.lit "unit"]), ([.name (here "ExitStatus") 0], [.path (here "ExitStatus")]),
   ([.name (here "Sign") 0], [.path (here "Sign")]), ([.name (here "Pair") 0], [.path (here "Pair")]),
   ([.name (here "Secret") 0], [.path (here "Secret")]),
   ([.name (pkgP ["data", "Sign"]) 0], [.path (pkgP ["data", "Sign"])])]

#guard renderedForms.all fun (t, old) => t.toks [] == old

/-- `fn f<T: copy>(x: T) -> r: T pure`, its type parameter spelled `t`. -/
def renamedSig (t : String) : Sig :=
  { generics := [{ name := t, bound := some "copy" }], params := [{ name := "x", ty := [.name (here t) 0] }],
    results := [{ name := "r", ty := [.name (here t) 0] }], row := [.lit "pure"] }

/-- `fn g<A, B>(x: X) -> r: B pure`. -/
def pairSig (x : String) : Sig :=
  { generics := [{ name := "A" }, { name := "B" }], params := [{ name := "x", ty := [.name (here x) 0] }],
    results := [{ name := "r", ty := [.name (here "B") 0] }], row := [.lit "pure"] }

-- MOD-15 renames a type parameter consistently: a declaration and a definition
-- that differ only in its name correspond, and two that use different type
-- parameters at one position do not.
#guard normalize Path.text (renamedSig "T") == normalize Path.text (renamedSig "U")
#guard normalize Path.text (pairSig "A") != normalize Path.text (pairSig "B")

/-- `alias ExitStatus = std::process::ExitStatus;` and
`public fn main() -> status: ExitStatus pure doc "Runs the program.";`. -/
def rootInterface (f : FileId) : RecordView :=
  { items := [exitAlias f 0 44,
      .decl { kind := .func, name := "main", isPublic := true, doc := true, header := mainSig, site := ⟨f, 46, 114⟩,
              clientNames := [(sigUse f (here "ExitStatus") 74 84, none)] }] }

/-- A function definition, its header at `⟨f, a, b⟩` and its body's
statements `stmts`. -/
def fnDef (name : String) (f : FileId) (a b : Nat) (stmts : List StmtW) (header : Sig := u8Sig) : DeclView :=
  { kind := .func, name, body := true, header, stmts, site := ⟨f, a, b⟩ }

def mainDef (f : FileId) (a b : Nat) (stmts : List StmtW) : DeclView := fnDef "main" f a b stmts mainSig

/-- A case's module program, the standard library fixture beside it. -/
def moduleProgram (dirs : List DirId) (files : List FileId) (g : GraphRecord)
    (records : List (FileId × RecordView)) : Program :=
  { host := { dirs := dirs ++ stdHost.dirs, files := files ++ stdHost.files }, stdRoot := stdDir,
    graphs := [([], g), (stdDir, stdGraph)], records := records ++ [(processFile, processInterface)],
    main := .graph [] }

/-- A case's source bundle, the standard library fixture beside it, with the
interfaces `std` of the other standard library modules it names. -/
def bundleProgram (file : FileId) (record : RecordView) (std : List (FileId × RecordView) := []) : Program :=
  { host := stdHost, stdRoot := stdDir, graphs := [(stdDir, stdGraph)],
    records := [(file, record), (processFile, processInterface)] ++ std, main := .bundle [file] }

def rootMod : ModId := ⟨[], []⟩
def dataMod : ModId := ⟨[], ["data"]⟩
def rootMain : FileId := ([], "main.wf")
def rootIface : FileId := ([], "module.wfm")
def graphFile : FileId := ([], "modules.wfg")
def dataIface : FileId := (["data"], "module.wfm")
def dataSign : FileId := (["data"], "sign.wf")

/-- A span of `main.wf`. -/
def mainAt (a b : Nat) : Site := ⟨rootMain, a, b⟩

/-- `fn name() -> result: u8 pure { let cell = box_new::<u8>(value: 1_u8);
return 0_u8; }` in `main.wf`, as the heap cases write it: its header at
`⟨rootMain, a, b⟩` and its first statement at `body`. -/
def boxedDef (name : String) (a b body : Nat) : DeclView :=
  let at_ (x y : Nat) : Site := mainAt (body + x) (body + y)
  fnDef name rootMain a b
    [letCall "cell" (callW (here "box_new") (at_ 11 37) [("value", lit "1" "u8" (at_ 32 36))] [tyP "u8"]) (at_ 0 38),
     retAtom (lit "0" "u8" (at_ 48 52)) (at_ 41 53)]

/-- `pkg::data: []; pkg: [deps]; entry main = pkg::main;` -/
def dataGraph (deps : List Path) : GraphRecord :=
  { rows := [row ["data"] [], row [] deps], entries := [entryOf "main" ["main"] false] }

/-- `pkg: [std::process];` and one entry naming `pkg::main`. -/
def mainGraph (entry : String) (noHeap : Bool) : GraphRecord :=
  { rows := [row [] [stdP ["process"]]], entries := [entryOf entry ["main"] noHeap] }

def signSig : Sig :=
  { params := [{ name := "value", ty := [.prim "i32"] }], results := [{ name := "result", ty := [.name (here "Sign") 0] }],
    row := [.lit "pure"] }

/-- `public enum Sign { Neg(); Zero(); Pos(); }` and its classifier's
declaration, as several cases' `data/module.wfm` write them. -/
def signItems : List ItemView :=
  [.decl { kind := .enum, name := "Sign", isPublic := true, variants := ["Neg", "Zero", "Pos"], site := ⟨dataIface, 0, 18⟩ },
   .decl { kind := .func, name := "sign_of", isPublic := true, doc := true, header := signSig, site := ⟨dataIface, 50, 139⟩,
           clientNames := [(sigUse dataIface (here "Sign") 84 88, none)] }]

/-- A span of `data/sign.wf`. -/
def signAt (a b : Nat) : Site := ⟨dataSign, a, b⟩

/-- `fn sign_of(value: i32) -> result: Sign pure { ... }` in `data/sign.wf`,
which returns `Sign::Neg()` below zero, `Sign::Zero()` at zero and
`Sign::Pos()` above. -/
def signOfDef : DeclView :=
  fnDef "sign_of" dataSign 0 45
    [stmt (.ifS (.infix "<" (rd "value" (signAt 93 98)) (lit "0" "i32" (signAt 101 106)) (signAt 93 106)) 0 1)
       (signAt 90 108),
     retVariant "Sign" "Neg" (signAt 120 131) (signAt 113 132) [0],
     stmt (.ifS (.infix "==" (rd "value" (signAt 142 147)) (lit "0" "i32" (signAt 151 156)) (signAt 142 156)) 2 3)
       (signAt 139 158),
     retVariant "Sign" "Zero" (signAt 170 182) (signAt 163 183) [2],
     retVariant "Sign" "Pos" (signAt 197 208) (signAt 190 209)]
    signSig

def signFiles : List DirId × List FileId := ([[], ["data"]], [rootMain, rootIface, graphFile, dataIface, dataSign])

/-! ## Rejections -/

-- tests/conformance/cases/mod3-neg-module-slot-collision
def slotCollision : Program :=
  moduleProgram [[], ["util"]] [rootMain, rootIface, graphFile, (["util"], "module.wfm")]
    { rows := [row ["util"] [], row [] [pkgP ["util"], stdP ["process"]]], entries := [entryOf "main" ["main"] false] }
    [(rootMain, { items := [exitAlias rootMain 0 44, exitFnAlias rootMain 45 91,
        .decl (fnDef "util" rootMain 93 125 [retAtom (lit "unit" "" (mainAt 135 139)) (mainAt 128 140)]
          { results := [{ name := "result", ty := [.prim "unit"] }], row := [.lit "pure"] }),
        .decl (mainDef rootMain 144 182 [exitWith "0" (mainAt 185 216)])] }),
     (rootIface, rootInterface rootIface), ((["util"], "module.wfm"), {})]

def slotCollisionProbe : Probe :=
  { id := "mod3-neg-module-slot-collision", kind := .reject, rule := some "MOD-3", program := some slotCollision }

#guard slotCollisionProbe.agrees

-- tests/conformance/cases/mod4-neg-alias-after-item
def aliasAfterItem : Program :=
  moduleProgram signFiles.1 signFiles.2 (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := signItems }), (dataSign, { items := [.decl signOfDef] }),
     (rootMain, { items := [exitAlias rootMain 0 44, exitFnAlias rootMain 45 91,
        .decl (mainDef rootMain 93 131 [exitWith "0" (mainAt 134 165)]),
        pathAlias "data" false ["data"] rootMain 169 192] }),
     (rootIface, rootInterface rootIface)]

def aliasAfterItemProbe : Probe :=
  { id := "mod4-neg-alias-after-item", kind := .reject, rule := some "MOD-12", payload := some ["main"],
    program := some aliasAfterItem }

#guard aliasAfterItemProbe.agrees

-- tests/conformance/cases/mod4-neg-alias-case-mismatch
def caseMismatch : Program :=
  moduleProgram signFiles.1 signFiles.2 (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := signItems }), (dataSign, { items := [.decl signOfDef] }),
     (rootMain, { items := [exitAlias rootMain 0 44, exitFnAlias rootMain 45 91,
        pathAlias "sign" false ["data", "Sign"] rootMain 92 121,
        .decl (mainDef rootMain 123 161 [exitWith "0" (mainAt 164 195)])] }),
     (rootIface, rootInterface rootIface)]

def caseMismatchProbe : Probe :=
  { id := "mod4-neg-alias-case-mismatch", kind := .reject, rule := some "MOD-4", program := some caseMismatch }

#guard caseMismatchProbe.agrees

-- tests/conformance/cases/mod5-neg-missing-edge
def missingEdge : Program :=
  moduleProgram [[], ["data"], ["report"]] (signFiles.2 ++ [(["report"], "module.wfm")])
    { rows := [row ["data"] [], row ["report"] [pkgP ["data"]], row [] [pkgP ["report"], stdP ["process"]]],
      entries := [entryOf "main" ["main"] false] }
    [(dataIface, { items := signItems }), (dataSign, { items := [.decl signOfDef] }),
     (rootMain, { items := [exitAlias rootMain 0 44, exitFnAlias rootMain 45 91,
        .decl (mainDef rootMain 93 131
          [letCall "sign" (callW (pkgP ["data", "sign_of"]) (mainAt 145 177) [("value", lit "1" "i32" (mainAt 171 176))])
             (mainAt 134 178),
           exitWith "0" (mainAt 181 212)])],
                  uses := [useAt rootMain (.path .callable (pkgP ["data", "sign_of"])) 145 163] }),
     (rootIface, rootInterface rootIface), ((["report"], "module.wfm"), {})]

def missingEdgeProbe : Probe :=
  { id := "mod5-neg-missing-edge", kind := .reject, rule := some "MOD-5", program := some missingEdge }

#guard missingEdgeProbe.agrees

/-- `public struct Pair { public left: u8; right: u8; }` and its two
functions, as `data/module.wfm` of the pair cases declares them. -/
def pairItems (makePublic : Bool) : List ItemView :=
  let pairUse (a b : Nat) : Use := sigUse dataIface (here "Pair") a b
  [.decl { kind := .struct, name := "Pair", isPublic := true, site := ⟨dataIface, 0, 20⟩,
           fields := [{ name := "left", isPublic := true, ty := [.prim "u8"], site := ⟨dataIface, 23, 39⟩ },
                      { name := "right", ty := [.prim "u8"], site := ⟨dataIface, 42, 52⟩ }] },
   .decl { kind := .func, name := "make", isPublic := makePublic, doc := true, site := ⟨dataIface, 56, 178⟩,
           header := { params := [{ name := "left", ty := [.prim "u8"] }, { name := "right", ty := [.prim "u8"] }],
                       results := [{ name := "pair", ty := [.name (here "Pair") 0] }], row := [.lit "pure"] },
           clientNames := [(pairUse 94 98, none)] },
   .decl { kind := .func, name := "right_of", isPublic := true, doc := true, site := ⟨dataIface, 180, 265⟩,
           header := { params := [{ name := "pair", ty := [.name (here "Pair") 0] }],
                       results := [{ name := "right", ty := [.prim "u8"] }], row := [.lit "pure"] },
           clientNames := [(pairUse 198 202, none)] }]

def pairFile : FileId := (["data"], "pair.wf")

/-- `data/pair.wf`: the two definitions, which construct the pair and read
its private field in their own module. -/
def pairImpl : RecordView :=
  let at_ (a b : Nat) : Site := ⟨pairFile, a, b⟩
  { items := [
      .decl (fnDef "make" pairFile 0 49
        [stmt (.ret [.call (callW (here "Pair") (at_ 134 164)
           [("left", rd "left" (at_ 145 149)), ("right", rd "right" (at_ 158 163))])]) (at_ 127 165)]
        { params := [{ name := "left", ty := [.prim "u8"] }, { name := "right", ty := [.prim "u8"] }],
          results := [{ name := "pair", ty := [.name (here "Pair") 0] }], row := [.lit "pure"] }),
      .decl (fnDef "right_of" pairFile 169 212 [retAtom (rd "pair" (at_ 222 232) [.field "right"]) (at_ 215 233)]
        { params := [{ name := "pair", ty := [.name (here "Pair") 0] }],
          results := [{ name := "right", ty := [.prim "u8"] }], row := [.lit "pure"] })] }

def pairFiles : List FileId := [rootMain, rootIface, graphFile, dataIface, pairFile]

-- tests/conformance/cases/mod5-neg-private-field-selection
def privateFieldSelection : Program :=
  moduleProgram [[], ["data"]] pairFiles (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := pairItems true }), (pairFile, pairImpl),
     (rootMain, { items := [exitAlias rootMain 0 44, pathAlias "data" false ["data"] rootMain 45 68,
        exitFnAlias rootMain 69 115,
        .decl (mainDef rootMain 117 155
          [letCall "pair" (callW ⟨.ident "data", ["make"]⟩ (mainAt 169 204)
             [("left", lit "1" "u8" (mainAt 186 190)), ("right", lit "2" "u8" (mainAt 199 203))]) (mainAt 158 205),
           stmt (.letE "right" (.atom (rd "pair" (mainAt 220 230) [.field "right"]))) (mainAt 208 231),
           exitWithBinder "right" (mainAt 234 266) (mainAt 259 264)])],
                  uses := [useAt rootMain (.path .callable ⟨.ident "data", ["make"]⟩) 169 179] }),
     (rootIface, rootInterface rootIface)]

def privateFieldSelectionProbe : Probe :=
  { id := "mod5-neg-private-field-selection", kind := .reject, rule := some "MOD-5",
    program := some privateFieldSelection }

#guard privateFieldSelectionProbe.agrees

-- tests/conformance/cases/mod5-neg-qualified-const-in-let
def qualifiedConst : Program :=
  moduleProgram [[], ["data"]] [rootMain, rootIface, graphFile, dataIface] (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := [.decl { kind := .constDecl, name := "marker", isPublic := true, site := ⟨dataIface, 0, 33⟩ }] }),
     (rootMain, { items := [exitAlias rootMain 0 44, exitFnAlias rootMain 45 91,
        .decl (mainDef rootMain 93 131
          [stmt (.letE "other" (.atom (lit "1" "u32" (mainAt 180 185)))) (mainAt 168 186),
           exitWith "0" (mainAt 189 220)])],
                  frontiers :=[{ tokens := [.pkg, .colons, .ident "data", .colons, .ident "marker", .other], consumed := 5,
                                  site := ⟨rootMain, 147, 164⟩ }] }),
     (rootIface, rootInterface rootIface)]

def qualifiedConstProbe : Probe :=
  { id := "mod5-neg-qualified-const-in-let", kind := .reject, rule := some "MOD-13", program := some qualifiedConst }

#guard qualifiedConstProbe.agrees

-- tests/conformance/cases/mod6-neg-public-in-implementation
def publicInImplementation : Program :=
  moduleProgram [[]] [rootMain, rootIface, graphFile] (mainGraph "main" false)
    [(rootMain, { items := [exitAlias rootMain 0 44, exitFnAlias rootMain 45 91,
        .decl { fnDef "helper" rootMain 93 132 [retAtom (lit "0" "u8" (mainAt 142 146)) (mainAt 135 147)] with
                isPublic := true },
        .decl (mainDef rootMain 151 189
          [letCall "code" (callW (here "helper") (mainAt 203 211)) (mainAt 192 212),
           exitWithBinder "code" (mainAt 215 246) (mainAt 240 244)])] }),
     (rootIface, rootInterface rootIface)]

def publicInImplementationProbe : Probe :=
  { id := "mod6-neg-public-in-implementation", kind := .reject, rule := some "MOD-6",
    program := some publicInImplementation }

#guard publicInImplementationProbe.agrees

def leakSig : Sig :=
  { params := [{ name := "value", ty := [.name (here "Secret") 0] }], results := [{ name := "result", ty := [.prim "i32"] }],
    row := [.lit "pure"] }

def leakFile : FileId := (["data"], "leak.wf")

-- tests/conformance/cases/mod6-neg-private-type-in-public-signature
def privateTypeInSignature : Program :=
  moduleProgram [[], ["data"]] [rootMain, rootIface, graphFile, dataIface, leakFile]
    (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := [
        .decl { kind := .struct, name := "Secret", site := ⟨dataIface, 0, 15⟩,
                fields := [{ name := "value", ty := [.prim "i32"], site := ⟨dataIface, 18, 29⟩ }] },
        .decl { kind := .func, name := "leak", isPublic := true, doc := true, header := leakSig,
                site := ⟨dataIface, 33, 115⟩, clientNames := [(sigUse dataIface (here "Secret") 54 60, none)] }] }),
     (leakFile, { items := [.decl (fnDef "leak" leakFile 0 44
        [retAtom (rd "value" ⟨leakFile, 54, 65⟩ [.field "value"]) ⟨leakFile, 47, 66⟩] leakSig)] }),
     (rootMain, { items := [exitAlias rootMain 0 44, exitFnAlias rootMain 45 91,
        .decl (mainDef rootMain 93 131 [exitWith "0" (mainAt 134 165)])] }),
     (rootIface, rootInterface rootIface)]

def privateTypeInSignatureProbe : Probe :=
  { id := "mod6-neg-private-type-in-public-signature", kind := .reject, rule := some "MOD-14",
    program := some privateTypeInSignature }

#guard privateTypeInSignatureProbe.agrees

-- tests/conformance/cases/mod7-neg-interface-body
def interfaceBody : Program :=
  moduleProgram [[]] [rootIface, graphFile] (mainGraph "main" false)
    [(rootIface, { items := [exitAlias rootIface 0 44, exitFnAlias rootIface 45 91,
        .decl { kind := .func, name := "main", isPublic := true, body := true, header := mainSig,
                site := ⟨rootIface, 93, 138⟩, stmts := [exitWith "0" ⟨rootIface, 141, 172⟩],
                clientNames := [(sigUse rootIface (here "ExitStatus") 121 131, none)] }] })]

def interfaceBodyProbe : Probe :=
  { id := "mod7-neg-interface-body", kind := .reject, rule := some "MOD-7", program := some interfaceBody }

#guard interfaceBodyProbe.agrees

-- tests/conformance/cases/mod7-neg-definition-differs
def definitionDiffers : Program :=
  moduleProgram signFiles.1 signFiles.2 (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := signItems }),
     (dataSign, { items := [.decl (fnDef "sign_of" dataSign 0 54
        [stmt (.ifS (.infix "<" (rd "value" (signAt 152 157)) (lit "0" "i32" (signAt 160 165)) (signAt 152 165)) 0 1)
           (signAt 149 167),
         retVariant "Sign" "Neg" (signAt 179 190) (signAt 172 191) [0],
         retVariant "Sign" "Pos" (signAt 205 216) (signAt 198 217)]
        { signSig with clauses := [.requires [.binder "value", .lit "!=", .lit "0_i32"]] })] }),
     (rootMain, { items := [exitAlias rootMain 0 44, exitFnAlias rootMain 45 91,
        .decl (mainDef rootMain 93 131 [exitWith "0" (mainAt 134 165)])] }),
     (rootIface, rootInterface rootIface)]

def definitionDiffersProbe : Probe :=
  { id := "mod7-neg-definition-differs", kind := .reject, rule := some "MOD-15",
    payload := some ["the number of contract clauses"], program := some definitionDiffers }

#guard definitionDiffersProbe.agrees

def laterSig : Sig :=
  { params := [{ name := "value", ty := [.prim "i32"] }], results := [{ name := "result", ty := [.prim "i32"] }],
    row := [.lit "pure"] }

/-- `Sign`, `sign_of` and the pending `later`, as both mod8 cases'
`data/module.wfm` declare them. -/
def pendingItems : List ItemView :=
  signItems ++
    [.decl { kind := .func, name := "later", isPublic := true, doc := true, header := laterSig,
             site := ⟨dataIface, 141, 216⟩ }]

-- tests/conformance/cases/mod8-neg-pending-declaration-blocks-composition
def pendingBlocks : Program :=
  moduleProgram signFiles.1 signFiles.2 (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := pendingItems }), (dataSign, { items := [.decl signOfDef] }),
     (rootMain, { items := [exitAlias rootMain 0 44, exitFnAlias rootMain 45 91,
        .decl (mainDef rootMain 93 131
          [letCall "value" (callW (pkgP ["data", "later"]) (mainAt 146 176) [("value", lit "1" "i32" (mainAt 170 175))])
             (mainAt 134 177),
           exitWith "0" (mainAt 180 211)])],
                  uses := [useAt rootMain (.path .callable (pkgP ["data", "later"])) 146 161] }),
     (rootIface, rootInterface rootIface)]

def pendingBlocksProbe : Probe :=
  { id := "mod8-neg-pending-declaration-blocks-composition", kind := .reject, rule := some "MOD-8",
    program := some pendingBlocks }

#guard pendingBlocksProbe.agrees

-- tests/conformance/cases/mod9-neg-private-entry
def privateEntry : Program :=
  moduleProgram [[]] [rootMain, rootIface, graphFile] (mainGraph "main" false)
    [(rootMain, { items := [exitAlias rootMain 0 44, exitFnAlias rootMain 45 91,
        .decl (mainDef rootMain 93 131 [exitWith "0" (mainAt 134 165)])] }),
     (rootIface, {})]

def privateEntryProbe : Probe :=
  { id := "mod9-neg-private-entry", kind := .reject, rule := some "MOD-9", program := some privateEntry }

#guard privateEntryProbe.agrees

-- tests/conformance/cases/mod9-neg-heap-declaration-in-module
def heapInModule : Program :=
  moduleProgram [[]] [rootMain, rootIface, graphFile] (mainGraph "main" false)
    [(rootMain, { items := [.heap ⟨rootMain, 0, 16⟩, exitAlias rootMain 18 62, exitFnAlias rootMain 63 109,
        .decl (mainDef rootMain 111 149 [exitWith "0" (mainAt 152 183)])] }),
     (rootIface, rootInterface rootIface)]

def heapInModuleProbe : Probe :=
  { id := "mod9-neg-heap-declaration-in-module", kind := .reject, rule := some "PROG-4", program := some heapInModule }

#guard heapInModuleProbe.agrees

def namesBoxFile : FileId := ([], "stor8-neg-no-heap-names-box.wf")

-- tests/conformance/cases/stor8-neg-no-heap-names-box.wf
def namesBox : Program :=
  bundleProgram namesBoxFile
    { items := [.heap ⟨namesBoxFile, 0, 16⟩, exitAlias namesBoxFile 18 62, exitFnAlias namesBoxFile 63 109,
        .decl { kind := .struct, name := "Cell", site := ⟨namesBoxFile, 111, 124⟩,
                fields := [{ name := "content", ty := tyN "Box" [tyP "u64"], site := ⟨namesBoxFile, 127, 145⟩ }] },
        .decl (mainDef namesBoxFile 149 187 [exitWith "0" ⟨namesBoxFile, 377, 408⟩])] }

def namesBoxProbe : Probe :=
  { id := "stor8-neg-no-heap-names-box", kind := .reject, rule := some "PROG-5", program := some namesBox }

#guard namesBoxProbe.agrees

def callsRowFile : FileId := ([], "stor8-neg-no-heap-calls-allocating-row.wf")

-- tests/conformance/cases/stor8-neg-no-heap-calls-allocating-row.wf
def callsRow : Program :=
  bundleProgram callsRowFile
    { items := [.heap ⟨callsRowFile, 0, 16⟩, exitAlias callsRowFile 18 62, exitFnAlias callsRowFile 63 109,
        .decl (mainDef callsRowFile 111 149
          [letCall "b" (callW (here "box_slots_new") ⟨callsRowFile, 338, 375⟩
             [("capacity", lit "4" "u64" ⟨callsRowFile, 369, 374⟩)] [tyP "u64"]) ⟨callsRowFile, 330, 376⟩,
           stmt (.letE "n" (.atom (rd "b" ⟨callsRowFile, 387, 398⟩ [.field "inner", .field "len"])))
             ⟨callsRowFile, 379, 399⟩,
           stmt (.ifS (.infix "==" (rd "n" ⟨callsRowFile, 405, 406⟩) (lit "0" "u64" ⟨callsRowFile, 410, 415⟩)
             ⟨callsRowFile, 405, 415⟩) 0 1) ⟨callsRowFile, 402, 417⟩,
           exitWith "1" ⟨callsRowFile, 433, 464⟩ [1],
           exitWith "0" ⟨callsRowFile, 471, 502⟩])] }

def callsRowProbe : Probe :=
  { id := "stor8-neg-no-heap-calls-allocating-row", kind := .reject, rule := some "PROG-5", program := some callsRow }

#guard callsRowProbe.agrees

-- tests/conformance/cases/stor8-neg-entry-closure-allocates
def closureAllocates : Program :=
  moduleProgram [[]] [rootMain, rootIface, graphFile] (mainGraph "small" true)
    [(rootMain, { items := [exitAlias rootMain 0 44, exitFnAlias rootMain 45 91,
        .decl (boxedDef "boxed" 93 124 127),
        .decl (mainDef rootMain 184 222
          [letCall "code" (callW (here "boxed") (mainAt 236 243)) (mainAt 225 244),
           exitWithBinder "code" (mainAt 247 278) (mainAt 272 276)])] }),
     (rootIface, rootInterface rootIface)]

def closureAllocatesProbe : Probe :=
  { id := "stor8-neg-entry-closure-allocates", kind := .reject, rule := some "MOD-17",
    payload := some ["main", "boxed"], program := some closureAllocates }

#guard closureAllocatesProbe.agrees

/-- The layout probe and its deeper variant bind `None<payload>()` in `wipe`. -/
def wipeDef (payload : TyW) : DeclView :=
  fnDef "wipe" rootMain 93 123
    [letCall "empty" { callW (here "None") (mainAt 291 306) with bare := [payload] } (mainAt 279 307),
     retAtom (lit "0" "u8" (mainAt 317 321)) (mainAt 310 322)]

def wipeProgram (wipe : DeclView) : Program :=
  moduleProgram [[]] [rootMain, rootIface, graphFile] (mainGraph "small" true)
    [(rootMain, { items := [exitAlias rootMain 0 44, exitFnAlias rootMain 45 91,
        .decl wipe,
        .decl (mainDef rootMain 326 364
          [letCall "code" (callW (here "wipe") (mainAt 378 384)) (mainAt 367 385),
           exitWithBinder "code" (mainAt 388 419) (mainAt 413 417)])] }),
     (rootIface, rootInterface rootIface)]

-- tests/conformance/cases/stor8-neg-entry-closure-holds-heap-layout
def holdsHeapLayout : Program := wipeProgram (wipeDef (tyN "Box" [tyP "u8"]))

def holdsHeapLayoutProbe : Probe :=
  { id := "stor8-neg-entry-closure-holds-heap-layout", kind := .reject, rule := some "MOD-17",
    payload := some ["main", "wipe"], program := some holdsHeapLayout }

#guard holdsHeapLayoutProbe.agrees

def nSig : Sig :=
  { params := [{ name := "n", ty := [.prim "u8"] }], results := [{ name := "result", ty := [.prim "u8"] }],
    row := [.lit "pure"] }

-- tests/conformance/cases/stor8-neg-recursive-allocating-component
def recursiveComponent : Program :=
  moduleProgram [[]] [rootMain, rootIface, graphFile] (mainGraph "small" true)
    [(rootMain, { items := [exitAlias rootMain 0 44, exitFnAlias rootMain 45 91,
        .decl (fnDef "ping" rootMain 93 128
          [letCall "cell" (callW (here "box_new") (mainAt 323 346) [("value", rd "n" (mainAt 344 345))] [tyP "u8"])
             (mainAt 312 347),
           stmt (.letE "done" (.infix "==" (rd "n" (mainAt 361 362)) (lit "0" "u8" (mainAt 366 370)) (mainAt 361 370)))
             (mainAt 350 371),
           stmt (.ifS (.atom (rd "done" (mainAt 377 381))) 0 1) (mainAt 374 383),
           retAtom (lit "0" "u8" (mainAt 395 399)) (mainAt 388 400) [0],
           stmt (.letE "next" (.infix "-" (rd "n" (mainAt 418 419)) (lit "1" "u8" (mainAt 422 426)) (mainAt 418 426)))
             (mainAt 407 427),
           letCall "back" (callW (here "pong") (mainAt 441 454) [("n", rd "next" (mainAt 449 453))]) (mainAt 430 455),
           retAtom (rd "back" (mainAt 465 469)) (mainAt 458 470)]
          nSig),
        .decl (fnDef "pong" rootMain 474 509
          [letCall "back" (callW (here "ping") (mainAt 523 533) [("n", rd "n" (mainAt 531 532))]) (mainAt 512 534),
           retAtom (rd "back" (mainAt 544 548)) (mainAt 537 549)]
          nSig),
        .decl (mainDef rootMain 553 591
          [letCall "code" (callW (here "ping") (mainAt 605 618) [("n", lit "3" "u8" (mainAt 613 617))]) (mainAt 594 619),
           exitWithBinder "code" (mainAt 622 653) (mainAt 647 651)])] }),
     (rootIface, rootInterface rootIface)]

def recursiveComponentProbe : Probe :=
  { id := "stor8-neg-recursive-allocating-component", kind := .reject, rule := some "MOD-17",
    payload := some ["main", "ping"], program := some recursiveComponent }

#guard recursiveComponentProbe.agrees

/-- The function-kind formal `fn work() -> result: u8 pure` of `runDef`. -/
def workFormal : Generic :=
  { name := "work", kind := "fn",
    fnSig := some { results := [{ name := "result", ty := [.prim "u8"] }], row := [.lit "pure"] } }

/-- `fn name<fn work() -> result: u8 pure>() -> result: u8 pure { body }`:
`run`, which calls its function-kind formal, or `keep`, which does not. -/
def runDef (name : String) (a b : Nat) (body : List StmtW) : DeclView :=
  { fnDef name rootMain a b body with
    generic := true,
    header := { u8Sig with generics := [workFormal] } }

-- tests/conformance/cases/stor8-neg-called-allocating-actual
def calledActual : Program :=
  moduleProgram [[]] [rootMain, rootIface, graphFile] (mainGraph "small" true)
    [(rootMain, { items := [exitAlias rootMain 0 44, exitFnAlias rootMain 45 91,
        .decl (boxedDef "allocate" 93 127 130),
        .decl (runDef "run" 187 246
          [letCall "code" (callW (here "work") (mainAt 415 421)) (mainAt 404 422),
           retAtom (rd "code" (mainAt 432 436)) (mainAt 425 437)]),
        .decl (mainDef rootMain 441 479
          [letCall "code" (callW (here "run") (mainAt 493 513) [] [[.fnArg (here "allocate") 0]]) (mainAt 482 514),
           exitWithBinder "code" (mainAt 517 548) (mainAt 542 546)])] }),
     (rootIface, rootInterface rootIface)]

def calledActualProbe : Probe :=
  { id := "stor8-neg-called-allocating-actual", kind := .reject, rule := some "MOD-17",
    payload := some ["main", "run", "allocate"], program := some calledActual }

#guard calledActualProbe.agrees

/-! ## Accepted and run cases -/

-- tests/conformance/cases/stor8-pos-uncalled-supplied-actual
def uncalledActual : Program :=
  moduleProgram [[]] [rootMain, rootIface, graphFile] (mainGraph "small" true)
    [(rootMain, { items := [exitAlias rootMain 0 44, exitFnAlias rootMain 45 91,
        .decl (boxedDef "allocate" 93 127 130),
        .decl (runDef "keep" 187 247 [retAtom (lit "0" "u8" (mainAt 400 404)) (mainAt 393 405)]),
        .decl (mainDef rootMain 409 447
          [letCall "code" (callW (here "keep") (mainAt 461 482) [] [[.fnArg (here "allocate") 0]]) (mainAt 450 483),
           exitWithBinder "code" (mainAt 486 517) (mainAt 511 515)])] }),
     (rootIface, rootInterface rootIface)]

def uncalledActualProbe : Probe :=
  { id := "stor8-pos-uncalled-supplied-actual", kind := .accept, program := some uncalledActual }

#guard uncalledActualProbe.agrees

-- tests/conformance/cases/stor8-pos-unused-allocating-helper
def unusedHelper : Program :=
  moduleProgram [[]] [rootMain, rootIface, graphFile] (mainGraph "small" true)
    [(rootMain, { items := [exitAlias rootMain 0 44, exitFnAlias rootMain 45 91,
        .decl (boxedDef "boxed" 93 124 127),
        .decl (mainDef rootMain 184 222 [exitWith "0" (mainAt 225 256)])] }),
     (rootIface, rootInterface rootIface)]

def unusedHelperProbe : Probe :=
  { id := "stor8-pos-unused-allocating-helper", kind := .accept, program := some unusedHelper }

#guard unusedHelperProbe.agrees

def aFile : FileId := ([], "a.wf")
def bFile : FileId := ([], "b.wf")

-- tests/conformance/cases/mod3-pos-forward-visibility-across-records
def forwardVisibility : Program :=
  moduleProgram [[]] [aFile, bFile, rootIface, graphFile] (mainGraph "main" false)
    [(aFile, { items := [exitAlias aFile 0 44, exitFnAlias aFile 45 91,
        .decl (mainView
          [stmt (.letE "p" (.call (callW (here "Point") ⟨aFile, 219, 234⟩ [("x", rd "limit" ⟨aFile, 228, 233⟩)])))
             ⟨aFile, 211, 235⟩,
           stmt (.letE "code" (.call (callW (here "narrow") ⟨aFile, 249, 267⟩
             [("value", rd "p" ⟨aFile, 263, 266⟩ [.field "x"])]))) ⟨aFile, 238, 268⟩,
           stmt (.ret [.call (callW (here "exit_status") ⟨aFile, 278, 301⟩ [("code", rd "code" ⟨aFile, 296, 300⟩)])])
             ⟨aFile, 271, 302⟩] ⟨aFile, 93, 131⟩)] }),
     (bFile, { items := [
        .decl { kind := .constDecl, name := "limit", constTy := tyP "u64", cvalue := [.ident "zero"],
                site := ⟨bFile, 0, 24⟩ },
        .decl { kind := .constDecl, name := "zero", constTy := tyP "u64", cvalue := [.num 0 "u64"],
                site := ⟨bFile, 26, 50⟩ },
        .decl { kind := .struct, name := "Point", site := ⟨bFile, 52, 66⟩,
                fields := [{ name := "x", ty := tyP "u64", site := ⟨bFile, 69, 76⟩ }] },
        .decl (fnView "narrow"
          { params := [{ name := "value", ty := tyP "u64" }], results := [{ name := "result", ty := tyP "u8" }],
            row := [.lit "pure"] }
          [stmt (.ifS (.infix "==" (rd "value" ⟨bFile, 128, 133⟩) (lit "0" "u64" ⟨bFile, 137, 142⟩) ⟨bFile, 128, 142⟩)
             0 1) ⟨bFile, 125, 144⟩,
           stmt (.ret [.atom (lit "0" "u8" ⟨bFile, 156, 160⟩)]) ⟨bFile, 149, 161⟩ [0],
           stmt (.ret [.atom (lit "1" "u8" ⟨bFile, 175, 179⟩)]) ⟨bFile, 168, 180⟩] ⟨bFile, 80, 120⟩)] }),
     (rootIface, rootInterface rootIface)]

def forwardVisibilityProbe : Probe :=
  { id := "mod3-pos-forward-visibility-across-records", kind := .accept, program := some forwardVisibility }

#guard forwardVisibilityProbe.agrees

-- tests/conformance/cases/mod4-pos-aliases
def aliases : Program :=
  moduleProgram signFiles.1 signFiles.2 (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := signItems ++ [
        .decl { kind := .struct, name := "Point", isPublic := true, site := ⟨dataIface, 141, 162⟩,
                fields := [{ name := "x", isPublic := true, ty := [.prim "i32"], site := ⟨dataIface, 165, 179⟩ }] },
        .decl { kind := .constDecl, name := "origin", isPublic := true, constTy := [.prim "i32"],
                cvalue := [.num 0 "i32"], site := ⟨dataIface, 183, 216⟩ }] }),
     (dataSign, { items := [.decl signOfDef] }),
     (rootMain, { items := [exitAlias rootMain 0 44, pathAlias "Point" true ["data", "Point"] rootMain 45 76,
        pathAlias "Pos" true ["data", "Sign", "Pos"] rootMain 77 110,
        pathAlias "classify" false ["data", "sign_of"] rootMain 111 147,
        pathAlias "data" false ["data"] rootMain 148 171, exitFnAlias rootMain 172 218,
        pathAlias "origin" false ["data", "origin"] rootMain 219 252,
        .decl (mainDef rootMain 254 292
          [letCall "p" (callW (here "Point") (mainAt 441 456) [("x", lit "3" "i32" (mainAt 450 455))]) (mainAt 433 457),
           letCall "wanted" (callW (here "Pos") (mainAt 473 478)) (mainAt 460 479),
           letCall "sign" (callW (here "classify") (mainAt 493 513) [("value", rd "p" (mainAt 509 512) [.field "x"])])
             (mainAt 482 514),
           letCall "also" (callW ⟨.ident "data", ["sign_of"]⟩ (mainAt 528 556) [("value", rd "origin" (mainAt 549 555))])
             (mainAt 517 557),
           stmt (.matchS (.atom (rd "sign" (mainAt 566 570))) [
             { head := .variant "Neg" [] false, inner := 0, site := mainAt 577 587 },
             { head := .variant "Zero" [] false, inner := 1, site := mainAt 636 647 },
             { head := .variant "Pos" [] false, inner := 2, site := mainAt 696 706 }]) (mainAt 560 572),
           exitWith "1" (mainAt 594 625) [0],
           exitWith "2" (mainAt 654 685) [1],
           exitWith "0" (mainAt 719 750)])],
                  uses := [useAt rootMain (.path .callable ⟨.ident "data", ["sign_of"]⟩) 528 540] }),
     (rootIface, rootInterface rootIface)]

def aliasesProbe : Probe := { id := "mod4-pos-aliases", kind := .accept, program := some aliases }

#guard aliasesProbe.agrees

def headerAfterHeapFile : FileId := ([], "mod4-pos-alias-header-after-heap-declaration.wf")

-- tests/conformance/cases/mod4-pos-alias-header-after-heap-declaration.wf
def headerAfterHeap : Program :=
  bundleProgram headerAfterHeapFile
    { items := [.heap ⟨headerAfterHeapFile, 0, 16⟩, exitAlias headerAfterHeapFile 18 62,
        exitFnAlias headerAfterHeapFile 63 109,
        .decl (mainDef headerAfterHeapFile 111 149 [exitWith "4" ⟨headerAfterHeapFile, 238, 269⟩])] }

def headerAfterHeapProbe : Probe :=
  { id := "mod4-pos-alias-header-after-heap-declaration", kind := .accept, program := some headerAfterHeap }

#guard headerAfterHeapProbe.agrees

/-- `mod5-pos-private-fields-stay-inside-their-module`, with `make` public
or, for the second locality pair, private. -/
def privateFieldsInsideWith (makePublic : Bool) : Program :=
  moduleProgram [[], ["data"]] pairFiles (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := pairItems makePublic }), (pairFile, pairImpl),
     (rootMain, { items := [exitAlias rootMain 0 44, pathAlias "data" false ["data"] rootMain 45 68,
        exitFnAlias rootMain 69 115,
        .decl (mainDef rootMain 117 155
          [letCall "pair" (callW ⟨.ident "data", ["make"]⟩ (mainAt 287 322)
             [("left", lit "1" "u8" (mainAt 304 308)), ("right", lit "2" "u8" (mainAt 317 321))]) (mainAt 276 323),
           stmt (.letE "left" (.atom (rd "pair" (mainAt 337 346) [.field "left"]))) (mainAt 326 347),
           letCall "right" (callW ⟨.ident "data", ["right_of"]⟩ (mainAt 362 388) [("pair", rd "pair" (mainAt 383 387))])
             (mainAt 350 389),
           stmt (.ifS (.infix "==" (rd "left" (mainAt 395 399)) (lit "1" "u8" (mainAt 403 407)) (mainAt 395 407)) 0 1)
             (mainAt 392 409),
           exitWith "1" (mainAt 425 456) [1],
           stmt (.ifS (.infix "==" (rd "right" (mainAt 466 471)) (lit "2" "u8" (mainAt 475 479)) (mainAt 466 479)) 2 3)
             (mainAt 463 481),
           exitWith "2" (mainAt 497 528) [3],
           exitWith "0" (mainAt 535 566)])],
                  uses := [useAt rootMain (.path .callable ⟨.ident "data", ["make"]⟩) 287 296,
                           useAt rootMain (.path .callable ⟨.ident "data", ["right_of"]⟩) 362 375] }),
     (rootIface, rootInterface rootIface)]

-- tests/conformance/cases/mod5-pos-private-fields-stay-inside-their-module
def privateFieldsInside : Program := privateFieldsInsideWith true

def privateFieldsInsideProbe : Probe :=
  { id := "mod5-pos-private-fields-stay-inside-their-module", kind := .accept, program := some privateFieldsInside }

#guard privateFieldsInsideProbe.agrees

-- tests/conformance/cases/mod7-pos-spelling-and-define-sharing-may-differ
def defineSharing : Program :=
  moduleProgram signFiles.1 signFiles.2 (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := signItems ++ [
        .decl { kind := .func, name := "bounded", isPublic := true, doc := true, site := ⟨dataIface, 141, 213⟩,
                header := { params := [{ name := "value", ty := [.prim "u64"] }],
                            results := [{ name := "result", ty := [.name (pkgP ["data", "Sign"]) 0] }],
                            row := [.lit "pure"],
                            clauses := [.define "limit" [.lit "10_u64"],
                                        .requires [.binder "value", .lit "<", .binder "limit"]] },
                clientNames := [(sigUse dataIface (pkgP ["data", "Sign"]) 175 190, none)] }],
                   uses := [sigUse dataIface (pkgP ["data", "Sign"]) 175 190] }),
     (dataSign, { items := [.decl signOfDef,
        .decl (fnDef "bounded" dataSign 213 267
          [stmt (.ifS (.infix "==" (rd "value" (signAt 405 410)) (lit "0" "u64" (signAt 414 419)) (signAt 405 419)) 0 1)
             (signAt 402 421),
           retVariant "Sign" "Zero" (signAt 433 445) (signAt 426 446) [0],
           retVariant "Sign" "Pos" (signAt 460 471) (signAt 453 472)]
          { params := [{ name := "value", ty := [.prim "u64"] }], results := [{ name := "result", ty := [.name (here "Sign") 0] }],
            row := [.lit "pure"], clauses := [.requires [.binder "value", .lit "<", .lit "10_u64"]] })] }),
     (rootMain, { items := [exitAlias rootMain 0 44, exitFnAlias rootMain 45 91,
        .decl (mainDef rootMain 93 131
          [letCall "sign" (callW (pkgP ["data", "bounded"]) (mainAt 145 177) [("value", lit "3" "u64" (mainAt 171 176))])
             (mainAt 134 178),
           exitWith "0" (mainAt 181 212)])],
                  uses := [useAt rootMain (.path .callable (pkgP ["data", "bounded"])) 145 163] }),
     (rootIface, rootInterface rootIface)]

def defineSharingProbe : Probe :=
  { id := "mod7-pos-spelling-and-define-sharing-may-differ", kind := .accept, program := some defineSharing }

#guard defineSharingProbe.agrees

-- tests/conformance/cases/mod8-pos-pending-declaration-checks
def pendingChecks : Program :=
  moduleProgram signFiles.1 signFiles.2 { rows := [row ["data"] [], row [] [pkgP ["data"]]] }
    [(dataIface, { items := pendingItems }), (dataSign, { items := [.decl signOfDef] }),
     (rootMain, { items := [.decl (fnDef "caller" rootMain 0 33
          [letCall "value" (callW (pkgP ["data", "later"]) (mainAt 48 78) [("value", lit "1" "i32" (mainAt 72 77))])
             (mainAt 36 79),
           retAtom (rd "value" (mainAt 89 94)) (mainAt 82 95)]
          { results := [{ name := "result", ty := [.prim "i32"] }], row := [.lit "pure"] })],
                  uses := [useAt rootMain (.path .callable (pkgP ["data", "later"])) 48 63] }),
     (rootIface, {})]

def pendingChecksProbe : Probe :=
  { id := "mod8-pos-pending-declaration-checks", kind := .accept, program := some pendingChecks }

#guard pendingChecksProbe.agrees

def noHeapFile : FileId := ([], "stor8-pos-no-heap-program.wf")

/-- A span of the no-heap program's record. -/
def noHeapAt (a b : Nat) : Site := ⟨noHeapFile, a, b⟩

-- tests/conformance/cases/stor8-pos-no-heap-program.wf
def noHeapProgram : Program :=
  bundleProgram noHeapFile
    { items := [.heap ⟨noHeapFile, 0, 16⟩, exitAlias noHeapFile 18 62, exitFnAlias noHeapFile 63 109,
        .decl (mainView
          [stmt (.letE "r" (.call (callW (here "slots_new") (noHeapAt 369 390) [] [tyP "u64", [.const { left := .num 4 }]])))
             (noHeapAt 361 391),
           stmt (.call (callW (here "place_back") (noHeapAt 394 430)
             [("window", .borrow (place "r" (noHeapAt 413 415))), ("value", lit "3" "u64" (noHeapAt 424 429))])) (noHeapAt 394 431),
           stmt (.letE "seen" (.atom (rd "r" (noHeapAt 445 453) [.index (.lit 0)]))) (noHeapAt 434 454),
           stmt (.ifS (.infix "==" (rd "seen" (noHeapAt 460 464)) (lit "3" "u64" (noHeapAt 468 473)) (noHeapAt 460 473)) 0 1)
             (noHeapAt 457 475),
           exitWith "1" (noHeapAt 491 522) [1],
           exitWith "0" (noHeapAt 529 560)] (noHeapAt 111 149))] }

def noHeapProgramProbe : Probe :=
  { id := "stor8-pos-no-heap-program", kind := .accept, program := some noHeapProgram }

#guard noHeapProgramProbe.agrees

/-! ## A constructed probe: heap use through a type argument

No manifest case has a no-heap entry whose heap use comes only from a type
argument. Here `main` calls `hold::<Box<u8>>()`, whose body binds
`None<T>()`, a value of `Option<T>`; no value of `main` holds a `Box`, and
the concrete type `Option<Box<u8>>` of `hold`'s instance does. -/

def typeArgument : Program :=
  moduleProgram [[]] [rootMain, rootIface, graphFile] (mainGraph "small" true)
    [(rootMain, { items := [exitAlias rootMain 0 44, exitFnAlias rootMain 45 91,
        .decl { fnDef "hold" rootMain 93 130
                  [letCall "empty" { callW (here "None") (mainAt 145 155) with bare := [tyN "T"] } (mainAt 133 156),
                   retAtom (lit "0" "u8" (mainAt 166 170)) (mainAt 159 171)] with
                generic := true, header := { u8Sig with generics := [{ name := "T" }] } },
        .decl (mainDef rootMain 180 220
          [letCall "code" (callW (here "hold") (mainAt 234 251) [] [tyN "Box" [tyP "u8"]]) (mainAt 223 252),
           exitWithBinder "code" (mainAt 255 286) (mainAt 280 284)])] }),
     (rootIface, rootInterface rootIface)]

def typeArgumentProbe : Probe :=
  { id := "constructed: a no-heap entry's heap use through a type argument", kind := .reject,
    rule := some "MOD-17", payload := some ["main", "hold"], program := some typeArgument, inManifest := false }

#guard typeArgumentProbe.agrees

-- The probes whose entries state the no-heap requirement: each walk their
-- conditions read ends within the probes' fuel.
#guard [closureAllocates, holdsHeapLayout, recursiveComponent, calledActual, uncalledActual, unusedHelper,
    typeArgument].all fun p =>
      let typed := p.typed fixtureParams l3Fixture
      closureEnds fixtureParams probeFuel typed (.decl rootMod "main") &&
        !(namedEntries typed).isEmpty && (namedEntries typed).all
        (entryWalksEnd fixtureParams probeFuel (perFunction (Kernel.chapter6InstanceCheck fixtureParams l3Fixture))
          typed)

/-! ## What chapter 6 derives from the probes' statements

No probe writes the calls, types, written types or field owners typing
gives: `Program.typed` derives them from each probe's declarations and
statements. These guards check what it derives of `namesBox`,
`noHeapProgram` and `forwardVisibility` against what their cases write: a
field's written type, the calls each function writes in written order, types
of values each function evaluates or binds, a nominal named by its identity,
and the struct whose field `main` selects or constructs. -/

def derivedDecl (p : Program) (f : FileId) (name : String) : Option DeclView :=
  ((p.typed fixtureParams l3Fixture).view f).decls.find? (·.name == name)

def derivedCalls (p : Program) (f : FileId) (name : String) : List Callee :=
  ((derivedDecl p f name).map fun d => d.calls.map (·.callee)).getD []

def derivedTypes (p : Program) (f : FileId) (name : String) : List TyRef :=
  ((derivedDecl p f name).map (·.types)).getD []

def derivedWritten (p : Program) (f : FileId) (name : String) : List TyRef :=
  ((derivedDecl p f name).map fun d => d.written.map (·.1)).getD []

def exitStatusRef : TyRef := prim "std::process::ExitStatus"

#guard (derivedWritten namesBox namesBoxFile "Cell").contains (boxOf (prim "u64"))
#guard derivedCalls noHeapProgram noHeapFile "main" ==
  [.op .construction [.head "Slots" 2, .param 0, .param 1], .op .other [], .func (here "exit_status") [] [],
   .func (here "exit_status") [] []]
#guard [exitStatusRef, prim "u8"].all (derivedTypes noHeapProgram noHeapFile "main").contains
#guard (derivedWritten noHeapProgram noHeapFile "main").contains (prim "u64")
#guard derivedCalls forwardVisibility aFile "main" == [.func (here "narrow") [] [], .func (here "exit_status") [] []]
#guard [exitStatusRef, prim "u8"].all (derivedTypes forwardVisibility aFile "main").contains
#guard [prim "u64", prim "u8"].all (derivedTypes forwardVisibility bFile "narrow").contains
#guard ((forwardVisibility.typed fixtureParams l3Fixture).view aFile).uses ==
  [useAt aFile (.construct (.decl rootMod "Point") ["x"]) 219 234, useAt aFile (.field (.decl rootMod "Point") "x") 263 266]

/-! ## The standard library's graph is judged as every package's

MOD-10 judges the standard library's graph by the rules of chapter 5, as
every package's. A program that selects standard library modules has that
graph formed too: one whose rows depend on each other, or that binds a
package, is refused, after the program's own graph. Part L3's finiteness of
instances rests on it: FN-6 judges each module's own recursion, so a cycle
of modules would hide a recursion that forms ever more instances. -/

def stdBundleFile : FileId := ([], "std-rows.wf")

/-- A standard library of the modules `rows` registers, with their
dependencies, and a bundle that names `std::a::g` and `std::b::h`. -/
def stdRowsBundle (rows : List (List String × List (List String))) (bindings : List Binding := []) : Program :=
  { host := { dirs := stdDir :: rows.map (fun r => stdDir ++ r.1),
              files := (stdDir, "modules.wfg") :: rows.map (fun r => (stdDir ++ r.1, "module.wfm")) },
    stdRoot := stdDir,
    graphs := [(stdDir, { bindings, rows := rows.map fun r =>
      { path := ⟨.pkg, r.1⟩, deps := r.2.map (fun d => (Path.mk .pkg d, (default : Site))), site := default } })],
    records := [(stdBundleFile, { items := [
      .aliasItem { name := "g", upper := false, path := stdP ["a", "g"], site := ⟨stdBundleFile, 0, 20⟩ },
      .aliasItem { name := "h", upper := false, path := stdP ["b", "h"], site := ⟨stdBundleFile, 21, 41⟩ }] })],
    main := .bundle [stdBundleFile] }

def unitRule : Formed BoundUnit → Option String
  | .reject r => some r.rule
  | _ => none

def unitModulesOf : Formed BoundUnit → List ModId
  | .ok u => u.modules
  | _ => []

-- Rows that depend on each other: `pkg::a: [pkg::b]; pkg::b: [pkg::a];`.
#guard unitRule (boundUnit (stdRowsBundle [(["a"], [["b"]]), (["b"], [["a"]])])) == some "MOD-1"
-- A standard library graph that binds a package.
#guard unitRule (boundUnit (stdRowsBundle [(["a"], []), (["b"], [["a"]])]
  [{ name := "other", location := "../other", site := default }])) == some "MOD-10"
-- The same rows in order form, and both modules are selected.
#guard unitModulesOf (boundUnit (stdRowsBundle [(["a"], []), (["b"], [["a"]])])) ==
  [⟨[], []⟩, ⟨stdDir, ["a"]⟩, ⟨stdDir, ["b"]⟩]

-- Only the last row is named. Its two predecessors must be discovered
-- in reverse order and returned in registration order.
def chainBundle : Program :=
  let p := stdRowsBundle [(["base"], []), (["unused"], []), (["mid"], [["base"]]), (["end"], [["mid"]])]
  let a : AliasView := { name := "lib", upper := false, path := stdP ["end"], site := default }
  { p with records := [(stdBundleFile, { items := [.aliasItem a] })] }

#guard unitModulesOf (boundUnit chainBundle) ==
  [⟨[], []⟩, ⟨stdDir, ["base"]⟩, ⟨stdDir, ["mid"]⟩, ⟨stdDir, ["end"]⟩]

/-- A module program whose own entry names an unregistered module and whose
row lists `std::a`, over the standard library of `stdRowsBundle`. -/
def ownFirst : Program :=
  let std := stdRowsBundle [(["a"], [["b"]]), (["b"], [["a"]])]
  { std with
    host := { dirs := [] :: std.host.dirs, files := ([], "modules.wfg") :: ([], "module.wfm") :: std.host.files },
    graphs := ([], { rows := [row [] [stdP ["a"]]], entries := [entryOf "main" ["nowhere", "main"] false] }) :: std.graphs,
    records := [], main := .graph [] }

-- The program's own graph is judged before the standard library's.
#guard unitRule (boundUnit ownFirst) == some "MOD-9"

-- The root lists the library, which illegally binds its parent back to
-- the root. Checking the root's graph alone leaves both edges in deps.
private def libraryBackEdge : Program :=
  { main := .graph [], stdRoot := ["lib"], records := [], host := {},
    graphs := [([], { rows := [row [] [stdP []]] }),
      (["lib"], { bindings := [{ name := "app", location := "..", site := default }],
                  rows := [row [] [⟨.ident "app", []⟩]] })] }

#guard match graphFormation libraryBackEdge [] with
  | .ok w => w.order == [[]] && registeredIn (libraryBackEdge.graphAt []) == [[]]
  | _ => false

#guard
  let lib : ModId := ⟨["lib"], []⟩
  libraryBackEdge.deps rootMod == [lib] && libraryBackEdge.deps lib == [rootMod]

#guard unitRule (boundUnit libraryBackEdge) == some "MOD-10"

/-! ## MOD-10 selection from written declarations

Only the bundle's written items can select x. The unused row must stay
out, and the dependency of x must precede it in the bound unit. -/

namespace BundleSelection

def site : Site := ⟨stdBundleFile, 0, 20⟩
def target := stdP ["x", "f"]
def x : ModId := ⟨stdDir, ["x"]⟩
def expected : List ModId := [⟨[], []⟩, ⟨stdDir, ["base"]⟩, x]

def bundle (items : List ItemView) (child := false) (header : Sig := {}) : Program :=
  let rows := [(["base"], []), (["unused"], []), (["x"], [["base"]])] ++
    (if child then [(["x", "f"], [])] else [])
  let f : FileId := (stdDir ++ ["x"], "module.wfm")
  let decl : DeclView := { kind := .func, name := "f", isPublic := true, doc := true, header, site := ⟨f, 0, 10⟩ }
  { stdRowsBundle rows with records := [(stdBundleFile, { items }), (f, { items := [.decl decl] })] }

def body (c : CallW) : ItemView := .decl (mainView [stmt (.call c) site] site {})

def direct := bundle [body (callW target site)]
#guard resolveFn fixtureParams direct ⟨[], []⟩ stdBundleFile target == some (.decl x "f")
#guard unitModulesOf (boundUnit direct) == expected
#guard unitModulesOf (boundUnit (direct.typed fixtureParams l3Fixture)) == expected

-- The same target supplied as a record use also selects x.
#guard unitModulesOf (boundUnit { direct with records := direct.records.map fun (f, r) =>
  (f, if f == stdBundleFile then { r with uses := [{ kind := .path .callable target, site }] } else r) }) == expected

-- The function occurs only as an argument, or only in a binding.
def actual := bundle [body (callW (here "apply") site [] [[.fnArg target 0]])]
#guard unitModulesOf (boundUnit actual) == expected
#guard unitModulesOf (boundUnit (actual.typed fixtureParams l3Fixture)) == expected

/-- Only the inner actual in `apply::<fn apply::<fn std::x::f>>()` names
the library. The written path selects x, and each instance of apply calls
its own actual. -/
def nestedActual : Program :=
  let applyFn := fnView "apply" { u8Sig with generics := [workFormal] }
    [stmt (.ret [.call (callW (here "work") site)]) site] site
  let call := callW (here "apply") site [] [[.fnArg (here "apply") 1, .fnArg target 0]]
  bundle [.decl applyFn, .decl (mainView [stmt (.ret [.call call]) site] site u8Sig)] (header := u8Sig)

#guard unitModulesOf (boundUnit nestedActual) == expected
#guard unitModulesOf (boundUnit (nestedActual.typed fixtureParams l3Fixture)) == expected
#guard (closure fixtureParams probeFuel (nestedActual.typed fixtureParams l3Fixture)
    (.decl rootMod "main")).map (fun v => v.1.fn) ==
  [.decl rootMod "main", .decl rootMod "apply", .decl rootMod "apply", .decl x "f"]

def chosen : DeclView :=
  { kind := .binding, name := "Chosen", site, bindsTo := some (here "Callback", []),
    entries := [{ member := "run", fn := target, site }] }
#guard unitModulesOf (boundUnit (bundle [.decl chosen])) == expected

-- A function nested in the type of a constant read by main.
#guard unitModulesOf (boundUnit (bundle [
  .decl { kind := .constDecl, name := "k", constTy := [.name (here "Map") 1, .fnArg target 0], site },
  .decl (mainView [stmt (.ret [.atom (rd "k" site)]) site] site {})])) == expected

-- MOD-3 must see the conflicting declaration in x. The child x::f
-- occupies the whole path only when the path is used as a module alias.
def collision := bundle [body (callW target site)] true
#guard resolveFn fixtureParams collision ⟨[], []⟩ stdBundleFile target == some (.decl x "f")
#guard (mod3 collision x).map (·.rule) == ["MOD-3"]
#guard unitModulesOf (boundUnit collision) == expected
#guard unitModulesOf (boundUnit (collision.typed fixtureParams l3Fixture)) == expected
def childAlias : AliasView := { name := "child", upper := false, path := target, site }
def aliasOnly := bundle [.aliasItem childAlias] true
-- Reinterpreting the header as a call would select the parent instead.
#guard resolveFn fixtureParams aliasOnly ⟨[], []⟩ stdBundleFile target == some (.decl x "f")
#guard match aliasTarget aliasOnly ⟨[], []⟩ stdBundleFile childAlias with
  | .target (.module m) => m == ⟨stdDir, ["x", "f"]⟩
  | _ => false
#guard unitModulesOf (boundUnit aliasOnly) == [⟨[], []⟩, ⟨stdDir, ["x", "f"]⟩]

-- A module alias can be followed by more module components.
def throughAlias : Program :=
  let f : FileId := (stdDir ++ ["x", "y"], "module.wfm")
  let decl : DeclView := { kind := .func, name := "g", isPublic := true, doc := true, site := ⟨f, 0, 10⟩ }
  let items := [ItemView.aliasItem { name := "lib", upper := false, path := stdP ["x"], site },
                body (callW ⟨.ident "lib", ["y", "g"]⟩ site)]
  { stdRowsBundle [(["x"], []), (["x", "y"], [])] with
    records := [(stdBundleFile, { items }), (f, { items := [.decl decl] })] }

#guard resolveFn fixtureParams throughAlias ⟨[], []⟩ stdBundleFile ⟨.ident "lib", ["y", "g"]⟩ ==
  some (.decl ⟨stdDir, ["x", "y"]⟩ "g")
#guard unitModulesOf (boundUnit throughAlias) == [⟨[], []⟩, x, ⟨stdDir, ["x", "y"]⟩]

def viaBinding : Program :=
  let a : AliasView := { name := "lib", upper := false, path := stdP ["x"], site }
  let b := { chosen with entries := [{ member := "run", fn := ⟨.ident "lib", ["y", "g"]⟩, site }] }
  let c := body (callW (here "apply") site [] [[.name (here "Box") 1, .name (here "Chosen") 0]])
  { throughAlias with records := (stdBundleFile, { items := [.aliasItem a, .decl b, c] }) ::
    throughAlias.records.tail }

#guard unitModulesOf (boundUnit viaBinding) == [⟨[], []⟩, x, ⟨stdDir, ["x", "y"]⟩]

-- The record view admits the same spelling in different domains.
-- Resolve binding entries in the record of the binding, whose alias
-- here selects x, even when a different declaration comes first.
def bindingScope : NameScope :=
  let first : FileId := ([], "first.wf")
  let other := fnView "Chosen" {} [] ⟨first, 0, 10⟩
  let a : AliasView := { name := "run_x", upper := false, path := target, site }
  let b := { chosen with entries := [{ member := "run", fn := here "run_x", site }] }
  let p := bundle [.aliasItem a, .decl b]
  let p' := { p with
    main := .bundle [first, stdBundleFile]
    records := (first, { items := [.decl other] }) :: p.records }
  NameScope.of fixtureParams l3Fixture p' ⟨[], []⟩ first other

#guard (type6Inventory fixtureParams l3Fixture bindingScope.p bindingScope.m).isEmpty
#guard match groupTarget bindingScope none site (here "Chosen") with
  | some (.binding _ b) => b.site.file == stdBundleFile
  | _ => false
#guard match groupTarget bindingScope none site (here "Chosen") with
  | some (.binding r b) =>
    ((scopeOf bindingScope r b).map (·.f)) == some stdBundleFile
  | _ => false

-- The bundle's synthetic root has no host graph. A graph program at
-- the same directory can see the binding and the dependency below.
def otherPath : Path := ⟨.ident "other", ["x", "f"]⟩
def hostModule : ModId := ⟨["library"], ["x"]⟩
def withHostGraph (items : List ItemView) : Program :=
  let g : GraphRecord := { bindings := [{ name := "other", location := "library", site }],
                           rows := [row [] [⟨.ident "other", ["x"]⟩]] }
  let f := hostModule.interfaceFile
  let fn : DeclView := { kind := .func, name := "f", isPublic := true, doc := true, site := ⟨f, 0, 8⟩ }
  { host := { dirs := [[], ["library"], hostModule.dir],
              files := [([], "modules.wfg"), (["library"], "modules.wfg"), f] }
    stdRoot := ["library"]
    graphs := [([], g), (["library"], { rows := [row ["x"] []] })]
    records := [(stdBundleFile, { items }), (f, { items := [.decl fn] })]
    main := .bundle [stdBundleFile] }

def unbound := withHostGraph [body (callW otherPath site)]
#guard resolveFn fixtureParams { unbound with main := .graph [] } ⟨[], []⟩ stdBundleFile otherPath ==
  some (.decl hostModule "f")
#guard (resolveFn fixtureParams unbound ⟨[], []⟩ stdBundleFile otherPath).isNone
#guard unitModulesOf (boundUnit unbound) == [⟨[], []⟩]
def unboundAlias : AliasView := { name := "run", upper := false, path := otherPath, site }
def badHeader := withHostGraph [.aliasItem unboundAlias]
#guard (mod4 fixtureParams badHeader ⟨[], []⟩).map (·.rule) == ["MOD-4"]
#guard unitModulesOf (boundUnit badHeader) == [⟨[], []⟩]
def localHeader := withHostGraph [
  .aliasItem { name := "other", upper := false, path := stdP ["x"], site },
  body (callW ⟨.ident "other", ["f"]⟩ site)]
#guard (mod4 fixtureParams localHeader ⟨[], []⟩).isEmpty
#guard resolveFn fixtureParams localHeader ⟨[], []⟩ stdBundleFile ⟨.ident "other", ["f"]⟩ ==
  some (.decl hostModule "f")
#guard unitModulesOf (boundUnit localHeader) == [⟨[], []⟩, hostModule]

-- Every std prefix in the library is rejected at its own occurrence.
def atX (i : Nat) : Site := ⟨x.interfaceFile, i, i + 9⟩
def inLibrary (r : RecordView) : Program :=
  { direct with records := (x.interfaceFile, r) :: direct.records.filter (·.1 != x.interfaceFile) }

def prefixSites (p : Program) := (mod10StdPrefix p x).map (·.site)
def repeated : DeclView :=
  { chosen with
    site := atX 10
    entries := [{ member := "a", fn := target, site := atX 20 },
                { member := "b", fn := target, site := atX 30 }] }
#guard prefixSites (inLibrary { items := [.decl repeated] }) == [atX 20, atX 30]
#guard prefixSites (inLibrary {
  items := [.decl repeated]
  uses := [{ kind := .path .callable target, site := atX 5 }] }) == [atX 5, atX 20, atX 30]
#guard prefixSites (inLibrary { items := [.aliasItem { childAlias with site := atX 1 }] }) == [atX 1]

def twoCalls := inLibrary { items := [.decl (fnView "f" {}
  [stmt (.call (callW target (atX 40))) (atX 40),
   stmt (.call (callW target (atX 60))) (atX 60)] (atX 10))] }
#guard prefixSites twoCalls == [atX 40, atX 60]
#guard prefixSites (twoCalls.typed fixtureParams l3Fixture) == [atX 40, atX 60]
#guard prefixSites (inLibrary {
  items := [.decl (fnView "f" {} [stmt (.call (callW target (atX 40))) (atX 40)] (atX 10))]
  uses := [{ kind := .path .callable target, site := atX 40 }] }) == [atX 40]

def passedFn := inLibrary { items := [.decl
  { fnView "f" {} [stmt (.call (callW (here "apply") (atX 40) [] [[.fnArg target 0]])) (atX 40)] (atX 10) with
    rawArgSites := [(0, atX 45)] }] }
#guard prefixSites passedFn == [atX 45]
#guard ((passedFn.typed fixtureParams l3Fixture).view x.interfaceFile).decls.flatMap (·.calls) ==
  [{ callee := .func (here "apply") [] [.ref (.decl x "f") [] []], site := atX 40 }]
#guard prefixSites (passedFn.typed fixtureParams l3Fixture) == [atX 45]
def nestedTy := inLibrary { items := [.decl
  { kind := .constDecl, name := "k", site := atX 10,
    constTy := [.name (here "Box") 1, .name (stdP ["x", "T"]) 0],
    argumentSites := [((0, 1), { argument := atX 15 })] }] }
#guard prefixSites nestedTy == [atX 15]

-- A lowercase module component cannot stand for a variant's enum.
def missingChild : AliasView :=
  { name := "Bad", upper := true, path := stdP ["x", "missing", "Thing"], site }
def missingAlias := bundle [.aliasItem missingChild]
#guard unitModulesOf (boundUnit missingAlias) == [rootMod]
#guard (mod4 fixtureParams missingAlias rootMod).map (·.rule) == ["MOD-4"]
def signAlias : AliasView := { name := "Minus", upper := true, path := stdP ["x", "Sign", "Neg"], site }
def variantAlias : Program :=
  let p := bundle [.aliasItem signAlias]
  let sign : DeclView := { kind := .enum, name := "Sign", isPublic := true, variants := ["Neg"],
                           site := atX 10 }
  { p with records := (x.interfaceFile, { items := [.decl sign] }) :: p.records.filter (·.1 != x.interfaceFile) }
#guard unitModulesOf (boundUnit variantAlias) == expected
#guard match aliasTarget variantAlias rootMod stdBundleFile signAlias with
  | .target (.variant (.decl m "Sign") _ "Neg") => m == x
  | _ => false

-- The host's directory coordinates may start at the standard library.
-- Its root module and a bundle's own module must remain distinct.
def atLibraryRoot (r : RecordView) : Program :=
  let libX : ModId := ⟨[], ["x"]⟩
  let fn : DeclView := { kind := .func, name := "f", isPublic := true, doc := true,
                         site := ⟨libX.interfaceFile, 0, 10⟩ }
  { host := { dirs := [[], ["x"]], files := [graphFile, rootIface, libX.interfaceFile] }
    stdRoot := []
    graphs := [([], { rows := [row [] [], row ["x"] [pkgP []]] })]
    records := [(stdBundleFile, r), (rootIface, {}), (libX.interfaceFile, { items := [.decl fn] })]
    main := .bundle [stdBundleFile] }
def rootUse := atLibraryRoot { uses := [{ kind := .path .callable target, site }] }
def rootCall := atLibraryRoot { items := [body (callW target site)] }
def libraryOrder (p : Program) : List ModId := [⟨p.ownRoot, []⟩, rootMod, ⟨[], ["x"]⟩]
#guard rootUse.ownRoot != rootUse.stdRoot
#guard unitModulesOf (boundUnit rootUse) == libraryOrder rootUse
#guard unitModulesOf (boundUnit rootCall) == libraryOrder rootCall
#guard resolveFn fixtureParams rootCall ⟨rootCall.ownRoot, []⟩ stdBundleFile target ==
  some (.decl ⟨[], ["x"]⟩ "f")
#guard rootCall.recordsOf rootMod == [rootIface]
#guard (mod10StdPrefix rootUse ⟨rootUse.ownRoot, []⟩).isEmpty
#guard unitModulesOf (boundUnit (atLibraryRoot {})) == [⟨rootUse.ownRoot, []⟩]
#guard unitModulesOf (boundUnit (atLibraryRoot { items := [body (callW (pkgP ["x", "f"]) site)] })) ==
  [⟨rootUse.ownRoot, []⟩]

-- The path of an entry can have a narrower span than the entry.
-- Root zero is the binding application, followed by the entry.
def preciseEntry : DeclView :=
  { chosen with
    site := atX 10
    entries := [{ member := "run", fn := target, site := ⟨x.interfaceFile, 20, 36⟩ }]
    argumentSites := [((1, 0), { argument := atX 26 })] }
#guard prefixSites (inLibrary { items := [.decl preciseEntry] }) == [atX 26]
#guard prefixSites (inLibrary {
  items := [.decl preciseEntry]
  uses := [{ kind := .path .callable target, site := atX 26 }] }) == [atX 26]
def preciseCall : Program :=
  let enclosing : Site := ⟨x.interfaceFile, 40, 60⟩
  let c := callW target enclosing [] [[.prim "u8"]]
  inLibrary { items := [.decl
    { fnView "f" {} [stmt (.call c) enclosing] (atX 10) with
      argumentSites := [((0, 0), { argument := atX 42 })] }] }
#guard prefixSites preciseCall == [atX 42]
#guard prefixSites (preciseCall.typed fixtureParams l3Fixture) == [atX 42]

-- In `musttail std::x::f()` the call starts nine bytes before its path.
def tailPaths (head : Option Site) (uses : List Use) : Program :=
  let span := Site.mk x.interfaceFile 0 20
  let c := { callW target span with calleeSite := head }
  inLibrary { items := [.decl (fnView "f" {} [stmt (.ret [.call c]) span] span)], uses }

def tailUse : Use := { kind := .path .callable target, site := atX 9 }
#guard prefixSites (tailPaths none [tailUse]) == [atX 9]
#guard prefixSites (tailPaths (some (atX 9)) []) == [atX 9]
#guard prefixSites ((tailPaths (some (atX 9)) [tailUse]).typed fixtureParams l3Fixture) == [atX 9]
-- A different occurrence of the same path cannot supply this call's span.
#guard prefixSites (tailPaths (some (atX 9)) [{ tailUse with site := atX 30 }]) == [atX 30, atX 9]
#guard prefixSites (inLibrary {
  items := [.decl (fnView "f" {} [stmt (.call (callW target (atX 40))) (atX 40)] (atX 10))]
  uses := [tailUse] }) == [atX 9, atX 40]

-- In `fn f<interface std::x::Key>()` the path occupies [15,26).
def keyPath := stdP ["x", "Key"]
def keySite : Site := ⟨x.interfaceFile, 15, 26⟩
def keyUse : Use := { kind := .path .typeName keyPath, role := .signature, site := keySite }
def keyIntro (head : Option Site) : Generic :=
  { name := "Key", kind := "interface", group := some keyPath, groupSite := head }
def groupPaths (gs : List Generic) (uses : List Use) (stop : Nat := 29) : Program :=
  inLibrary { items := [.decl (fnView "f" { generics := gs } [] ⟨x.interfaceFile, 0, stop⟩)], uses }

#guard prefixSites (groupPaths [keyIntro none] [keyUse]) == [keySite]
#guard prefixSites (groupPaths [keyIntro (some keySite)] []) == [keySite]
#guard prefixSites (inLibrary { items := [.decl
  { fnView "f" { generics := [keyIntro none] } [] ⟨x.interfaceFile, 0, 29⟩ with
    clientNames := [(keyUse, none)] }] }) == [keySite]
#guard prefixSites ((groupPaths [keyIntro (some keySite)] [keyUse]).typed fixtureParams l3Fixture) == [keySite]
-- Two introductions in one header have distinct spans even with one explicit use.
#guard prefixSites (groupPaths [keyIntro (some keySite), keyIntro (some ⟨x.interfaceFile, 38, 49⟩)]
  [keyUse] 52) == [keySite, ⟨x.interfaceFile, 38, 49⟩]

-- `alias run = std::x::f;` has both an alias site and a path site.
#guard prefixSites (inLibrary { items := [.aliasItem
  { name := "run", upper := false, path := target, pathSite := some (atX 12),
    site := ⟨x.interfaceFile, 0, 22⟩ }] }) == [atX 12]

end BundleSelection

end Kernel.Modules.Fixtures
