import Whitefoot.ArgumentOffsets
import Whitefoot.ReadProgram.OffsetSyntax
import Whitefoot.ViewsAgree
import Fixtures.ChapterSetting
import Whitefoot.TypeProof.Storage
import Fixtures.ProgramCallables
import Fixtures.ProgramRows
import Whitefoot.ReadProgram.Calls
import Whitefoot.ReadProgram.Functions
import Fixtures.ProgramStates
import Fixtures.FirstCaseCalls
import Whitefoot.SecondCaseState

/-!
# Calls read from records (FN-2, EFF-5)

The names of the calls in the record must be the names the supplied
declarations have. Paths with and without a field in common distinguish a
rejection for overlap from a failure to resolve the paths.
-/

namespace Kernel.ReadProgram.Fixtures

def entryTargets (src : SourceProgram) : Option (List String) := do
  let b := builtOf given src
  let o := outerOf b
  let main ← b.callable? "main"
  let (_, _, d) ← Modules.definitionOf b.parts.raw main.inst.fn
  d.writtenCalls.mapM fun (_, c) => callTarget b o main.inst c

#guard entryTargets constants == some [ReadRecords.instanceName fThree]
#guard (entryTargets supplies).any fun ns =>
  ns.length == 5 && ns.eraseDups.length == 5 && ns.all fun n => (suppliedIn supplies).any (·.1 == n)

/-- The four library calls enter distinct definitions. The host call
names a declaration but enters no point of the program. -/
def callEntries : Bool := Id.run do
  let b := builtOf given supplies
  let o := outerOf b
  let prm := rowInputs b o (selectedOf b)
  let I := chapterInput b o prm
  let sp := stateParams b o prm I
  let owed := (srcCode prm sp b.source).owedCalls.map fun (_, _, info) => info.callee
  let l := pointLayout b o (fun _ => some 7)
  let some main := l.entry "main" | return false
  let targets := o.calls.filterMap fun c => prm.target c.caller c.offset
  let entries := targets.filterMap fun t => l.entry t.name
  return l.site main == some ("main", 7) && (l.supplied main).isNone &&
    targets.length == 5 && entries.eraseDups.length == 4 && targets.all fun t =>
      owed.contains t.name &&
      (declarationOf? b o I.chapterSetting some t.name).any (fun (sig, _, _) => sig.fn == t.name) &&
      match t.kind with
      | .host .. => (l.entry t.name).isNone
      | .supplied p => l.entry t.name == some p && l.supplied p == some t.name && (l.site p).isNone

#guard callEntries

/-- The constructor is identified by instance, the window row by spelling.
The first two calls construct empty windows with capacity four. The next
two append at their respective element types. A front insertion needs a
ring even when its operands individually have their declared types. -/
def storageCalls : Bool := Id.run do
  let b := builtOf given supplies
  let o := outerOf b
  let I := chapterInput b o (rowInputs b o (selectedOf b))
  let some [a, b', x, y, _] := entryTargets supplies | return false
  let empty := ChapterSettingCases.storage 0 4 0 [none, none, none, none]
  let puts (width : Nat) (n : Int) (fn : String) :=
    let v := Owned.int width false n
    let t := Ty.prelude "Slots" [.int width false] [.lit 4]
    let os := [(MT.owned t, empty), (.owned (.int width false), v)]
    let full := ChapterSettingCases.storage 1 4 0 [some v, none, none, none]
    I.rowOp fn == some "place_back" && I.rowStored "place_back" os == some ([full], Owned.unit) &&
      (I.rowStored "place_front" os).isNone
  return [a, b'].all (fun id => I.rowOp id == some id && I.rowStored id [] == some ([], empty)) &&
    puts 8 1 x && puts 64 2 y

#guard storageCalls

/-- The same call reads one field and writes the other, or reads and writes
the same field. The parameter names and caller's fields are deliberately
different. -/
def fieldCall (field : String) : SourceProgram := bundle
  ("struct Pair {\n  a: u64;\n  b: u64;\n}\n\nfn put(dst: &u64, src: &u64) -> result: unit writes(dst), reads(src) {\n  set dst^ = src^;\n  return unit;\n}\n\nfn main(p: &Pair) -> result: unit writes(p) {\n  put(dst: &p^.a, src: &p^." ++ field ++ ");\n  return unit;\n}\n")

def fieldComparison (field : String) : Option (Option Eff5Fail) := do
  let b := builtOf given (fieldCall field)
  let main ← b.callable? "main"
  let (_, _, d) ← Modules.definitionOf b.parts.raw main.inst.fn
  let (_, c) ← d.writtenCalls.head?
  let o := outerOf b
  let target ← callTarget b o main.inst c
  let callee ← (b.callable? target).bind b.boundary?
  let sc : PlaceScope := { inv := b.inv, binding := main.parameter, value := fun _ => none }
  let site ← callAt b.relationInput.cells false target callee c sc.read sc.value
  let rootTy : SRoot → Option Ty
    | .refParam x => (main.params.lookup x).bind referentOf
    | _ => none
  let st : OverlapAt Ty :=
    { tc := b.relationInput.cells, pr := fun _ => false, opened := []
      resolve := resolvePath b.relationInput rootTy (fun _ => none) (fun _ _ _ => none) }
  letI : DecidableEq Ty := Ty.decEq
  letI := b.typeSys
  return eff5Check st callee site

#guard fieldComparison "b" == some none
#guard fieldComparison "a" == some (some
  ⟨⟨true, .mk (.refParam "p") [.field "a"]⟩, ⟨false, .mk (.refParam "p") [.field "a"]⟩⟩)

open Kernel.Modules.Fixtures.Forms (inputOf mainFile libFile)

/-- Supply the two declarations these cases use from the process
interface. Each case's program text is unchanged. -/
def processBundle (text : String) : SourceProgram :=
  let dir := (libFile "process" "module.wfm").1
  let face := (include_str "../../lib/std/process/module.wfm").splitOn "\n"
  let decls := face.filter fun l => l.startsWith "public fn exit_status(" ||
    l.startsWith "public opaque nocopy struct ExitStatus "
  let selected := String.intercalate "\n}\n" decls ++ "\n"
  inputOf (.bundle [mainFile]) [[], dir.dropLast, dir]
    [(mainFile, text), ((dir.dropLast, "modules.wfg"), "pkg::process: [];\n"),
     (libFile "process" "module.wfm", selected)]

/-- The window call needs the target selected by the local reference,
including the segment selection, even with the real binding types. -/
def throughAll := processBundle (include_str "../../tests/conformance/cases/eff5-pos-window-operation-through-all.wf")

/-- The same parameter names its entry target before the assignment and
the selected range of b afterwards. Inspect the actuals independently of
whether a different check would also reject the call. -/
def beforeRebind := processBundle (include_str "../../tests/conformance/cases/state3-pos-a-parameter-reference-read-before-it-is-rebound.wf")
def afterRebind := processBundle (include_str "../../tests/conformance/cases/eff5-neg-a-rebound-parameter-names-the-other-argument.wf")

def parameterActuals (src : SourceProgram) (pos : SPos) : Option (List CallArg) := do
  let b := builtOf given src
  let o := outerOf b
  let f ← b.source.fns.find? fun f => f.params == ["a", "b"]
  let r ← recordBody b f
  let (i, stmt) ← r.statement pos
  let ps ← readPoints b o []
  let some use := ps.callUse r o { fn := f.name, pos } | none
  let sc := use.places
  let [(_, site)] ← r.callsAt o (functionsOf b o (fun _ => none)) sc i stmt | none
  return site.args

#guard (parameterActuals beforeRebind [0]).any fun args =>
  match args with
  | [.ref [⟨.refParam "a", []⟩], .ref [⟨.refParam "b", [.index _]⟩]] => true
  | _ => false
#guard (parameterActuals afterRebind [1]).any fun args =>
  match args with
  | [.ref [⟨.refParam "b", [.range _ _]⟩], .ref [⟨.refParam "b", [.index _]⟩]] => true
  | _ => false

def segmentTarget : Option (List (Loc Ty)) := do
  let b := builtOf given throughAll
  let o := outerOf b
  let f ← b.source.fns.find? (·.name != "main")
  let r ← recordBody b f
  let ps ← readPoints b o []
  let some use := ps.callUse r o { fn := f.name, pos := [3] } | none
  let (_, _, actual) ← use.places.binding "all"
  actual.paths.mapM use.env.resolve

#guard segmentTarget.any fun xs => !xs.isEmpty && xs.all fun
  | .path q => q.root == .refParam "s" && q.steps.map StepR.tag == [.segAll]
  | _ => false

/-- Check the actual comparison, since rejection for a missing row
entry would not show overlap of the rebound arguments. -/
def comparedAt (src : SourceProgram) (params : List String) (pos : SPos) :
    Option (Option Eff5Fail × List CodePath × List (String × Term)) := do
  let b := builtOf given src
  let o := outerOf b
  let f ← b.source.fns.find? (·.params == params)
  let r ← recordBody b f
  let self ← b.boundary? r.caller
  let (i, stmt) ← r.statement pos
  let ps ← readPoints b o []
  let some use := ps.callUse r o { fn := f.name, pos } | none
  let prog := functionsOf b o (fun _ => none)
  let [(_, site)] ← r.callsAt o prog use.places i stmt | none
  let callee ← boundaryOf prog site.callee
  let (part, _) ← ps.bodies.nodesOf { fn := f.name, pos }
  let offsets := part.captures.filterMap fun (k, _, _, _) => do
    return (← use.env.name k, ← literalCapture part k)
  let writes := (callee.substRow site.args).filterMap fun e =>
    if e.access.write then some e.access.path else none
  letI : DecidableEq Ty := Ty.decEq
  letI := b.typeSys
  return (eff5Check (use.node.withRow self) callee site, writes, offsets)

#guard (comparedAt beforeRebind ["a", "b"] [0]).any fun (failure, _, _) => failure.isNone
#guard (comparedAt afterRebind ["a", "b"] [1]).any fun (failure, _, offsets) =>
  match failure with
  | some clash =>
    let paths := [clash.first, clash.second]
    (paths.any fun
      | ⟨false, ⟨.refParam "b", [.range lo hi]⟩⟩ =>
        offsets.lookup lo == some (.lit 64 false 0) && offsets.lookup hi == some (.lit 64 false 1)
      | _ => false) && paths.any fun
      | ⟨true, ⟨.refParam "b", [.index i]⟩⟩ => offsets.lookup i == some (.lit 64 false 0)
      | _ => false
  | none => false

#guard (comparedAt throughAll ["s"] [3]).any fun (failure, writes, _) =>
  failure.isNone && match writes with
    | [⟨.refParam "s", [.index "@all", .index i, .part .last]⟩,
       ⟨.refParam "s", [.index "@all", .index j, .measure "len"]⟩] => i == j
    | _ => false

end Kernel.ReadProgram.Fixtures

namespace Kernel.ReadProgram.Fixtures

/-- Only the callee's assignment exhibits these two effects. Forming
references to the fields in its caller adds no reads of the fields. -/
def assignmentEffects (name : String) : Option (List PathAccess) := do
  let b := builtOf given (fieldCall "b")
  let c ← b.callables.find? fun c => (c.name == "main") == (name == "main")
  let (_, _, d) ← Modules.definitionOf b.parts.raw c.inst.fn
  let s ← d.stmts.head?
  let sc : PlaceScope := { inv := b.inv, binding := c.parameter, value := fun _ => none }
  let r ← recordBody b (← b.source.fn? c.name)
  r.contributions sc 0 s

#guard assignmentEffects "main" == some []
#guard assignmentEffects "put" == some [⟨true, .mk (.refParam "dst") []⟩, ⟨false, .mk (.refParam "src") []⟩]

def borrowedIndex (name : String) : Option (List PathAccess) := do
  let b := builtOf given constants
  let t := Ty.prelude name [Ty.u8] [.lit 4]
  let sc : PlaceScope :=
    { inv := b.inv
      binding := fun x => some (t, .ref, { paths := [.mk (.refParam x) []] })
      value := fun _ => some "k" }
  let i := Modules.AtomW.lit "0" default default
  sc.borrowReads ⟨"p", [.referent, .index i], default⟩

#guard borrowedIndex "Ring" == some [⟨false, .mk (.refParam "p") [.index "k"]⟩]
#guard borrowedIndex "Slots" == some []

/-- A template passes `move x` to a function taking T by value. Its
argument is read at T = u8 and consumed at T = Box<u8> [FN-2, EFF-5]. -/
def movedEffect (t : Ty) : Option (List PathAccess) := do
  let callee : Boundary Ty RelClause :=
    { params := [⟨"item", .owned, t⟩], results := [], row := [], waits := false
      requires := [], ensures := [], supplied := false }
  let call : Modules.CallW :=
    { callee := default, args := [("item", .move ⟨"x", [], default⟩)], site := default }
  let read := fun (_ : Modules.PlaceW) => some ({ paths := [.mk (.binding "x") []] } : ActualPlaces)
  let tc := (builtOf given constants).relationInput.cells
  let site ← callAt tc true "take" callee call read (fun _ => some "value")
  return (byValueEffects site.args).map (·.access)

#guard movedEffect Ty.u8 == some [⟨false, .mk (.binding "x") []⟩]
#guard movedEffect (Ty.prelude "Box" [Ty.u8]) == some [⟨true, .mk (.binding "x") []⟩]

/-- ERR-2 compares decoded values. A named constant and a character
literal can denote the same integer even though their spellings differ. -/
def matchEffects (n : String) : Option (Option Err2Fail) := do
  let src := bundle ("const k: u8 = " ++ n ++ "_u8;\n\nfn main(x: u8) -> result: unit pure {\n  match x {\n    k => {\n      return unit;\n    }\n    'A'_u8 => {\n      return unit;\n    }\n    else => {\n      return unit;\n    }\n  }\n}\n")
  let b := builtOf given src
  let main ← b.callable? "main"
  let (m, f, d) ← Modules.definitionOf b.parts.raw main.inst.fn
  let sc := NameScope.of given.modules given.types b.parts.raw m f d
  let s ← d.stmts.head?
  let .matchS _ arms := s.kind | none
  let .matchOn t labels other ← matchNode b sc 0 Ty.u8 arms | none
  guard other
  letI := b.typeSys
  return err2Check t labels other

#guard matchEffects "64" == some none
#guard matchEffects "65" == some (some ⟨.twice (.int 65)⟩)

/-- A return uses the written expressions in order, even if the declared
results disagree. Forwarding takes its operand type before unwrapping. -/
def exitsOf (src : SourceProgram) : Option (List String) :=
  let b := builtOf given src
  letI : DecidableEq Ty := Ty.decEq
  letI := b.typeSys
  (b.source.fns.mapM fun f => do
    let r ← recordBody b f
    let boundary ← b.boundary? r.caller
    let mut out : List String := []
    for (pos, s) in statementsOf f do
      let (i, stmt) ← r.statement pos
      match ← r.finishNode pos s i stmt with
      | .ret ts =>
        out := out ++ [if (returnCheck i boundary.results ts).isNone then "return" else "FN-1"]
      | .propagate m t =>
        out := out ++ [if (err3Check boundary m t).isNone then "propagate" else "ERR-3"]
      | .matchOn t arms other =>
        out := out ++ [if (err2Check t arms other).isNone then "match" else "ERR-2"]
      | _ => pure ()
    return out).map List.flatten

def pairedReturn (values : String) := bundle
  ("fn main() -> (a: u8, b: u64) pure {\n  return " ++ values ++ ";\n}\n")

#guard exitsOf (pairedReturn "1_u8, 2_u64") == some ["return"]
#guard exitsOf (pairedReturn "2_u64, 1_u8") == some ["FN-1"]
#guard (exitsOf (failing "False()")).any fun seen =>
  seen.length == 7 && seen.count "return" == 5 && seen.contains "match" && seen.contains "propagate"

/-- Two calls in one return. The local has storage, the folded constant
does not. The generic call below names a const parameter spelled just
like that local. -/
def passingNames := bundle
  "const k: u64 = 3_u64;\n\nfn keep(x: u64) -> result: u64 pure {\n  return x;\n}\n\nfn read_n<const n: u64>() -> result: u64 pure {\n  return keep(x: n);\n}\n\nfn main() -> (a: u64, b: u64) pure {\n  let n = read_n::<4>();\n  return keep(x: n), keep(x: k);\n}\n"

def valuePaths (entry : Bool) : Option (List (Option CodePath)) := do
  let b := builtOf given passingNames
  let o := outerOf b
  let prog := functionsOf b o (fun _ => none)
  let f ← b.source.fns.find? fun f =>
    if entry then f.name == "main" else (b.callable? f.name).any fun c => !c.inst.tys.isEmpty
  let r ← recordBody b f
  let pos := [if entry then 1 else 0]
  let (i, stmt) ← r.statement pos
  let sc := r.places pos i (fun _ => none) (fun a => some (toString a.site.start))
  let calls ← r.callsAt o prog sc i stmt
  calls.mapM fun (_, c) => do
    let [.byValue false p [] _] := c.args | none
    return p

#guard valuePaths true == some [some ⟨.binding (binderName "n" [0]), []⟩, none]
#guard valuePaths false == some [none]

/-- Rebinding a reference does not write the old target. An exchange
through two references writes both targets, even without an ordinary call. -/
def directEffects (body : String) (pos : SPos) : Option (List PathAccess) := do
  let src := bundle ("fn main(p: &Slots<u8, 4>, q: &Slots<u8, 4>) -> result: unit writes(p), writes(q) {\n" ++
    body ++ "  return unit;\n}\n")
  let b := builtOf given src
  let r ← recordBody b (← b.source.fn? "main")
  let (i, stmt) ← r.statement pos
  let targets := fun (key : String) =>
    let param := if key == binderName "x" [0] then "p" else key
    (r.caller.parameter param).map (·.2.2)
  let sc := r.places pos i targets (fun _ => none)
  r.contributions sc i stmt

#guard directEffects "  let x = &p^;\n  set x = &q^;\n" [1] == some []
#guard directEffects "  swap(first: &p^, second: &q^);\n" [0] ==
  some [⟨true, .mk (.refParam "p") []⟩, ⟨true, .mk (.refParam "q") []⟩]

end Kernel.ReadProgram.Fixtures

namespace Kernel.ReadProgram.Fixtures

/-- The entry root stays fixed in the signature. Both spellings through
the holder use its current selection, including a saved endpoint. -/
def holderUse : Bool := Id.run do
  let b := builtOf given afterRebind
  let some f := b.source.fns.find? (fun f => f.params == ["a", "b"]) | return false
  let some r := recordBody b f | return false
  let some (i, _) := r.statement [1] | return false
  let t := Ty.run false Ty.u64
  let rootTy := fun (_ : SRoot) => some t
  let loc : Loc Ty := .path ⟨.refParam "b", [.range t (.at 2) (.at 3)]⟩
  let st := ({} : AState Ty).bindRef "a" [loc]
  let env : TargetReading := {
    input := b.relationInput, rootTy
    capture := fun x => if x == "lo" then some (.at 2) else if x == "hi" then some (.at 3) else none
    name := fun k => if k == .at 2 then some "lo" else if k == .at 3 then some "hi" else none
    summary := fun _ _ _ => none }
  let sc := r.places [1] i (env.targets st) (fun _ => none)
  let some first := sc.read ⟨"a", [], default⟩ | return false
  let some second := sc.read ⟨"a", [.referent], default⟩ | return false
  let some (_, _, entry) := r.caller.parameter "a" | return false
  let missing := r.places [1] i (env.targets {}) (fun _ => none)
  return first.paths == [.mk (.refParam "b") [.range "lo" "hi"]] &&
    first.paths == second.paths && entry.paths == [.mk (.refParam "a") []] &&
    (missing.binding "a").isNone && (env.targets st "b").isNone

#guard holderUse

end Kernel.ReadProgram.Fixtures

namespace Kernel.ReadProgram.Fixtures

/-- Two uses in one node straddle a rebinding. The query uses the
converged input and exactly the preceding events of that node. -/
def withinNode : Bool := Id.run do
  let I := (builtOf given afterRebind).relationInput
  let t := Ty.u64
  let a : RPlace Ty := ⟨.binding "a", [.deref]⟩
  let b : RPlace Ty := ⟨.binding "b", [.deref]⟩
  let body : Body Ty :=
    { params := [("a", t, .ref), ("b", t, .ref)]
      nodes := [{ evs := [.read a, .formRef "a" b, .read a] }] }
  let flow := referenceFacts I.cells (fun _ _ => false) body
  let some before := flow.atOccurrence 0 0 | return false
  let some later := flow.atOccurrence 0 2 | return false
  let roots (st : AState Ty) := (Kernel.resolve st a).map Loc.root
  return roots before == [.refParam "a"] && roots later == [.refParam "b"] &&
    (flow.atOccurrence 0 4).isNone && (flow.atOccurrence 1 0).isNone

#guard withinNode

end Kernel.ReadProgram.Fixtures

namespace Kernel.ReadProgram.Fixtures

/-- The holder and loop alone cannot identify the anchor or its
descriptor restriction. These two captures even print the same. -/
def joinedTargets : Bool := Id.run do
  let I := (builtOf given afterRebind).relationInput
  let t := Ty.run false Ty.u64
  let body : Body Ty := { params := [("a", t, .ref), ("b", t, .ref)], locals := [("x", t, .ref)] }
  let path (x : String) (measured : Bool) : Loc Ty :=
    let root := SRoot.refParam x
    let sym := Sym.header 1 "x" root [.index] 0
    .cover ⟨root, []⟩ (1, "x") [.index t sym] measured
  let st := ({} : AState Ty).bindRef "x" [path "a" false, path "b" true]
  let env := TargetReading.ofState I body st [] []
  let some ps := env.targets st "x" | return false
  let [a, b] := ps.paths | return false
  letI : DecidableEq Ty := Ty.decEq
  return env.resolve a == some (path "a" false) && env.resolve b == some (path "b" true) &&
    a.steps != b.steps && (env.targets st "absent").isNone

#guard joinedTargets

end Kernel.ReadProgram.Fixtures

namespace Kernel.ReadProgram.Fixtures

/-- A set used to select entries participates in a comparison even
when the reference to the entries was saved earlier. -/
def entrySelection : Bool := Id.run do
  let I := (builtOf given constants).relationInput
  let tab := Ty.prelude "ConcurrentHashMap" [Ty.u8]
  let ks := Ty.prelude "KeySet" []
  let body : Body Ty :=
    { params := [("m", tab, .ref), ("k", ks, .ref)]
      nodes := [{ evs := [.formEntries "x" ⟨.binding "m", [.deref]⟩ ⟨.binding "k", [.deref]⟩ (.at 7)] }] }
  let flow := referenceFacts I.cells (fun _ _ => false) body
  let some st := flow.atOccurrence 0 1 | return false
  let env := TargetReading.ofState I body st [] []
  let some ps := env.targets st "x" | return false
  let [p] := ps.paths | return false
  let some (.path target) := env.resolve p | return false
  letI : DecidableEq Ty := Ty.decEq
  let node := env.overlap body (fun _ => false)
  let arg : Arg Ty := .ref ⟨.binding "x", [.deref]⟩
  let site : CallSite :=
    { callee := "use", args := [.ref ps.paths], selectors := ps.selectors.map (0, ·) }
  let write : CallEffect := { arg := 0, declared := none, access := ⟨true, .mk (.refParam "k") []⟩ }
  let conflict := fun c => firstOverlap node (comparedPairs [write] [] (keySetReads c))
  let omitted := { site with selectors := [] }
  return node.sameSelectors st [arg] site && !node.sameSelectors st [arg] omitted &&
    (conflict site).isSome && (conflict omitted).isNone &&
    target.root == .refParam "m" && target.steps.map StepR.tag == [.keys] &&
    target.steps.flatMap StepR.syms == [.at 7] && ps.selectors == [.mk (.refParam "k") []]

#guard entrySelection

/-- At entry, the caller's row compares a with b. The symbolic
state alone says nothing about their separation. -/
def rowAnswers : Bool := Id.run do
  let b := builtOf given beforeRebind
  let some f := b.source.fns.find? (fun f => f.params == ["a", "b"]) | return false
  let some r := recordBody b f | return false
  let some boundary := b.boundary? r.caller | return false
  let t := Ty.run false Ty.u64
  let body : Body Ty := { params := [("a", t, .ref), ("b", t, .ref)] }
  let I := b.relationInput
  let env := TargetReading.ofState I body (entryState body) [] []
  let q := Query.apart (Ty := Ty) ⟨.refParam "a", []⟩ ⟨.refParam "b", []⟩
  let raw := stateAnswers I (fun _ _ => none) [body] (fun _ _ => none) 0 0
  let node := env.overlap body raw
  letI : DecidableEq Ty := Ty.decEq
  letI := b.typeSys
  return !node.pr q && (node.withRow boundary).pr q &&
    !(node.withRow boundary).pr (.apart ⟨.refParam "b", []⟩ ⟨.refParam "b", []⟩)

#guard rowAnswers

end Kernel.ReadProgram.Fixtures

namespace Kernel.ReadProgram.Fixtures

/-- Sharing the holder facts does not force agreement. One changed
record argument must still fail the comparison at this occurrence. -/
def argumentControl : Bool := Id.run do
  let b := builtOf given beforeRebind
  let o := outerOf b
  let some f := b.source.fns.find? (fun f => f.params == ["a", "b"]) | return false
  let some r := recordBody b f | return false
  let some (i, stmt) := r.statement [0] | return false
  let some boundary := b.boundary? r.caller | return false
  let body : Body Ty := { params := boundary.bodyParams, nodes := [{}] }
  let I := b.relationInput
  let raw := stateAnswers I (fun _ _ => none) [body] (fun _ _ => none) 0
  let flow := boundaryFacts b I boundary body [] raw
  let [c] := stmt.calls | return false
  let [_, (_, .borrow ⟨_, [.referent, .index off], _⟩)] := c.args | return false
  let some use := r.atUse I flow [0] i 0 0 [] [(off.site, .at 1)] (raw 0) | return false
  let some [(_, site)] := r.callsAt o (functionsOf b o (fun _ => none)) use.places i stmt | return false
  let [first, second] := site.args | return false
  letI : DecidableEq Ty := Ty.decEq
  letI := b.typeSys
  let arg : Arg Ty := .ref ⟨.binding "a", [.deref]⟩
  let q : Query Ty := .apart ⟨.refParam "a", []⟩ ⟨.refParam "b", []⟩
  return use.node.sameArg use.state arg first && !use.node.sameArg use.state arg second &&
    !use.node.pr q && flow.answers 0 q && (use.node.withRow boundary).pr q

#guard argumentControl

end Kernel.ReadProgram.Fixtures

namespace Kernel.ReadProgram.Fixtures

/-- These are record indices, before #2174 assigns nodes. A break exits
the entire loop, whereas a continue enters its body again. Both edges
of the conditional remain even over the same comparison. -/
def loopEdges (transfer : String) : Option (List (List RecordTarget)) := do
  let src := bundle ("fn main(i: u64) -> result: u64 pure {\n  loop {\n    if i == 0_u64 {\n      " ++
    transfer ++ ";\n    }\n    return i;\n  }\n  return 0_u64;\n}\n")
  let b := builtOf given src
  let r ← recordBody b (← b.source.fn? "main")
  let ss := r.scope.d.stmts
  (List.range ss.length).mapM (recordTargets ss)

#guard loopEdges "break" == some [
  [.block [0], .stmt 4], [.block [0, 1], .stmt 3], [.stmt 4], [.sink], [.sink]]
#guard loopEdges "continue" == some [
  [.block [0]], [.block [0, 1], .stmt 3], [.block [0]], [.sink], [.sink]]

/-- An atomic statement gives no control, so its body is left unread. The
record holds the statement, its guard and its block [SHARE-2]. -/
def atomicEdges : Option (Nat × List Bool) := do
  let src := bundle ("fn main(c: Shared<u64>) -> result: unit pure waits {\n" ++
    "  atomic v = &c when v^ == 0_u64 {\n    set v^ = 1_u64;\n  }\n  return unit;\n}\n")
  let b := builtOf given src
  let r ← recordBody b (← b.source.fn? "main")
  let ss := r.scope.d.stmts
  return (ss.length, (List.range ss.length).map fun i => (recordTargets ss i).isSome)

#guard atomicEdges == some (4, [false, false, true, true])

end Kernel.ReadProgram.Fixtures

namespace Kernel.ReadProgram.Fixtures

/-- The next subscript indexes the selected run or Entries view. Its
base type must survive the trip through chapter 9's path representation. -/
def selectedPaths : Bool := Id.run do
  let I := (builtOf given constants).relationInput
  let seg := Ty.prelude "Segments" [Ty.u8]
  let tab := Ty.prelude "ConcurrentHashMap" [Ty.u8]
  let body : Body Ty := { params := [("m", tab, .ref), ("s", seg, .ref)] }
  let env := TargetReading.ofState I body (entryState body) [] [.at 1, .at 2]
  let sc : PlaceScope :=
    { inv := I.inv, binding := fun _ => none, value := fun _ => some "k" }
  let i := Modules.AtomW.lit "0" default default
  return (sc.steps seg [.index i, .index i]).isSome &&
    (env.path (.path ⟨.refParam "s", [.segment seg (.at 1), .index (.run false Ty.u8) (.at 2)]⟩)).isSome &&
    (env.path (.path ⟨.refParam "m", [.key (.at 1)]⟩)).isSome &&
    (env.path (.path ⟨.refParam "m", [.keys (.at 1), .index (Ty.entries Ty.u8) (.at 2)]⟩)).isSome &&
    (env.path (.path ⟨.refParam "m", [.keys (.at 1), .key (.at 2)]⟩)).isNone

#guard selectedPaths

end Kernel.ReadProgram.Fixtures

namespace Kernel.ReadProgram.Fixtures

/-- A live holder into an owned box prevents its release before a
self-tail transfer. An invalidated holder cannot cause that refusal. -/
def tailRelease : Bool := Id.run do
  let I := (builtOf given constants).relationInput
  let box := Ty.prelude "Box" [Ty.u8]
  let body : Body Ty := { params := [("b", box, .own), ("i", Ty.u8, .own)] }
  let st : AState Ty := (entryState body).bindRef "r" [.path ⟨.binding "b", []⟩] {} false []
  let facts := tailAt I.cells 10 body st true true
  let invalid := { st with holders := st.holders.map fun (h : Holder Ty) => { h with invalid := some "write" } }
  let some live := facts | return false
  let some dead := tailAt I.cells 10 body invalid true true | return false
  let self : Boundary Ty RelClause :=
    { params := [], results := [], row := [], waits := false
      requires := [], ensures := [], supplied := false }
  let site : CallSite := { callee := "f", args := [] }
  return live.nonemptyRelease == ["b"] && live.liveRefs == [("r", ["b"])] &&
    fn10Check self site live == some (Fn10Fail.ownerRelease "b") &&
    (fn10Check self site dead).isNone && (tailAt I.cells 0 body st true true).isNone

#guard tailRelease

end Kernel.ReadProgram.Fixtures

namespace Kernel.ReadProgram.Fixtures

def transferShape (call : String) : Option (Bool × Bool × Bool) := do
  let src := bundle ("fn other(n: u64) -> result: u64 pure {\n  return n;\n}\n\n" ++
    "fn main(n: u64) -> result: u64 pure {\n  return " ++ call ++ "(n: n);\n}\n")
  let b := builtOf given src
  let r ← recordBody b (← b.source.fn? "main")
  let (i, stmt) ← r.statement [0]
  let [c] := stmt.calls | none
  r.transferShape i c

#guard transferShape "musttail main" == some (true, true, true)
#guard transferShape "musttail other" == some (true, true, false)
#guard transferShape "main" == some (false, true, true)

end Kernel.ReadProgram.Fixtures

namespace Kernel.ReadProgram.Fixtures

/-- A rebinding needs the new referent but never reads the old one.
The assignment is taken from the same record as the later call. -/
def rebindEffects (sourceKnown : Bool) : Option (List PathAccess) := do
  let b := builtOf given afterRebind
  let f ← b.source.fns.find? fun f => f.params == ["a", "b"]
  let r ← recordBody b f
  let (i, stmt) ← r.statement [0]
  let current := fun x =>
    if sourceKnown && x == "b" then some ({ paths := [.mk (.refParam "b") []] } : ActualPlaces)
    else none
  let sc := r.places [0] i current (fun a => some (toString a.site.start))
  r.contributions sc i stmt

#guard rebindEffects true == some []
#guard rebindEffects false == none

end Kernel.ReadProgram.Fixtures

namespace Kernel.ReadProgram.Fixtures

/-- Both assignments are members. Only the supplied site gives the
starter a direct edge to the return. -/
def runControl (placed : Bool) : Option Bool := do
  let b := builtOf given (bundle ("fn main(x: u64, y: u64) -> result: u64 pure {\n" ++
    "  set x = 1_u64;\n  set y = 2_u64;\n  return x;\n}\n"))
  let r ← recordBody b (← b.source.fn? "main")
  let site : SourceSite := { fn := "main", first := [0], count := 2 }
  let data ← readCalls b (outerOf b) (if placed then [site] else [])
  let ps := data.points
  let view := (← data.readings.lookup r.fn.name).view
  guard (fn11Check view).isNone
  let (_, dest) ← ps.bodies.nodeAt "main" ([2], 0)
  let (_, src) ← ps.bodies.nodeAt "main" ([0], if placed then ReadBodies.runLaunchPoint else 0)
  return (view.succ src).contains dest

#guard runControl false == some false
#guard runControl true == some true

end Kernel.ReadProgram.Fixtures

namespace Kernel.ReadProgram.Fixtures

/-- Exercise the complete chapter 9 judgment, including row exactness
and the source location of a conflicting call. -/
def callVerdicts (src : SourceProgram) : Option (List String) := do
  let b := builtOf given src
  let data ← readCalls b (outerOf b) []
  letI : DecidableEq Ty := Ty.decEq
  letI := b.typeSys
  return data.functions.filterMap fun f =>
    (fnCheck data.functions (data.nodeStates f.name) f).map fun bad =>
      match bad with
      | .eff5 j _ =>
        let site := (data.readings.lookup f.name).bind fun r => r.sites.lookup j
        "EFF-5 " ++ ((site.map (lineAt src)).getD "missing site")
      | .fn1 _ => "FN-1"
      | .fn11 _ => "FN-11"
      | .fn10 .. => "FN-10"
      | .wait1 .. => "WAIT-1"
      | .eff1 _ => "EFF-1"
      | .eff2 _ => "EFF-2"
      | .err2 .. => "ERR-2"
      | .err3 .. => "ERR-3"
      | .unresolved .. => "unresolved"

#guard callVerdicts constants == some []
#guard callVerdicts twice == some []
#guard callVerdicts (sameTypes "q") == some []
#guard callVerdicts (relying false) == some []
#guard callVerdicts (requiring "3_u64") == some []
#guard callVerdicts beforeRebind == some []
#guard callVerdicts afterRebind == some ["EFF-5 write_both(first: a, second: &b^[0_u64]);"]
#guard callVerdicts throughAll == some []
end Kernel.ReadProgram.Fixtures

namespace Kernel.ReadProgram.Fixtures

/-- The first argument keeps the subscript captured when r was assigned.
The second reads the same variable after it has changed. -/
def savedOffset : SourceProgram := bundle
  ("fn see(first: &u64, second: &u64) -> result: u64 reads(first), reads(second) {\n" ++
   "  return first^ +wrap second^;\n}\n\n" ++
   "fn main(a: &u64, b: &Array<u64, 2>) -> result: u64 reads(b) {\n" ++
   "  let i = 0_u64;\n  let r = &a^;\n  set r = &b^[i];\n  set i = 1_u64;\n" ++
   "  return see(first: r, second: &b^[i]);\n}\n")

def offsetUses : Option Bool := do
  let data ← (readChapters given savedOffset []).calls.toOption
  let main ← data.readings.lookup "main"
  let part ← (data.points.bodies.parts.lookup "main").join
  let (_, j) ← data.points.bodies.nodeAt "main" ([4], 0)
  let site ← (main.view.node j).callSite?
  let [.ref [p], .ref [q]] := site.args | none
  let st := data.nodeStates "main" j
  let some (.path ⟨.refParam "b", [.index _ x]⟩) := st.resolve p | none
  let some (.path ⟨.refParam "b", [.index _ y]⟩) := st.resolve q | none
  let key := binderName "i" [0]
  return x != y && part.body.syms.lookup x == some key && part.body.syms.lookup y == some key &&
    (part.captures.lookup x).map Prod.fst == some [2] && (part.captures.lookup y).map Prod.fst == some [4]

#guard offsetUses == some true

/-- Compare with the pre-existing chapter 9 boundaries. The declaration
record holds the atomic statements and the starting call. -/
def firstBoundaries : Bool := Id.run do
  let src := processBundle (include_str "../../tests/programs/bound_context_block_end.wf")
  let b := builtOf given src
  return (ReadRecords.unreadProgram src).isEmpty &&
    Probe.FirstCaseCalls.prog.all fun f =>
      match b.callables.find? (·.inst.fn.name == f.name) with
      | none => false
      | some c =>
        f.boundary.waits == c.waits && c.params.map Prod.fst == f.boundary.params.map (·.name) &&
          c.results.length == f.boundary.results.length && c.row.isEmpty &&
          (contractOf src f.name).any fun contract =>
            contract.params == f.boundary.params.map (·.name) &&
              contract.result == (if f.name == "main" then "status" else "result") &&
              contract.requires.isEmpty && contract.ensures.isEmpty

#guard firstBoundaries

def secondText := processBundle
  (include_str "../../tests/conformance/cases/op4-pos-subscript-bound-by-caller-requirement.wf")

private def countBound (c : Contract) : Bool :=
  c.ensures.isEmpty && match c.requires with
    | [.rel (.cmp .le (.name "count") (.lit 64 false 4))] => true
    | _ => false

def secondBoundaries : Bool := Id.run do
  let b := builtOf given secondText
  letI : DecidableEq Ty := Ty.decEq
  return ["main", "fill", "total"].all fun name =>
    let old := secondCaseParamTys secondCaseSource name
    let same := match secondCaseContract secondCaseSource name, contractOf secondText name with
      | some x, some y =>
        x.params == y.params && x.result == y.result &&
          if name == "fill" then countBound x && countBound y
          else x.requires.isEmpty && y.requires.isEmpty && x.ensures.isEmpty && y.ensures.isEmpty
      | _, _ => false
    same && (b.callables.find? (·.inst.fn.name == name)).any fun c =>
      old.length == c.params.length && (old.zip c.params).all fun ((x, t, _), y, u) =>
        x == y && match t, u with
          | .ref (.one a), .ref (.one d) | .owned a, .owned d => decide (a = d)
          | _, _ => false

#guard secondBoundaries
#guard callVerdicts secondText == some []

end Kernel.ReadProgram.Fixtures

namespace Kernel.ReadProgram.Fixtures

def slotWrite := processBundle
  (include_str "../../tests/conformance/cases/eff1-pos-index-parameter-written-after-last-access.wf")
def outsideRange := processBundle
  (include_str "../../tests/conformance/cases/own7-pos-index-outside-range-separate.wf")
def indexedResult := processBundle
  (include_str "../../tests/conformance/cases/call4-pos-indexed-writable-set-result.wf")

def assignmentPhases : Option Bool := do
  let data ← (readChapters given indexedResult []).calls.toOption
  let main ← data.readings.lookup "main"
  let (_, call) ← data.points.bodies.nodeAt "main" ([2], 0)
  let (_, store) ← data.points.bodies.nodeAt "main" ([2], 1)
  return !(main.view.contributes call).any (·.write) && (main.view.contributes store).any fun a =>
    a.write && ((data.nodeStates "main" store).resolve a.path).isSome

def lateInvariant : Option String := do
  let src := bundle "fn main(x: u64) -> result: unit pure {\n  return unit;\n  invariant late: x <= 1_u64;\n}\n"
  let data ← (readChapters given src []).calls.toOption
  let main ← data.readings.lookup "main"
  let some (.unreachable j) := fn11Check main.view | none
  return lineAt src (← main.sites.lookup j)

#guard callVerdicts slotWrite == some []
#guard callVerdicts outsideRange == some []
#guard callVerdicts indexedResult == some []
#guard assignmentPhases == some true
#guard lateInvariant == some "invariant late: x <= 1_u64;"

def slotPosition (src : SourceProgram) : Option Bool := do
  let program := readChapters given src []
  let data ← program.calls.toOption
  let slot ← program.built.callables.find? (·.inst.fn.name == "write_slot")
  let f ← data.functions.find? (·.name == slot.name)
  let rd ← data.readings.lookup f.name
  let part ← (data.points.bodies.parts.lookup f.name).join
  let accesses := List.flatMap rd.view.contributes (List.range rd.view.nodes.length)
  let agreed := Id.run do
    letI : DecidableEq Ty := Ty.decEq
    return (List.range part.body.nodes.length).all fun j =>
      (data.nodeStates f.name j).sameRow f.boundary.row part.body.row
  guard agreed
  let a ← accesses.find? fun a => a.write && a.path.root == .refParam "window"
  let [.index name] := a.path.steps | none
  return name == "index"

def earlyWrite := processBundle
  ((include_str "../../tests/conformance/cases/eff1-pos-index-parameter-written-after-last-access.wf").replace
    "set window^[index] = 9_u64;\n  set index = 0_u64;" "set index = 0_u64;\n  set window^[index] = 9_u64;")
def insideRange := processBundle
  ((include_str "../../tests/conformance/cases/own7-pos-index-outside-range-separate.wf").replace
    "slot: 3_u64" "slot: 1_u64")

#guard slotPosition slotWrite == some true
#guard slotPosition earlyWrite == some false
#guard (callVerdicts insideRange).any fun xs => xs.any (·.startsWith "EFF-5 record_run(")
#guard callVerdicts (bundle "fn main(x: u64) -> result: unit pure { invariant early: x <= 1_u64; return unit; }") == some []

end Kernel.ReadProgram.Fixtures

namespace Kernel.ReadProgram.Fixtures

def copyAt := bundle
  "fn copy_at(src: &Array<u64, 4>, dst: &Array<u64, 4>, i: u64) -> result: unit reads(src[i]), writes(dst[i]) contract {\n  requires i < 4_u64;\n} {\n  set dst^[i] = src^[i];\n  return unit;\n}\nfn main() -> result: unit pure { return unit; }\n"

def copyPositions : Option Bool := do
  let program := readChapters given copyAt []
  let data ← program.calls.toOption
  let slot ← program.built.callables.find? (·.inst.fn.name == "copy_at")
  let rd ← data.readings.lookup slot.name
  let part ← (data.points.bodies.parts.lookup slot.name).join
  let (_, j) ← data.points.bodies.nodeAt slot.name ([0], 0)
  let o := data.nodeStates slot.name j
  let [left, right] := (part.captures.mergeSort fun x y =>
    (startOf x.2.2.2).getD 0 <= (startOf y.2.2.2).getD 0).map Prod.fst | none
  let check := fun (root : String) (write : Bool) (k : Sym) =>
    (rd.view.contributes j).any fun a =>
      a.write == write && a.path == ⟨.refParam root, [.index "i"]⟩ &&
        match o.resolve a.path with
        | some (.path ⟨.refParam x, [.index _ sym]⟩) => x == root && sym == k
        | _ => false
  return left != right && check "dst" true left && check "src" false right

def copyConstant (generic : Bool) (n : Nat) : SourceProgram :=
  let source := include_str "../../tests/conformance/cases/eff5-neg-one-argument-index-positions.wf"
  let caller := if generic then
      "fn run<const first: u64>() -> result: unit pure {\n  let values = array_filled::<u8, 4>(value: 1_u8);\n  copy_within(values: &values, i: first, j: 1_u64);\n  return unit;\n}\nfn main() -> status: ExitStatus pure {\n  run::<" ++ toString n ++ ">();\n"
    else "const first: u64 = " ++ toString n ++ "_u64;\nfn main() -> status: ExitStatus pure {\n  let values = array_filled::<u8, 4>(value: 1_u8);\n  copy_within(values: &values, i: first, j: 1_u64);\n"
  processBundle (((source.splitOn "fn main").headD "") ++ caller ++ "  return exit_status(code: 0_u8);\n}\n")

#guard callVerdicts copyAt == some []
#guard copyPositions == some true
#guard callVerdicts (copyConstant false 0) == some []
#guard callVerdicts (copyConstant true 0) == some []
#guard [false, true].all fun g => (callVerdicts (copyConstant g 1)).any fun xs =>
  xs == ["EFF-5 copy_within(values: &values, i: first, j: 1_u64);"]

end Kernel.ReadProgram.Fixtures

namespace Kernel.ReadProgram.Fixtures

def borrowProgram (swap : Bool) (between row : String) : SourceProgram :=
  let args := if swap then "x: y, y: x" else "x: x, y: y"
  bundle ("fn equal(x: &u64, y: &u64) -> result: Bool reads(x), reads(y) {\n  return x^ == y^;\n}\n" ++
    "fn check(a: &Array<u64, 4>, i: u64) -> result: Bool " ++ row ++ " contract {\n  requires i < 4_u64;\n} {\n" ++
    "  let x = &a^[i];\n" ++ between ++ "  let y = &a^[i];\n  return equal(" ++ args ++ ");\n}\n" ++
    "fn main() -> result: unit pure { return unit; }\n")

def repeatedBorrow (swap : Bool) := borrowProgram swap "" "reads(a[i])"

def borrowRows (src : SourceProgram) : Option (List PathAccess) := do
  let b := builtOf given src
  let data ← readCalls b (outerOf b) []
  let check ← b.callables.find? (·.inst.fn.name == "check")
  let f ← data.functions.find? (·.name == check.name)
  return (exhibited data.functions f.boundary (← f.body)).filter (·.path.root == .refParam "a")

def borrowedTwice (swap : Bool) : Option Bool := do
  let b := builtOf given (repeatedBorrow swap)
  let o := outerOf b
  let f ← b.source.fns.find? (·.params == ["a", "i"])
  let r ← recordBody b f
  let ps ← readPoints b o []
  let pt : SourcePt := { fn := f.name, pos := [2] }
  let some use := ps.callUse r o pt | none
  let part ← (ps.bodies.parts.lookup f.name).join
  let [(x, [0], _, _), (y, [1], _, _)] := part.captures | none
  let (i, stmt) ← r.statement [2]
  let [(_, site)] ← r.callsAt o (functionsOf b o (fun _ => none)) use.places i stmt | none
  let [first, second] := site.args | none
  let matchesHolder := fun (name : String) (pos : Nat) (k : Sym) (arg other : CallArg) => Id.run do
    let .ref [p] := arg | return false
    let some (.path ⟨.refParam "a", [.index _ actual]⟩) := use.node.resolve p | return false
    let ref : Arg Ty := .ref ⟨.binding (binderName name [pos]), [.deref]⟩
    letI : DecidableEq Ty := Ty.decEq
    return actual == k && use.node.stepwise p && use.node.sameArg use.state ref arg &&
      !use.node.sameArg use.state ref other
  let (a, d) := if swap then (second, first) else (first, second)
  return x != y && matchesHolder "x" 0 x a d && matchesHolder "y" 1 y d a

#guard borrowedTwice false == some true
#guard borrowedTwice true == some true
#guard callVerdicts (repeatedBorrow false) == some []
#guard callVerdicts (repeatedBorrow true) == some []

#guard [false, true].all fun swap =>
  (borrowRows (repeatedBorrow swap)).any fun rows =>
    (rows.filter (·.path.steps == [.index "i"])).length == 2 && rows.all (!·.write)
#guard callVerdicts (borrowProgram false "" "writes(a[i])") == some ["EFF-2"]
#guard callVerdicts (borrowProgram false "  set i = 0_u64;\n" "reads(a[i])") == some ["EFF-2"]

end Kernel.ReadProgram.Fixtures

namespace Kernel.ReadProgram.Fixtures

def repeatedSwap (row : String) := bundle
  ("fn check(a: &Array<u64, 4>, i: u64) -> result: unit " ++ row ++ " contract {\n" ++
   "  requires i < 4_u64;\n} {\n  swap(first: &a^[i], second: &a^[i]);\n  return unit;\n}\n" ++
   "fn main() -> result: unit pure { return unit; }\n")

def swapCaptures : Option Bool := do
  let program := readChapters given (repeatedSwap "writes(a[i])") []
  let data ← program.calls.toOption
  let slot ← program.built.callables.find? (·.inst.fn.name == "check")
  let rd ← data.readings.lookup slot.name
  let part ← (data.points.bodies.parts.lookup slot.name).join
  let (_, j) ← data.points.bodies.nodeAt slot.name ([0], 0)
  let o := data.nodeStates slot.name j
  let [left, right] := (part.captures.mergeSort fun x y =>
    (startOf x.2.2.2).getD 0 <= (startOf y.2.2.2).getD 0).map Prod.fst | none
  let [p, q] := (rd.view.contributes j).filter (·.write) | none
  let check := fun (a : PathAccess) (k : Sym) =>
    letI : DecidableEq Ty := Ty.decEq
    o.stepwise a.path && match o.resolve a.path with
    | some (.path ⟨.refParam "a", [.index _ sym]⟩) => sym == k
    | _ => false
  return left != right && check p left && check q right

#guard swapCaptures == some true
#guard callVerdicts (repeatedSwap "writes(a[i])") == some []
#guard (borrowRows (repeatedSwap "writes(a[i])")).any fun rows =>
  (rows.filter (·.write)).map (·.path.steps) == [[.index "i"], [.index "i"]]
#guard callVerdicts (repeatedSwap "reads(a[i])") == some ["EFF-2"]

end Kernel.ReadProgram.Fixtures

namespace Kernel.ReadProgram.Fixtures

/-- At the same numbered call compare the final view with the state just
before the ownership event and the answers supplied to its analysis. -/
private def atRecordedCall (src : SourceProgram) (params : List String) (pos : SPos)
    (check : Built → CallReading → Boundary Ty RelClause → OverlapAt Ty → CallSite →
      AState Ty → (Query Ty → Bool) → Bool) : Option Bool := do
  let b := builtOf given src
  let o := outerOf b
  let data ← readCalls b o []
  let f ← b.source.fns.find? (·.params == params)
  let r ← recordBody b f
  let self ← b.boundary? r.caller
  let pt : SourcePt := { fn := f.name, pos }
  let (fn, j, prior) ← data.points.callOccurrence pt
  let (part, _) ← data.points.bodies.nodesOf pt
  let reading ← data.readings.lookup f.name
  guard reading.analysis.converged
  guard (j < reading.states.length)
  let .call site _ ← reading.view.nodes[j]? | none
  let I := chapterInput b o data.points.code.base.params
  let flow := (data.points.inputs b o I r part self fn).flow
  let st ← flow.atOccurrence j prior
  return check b data self (data.nodeStates f.name j) site st (flow.answers j)

def joinedCall := bundle
  ("fn observe(x: &u64) -> result: u64 reads(x) { return x^; }\n" ++
   "fn choose(a: &u64, b: &u64, pick: Bool) -> result: u64 reads(a), reads(b) {\n" ++
   "  let x = a;\n  if pick { set x = b; }\n  return observe(x: x);\n}\n" ++
   "fn main() -> result: unit pure { return unit; }\n")

#guard (atRecordedCall joinedCall ["a", "b", "pick"] [2] fun _ _ _ node site st _ => Id.run do
  let [.ref paths] := site.args | return false
  let holder : Arg Ty := .ref ⟨.binding (binderName "x" [0]), [.deref]⟩
  letI : DecidableEq Ty := Ty.decEq
  return paths.length == 2 && paths.contains ⟨.refParam "a", []⟩ && paths.contains ⟨.refParam "b", []⟩ &&
    node.sameArg st holder (.ref paths) && !node.sameArg st holder (.ref (paths.take 1))) == some true

/-- The offset, rather than the borrowed array, is reached through a joined reference. -/
def joinedOffset (twice : Bool) (write : Option String) : SourceProgram :=
  let arg := if twice then "run: &[u64]" else "at: &u64"
  let row := if twice then "reads(run)" else "reads(at)"
  let result := if twice then "run^.len" else "at^"
  let borrow := if twice then "run: &v[0_u64..3_u64][r^..r^]" else "at: &v[0_u64..3_u64][r^]"
  let extra := if write.isSome then "out: &u64" else "token: Token"
  let effect := if write.isSome then ", writes(out)" else ""
  let body := if write.isSome then "  set out^ = 2_u64;\n" else ""
  let actual := write.elim "token: move token" ("out: &" ++ ·)
  processBundle ("nocopy struct Token {\n  number: u64;\n}\n\n" ++
    "fn see(" ++ arg ++ ", " ++ extra ++ ") -> result: u64 " ++ row ++ effect ++ " {\n" ++
    body ++ "  return " ++ result ++ ";\n}\n\n" ++
    "fn choose(pick: Bool, token: Token) -> result: u64 pure {\n" ++
    "  let v = array_filled::<u64, 3>(value: 1_u64);\n  let i = 0_u64;\n  let j = 1_u64;\n" ++
    "  let k = 2_u64;\n  let r = &i;\n  if pick {\n    set r = &j;\n  }\n" ++
    "  return see(" ++ borrow ++ ", " ++ actual ++ ");\n}\n\n" ++
    "fn main() -> status: std::process::ExitStatus pure {\n" ++
    "  return std::process::exit_status(code: 0_u8);\n}\n")

-- Derive the order from the holder at the call, independently of the recorded
-- offset list. The only alternatives in these programs are plain local roots.
private def joinedRoots (st : AState Ty) : Option (List CodePath) :=
  letI : DecidableEq Ty := Ty.decEq
  (Kernel.resolve st ⟨.binding (binderName "r" [4]), [.deref]⟩).mapM fun
    | .path ⟨root, []⟩ => some ⟨root, []⟩
    | _ => none

private def joinedExpansion (twice : Bool) : Option Bool :=
  atRecordedCall (joinedOffset twice none) ["pick", "token"] [6] fun b _ _ node site st _ => Id.run do
    let some f := b.source.fns.find? (·.params == ["pick", "token"]) | return false
    let some s := stmtAt f.body [6] | return false
    let [e] := rowExprs s.stmt | return false
    let args := operandsOf e
    let i : CodePath := ⟨.binding (binderName "i" [1]), []⟩
    let j : CodePath := ⟨.binding (binderName "j" [2]), []⟩
    let holder : Arg Ty := .ref ⟨.binding (binderName "r" [4]), [.deref]⟩
    let some paths := joinedRoots st | return false
    letI : DecidableEq Ty := Ty.decEq
    let expected := paths.map (0, ·)
    return node.sameArg st holder (.ref paths) && paths.contains i && paths.contains j &&
      site.borrowOffsets == (if twice then expected ++ expected else expected) &&
      (borrowReads args).length == (if twice then 2 else 1)

#eval Kernel.Modules.Fixtures.Forms.demand <| [false, true].flatMap fun twice =>
  let got := joinedExpansion twice
  if got == some true then [] else [s!"joined offset, repeated {twice}: {repr got}"]

-- The paths contributed by every single occurrence must reproduce the recorded list.
private def expansionFailures : List String := [false, true].flatMap fun twice =>
  let got := atRecordedCall (joinedOffset twice none) ["pick", "token"] [6] fun b _ _ _ site st _ => Id.run do
    let some f := b.source.fns.find? (·.params == ["pick", "token"]) | return false
    let some s := stmtAt f.body [6] | return false
    let [e] := rowExprs s.stmt | return false
    let some paths := joinedRoots st | return false
    let exactList := fun reads => resolvedReads (fun _ _ _ => some paths) (operandsOf e) == some reads
    let reads := site.borrowOffsets
    return exactList reads && !exactList reads.reverse && !exactList (reads.drop 2) &&
      (List.range reads.length).all fun k =>
        !exactList (reads.eraseIdx k) && !exactList (reads.modify k fun x => (1, x.2))
  if got == some true then [] else [s!"source expansion, repeated {twice}: {repr got}"]

#eval Kernel.Modules.Fixtures.Forms.demand expansionFailures

/-- The joined selector case from eff5-neg-key-set-of-one-joined-entries-reference-written.
Only the callee boundary is needed here, so omit the unrelated global array slice. -/
def joinedEntries := bundle
  ("fn fill(entries: &Entries<u8>, keys: &KeySet) -> result: u64 reads(entries), writes(keys) {\n" ++
   "  return entries^.len;\n}\n" ++
   "fn call(m: &ConcurrentHashMap<u8>, first: &KeySet, second: &KeySet, pick: Bool) -> result: u64 " ++
   "reads(m), reads(first), writes(second) {\n  let entries = &m^[first^];\n" ++
   "  if pick { set entries = &m^[second^]; }\n  return fill(entries: entries, keys: second);\n}\n" ++
   "fn main() -> result: unit pure { return unit; }\n")

#guard (atRecordedCall joinedEntries ["m", "first", "second", "pick"] [2] fun b data self node site st _ => Id.run do
  let some callee := boundaryOf data.functions site.callee | return false
  let args : List (Arg Ty) := [.ref ⟨.binding (binderName "entries" [0]), [.deref]⟩,
    .ref ⟨.binding "second", [.deref]⟩]
  let second : CodePath := ⟨.refParam "second", []⟩
  let dropped := { site with selectors := site.selectors.filter (·.2 != second) }
  letI : DecidableEq Ty := Ty.decEq
  letI := b.typeSys
  let atCall := node.withRow self
  let pair := (eff5Check atCall callee site).toList.flatMap fun clash => [clash.first, clash.second]
  return site.selectors.contains (0, ⟨.refParam "first", []⟩) && site.selectors.contains (0, second) &&
    node.sameSelectors st args site && !node.sameSelectors st args dropped &&
    pair.contains ⟨true, second⟩ && pair.contains ⟨false, second⟩ && (eff5Check atCall callee dropped).isNone) == some true

#guard (atRecordedCall beforeRebind ["a", "b"] [0] fun b _ self node site st answers => Id.run do
  let [first, second] := site.args | return false
  let arg : Arg Ty := .ref ⟨.binding "a", [.deref]⟩
  letI : DecidableEq Ty := Ty.decEq
  letI := b.typeSys
  let agrees := fun (left right : String) (expected : Bool) =>
    let q := Query.apart (Ty := Ty) ⟨.refParam left, []⟩ ⟨.refParam right, []⟩
    !node.pr q && answers q == expected && (node.withRow self).pr q == answers q
  return node.sameArg st arg first && !node.sameArg st arg second &&
    agrees "a" "b" true && agrees "b" "b" false) == some true

end Kernel.ReadProgram.Fixtures

namespace Kernel.ReadProgram.Fixtures

def directEntries := bundle
  ("fn fill(entries: &Entries<u8>, keys: &KeySet) -> result: u64 reads(entries), writes(keys) {\n" ++
   "  let names = array_filled::<u8, 2>(value: 97_u8);\n" ++
   "  key_set_insert(keys: keys, key: &names[0_u64..1_u64]);\n" ++
   "  return entries^.len;\n}\n" ++
   "fn call(m: &ConcurrentHashMap<u8>, keys: &KeySet) -> result: u64 reads(m), writes(keys) {\n" ++
   "  return fill(entries: &m^[keys^], keys: keys);\n}\n" ++
   "fn main() -> result: unit pure { return unit; }\n")

def incomingEntries := processBundle
  (include_str "../../tests/conformance/cases/fn10-pos-incoming-key-set-selection.wf")

/-- Compare the actual event and the independently read call at the same
point, including the capture and the argument number of the selector. -/
def directSelection (src : SourceProgram) (tail : Bool) : Option Bool := do
  let b := builtOf given src
  let o := outerOf b
  let data ← readCalls b o []
  let f ← b.callables.find? (·.inst.fn.name == (if tail then "walk" else "call"))
  let pt : SourcePt := { fn := f.name, pos := [0] }
  let (_, j, prior) ← data.points.callOccurrence pt
  let (part, _) ← data.points.bodies.nodesOf pt
  let ev ← part.body.nodes[j]?
  let .call _ args _ _ actualTail ← ev.evs[prior]? | none
  let rd ← data.readings.lookup f.name
  let site ← (rd.view.node j).callSite?
  let r ← recordBody b (← b.source.fn? f.name)
  let some use := data.points.callUse r o pt | none
  let node := data.nodeStates f.name j
  let index := if tail then 2 else 0
  let .ref [path] ← site.args[index]? | none
  let arg ← args[index]?
  let [(k, _, _, _)] := part.captures | none
  let .path ⟨.refParam "m", [.keys selected]⟩ ← node.resolve path | none
  let callee ← boundaryOf data.functions site.callee
  let self ← b.boundary? r.caller
  -- Evaluating the subscript reads the key set, so the call lists that read with its offsets too.
  let empty := { site with selectors := [], borrowOffsets := [] }
  let keys : CodePath := ⟨.refParam "keys", []⟩
  letI : DecidableEq Ty := Ty.decEq
  letI := b.typeSys
  let atCall := node.withRow self
  return actualTail == tail && selected == k && node.stepwise path &&
    site.selectors == [(index, keys)] && node.sameArg use.state arg (.ref [path]) &&
    node.sameSelectors use.state args site && !node.sameSelectors use.state args empty &&
    (eff5Check atCall callee empty).isNone &&
    eff5Check atCall callee site == (if tail then none else some ⟨⟨false, keys⟩, ⟨true, keys⟩⟩)

#guard directSelection directEntries false == some true
#eval Kernel.Modules.Fixtures.Forms.demand <|
  let got := callVerdicts directEntries
  if got == some ["EFF-5 fill(entries: &m^[keys^], keys: keys);"] then []
  else [s!"direct entries: {reprStr got}, unread {reprStr (unreadIn directEntries)}"]
#guard directSelection incomingEntries true == some true
#guard callVerdicts incomingEntries == some []

end Kernel.ReadProgram.Fixtures

namespace Kernel.ReadProgram.Fixtures

/-- [EFF-5] The key-set reference joins before the Entries view is formed.
Only one incoming edge can supply the set written by fill. -/
private def joinedKey (conflict : Bool) := bundle
  ("fn fill(entries: &Entries<u8>, keys: &KeySet) -> result: u64 reads(entries), writes(keys) {\n" ++
   "  let names = array_filled::<u8, 2>(value: 97_u8);\n" ++
   "  key_set_insert(keys: keys, key: &names[0_u64..1_u64]);\n  return entries^.len;\n}\n" ++
   "fn call(m: &ConcurrentHashMap<u8>, first: &KeySet, second: &KeySet, third: &KeySet, pick: Bool) " ++
   "-> result: u64 reads(m), reads(first), " ++
   (if conflict then "" else "reads(third), ") ++ "writes(second) {\n" ++
   "  let which = first;\n  if pick { set which = " ++ (if conflict then "second" else "third") ++
   "; }\n  return fill(entries: &m^[which^], keys: second);\n}\n" ++
   "fn main() -> result: unit pure { return unit; }\n")

private def expectComparison (src : SourceProgram) (expected : List String) : IO Unit :=
  let got := callVerdicts src
  let errors := typingRefusals src
  Kernel.Modules.Fixtures.Forms.demand <|
    if errors.isEmpty && got == some expected then []
    else
      let unread := match (readChapters given src []).calls with
        | .error forms => forms
        | .ok _ => []
      [s!"typing {errors}, calls {reprStr got}, expected {expected}, unread {reprStr unread}"]

#eval expectComparison (joinedKey false) []
#eval expectComparison (joinedKey true) ["EFF-5 fill(entries: &m^[which^], keys: second);"]

/-- [FN-2, EFF-5] The same call span occurs twice. Only the instance with
first = 1 compares a read and a write of the same element. -/
private def twoOffsets (other : Nat) : SourceProgram :=
  let source := include_str "../../tests/conformance/cases/eff5-neg-one-argument-index-positions.wf"
  processBundle (((source.splitOn "fn main").headD "") ++
    "fn run<const first: u64>() -> result: unit pure {\n" ++
    "  let values = array_filled::<u8, 4>(value: 1_u8);\n" ++
    "  copy_within(values: &values, i: first, j: 1_u64);\n  return unit;\n}\n" ++
    "fn main() -> status: ExitStatus pure {\n  run::<0>();\n  run::<" ++ toString other ++
    ">();\n  return exit_status(code: 0_u8);\n}\n")

#eval expectComparison (twoOffsets 2) []
#eval expectComparison (twoOffsets 1) ["EFF-5 copy_within(values: &values, i: first, j: 1_u64);"]

/-- The ownership reader can emit the projected offset read before an
exchange on owned storage. An initial referent step would leave an
unfinished access before that read. -/
private def swapWithOffset :=
  let src := include_str "../../tests/conformance/cases/eff5-neg-swap-borrow-offset-beside-target.wf"
  (src.replace "v: &Array<Token, 1>) -> result: unit writes(v)"
    "v: Array<Token, 1>) -> result: unit pure").replace "v^[" "v["

#eval expectComparison (bundle swapWithOffset)
  ["EFF-5 swap(first: &v[t.number], second: &t);"]
#eval expectComparison (bundle (swapWithOffset.replace
  "  swap(first: &v[t.number]" "  let k = t.number;\n  swap(first: &v[k]")) []
#eval expectComparison (bundle ((swapWithOffset.replace "  let t = Token(number: 0_u64);\n" "").replace
  "swap(first: &v[t.number], second: &t)" "swap(first: &v[0_u64], second: &v[0_u64])")) []

/-- A fixed window's capacity is a measure word the ownership reader can
read through a reference. It supplies the same upper bound as the array
length in the compiler cases. -/
private def endpointMeasure (src : String) : SourceProgram :=
  bundle ((src.replace "data: Array<u64, 1>" "data: Slots<u64, 1>").replace "data.len" "data.cap")

#eval expectComparison (endpointMeasure (include_str
  "../../tests/conformance/cases/eff2-neg-uncovered-borrow-endpoint-beside-call-conflict.wf")) ["EFF-2"]
#eval expectComparison (endpointMeasure (include_str
  "../../tests/conformance/cases/eff5-neg-covered-borrow-endpoint-beside-call-conflict.wf"))
  ["EFF-5 reset(run: &v[s^.lo..s^.data.cap], lo: &s^.lo);"]

end Kernel.ReadProgram.Fixtures

namespace Kernel.ReadProgram.Fixtures

/-! ## The reads of a borrow's offsets [GRAM-13, EFF-5] -/

/-- `look(at: <borrow>, token: move <part>)` after arrays of indices and a record of them, one of
which is a field of the token. -/
private def besideMove (borrow part : String) : SourceProgram := bundle
  ("nocopy struct Token {\n  number: u64;\n}\n\n" ++
   "nocopy struct Slot {\n  lo: u64;\n  hi: u64;\n  k: u64;\n  token: Token;\n}\n\n" ++
   "fn look(at: &u64, token: Token) -> made: u64 reads(at) {\n  return at^ +wrap token.number;\n}\n\n" ++
   "fn main() -> result: u64 pure {\n  let v = array_filled::<u64, 3>(value: 1_u64);\n" ++
   "  let i = 1_u64;\n  let other = Token(number: 1_u64);\n  let t = Token(number: 1_u64);\n" ++
   "  let s = Slot(lo: 0_u64, hi: 3_u64, k: 1_u64, token: move t);\n  let r = &v[i];\n" ++
   "  let x = look(at: " ++ borrow ++ ", token: move " ++ part ++ ");\n  return x;\n}\n")

/-- What the site read from the source lists, whether the views agree on it, and whether they
still do with each entry left out, or given to the other argument. -/
private def listedOffsets (borrow part : String) (phase : Nat) :
    Option (List (Nat × CodePath) × Bool × Bool × Bool) := do
  let b := builtOf given (besideMove borrow part)
  let o := outerOf b
  let data ← readCalls b o []
  let r ← recordBody b (← b.source.fn? "main")
  let self ← b.boundary? r.caller
  let pt : SourcePt := { fn := "main", pos := [6], phase }
  let (fn, j, prior) ← data.points.callOccurrence pt
  let (part, _) ← data.points.bodies.nodesOf pt
  let site ← ((← data.readings.lookup "main").view.node j).callSite?
  let I := chapterInput b o data.points.code.base.params
  let st ← (data.points.inputs b o I r part self fn).flow.atOccurrence j prior
  let _ : DecidableEq Ty := Ty.decEq
  let c : Ctx Ty := { tc := I.cells, pr := fun _ _ => false, body := part.body, node := j }
  let (_, args, _) ← (← (← part.body.nodes[j]?).evs[prior]?).madeCall c
  let agree := fun reads => (data.nodeStates "main" j).sameBorrowOffsets c st args { site with borrowOffsets := reads }
  let reads := site.borrowOffsets
  return (reads, agree reads, (List.range reads.length).any fun k => agree (reads.eraseIdx k),
    (List.range reads.length).any fun k => agree (reads.modify k fun x => (1, x.2)))

private def slot (steps : List String) : Nat × CodePath :=
  (0, ⟨.binding (binderName "s" [4]), steps.map .field⟩)
private def index : Nat × CodePath := (0, ⟨.binding (binderName "i" [1]), []⟩)

/-- Where the call moves a part of the record its offsets are read from, the call is in the
statement's second row and its offsets are held values. -/
private def offsetCases : List (String × String × Nat × List (Nat × CodePath)) :=
  [("&v[s.lo..s.hi][s.k]", "s.token", afterPartMove, [slot ["lo"], slot ["hi"], slot ["k"]]),
    ("&v[s.lo..s.hi][s.token.number]", "s.token", afterPartMove, [slot ["lo"], slot ["hi"], slot ["token", "number"]]),
    ("&v[i]", "s.token", afterPartMove, [index]),
    ("&v[s.k]", "other", 0, [slot ["k"]]),
    ("&v[0_u64..3_u64][i]", "other", 0, [index]),
    -- A reference formed earlier read its offset then.
    ("r", "other", 0, [])]

#eval Kernel.Modules.Fixtures.Forms.demand <| offsetCases.flatMap fun (borrow, part, phase, reads) =>
  let got := listedOffsets borrow part phase
  if got == some (reads, true, false, false) then [] else [s!"{borrow} beside {part}: {reprStr got}"]

-- Grammar and record reading only. A borrowed offset has its own
-- suffixes even before checking whether the container accepts its type.
private def nestedReadOrder (text : String) : Except String (List (String × Nat) × List (String × Nat)) := do
  let before := "fn main() -> result: u64 pure { let x = "
  let src := before ++ text ++ "; return 0_u64; }"
  let ts ← (formSegment 0 (bytesOf src)).mapError (fun e => reprStr e)
  let tree ← (derive "program" ts).mapError (fun e => reprStr e)
  let some a := (Tree.all tree.size tree).find? fun t =>
    t.prod == "atom" && String.join (t.tokens.map (·.text)) == text
    | throw "missing argument atom"
  let w : ReadRecords.Where := { file := Kernel.Modules.Fixtures.Forms.file }
  let (some arg, met) := ReadRecords.readAtom w a | throw "unread atom"
  unless met.unread.isEmpty do throw "unread child"
  let written ← (borrowReads [a]).mapM fun (_, t) => do
    let some head := t.tokens.head? | throw "empty offset"
    return (String.join (t.tokens.map (·.text)), head.start - before.length)
  let recorded := (ReadRecords.borrowAtoms arg).flatMap atomPlaces
  return (written, recorded.map (fun p => (p.base, p.site.start - before.length)))

#eval Kernel.Modules.Fixtures.Forms.demand <|
  [("&v[k[i..i]]", "k[i..i]", 3, 5, 8), ("&v[&k[i..i]]", "&k[i..i]", 4, 6, 9)].flatMap
    fun (text, name, base, lo, hi) =>
      let got := nestedReadOrder text
      let ends := [("i", lo), ("i", hi)]
      match got with
      | .error reason => [s!"{text}: {reason}"]
      | .ok pair =>
        if pair == (ends ++ [(name, 3)], ends ++ [("k", base)]) then []
        else [s!"{text}, syntax and record order: {reprStr pair}"]

-- The offset of an offset's own place is read before it.
#eval Kernel.Modules.Fixtures.Forms.demand <|
  match listedOffsets "&v[v[i]]" "other" 0 with
  | some ([first, (0, ⟨.binding v, [.index _]⟩)], true, false, false) =>
    if first == index && v == binderName "v" [0] then [] else [s!"another read first: {reprStr first}"]
  | got => [s!"an offset under an offset: {reprStr got}"]

/-- Run the two whole-owner checks with the other field-move verdicts.
Keeping them together lets the caller inspect all stages of a result list. -/
def checkSiblingRange : IO Unit :=
  expectComparison (besideMove "&v[s.lo..s.hi][s.k]" "s.token")
    ["EFF-5 look(at: &v[s.lo..s.hi][s.k], token: move s.token);"]

def checkSiblingIndex : IO Unit :=
  expectComparison (besideMove "&v[s.k]" "s.token")
    ["EFF-5 look(at: &v[s.k], token: move s.token);"]

-- A whole binding moves here, so the call is one row, and its offsets are no held values.
#eval expectComparison (besideMove "&v[other.number]" "other")
  ["EFF-5 look(at: &v[other.number], token: move other);"]
#eval expectComparison (besideMove "&v[s.lo..s.hi][other.number]" "other")
  ["EFF-5 look(at: &v[s.lo..s.hi][other.number], token: move other);"]
#eval expectComparison (besideMove "&v[s.lo..s.hi][s.k]" "other") []
#eval expectComparison (besideMove "&v[s.token.number]" "s.token")
  ["EFF-5 look(at: &v[s.token.number], token: move s.token);"]
#eval expectComparison (besideMove "&v[s.lo..s.hi][s.token.number]" "s.token")
  ["EFF-5 look(at: &v[s.lo..s.hi][s.token.number], token: move s.token);"]

#eval expectComparison (joinedOffset false none) []
#eval expectComparison (joinedOffset true none) []
#eval expectComparison (joinedOffset false (some "k")) []
#eval expectComparison (joinedOffset false (some "i")) ["EFF-5 see(at: &v[0_u64..3_u64][r^], out: &i);"]
#eval expectComparison (joinedOffset false (some "j")) ["EFF-5 see(at: &v[0_u64..3_u64][r^], out: &j);"]

end Kernel.ReadProgram.Fixtures
