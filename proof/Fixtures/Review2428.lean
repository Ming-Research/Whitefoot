import Fixtures.EntryArguments
import Fixtures.DeclarationReading
import Whitefoot.ReadProgram.ReaderLinks
import Whitefoot.ReadProgram.Carried
import Whitefoot.ReadProgram.ParameterNames
import Whitefoot.ReadProgram.OperationNames
import Whitefoot.ReadProgram.CarrierLaws
import Whitefoot.ReadProgram.ClauseLaws
import Whitefoot.StateCallsAgree
import Whitefoot.ChapterSettingProof.Values

namespace Kernel.ReadProgram.Fixtures.Review2428
open _root_.Kernel.ReadProgram.Fixtures.Declarations

def modVerdict (p : SourceProgram) : String :=
  match Modules.Fixtures.runProbe (ReadRecords.readProgram p) with
  | .accept => "ok"
  | .reject r => r.rule
  | _ => "other"

def tests := [dup, badMove, goodCopy, doubles, tooBig, collision, indexed, sliced, pathName, constants, carrying "4_u64", twice]

def choose (p : SourceProgram) := match p.main with
  | .graph root => { given with entry := some (.decl ⟨root, []⟩ "run") }
  | _ => given

def recordsOK (p : SourceProgram) := p.binds && p.records.all fun r =>
  match judgeRecord r.2.1 r.2.2 with
  | .derived tree _ => canonical tree r.2.2 && (giveFailures tree).isEmpty
  | _ => false

-- These cases have no loops, contexts or certificates. Check this explicitly.
def judge (r : Parallel) : List String :=
  let ps := r.calls.points
  letI : DecidableEq Ty := Ty.decEq
  letI := r.built.typeSys
  let c := r.symbolic
  let prm := r.code.base.params
  let src := r.built.source
  let derive : State r.input.chapterSetting → Obligation → Bool := ObligationProblem.derives
  let states := statesOf c derive
  let heads := fun fn j => (ps.sourcePoint fn j).map fun pt => s!"L{pt.pos}"
  let atNode := fun fn j => (ps.sourcePoint fn j).bind fun pt => states.lookup (SPt.of pt)
  let answers := stateAnswers r.input heads ps.bodies.prog atNode
  let test (k : String) (b : Bool) := if b then [] else [k]
  test "unread" r.unread.isEmpty ++
  test "ownership" (accepted r.calls.cells answers ps.bodies.prog) ++
  (r.calls.functions.filterMap fun f =>
    (fnCheck r.calls.functions (r.calls.nodeStates f.name) f).map fun bad =>
      match bad with
      | .eff1 _ => "EFF-1"
      | .eff2 _ => "EFF-2"
      | .fn11 _ => "FN-11"
      | _ => "other call") ++
  test "flow" (incompleteFlow prm src c states).isEmpty ++
  test "missing" (missingCalls prm r.params src c).isEmpty ++
  test "calls" (unformedCalls c states).isEmpty ++
  test "steps" (unformedSteps c derive states).isEmpty ++
  test "headers" (c.table.all fun e => match e.2 with | .header .. => false | _ => true) ++
  test "requires" (callRejections c derive).isEmpty ++
  test "states" (stateRejections r.params src c derive).isEmpty ++
  test "contexts" ((startingCallsOf prm src firstCaseTyping).isEmpty &&
    (atomicStmtsOf prm src firstCaseTyping).isEmpty && (shareCasesOf prm src firstCaseTyping).isEmpty) ++
  test "certs" r.certified.isEmpty

def faults (p : SourceProgram) := ((readParallel (choose p) p).toOption.map judge).getD ["read failed"]
def scalar := bundle "const n: u64 = 3_u64;\n\nfn main() -> result: u64 pure {\n  return n;\n}\n"
def runTy := extra "fn f(a: &Run<u8>) -> r: unit pure {\n  return unit;\n}"
def rangeTy := extra "fn f(a: &[u8]) -> r: unit pure {\n  return unit;\n}"
def validIndex := extra "fn f(a: &Array<u8, 3>, i: u64) -> r: u8 reads(a[i]) contract {\n  requires i < 3_u64;\n} {\n  return a^[i];\n}"
def validWrite := extra "fn f(a: &Array<u8, 3>, i: u64) -> r: unit writes(a[i]) contract {\n  requires i < 3_u64;\n} {\n  set a^[i] = 2_u8;\n  return unit;\n}"
def variants := extra "enum Pick {\n  A();\n  A();\n}"
def splitFields := extra "enum Pick {\n  A(x: u8, x: u8);\n}"
def slicing := bundle "fn at(p: &[u8], k: u64) -> r: u8 reads(p[k]) contract {\n  requires k < p^.len;\n} {\n  return p^[k];\n}\n\nfn main(a: &Array<u8, 3>, i: u64, j: u64, k: u64) -> r: u8 reads(a[i..j][k]) contract {\n  requires i <= j;\n  requires j <= a^.len;\n  requires k + i < j;\n} {\n  let x = at(p: &a^[i..j], k: k);\n  return x;\n}\n"
def arr := Owned.fullArray [.int 8 false 10,.int 8 false 20,.int 8 false 30]
def sampleAt (lo hi : Int) : EntryStart :=
  let arg := Held.ref ⟨.binding ([], 0) "data", []⟩
  { args := [("a",arg),(entryName "a",arg),("i",.owned (.int 64 false lo)),("j",.owned (.int 64 false hi)),("k",.owned (.int 64 false 1))], caller := [("data", arr)] }
def sample := sampleAt 0 2
def execute (p : SourceProgram) (s : EntryStart := {}) : String := Id.run do
  let .ok r := readParallel (choose p) p | return "read"
  match Kernel.runFrom r.code {} 500 (startWith r.code s) with
  | .ended [.owned (.int _ _ n)] _ => return toString n
  | .ended .. => return "other"
  | .stopped ss _ => return s!"stopped {reprStr ss}"
  | .outOfFuel _ => return "fuel"
def observation (p : SourceProgram) (lo : Int := 0) (hi : Int := 2) := (readParallel given p).toOption.bind fun (r : Parallel) => do
  let f ← r.built.source.fns.find? fun f => f.params == ["a","i","j","k"]
  let sig ← r.params.entry f
  let σ := r.input.chapterSetting
  let [row] := σ.rowPaths f.name "a" | none
  let [("a",ty,true),("i",_,false),("j",_,false),("k",_,false)] := sig.params | none
  let t ← σ.referent ty
  let a := arr
  let idx := fun x => [("i",lo),("j",hi),("k",1)].lookup x
  let held := Held.ref ⟨.binding ([], 0) "data", []⟩
  let some [] := row.places σ idx t held (some a) | none
  let leaves := fun (q : RowRegion) => ((q.parts σ idx t (some a) false).filter (!·.support)).map (·.path)
  return (row.rowTokens, row.typedAt σ t, σ.typed a t, leaves row, leaves {path := [.index "k"]})
#guard ((casesToRead.drop 12).flatMap probe).eraseDups.length == 12

#guard tests.all fun p => complete p && recordsOK p
#guard tests.map modVerdict == ["TYPE-6","ok","ok","TYPE-6","CONST-1","TYPE-6","ok","ok","ok","ok","ok","ok"]
#guard tests.map faults == [["steps"],["ownership","steps"],[],[],[],["steps"],["EFF-1"],["EFF-2"],[],[],[],[]]
#guard [variants, splitFields].all fun p => complete p && recordsOK p && modVerdict p == "TYPE-6"
#guard [variants, splitFields].map probe == [["variantNames"], ["fieldNames"]]

def clear (p : SourceProgram) := recordsOK p && modVerdict p == "ok" && (faults p).isEmpty
#guard [runTy, rangeTy, validIndex, scalar, slicing, pathName].all clear
#guard [runTy, rangeTy, validIndex, scalar].all (probe · == [])
#guard probe slicing == ["placed"]
#guard OwnFixture.EntryArguments.formedCheck sample
#guard execute slicing sample == "20"
#guard observation slicing == some (some ["[","i","..","j","]","[","k","]"], false, true, [], [Layout.slotPath 1])
#guard OwnFixture.EntryArguments.formedCheck (sampleAt 1 3)
#guard execute slicing (sampleAt 1 3) == "30"
#guard observation slicing 1 3 == some (some ["[","i","..","j","]","[","k","]"], false, true, [], [Layout.slotPath 1])

-- Pin the failures to the actual reader parameters, including body releases.
def testRead (p : SourceProgram) (q : Parallel → Bool) :=
  (readParallel (choose p) p).toOption.any fun r => r.unread.isEmpty && q r

#guard testRead dup fun r => r.built.source.decls.any fun d =>
  let f := readFn d
  d.prod == "fn_decl" && f.params == ["x","x"] && f.refParams.contains "x" &&
    !decide (bindingRoots f).Nodup && (r.params.entry f).any fun s =>
    s.params.any (fun t => t.1 == "x" && !t.2.2) &&
    (writtenParams d).any fun (x,_,ks) =>
      x == "x" && hasLeaf ks "&" &&
        (writtenPart (σ := r.input.chapterSetting) ks ((s.params.lookup x).map (·.1))).isNone

-- A missing right side defeats every total typeAt, independently of the
-- fixture's choice of map.
example {σ : StateSetting} (sp : SourceStateParams σ) (d : Tree)
    (x : String) (n : Tree) (ks : List Tree) (mem : (x,n,ks) ∈ writtenParams d)
    (miss : writtenPart (σ := σ) ks ((sp.entry (readFn d)).bind fun s =>
      (s.params.lookup x).map (·.1)) = none) (typeAt : Tree → Option σ.Ty)
    (total : ∀ t ∈ (writtenParams d).map (·.2.1) ++ (writtenResults d).map (·.2), (typeAt t).isSome = true) :
    ¬ Fixes (signatureEquations sp typeAt d) := by
  intro fixes
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp
    (total n (List.mem_append_left _ (List.mem_map.mpr ⟨_,mem,rfl⟩)))
  have occ : (typeAt n, (none : Option σ.Ty)) ∈ signatureEquations sp typeAt d :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,mem,by simp only [miss]⟩))
  have h : none = some t := fixes _ occ t ht
  cases h

#guard testRead badMove fun r => r.built.source.fns.any (!referencesCopied ·)
#guard testRead goodCopy fun r => r.built.source.fns.all referencesCopied
#guard testRead indexed fun r => r.built.source.decls.any fun d =>
  d.prod == "fn_decl" && !writesRead r.input.chapterSetting d && !readsRead r.input.chapterSetting d "a"

#guard testRead collision fun r => r.built.source.decls.any fun d =>
  let f := readFn d
  let post := fun ctx => (invariantPositions r.input.chapterSetting.toRelSetting ctx).any fun pos =>
    pos.1 == "x" && pos.2.2 == .postcondition
  d.prod == "fn_decl" && f.params.contains "x" && (r.params.entry f).any fun s =>
    !post (writtenCtx d s) && post s.ctx && (r.params.declared f.name).any (post ·.ctx)

#guard [scalar, constants, carrying "4_u64", pathName].all fun p => testRead p fun r =>
  !r.built.constants.isEmpty &&
  Code.consts r.code == r.built.constants.map (fun c => (constantName c.id, c.value)) &&
  r.built.constants.all fun c =>
    let x := constantName c.id
    (r.input.chapterSetting.constant x).any (fun t => r.input.chapterSetting.typed c.value t.1) &&
      (Machine.start r.code).store.get? ⟨.constant x, []⟩ == some (.owned c.value)

-- The range starts at one, so index one in the callee denotes the third byte.
private def constantSlice := bundle
  ("const data: Array<u8, 3> =[10_u8, 20_u8, 30_u8];\n\n" ++
   "fn at(p: &[u8], k: u64) -> r: u8 reads(p[k]) contract {\n  requires k < p^.len;\n} {\n  return p^[k];\n}\n\n" ++
   "fn main() -> r: u8 pure {\n  let x = at(p: &data[1_u64..3_u64], k: 1_u64);\n  return x;\n}\n")

#eval show IO Unit from do
  let r ← IO.ofExcept ((readParallel given constantSlice).mapError fun es => reprStr es)
  unless r.unread.isEmpty do throw (IO.userError (reprStr r.unread))
  let result := execute constantSlice
  unless result == "30" do throw (IO.userError s!"constant slice returned {result}")

-- Holding the slice across statements requires the formation proof before
-- the call can resolve its actual argument.
private def heldSlice (hi : Nat) := bundle
  ("const data: Array<u8, 3> =[10_u8, 20_u8, 30_u8];\n\n" ++
   "fn at(p: &[u8], k: u64) -> r: u8 reads(p[k]) contract {\n  requires k < p^.len;\n} {\n  return p^[k];\n}\n\n" ++
   "fn main() -> r: u8 pure {\n  let part = &data[1_u64.." ++ toString hi ++
   "_u64];\n  let x = at(p: part, k: 1_u64);\n  return x;\n}\n")

private def checkHeld (hi : Nat) : IO Unit := do
  let p := heldSlice hi
  let b := builtOf given p
  let o := outerOf b
  let ps ← IO.ofExcept ((readPointsChecked b o (programSites b o)).mapError reprStr)
  let inputs := ps.inputs b o (chapterInput b o ps.code.base.params)
  let some f := b.source.fn? "main" | throw (IO.userError "missing main")
  let some a := prepareFunction ps b inputs f | throw (IO.userError "missing analysis")
  let issues := a.failures.map fun (issue, pt) => (issue.rule, pt.map (·.pos))
  if hi == 3 then
    unless issues.isEmpty do throw (IO.userError s!"valid slice {reprStr issues}")
    let prm := ps.code.base.params
    let I := chapterInput b o prm
    let code := srcCode prm (stateParams b o prm I) b.source
    let states := statesOf code (localDerives b o prm I)
    let some st := states.lookup { fn := "main", pos := [1] } |
      throw (IO.userError "no incoming state after the constant slice")
    let key := constantName (.named (.decl (bundleModuleOf p) "data"))
    unless st.rootVer (State.constRootName key) == some (State.constVersion key) do
      throw (IO.userError "constant slice lost its declaration version")
    let result := execute p
    unless result == "30" do throw (IO.userError s!"held slice returned {result}")
  else
    unless issues.contains ("REF-4", some [0]) do throw (IO.userError s!"bad slice {reprStr issues}")

#eval checkHeld 3
#eval checkHeld 4

-- A bad table must stop the reading even when its values are never addressed.
private def invalidTable (values : List (String × Owned)) : Bool :=
  let b := builtOf given scalar
  let o := outerOf b
  let prm := { rowInputs b o (selectedOf b) with constants := fun _ => values }
  (prm.installed b.source).isEmpty && (prm.constant b.source "n").isNone &&
    (bodyInputs b o prm (chapterInput b o prm)).isNone

#guard invalidTable [("n", .int 64 false 3), ("n", .int 64 false 4)]
#guard invalidTable [("n", .agg true 0 .nil)]

def borrowLimit := bundle
  ("const limit: u64 = 2_u64;\n\n" ++
   "fn g(a: &u64, b: u64) -> result: u64 reads(a) {\n  return a^;\n}\n\n" ++
   "fn main() -> result: u64 pure {\n  let b = 9_u64;\n  return g(a: &limit, b: b);\n}\n")

-- The record spells the bare name. Only the expanded declaration's
-- qualified root is a valid argument, and forming it has no read of its own.
def limitArgument : Option (List CodePath × List PathAccess) := do
  let b := builtOf given borrowLimit
  let o := outerOf b
  let r ← recordBody b (← b.source.fn? "main")
  let (i, stmt) ← r.statement [1]
  let sc := r.places [1] i (fun _ => none) (fun a => some (toString a.site.start))
  let [(_, site)] ← r.callsAt o (functionsOf b o (fun _ => none)) sc i stmt | none
  let [.ref paths, .byValue false (some ⟨.binding _, []⟩) [] _] := site.args | none
  return (paths, ← r.contributions sc i stmt)

#guard limitArgument == some ([⟨.constant (constantName (.named (.decl (bundleModuleOf borrowLimit) "limit"))), []⟩], [])
#eval show IO Unit from do
  match readParallel given borrowLimit with
  | .error why => throw (IO.userError s!"constant argument: {reprStr why}")
  | .ok r =>
    unless r.unread.isEmpty && r.built.constants.length == 1 do
      throw (IO.userError s!"constant argument: {reprStr r.unread}, {r.built.constants.length} constants")
    let result := execute borrowLimit
    unless result == "2" do throw (IO.userError s!"borrowed limit returned {result}, expected 2")

#guard testRead scalar fun r =>
  let st := (Machine.start r.code).store
  let allowed (kind : AccessKind) (x : String) :=
    Access.defined { kind, place := ⟨.constant x, []⟩ } st []
  r.built.constants.any fun c =>
    let x := constantName c.id
    allowed .read x && !allowed .write x && !allowed .consume x && !allowed .read "unknown"

#guard execute scalar == "3" && execute (carrying "4_u64") == "4"
#guard testRead pathName fun r => r.built.constants.any fun c =>
  let x := constantName c.id
  (r.input.consts x).isSome && x.toList.contains ' '
#guard testRead tooBig fun r => r.built.constants.any fun c =>
  let x := constantName c.id
  (r.input.chapterSetting.constant x).any fun (t,z) =>
    z == some 256 && ((t : MT) matches .owned (.int 8 false)) && !r.input.chapterSetting.typed c.value t

-- Independent control, an ordinary write to a parameter-indexed array.
#guard recordsOK validWrite && modVerdict validWrite == "ok" && faults validWrite == ["states"]
#guard testRead validWrite fun r =>
  (subscriptRejections r.symbolic ObligationProblem.derives).any fun s =>
    match s.fault with
    | .unread what => what.startsWith "the length a subscript"
    | _ => false

def reuse := bundle "fn main(b: Bool) -> result: u64 pure {\n  if b {\n    let result = 1_u8;\n  }\n  let result = 2_u64;\n  return result;\n}\n"
def shadow := bundle "fn main(b: Bool) -> result: u64 pure {\n  let x = 2_u64;\n  if b {\n    let x = 1_u8;\n  }\n  return x;\n}\n"
def multi := bundle "fn ident<T: copy>(x: T) -> y: T pure {\n  return x;\n}\n\nfn main() -> result: u64 pure {\n  let a = ident::<u8>(1_u8);\n  let b = ident::<u64>(2_u64);\n  return b;\n}\n"
#guard [reuse, multi].all fun p => clear p && probe p == []
#guard recordsOK shadow && modVerdict shadow == "TYPE-6"
#guard complete supplies && probe supplies == []
#guard testRead supplies fun r =>
  (r.calls.functions.filter (·.boundary.supplied)).length == 5 &&
    (r.calls.functions.filter (·.boundary.supplied)).all fun f =>
      (r.params.declared f.name).isSome && (OpFamily.ofSpelling? f.name).isNone

def agrees (p : SourceProgram) := testRead p fun r =>
  letI : DecidableEq Ty := Ty.decEq
  letI : DecidableEq r.input.chapterSetting.Ty := inferInstanceAs (DecidableEq MT)
  letI := r.built.typeSys
  callReading r.built.source r.params MT.owned r.calls.functions

#guard [multi, goodCopy, validIndex, scalar, pathName, supplies].all agrees
#guard !agrees dup && !agrees indexed
#guard agrees slicing

-- Even a different store cannot supply the integer required by tooBig.
example (I : ChapterInput) (w : Owned) (ok : I.typed w (.owned (.int 8 false)) = true)
    (value : ∃ b s, w = .int b s 256) : False := by
  obtain ⟨b,s,rfl⟩ := value
  have fits : (Ty.int 8 false == Ty.int b s && inRange b s 256) = true :=
    ChapterInput.proper_of_typed ok
  change (8 == b && false == s && inRange b s 256) = true at fits
  simp only [Bool.and_eq_true, beq_iff_eq] at fits
  obtain ⟨⟨rfl,rfl⟩,bad⟩ := fits
  exact absurd bad (by decide)

#guard complete (carrying "10_u64") && faults (carrying "10_u64") == ["requires","states"]

end Kernel.ReadProgram.Fixtures.Review2428
