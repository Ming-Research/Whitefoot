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
  match localComposition p with
  | .accept => "ok"
  | .reject r => r.rule
  | _ => "other"

def tests := [dup, badMove, goodCopy, doubles, tooBig, collision, Kernel.ReadProgram.Fixtures.Declarations.indexed, sliced, pathName, constants, carrying "4_u64", twice]

-- Each owner has its own name domain, including unused declarations.
def nameDomains := [
  extra "struct Pair {\n  x: u8;\n  x: u8;\n}",
  extra "enum Pick {\n  A();\n  A();\n}",
  extra "enum Pick {\n  A(x: u8, x: u8);\n}",
  extra "enum Pick {\n  A(x: u8);\n  B(x: u8);\n}"]

#guard nameDomains.map modVerdict == ["TYPE-6", "TYPE-6", "TYPE-6", "ok"]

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
#guard ((casesToRead.drop 12).flatMap probe).eraseDups == ["signatures","keys","entry","used","fieldNames","variantNames","constants","atParameters","writes","reads","placed"]

#guard tests.all fun p => Kernel.ReadProgram.Fixtures.Declarations.complete p && recordsOK p
#guard tests.map modVerdict == ["TYPE-6","ok","ok","TYPE-6","CONST-1","TYPE-6","ok","ok","ok","ok","ok","ok"]
#guard tests.map faults == [["steps"],["ownership","steps"],[],[],[],["steps"],["EFF-1"],["EFF-2"],[],[],[],[]]
#guard [variants, splitFields].all fun p => Kernel.ReadProgram.Fixtures.Declarations.complete p && recordsOK p && modVerdict p == "TYPE-6"
#guard [variants, splitFields].map probe == [["variantNames"], ["fieldNames"]]

def clear (p : SourceProgram) := recordsOK p && modVerdict p == "ok" && (faults p).isEmpty
#guard [runTy, rangeTy, validIndex, scalar, slicing, pathName, validWrite].all refusedProcess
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
#guard testRead Kernel.ReadProgram.Fixtures.Declarations.indexed fun r => r.built.source.decls.any fun d =>
  d.prod == "fn_decl" && !writesRead r.input.chapterSetting d && !readsRead r.input.chapterSetting d "a"

#guard testRead collision fun r => r.built.source.decls.any fun d =>
  let f := readFn d
  let post := fun ctx => (invariantPositions r.input.chapterSetting.toRelSetting ctx).any fun pos =>
    pos.1 == "x" && pos.2.2 == .postcondition
  d.prod == "fn_decl" && f.params.contains "x" && (r.params.entry f).any fun s =>
    !post (writtenCtx d s) && post s.ctx && (r.params.declared f.name).any (post ·.ctx)

#guard [scalar, constants, carrying "4_u64", pathName].all fun p => testRead p fun r =>
  (Code.consts r.code).isEmpty && r.built.constants.any fun c =>
    let x := constantName c.id
    (r.input.chapterSetting.constant x).any (fun t => r.input.chapterSetting.typed c.value t.1) &&
      ((Machine.start r.code).store.get? ⟨.constant x, []⟩).isNone
#guard execute scalar == "3" && execute (carrying "4_u64") == "4"
#guard testRead pathName fun r => r.built.constants.any fun c =>
  let x := constantName c.id
  (r.input.consts x).isSome && !(x.toList.any [' ', '#', '?', '^', '&'].contains)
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
#guard [reuse, multi].all refusedProcess
#guard [reuse, multi].all fun p => clear p && probe p == []
#guard recordsOK shadow && modVerdict shadow == "TYPE-6"
#guard Kernel.ReadProgram.Fixtures.Declarations.complete supplies && probe supplies == []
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
#guard !agrees dup && !agrees Kernel.ReadProgram.Fixtures.Declarations.indexed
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

#guard Kernel.ReadProgram.Fixtures.Declarations.complete (carrying "10_u64") && faults (carrying "10_u64") == ["requires","states"]

end Kernel.ReadProgram.Fixtures.Review2428

namespace Kernel.ReadProgram.Fixtures.Review2428

def underRoot (dir body : String) : SourceProgram :=
  let root := [dir]
  Kernel.Modules.Fixtures.Forms.inputOf (.graph root) [root]
    [((root, "modules.wfg"), "pkg: [];\n\nentry main = pkg::run;\n"),
     ((root, "module.wfm"), "public fn run() -> result: u64 pure doc \"Runs.\";\n"),
     ((root, "main.wf"), body)]

def namedSize (dir : String) := underRoot dir
  "const size: u64 = 3_u64;\n\nfn run() -> result: u64 pure {\n  return size;\n}\n"

def sizeKeys (dir : String) : Option (List String) := do
  let p := namedSize dir
  let r ← (readParallel (choose p) p).toOption
  guard r.unread.isEmpty
  r.built.constants.mapM fun c => do
    let x := constantName c.id
    guard ((r.input.consts x).isSome && !(x.toList.any [' ', '#', '?', '^', '&'].contains))
    return x

#guard ["dir", "x#","x~1","x~~","x#~ ?^&$"].all fun dir =>
  (sizeKeys dir).any (·.length == 1) && execute (namedSize dir) == "3"
#guard sizeKeys "x#" != sizeKeys "x~1"

def twoSizes (dir : String) := underRoot dir
  ("fn f<const n: u64>() -> result: u64 pure contract {\n  ensures result == n;\n} {\n  return n;\n}\n\n" ++
   "fn run() -> result: u64 pure {\n  let x = f::<4>();\n  let y = f::<3>();\n  return y;\n}\n")

def distinctSizes (dir : String) : Bool :=
  let p := twoSizes dir
  execute p == "3" && testRead p fun r =>
    let keys := r.built.constants.map fun c => constantName c.id
    keys.eraseDups.length == 2 && keys.all fun x => (r.input.consts x).isSome

#guard distinctSizes "dir"
#guard distinctSizes "x#~ ?^&$"

def nominalSize (dir : String) := underRoot dir
  ("struct Cell {\n  v: u64;\n}\n\nfn get(c: Cell) -> result: u64 pure {\n  return c.v;\n}\n\n" ++
   "fn run() -> result: u64 pure {\n  let c = Cell(v: 3_u64);\n  let n = get(c: c);\n  return n;\n}\n")

#guard execute (nominalSize "dir") == "3"
#guard execute (nominalSize "x#~ ?^&$") == "3"

end Kernel.ReadProgram.Fixtures.Review2428

namespace Kernel.ReadProgram.Fixtures.Review2428

/-- The caller has an instance key containing the directory. Both calls
select the same external declaration with opposite argument orders. -/
def hostProgram (dir : String) (adjacent : Bool) : SourceProgram :=
  let between := if adjacent then "" else "  if a == 0_u64 {\n    return a;\n  }\n"
  let root := [dir]
  let std := Modules.Reader.stdDir
  Modules.Fixtures.Forms.inputOf (.graph root) [root, std, std ++ ["a"]]
    [((root, "modules.wfg"), "pkg: [std::a];\n\nentry main = pkg::run;\n"),
     ((root, "module.wfm"), "public fn run() -> result: u64 pure doc \"Runs.\";\n"),
     ((root, "main.wf"),
       "fn ask(x: u64, y: u64) -> result: u64 pure {\n  let a = std::a::probe(p: x, q: y);\n" ++ between ++ "  let b = std::a::probe(p: y, q: x);\n  return b;\n}\n\nfn run() -> result: u64 pure {\n  let n = ask(x: 3_u64, y: 7_u64);\n  return n;\n}\n"),
     ((std, "modules.wfg"), "pkg::a: [];\n"),
     ((std ++ ["a"], "module.wfm"),
       "public fn probe(p: u64, q: u64) -> result: u64 pure doc \"Asks.\";\n")]

/-- Adjacent calls form a site. Even in source order each member has
its own origin and makes its first call. With an intervening return branch the
two calls instead use successive inputs of the initial origin. -/
def hostTrace (dir : String) (adjacent : Bool) : Bool := Id.run do
  let p := hostProgram dir adjacent
  let .ok r := readParallel (choose p) p | return false
  let word := Owned.int 64 false
  let outcome := fun (o : StrandId) (k : Nat) =>
    Held.owned (word (if o == [1] || k == 1 then 19 else 11))
  let env : Env := { inputs := { hostOutcome := outcome } }
  let .ended [.owned (.int 64 false 19)] m := Kernel.runFrom r.code env 500 (startWith r.code {}) | return false
  let calls := m.trace.toList.filterMap fun e => match e.kind with
    | .hostNow fn args k v ws _ => some (e.origin, fn, args, k, v, ws)
    | _ => none
  let host : Modules.Inst := ⟨.decl ⟨Modules.Reader.stdDir, ["a"]⟩ "probe", [], []⟩
  let key := String.ofList ('@' :: ReadRecords.instanceChars host [])
  let first := if adjacent then [0] else []
  let second := if adjacent then [1] else []
  return calls == [(first, key, [word 3, word 7], 0, .owned (word 11), []),
                   (second, key, [word 7, word 3], if adjacent then 0 else 1, .owned (word 19), [])]

#guard hostTrace "dir" false
#guard hostTrace "x#~ ?^&$" false
#guard hostTrace "dir" true
#guard hostTrace "x#~ ?^&$" true

end Kernel.ReadProgram.Fixtures.Review2428
