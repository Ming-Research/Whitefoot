import Fixtures.ProgramStates
import Fixtures.ProgramCallables
import Whitefoot.StateReadingProof
import Whitefoot.ReadProgram.Parallel.Defs

namespace Kernel.ReadProgram.Fixtures.Declarations

def mainText := "fn main() -> result: unit pure {\n  return unit;\n}\n"
def extra (s : String) := bundle (s ++ "\n\n" ++ mainText)
def dup := extra "fn f(x: u8, x: &u64) -> r: unit pure {\n  return unit;\n}"
def badMove := extra "fn f(x: &u8) -> r: unit pure {\n  let y = move x;\n  return unit;\n}"
def goodCopy := extra "fn f(x: &u8) -> r: unit pure {\n  let y = x;\n  return unit;\n}"
def doubles := extra "struct Pair {\n  x: u8;\n  x: u8;\n}\n\nenum Pick {\n  A();\n  A();\n}"
def tooBig := bundle "fn f<const n: u8>() -> r: unit pure {\n  return unit;\n}\n\nfn main() -> result: unit pure {\n  let a = f::<256>();\n  return unit;\n}\n"
def collision := extra "struct Cell {\n  v: u64;\n  invariant small(c): c.v <= 3_u64;\n}\n\nfn f(x: Cell) -> x: Cell pure {\n  return x;\n}"
def sep := bundle "fn main() -> result: unit pure {\n  for (\n    i in 0_u64..4_u64,\n    apart(a, b) {\n      use (a < b);\n    }\n  ) {\n    let m = 0_u64;\n  }\n  return unit;\n}\n"

def probe (p : SourceProgram) : List String :=
  let given := match p.main with
    | .graph root => { given with entry := some (.decl ⟨root, []⟩ "run") }
    | _ => given
  let b := builtOf given p
  let o := outerOf b
  let prm := rowInputs b o (selectedOf b)
  let I := chapterInput b o prm
  let σ := I.chapterSetting
  letI : DecidableEq I.chapterSetting.Ty := inferInstanceAs (DecidableEq MT)
  let sp := stateParams b o prm I
  let fs := b.source.fns
  let ds := b.source.decls
  let fail (key : String) (ok : Bool) := if ok then [] else [key]
  let pos := fun ctx => (invariantPositions σ.toRelSetting ctx).map fun a => (a.1,a.2.2)
  let nodes := ds.flatMap fun d =>
    let f := readFn d
    let res := (sp.declared f.name).map (·.resultTy)
    ((writtenParams d).map fun (x,n,k) =>
      (n, writtenPart (σ := σ) k ((sp.entry f).bind fun s => (s.params.lookup x).map (·.1)))) ++
    ((writtenResults d).map fun (x,n) => (n, if f.results.length == 1 then res else fieldTyOf (σ := σ) res x))
  let typeAt := fun n => ((nodes.find? fun z => z.1.same n).bind (·.2))
  fail "empty" (!fs.isEmpty) ++ fail "unread" (unreadData given p).isEmpty ++
  fail "body" (readCalls b o []).isSome ++
  fail "program" (I.inv.decls.length == b.inv.decls.length) ++
  fail "functionKeys" (decide (fs.map SourceFn.name).Nodup) ++
  fail "signatures" (ds.all (signatureRead sp typeAt)) ++
  (I.inv.decls.flatMap fun (id,_) => ((I.inv.find? id).toList.flatMap fun d =>
    fail "variantNames" (decide (d.variants.map (·.name)).Nodup) ++
    fail "fieldNames" (decide (d.fields.map (·.name)).Nodup && d.variants.all fun v => decide (v.fields.map (·.name)).Nodup))) ++
  (b.constants.flatMap fun c =>
    let x := constantName c.id
    fail "constNames" (!(I.consts x).isSome || x.toList.all fun k => ![' ', '#', '?', '^', '&'].contains k) ++
    fail "constants" ((prm.constant b.source x).any fun w => (σ.constant x).any fun t => σ.typed w t.1)) ++
  (ds.flatMap fun d =>
    let f := readFn d
    fail "derived" (d.paramsShaped && d.tokens.all Tok.readable && ascending 0 d.tokens) ++
    fail "carried" (writtenInvariants d).isSome ++
    fail "writes" (writesRead σ d) ++ fail "reads" (f.params.all (readsRead σ d)) ++
    fail "ranges" (rangesRead sp d) ++
    fail "contract" (d.prod != "fn_decl" || f.results.length != 1 ||
      ((writtenContract d).isSome && (readContract sp d).any fun c => (sp.entry f).any fun s =>
        s.contract.params == c.params && s.contract.result == c.result && s.contract.ensures.length == c.ensures.length))) ++
  (fs.flatMap fun f =>
    fail "keys" (decide (bindingRoots f).Nodup) ++ fail "entry" (entryRead sp f) ++
    fail "declared" (declaredRead sp f) ++ fail "used" (referencesCopied f) ++
    fail "parameters" (f.params.all fun x => (referentBinding x).isNone && !declaredInBody x) ++
    fail "source" (σ.rowOp f.name).isNone ++ fail "component" ((σ.component f.name).contains f.name) ++
    fail "inPlace" ((fnPositions f).all (operandsAt prm sp b.source f)) ++
    ((statementsOf f).flatMap fun (q,t) =>
      fail "headers" ((sp.headerInvariants f q).length == (t.stmt.kids.filter (·.prod == "header_invariant")).length) ++
      fail "locals" ((sp.localInvariant f q).isSome == (t.stmt.prod == "invariant_stmt")) ++
      fail "separations" ((sp.separation f q).isSome == (t.stmt.kids.any (·.prod == "apart_clause")))) ++
    match (ds.find? fun d => d.prod == "fn_decl" && (readFn d).name == f.name), sp.entry f, sp.declared f.name with
    | some d, some s, some g =>
      let req := fun ctx => (pos ctx).filter (·.2 == .requirement)
      fail "placed" (((σ.rowWrites f.name) ++ (rowRegions b o .reads f.name)).all fun (x,r) =>
        s.params.any fun a => a.1 == x && a.2.2 && (σ.referent a.2.1).any fun t => r.typedAt σ t) ++
      fail "entered" (req s.ctx == req {params := s.params.map fun a => (a.1,a.2.1)}) ++
      fail "required" (req s.ctx == req g.ctx) ++
      fail "called" (pos g.ctx == pos {g.ctx with written := (σ.rowWrites f.name).map (·.1), supplied := false}) ++
      fail "atParameters" ((pos s.ctx ++ pos g.ctx).all fun a => !f.params.contains a.1 || (pos (writtenCtx d s)).contains a) ++
      fail "carriers" (s.ctx.params.all fun a => (σ.carries a.2).isEmpty || (σ.referent a.2).isNone)
    | _,_,_ => ["functions or missing signature"]) ++
  fail "supplied" ((o.apps.map (·.1.id) ++ b.callables.map (·.name)).all fun x => (OpFamily.ofSpelling? x).isNone)

def indexed := extra "const i: u64 = 0_u64;\n\nfn f(a: &Array<u8, 3>) -> r: unit reads(a[i]), writes(a[i]) {\n  return unit;\n}"
def sliced := extra "fn f(a: &Array<u8, 3>, i: u64, j: u64) -> r: unit reads(a[i..j][i]) {\n  return unit;\n}"
def pathName : SourceProgram :=
  let root := ["a b"]
  Kernel.Modules.Fixtures.Forms.inputOf (.graph root) [root]
    [((root, "modules.wfg"), "pkg: [];\n\nentry main = pkg::run;\n"),
     ((root, "module.wfm"), "public fn run() -> result: unit pure doc \"Runs.\";\n"),
     ((root, "main.wf"), "const size: u64 = 3_u64;\n\nfn run() -> result: unit pure {\n  return unit;\n}\n")]

-- Same spelling, different declarations. Check both the match-arm lookup
-- and the actual initial roots, including the absence of a bare alias.
#guard
  let b := builtOf given twice
  (readCalls b (outerOf b) []).any fun data =>
    let code := data.points.code
    let st := (Machine.start code).store
    let expected : List (String × Owned) :=
      [(constantName (.named (.decl moduleA "size")), .int 64 false 1),
       (constantName (.named (.decl moduleB "size")), .int 64 false 2)]
    Code.consts code == expected && (st.root? (.constant "size")).isNone &&
      expected.all fun (x, v) =>
        code.base.params.constant b.source x == some v &&
        st.root? (.constant x) == some (.owned v)

def casesToRead := [constants, twice, generic, contracts, rows, mutual_, counting "5_u64" "3_u64", carrying "4_u64", sep,
  shifted "ishr.wrap", outside, goodCopy, dup, badMove, doubles, tooBig, collision, indexed, sliced, pathName]

#guard casesToRead.map probe == List.replicate 12 [] ++
  [["signatures", "keys", "entry"], ["used"], ["fieldNames", "variantNames"], ["constants"],
   ["atParameters"], ["writes", "reads"], ["placed"], ["constNames"]]

-- Unsupported relation terms must leave a diagnostic in the ordinary read.
def badContract := extra "fn f(x: u8) -> r: unit pure contract {\n  requires move x == x;\n} {\n  return unit;\n}"
def badInvariant := extra "struct Boxed {\n  v: u64;\n  invariant test(c): move c.v == c.v;\n}"

#guard (unreadData given badContract).any (·.form == .unreadContract)
#guard (unreadData given badInvariant).any (·.form == .unreadClause)

-- A failed entailment still has a reading.
#guard probe (carrying "10_u64") == []

-- Isolate the missing referent in the signature equation. The target
-- cannot be absent, even if a different type map is chosen.
#guard
  let b := builtOf given dup
  let o := outerOf b
  let prm := rowInputs b o (selectedOf b)
  let I := chapterInput b o prm
  let sp := stateParams b o prm I
  b.source.decls.any fun d =>
    let f := readFn d
    (writtenParams d).any fun (x,_,ks) =>
      x == "x" && hasLeaf ks "&" && (sp.entry f).any fun sig =>
        sig.params.length == 2 && sig.params.any (·.2.2) &&
          (writtenPart (σ := I.chapterSetting) ks ((sig.params.lookup x).map (·.1))).isNone

open Kernel.Modules.Fixtures.Forms (mainFile)
def repeated : SourceProgram :=
  { extra "struct Cell {\n  v: u64;\n  invariant small(c): c.v <= 3_u64;\n}" with
    main := .bundle [mainFile,mainFile] }

#guard
  let ds := (builtOf given repeated).source.decls.filter (·.prod == "struct_decl")
  (unreadData given repeated).isEmpty && ds.length == 2 && ds.all (fun d => (writtenInvariants d).isSome)


-- Read through the ordinary site selection too. In particular, compare a
-- constant against the store the interpreter actually starts with.
def complete (p : SourceProgram) : Bool :=
  let g := match p.main with
    | .graph root => { given with entry := some (.decl ⟨root, []⟩ "run") }
    | _ => given
  (readParallel g p).toOption.any fun r => r.unread.isEmpty

#guard complete dup
#guard complete badMove
#guard complete doubles
#guard complete tooBig
#guard complete collision
#guard complete indexed
#guard complete sliced
#guard complete pathName

#guard [constants,carrying "4_u64"].all fun p =>
  (readParallel given p).toOption.any fun r =>
    r.unread.isEmpty && !r.built.constants.isEmpty &&
      Code.consts r.code == r.built.constants.map (fun c => (constantName c.id, c.value)) &&
      r.built.constants.all fun c =>
        let x := constantName c.id
        (r.input.chapterSetting.constant x).any fun t =>
          r.input.chapterSetting.typed c.value t.1

end Kernel.ReadProgram.Fixtures.Declarations
