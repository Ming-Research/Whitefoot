import Fixtures.ReadingProbe
import Fixtures.ProgramSource
import Whitefoot.ReadProgram.Parallel.Defs
import Whitefoot.StateReadingProof

namespace Kernel.ReadProgram.Probes
open Fixtures

-- The body reader visits reachable statements. The projections also
-- quantify over the written statements following a return.
def afterReturn (s : String) := bundle ("fn main() -> result: unit pure {\n  return unit;\n  " ++ s ++ "\n}\n")
def afterArm := bundle "enum Choice {\n  First(x: u64);\n}\n\nfn main() -> result: unit pure {\n  let c = Choice::First(x: 1_u64);\n  return unit;\n  match c {\n    First(y: a) => {\n      return unit;\n    }\n  }\n}\n"
def afterSplit := bundle "struct Cell {\n  x: u64;\n}\n\nfn main() -> result: unit pure {\n  let c = Cell(x: 1_u64);\n  return unit;\n  let Cell(y: a) = move c;\n}\n"
def afterDup := bundle "struct Cell {\n  x: u64;\n  x: u8;\n}\n\nfn main() -> result: unit pure {\n  return unit;\n  let c = Cell(x: 1_u64);\n  let Cell(x: a) = move c;\n}\n"
def afters := [afterArm,afterSplit,afterDup,
  afterReturn "let x = 1_u64;\n  let y = propagate x;",
  afterReturn "let x = 1_u64;\n  let y = &x + &x;",
  afterReturn "let x = array_filled::<u64, 2>();",
  afterReturn "let x = False(value: 1_u64);",
  afterReturn "let x = 1_u8 + 1_u64;",
  afterReturn "let x = 1_u8;\n  let y = Ok<u64, Overflow>(value: &x);"]
#guard afters.map (fun p => probe p) == [
  ["arm","expressions","TYPE-5"], ["destructure","expressions"],
  ["split","construct","fields","TYPE-6"], ["propagate","expressions"],
  ["plain","expressions","TYPE-5"], ["arity"], ["nullary"], ["expressions"], ["plain","TYPE-5"]]
#guard arityAtLet (afterReturn "let x = array_filled::<u64, 2>();") 1

def repeatedNames := bundle "fn main() -> (a: u8, a: u64) pure {\n  return 1_u8, 2_u64;\n}\n"

-- Each result of a list is looked up by its ordinal, so two of one name keep
-- their own types.
def packedByOrdinal : Bool := Id.run do
  let .ok r := readParallel given repeatedNames | return false
  let some f := r.built.source.fn? "main" | return false
  let some d := r.params.declared f.name | return false
  let σ := r.input.chapterSetting
  let u := MT.owned Ty.u8
  let w := Owned.int 8 false 1
  return r.unread.isEmpty && f.results == ["0","1"] &&
    (σ.field d.resultTy "1").map Prod.fst == some 1 &&
    (show Option MT from fieldTyOf (σ := r.input.chapterSetting) (some d.resultTy) "0") == some u &&
    σ.typed w u && σ.typed (packResults [w,Owned.int 64 false 2]) d.resultTy && !σ.typed (packResults [w,w]) d.resultTy
#guard packedByOrdinal

def missingBinding (src : SourceProgram) : Bool := Id.run do
  let .ok r := readParallel given src | return false
  return r.unread.isEmpty && r.built.source.fns.any fun f =>
    (statementsOf f).any fun (pos,s) =>
      (introduced r.code.base.params r.params r.built.source f pos s).any (·.2.isNone)

#guard missingBinding (afterReturn "let x = 1_u8 + 1_u64;")

-- The component of a generated nominal name preserves the space
-- in a directory name. The row decoder splits at this space too.
def spaceGraph := Kernel.Modules.Fixtures.Forms.inputOf (.graph ["my dir"]) [["my dir"]]
  [((["my dir"],"modules.wfg"), "pkg: [];\n\nentry main = pkg::run;\n"),
   ((["my dir"],"module.wfm"),"public fn run() -> result: unit pure doc \"Runs.\";\n"),
   ((["my dir"],"main.wf"),"struct Foo {\n  value: u64;\n}\n\nfn run() -> result: unit pure {\n  return unit;\n  let x = cvt::<Foo, u64>(1_u64);\n}\n")]
def spaceWitness : Bool := Id.run do
  let g := { given with entry := some (.decl ⟨["my dir"], []⟩ "run") }
  let .ok r := readParallel g spaceGraph | return false
  let src := r.built.source
  return r.unread.isEmpty && src.fns.any fun f => (typedExprs f).any fun (_,e) =>
    !rowKeyRead r.code.base.params src e
#guard spaceWitness
end Kernel.ReadProgram.Probes

namespace Kernel.ReadProgram.Probes
#guard (repeatedNames :: spaceGraph :: afters).all fun p => (ReadRecords.unreadProgram p).isEmpty
end Kernel.ReadProgram.Probes
