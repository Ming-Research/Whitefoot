import Fixtures.ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures
local instance : DecidableEq Ty := Ty.decEq

def prerequisite (explicitRead : Bool) := bundle ("fn main(v: &u64, w: &u64) -> result: unit " ++
  (if explicitRead then "reads(v), " else "") ++ "writes(w) contract {
  requires v^ < 9_u64;
} {
  set w^ = 1_u64;
  return unit;
}
")

def underRows (p : SourceProgram) :=
  let r := project (inputs p none 64) p
  letI := r.built.typeSys
  let v : RPlace Ty := ⟨.refParam "v", []⟩
  let w : RPlace Ty := ⟨.refParam "w", []⟩
  (r.calls.functions.fn? "main").map fun f =>
    let atEntry := r.calls.nodeStates f.name 0
    (rowApart f.boundary atEntry v w,
     coversApart f.boundary.rowCovers f.boundary atEntry v w)

def rowProbe (p : SourceProgram) := (domain p, sample p, underRows p)

def selects (kind : String) := bundle ("fn main(a: &" ++ kind ++ ") -> result: u64 reads(a) {
  return a^.len;
}
")

def testRange (p : SourceProgram) :=
  let r := project (inputs p none 64) p
  let signature := (r.built.callable? "main").bind (signatureOf r.built r.outer r.input.chapterSetting some)
  (domain p, sample p, signature.map fun s => s.params.map fun x =>
    (x.2.2,(s.ranges.lookup x.1).isSome, (r.input.chapterSetting.referent x.2.1).map fun t =>
      (r.input.chapterSetting.entryElement t).isSome))

#guard [false,true].map (rowProbe ∘ prerequisite) ==
  [("[]", (true, []), some (true, false)), ("[]", (false, [22]), some (true, true))]
#guard ["[u64]","Run<u64>","Entries<u64>"].map (testRange ∘ selects) ==
  [("[]", (true, []), some [(true, true, some false)]), ("[]", (true, []), some [(true, true, some false)]),
   ("[]", (true, []), some [(true, true, some true)])]
end ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures
local instance : DecidableEq Ty := Ty.decEq

theorem requirementConflict {p : SourceProgram} (apart : underRows p = some (true,false)) :
    let r := project (inputs p none 64) p
    letI := r.built.typeSys
    ¬ RowAloneSeparates r.calls.functions r.calls.nodeStates := by
  intro r law
  unfold underRows at apart
  obtain ⟨f, found, eq⟩ := Option.map_eq_some_iff.mp apart
  obtain ⟨yes,no⟩ := Prod.mk.inj eq
  exact Bool.false_ne_true (no.symm.trans (law f (List.mem_of_find?_eq_some found) 0 _ _ yes))

def fields (aliasing : Bool) := bundle ("struct Pair {
  left: u64;
  right: u64;
}

fn put(dst: &Pair, src: &Pair) -> result: unit writes(dst.left), reads(src.right) {
  set dst^.left = src^.right;
  return unit;
}

fn main() -> result: unit pure {
  let a = Pair(left: 1_u64, right: 2_u64);
  let b = Pair(left: 3_u64, right: 4_u64);
  let result_of_put = put(dst: &a, src: &" ++ (if aliasing then "a" else "b") ++ ");
  return unit;
}
")

#guard [true,false].all fun a => domain (fields a) == "[]" && sample (fields a) == (false,[22])
end ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

def parameters (other : String) := bundle ("fn main(x: u64, " ++ other ++ ": u64) -> result: u64 pure {
  return x;
}
")

def deadField (moved : Bool) := bundle ("fn main(a: Array<Box<u64>, 2>) -> result: u64 pure {
  let size = a.len;
" ++ (if moved then "  let b = move a;
" else "") ++ "  return size;
}
")

def measuredClause := bundle "fn main(a: &Array<u64, 2>) -> result: unit pure {
  for (
    i in 0_u64..2_u64,
    apart(p, q) {
      use (p < q);
      use (q < a^.len);
    }
  ) {
    let x = i;
  }
  return unit;
}
"

def stepEnd : ProofUse → String
  | .cmp _ _ (.field _ _) => "field"
  | .cmp _ _ (.measure _ _) => "measure"
  | _ => "other"

def stepForms (p : SourceProgram) :=
  let a := R p
  ((a.certified p).map fun loop => loop.steps.map stepEnd,
    (a.source p).fns.flatMap fun f => (statementsOf f).filterMap fun x =>
      ((a.stateParams p).separation f x.1).map fun c => c.steps.map stepEnd)

def unused := bundle "fn main(x: u64, x: u64) -> result: unit pure {
  return unit;
}
"

#guard [parameters "y",deadField true,deadField false].all fun p => checksPass (R p) p
#guard !(R (parameters "x")).readable (parameters "x")
#guard sample unused == (false,[1,9])
#guard stepForms measuredClause == ([["other","field"]],[["other","measure"]])
#guard stepCounts measuredClause && !checksPass (R measuredClause) measuredClause

def clauseChecks (p : SourceProgram) :=
  let a := R p
  let c := a.symbolic p
  let st := statesOf c (a.derives p)
  [a.readable p,p.records.all record,
   SafetyControls.isAccept (Modules.check a.moduleParams (a.fuel p) a.select a.judgments a.instances a.suppliedDecl (a.modules p)),
   (incompleteFlow (a.params p) (a.source p) c st).isEmpty,
   (missingCalls (a.params p) (a.stateParams p) (a.source p) c).isEmpty,
   (unformedSteps c (a.derives p) st).isEmpty, SafetyControls.headersPass c (a.derives p),
   (stateRejections (a.stateParams p) (a.source p) c (a.derives p)).isEmpty,
   (sourceRejections (a.params p) (a.source p) (a.typing p)).isEmpty,
   (a.certified p).all fun l => ((a.judges p).certificate l).isNone]
#guard [measuredClause,unused,ParallelVariants.fill false,ParallelVariants.fill true].map clauseChecks ==
  [[true,true,true,true,true,true,true,true,true,false],
   [true,true,false,true,true,false,true,true,true,true],
   [true,true,true,true,true,true,true,true,true,false],
   [false,true,true,true,true,true,true,true,true,true]]
end ProgramReader
