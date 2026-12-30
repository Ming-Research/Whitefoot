import Fixtures.ProgramEntryCall
import Fixtures.Review2173Rules
import Whitefoot.ReadProgram.StorageQuestions

namespace Review2173.Mend
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader
local instance mendEq : DecidableEq Ty := Ty.decEq

def field (formal : String) (writing : Bool) := bundle ("struct Pair {
  left: u64;
  right: u64;
}

interface Touch {
  fn touch(pair: &Pair) -> answer: u64 " ++ formal ++ ";
}

fn update(actual: &Pair) -> output: u64 " ++ (if writing then "writes(actual.left) {
  set actual^.left = 1_u64;
  return 3_u64;" else "reads(actual.left) {
  return actual^.left;") ++ "
}

binding FieldTouch : Touch {
  touch = update;
}

fn main() -> result: unit pure {
  return unit;
}
")

def scaled (step : String) := bundle ("fn main(n: u64, x: u64, y: u64) -> result: unit pure contract {
  requires n <= 100_u64;
  requires x <= 100_u64;
  requires y <= 100_u64;
  requires x <= y;
} {
  let sx = n * x;
  let sy = n * y;
" ++ (if step.isEmpty then "" else "  invariant scaled: sx <= sy {
    use " ++ step ++ ";
  }
") ++ "  return unit;
}
")

def usingFact (step : String) := bundle ("fn main(a: u64, upper: u64, limit: u64) -> result: u64 pure contract {
  requires a < upper;
  requires forall low(t in 0_u64..upper): t <= limit;
} {
  invariant bounded: a <= limit {
    use " ++ step ++ ";
  }
  return a;
}
")

def generic (call : Bool) := bundle ("fn first<T: copy>(x: T) -> result: T pure {
  return x;
}

fn main() -> result: u64 pure {
  return " ++ (if call then "first::<u64>(x: 3_u64)" else "3_u64") ++ ";
}
")

def storage := bundle "fn main(a: Array<Box<u64>, 2>, b: Array<u64, 2>) -> result: u64 pure {
  let spare = move a;
  let k = 1_u64;
  return b[k];
}
"

def ask := Id.run do
  let p := storage
  let r := project (inputs p none 64) p
  let c : Started SiteCode := ⟨r.code,argStart,argFormed⟩
  let some u := stepBy c {} (Machine.start c) [] | return none
  let some m := stepBy c {} u [] | return none
  let some st := m.strand? [] | return none
  let some f := st.frames.head? | return none
  let some (i,j) := r.code.nodeOf r.calls.points.bodies f.point | return none
  let report := fun x =>
    let a : RPlace Ty := ⟨.binding x,[]⟩
    (r.proves i j (.ltLen (.at 0) a),r.proves i j (.leLen (.at 0) a),
      wordAt m.store (.binding f.act x) Layout.len)
  return some (checksPass (R p) p,i,j,report "a",report "b")

def detail (p : SourceProgram) :=
  let a := R p
  (checksPass a p,a.readable p,p.records.all record,domain p,stages p,
    SafetyControls.isAccept (Modules.check a.moduleParams (a.fuel p) a.select a.judgments a.instances a.suppliedDecl (a.modules p)))
#eval ask
#eval [true,false].map fun w => ["writes(pair.left)", "writes(pair)", "writes(pair.right)", "reads(pair.left)", "reads(pair)"].map fun row => detail (field row w)
#eval ["","n times (x <= y)","n times (y < x)"].map fun st => (detail (scaled st),certTest (scaled st))
#eval ["low(a)","low(a, a)","gone(a)","low(a);\n    use (1_u64 < 0_u64)","low(a);\n    use low(a)"].map fun st => certTest (usingFact st)
#eval [true,false].map fun call => (observations (generic call), detail (generic call))
#eval ["u8","i32","f32","Bool"].map fun name => (detail (concrete name),concreteCarries name)
#eval [false,true].map fun m => (atReturn m)
end Review2173.Mend
