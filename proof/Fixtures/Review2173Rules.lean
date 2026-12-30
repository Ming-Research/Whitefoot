import Fixtures.Review2173Reading

namespace Review2173
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader
def bindingCase (row : String) := bundle ("interface Touch {
  fn touch(x: &u64, y: &u64) -> result: unit " ++ row ++ ";
}

fn assign(x: &u64, y: &u64) -> result: unit reads(y), writes(x) {
  set x^ = y^;
  return unit;
}

binding Acting : Touch {
  touch = assign;
}

fn main() -> result: unit pure {
  return unit;
}
")
def invCase (bound : String) := bundle ("struct Pair<T" ++ bound ++ "> {
  x: T;
  y: T;
  invariant ordered(p): p.x <= p.y;
}

fn main() -> result: unit pure {
  return unit;
}
")
def inspect (p : SourceProgram) :=
  (observations p, p.records.map record, (clauseChecks p).take 3, ((R p).invariantFailures p).length, sample p)
#eval ((["reads(y), writes(x)", "reads(x), writes(y)", "pure"].map (inspect ∘ bindingCase)),
  ["",": copy",": Int",": Float"].map (inspect ∘ invCase))
end Review2173

namespace Review2173
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader

def certCase (step : String) := bundle ("fn main(n: u64) -> result: unit pure {
  invariant low: 0_u64 <= n" ++ (if step.isEmpty then ";\n" else " {
    use " ++ step ++ ";
  }
") ++ "  return unit;
}
")

def heldCase := bundle "fn main(v: u64, n: u64, m: u64) -> r: u64 pure contract {
  requires v < n;
  requires forall f(q in 0_u64..n): q <= m;
} {
  invariant small: v <= m {
    use f(v);
  }
  return v;
}
"

def certTest (p : SourceProgram) :=
  let a := R p
  (checksPass a p, p.records.all record, domain p,
   (a.source p).fns.flatMap fun f => (statementsOf f).filterMap fun (pos,_) =>
      ((a.stateParams p).localInvariant f pos).map fun inv => (inv.certificate.getD []).length)
#eval ((["", "missing(0_u64)", "(2_u64 < 1_u64)", "(0_u64 <= n)"].map (certTest ∘ certCase)), certTest heldCase)
end Review2173

namespace Review2173
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader
def concrete (ty : String) := bundle ("struct Pair<T: copy> {
  x: T;
  y: T;
  invariant ordered(p): p.x <= p.y;
}

fn main(a: Pair<" ++ ty ++ ">) -> result: unit pure {
  return unit;
}
")
def wrongMove (generic : Bool) (moveIt : Bool) := bundle ("fn identity" ++ (if generic then "<T: copy>" else "") ++
  "(x: u64) -> result: u64 pure {
  return " ++ (if moveIt then "move " else "") ++ "x;
}

fn main() -> result: unit pure {
  return unit;
}
")
#eval (["u64","f64","bool"].map (inspect ∘ concrete),
  [false,true].flatMap fun g => [false,true].map fun b => inspect (wrongMove g b))
end Review2173

namespace Review2173
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader
#eval (stages heldCase, [false,true].map fun g => stages (wrongMove g true))
#guard [false,true].map (fun g => let p := wrongMove g true; checksPass (R p) p) == [false,true]
#guard [false,true].map (fun b => let p := concrete (if b then "f64" else "u64"); checksPass (R p) p) == [true,true]
#guard ["reads(y), writes(x)", "reads(x), writes(y)", "pure"].map (fun x =>
  let p := bindingCase x; checksPass (R p) p) == [true,true,false]
#guard ["missing(0_u64)", "(2_u64 < 1_u64)", "(0_u64 <= n)"].all fun x =>
  certTest (certCase x) == (true,true,"[]",[1])
end Review2173
