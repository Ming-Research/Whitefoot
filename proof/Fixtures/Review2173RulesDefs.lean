import Fixtures.Review2173ReadingDefs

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
  (functionChecks a p, p.records.all recordPasses, domain p,
   (a.source p).fns.flatMap fun f => (statementsOf f).filterMap fun (pos,_) =>
      ((a.stateParams p).localInvariant f pos).map fun inv => (inv.certificate.getD []).length)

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

end Review2173

namespace Review2173
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader

-- REL-3 forms the symbolic comparison and drops it when inactive.
def concreteCarries (name : String) :=
  let p := concrete name
  let r := project (inputs p none 64) p
  (r.calls.points.bodies.prog.head?.bind fun b => b.params.head?).map fun a =>
    (r.built.carrying.carries (.owned a.2.1)).length

end Review2173

namespace Review2173
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader

def indexBinding (first second index : String) := bundle ("interface Lookup {
  fn pick(row: &Array<u64, 4>, " ++ first ++ ": u64, " ++ second ++ ": u64) -> result: u64 reads(row[" ++ index ++ "]) contract {
    requires " ++ index ++ " < 4_u64;
  };
}

fn at_index(row: &Array<u64, 4>, i: u64, j: u64) -> result: u64 reads(row[i]) contract {
  requires i < 4_u64;
} {
  return row^[i];
}

binding Acting : Lookup {
  pick = at_index;
}

fn main() -> result: unit pure {
  return unit;
}
")

end Review2173

namespace Review2173
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader

-- The same proof text refers to different requirement ordinals.
def twoScopes (missing : Bool) := bundle ("fn other(v: u64, n: u64, m: u64) -> r: u64 pure contract {
  requires forall " ++ (if missing then "g" else "f") ++ "(q in 0_u64..n): q <= m;
  requires v < n;
} {
  invariant small: v <= m {
    use f(v);
  }
  return v;
}

fn main(v: u64, n: u64, m: u64) -> r: u64 pure contract {
  requires v < n;
  requires forall f(q in 0_u64..n): q <= m;
} {
  invariant small: v <= m {
    use f(v);
  }
  return v;
}
")

end Review2173
