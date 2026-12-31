import Fixtures.ProgramReader

/-! W2173. Probe the synthetic symbols assigned to value arguments.
Run the declarations below in a temporary copy of Fixtures.ProgramReader
after its own declarations, or import that module as above. -/

namespace SignedArgument2173
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader
local instance : DecidableEq Ty := Ty.decEq

def echoSigned := bundle "fn echo(x: i64) -> result: i64 pure {
  return x;
}

fn main() -> result: i64 pure {
  let y = echo(x: -1_i64);
  return y;
}
"

def pairSigned (second : String) := bundle ("fn pick(x: i64, y: " ++ second ++ ") -> result: i64 pure {
  return x;
}

fn main() -> result: i64 pure {
  let y = pick(x: -1_i64, y: 0_" ++ second ++ ");
  return y;
}
")

def inspectNode (r : Kernel.ReadProgram.Parallel) (i j : Nat) :
    Option (Nat × Nat × List (Nat × Int × Int × List Bool)) := do
  let ps := r.calls.points
  let pt ← ps.sourcePoint i j
  guard (ps.code.nodeOf ps.bodies pt == some (i,j))
  let st ← r.atNode i j
  let f ← r.built.source.fn? pt.fn
  let recBody ← recordBody r.built f
  let bd ← r.built.boundary? recBody.caller
  let part ← (ps.bodies.parts.lookup pt.fn).join
  let nd ← part.body.nodes[j]?
  let ins := ps.inputs r.built r.outer r.input recBody part bd i
  let facts := ins.facts j
  let ints := facts.terms.filterMap fun (k,t) => match k,t with
    | .at n, .lit _ _ z => some (n,z)
    | _,_ => none
  guard (!ints.isEmpty)
  let rows := ints.flatMap fun (n,x) => ints.map fun (m,y) =>
    let q : Query Ty := if n == m then .le (.at n) (.at m) else .lt (.at n) (.at m)
    let o := captureObligation r.input part j st facts q
    (n,x,y,[o.isSome, o.any (r.derive st), ins.raw j q, r.proves i j q,
      (q.toObligation part.body j st).isSome,
      nd.evs.any fun e => e.offsets.contains (.at n),
      ArrivalValues.generated r.calls.cells (r.proves i) part.body j q])
  return (i,j,rows)

def probe (p : SourceProgram) :=
  let r := project (inputs p none 64) p
  (checksPass (R p) p, (r.calls.points.bodies.prog.zipIdx.flatMap fun (b,i) =>
    (List.range b.nodes.length).filterMap (inspectNode r i)))

-- Per mapped node and literal pair report capture translation, its
-- derivation, raw and final answers, ordinary translation, use as an
-- event offset and generation by an event. A diagonal uses ≤.
#eval probe echoSigned
#eval probe (pairSigned "i64")
#eval probe (pairSigned "u64")

#guard (probe echoSigned).1
#guard (probe echoSigned).2.any fun row => row.2.2.any fun (_,x,y,flags) =>
  x == -1 && y == -1 && flags == [true,true,true,true,false,false,false]

end SignedArgument2173
