import Fixtures.ProgramCalls

/-! Which node of a loop contributes what an iteration writes through a
parameter of its function. The launch of the iterations stands at the loop. -/

namespace Kernel.ReadProgram.Fixtures

def passedLoop := bundle
  "fn f(r: &Array<u64, 3>) -> result: unit writes(r) {\n  for (i in 0_u64..3_u64) {\n    set r^[i] = 1_u64;\n  }\n  return unit;\n}\nfn main() -> result: unit pure { return unit; }\n"

/-- Whether the source reading has a node at a position of `f`, and whether
one there contributes a write at the parameter. -/
def writesParameter (pos : SPos) : Option (Bool × Bool) := do
  let program := readChapters given passedLoop []
  let data ← program.calls.toOption
  let f ← program.built.callables.find? (·.inst.fn.name == "f")
  let rd ← data.readings.lookup f.name
  let nodes := (List.range 32).filterMap fun phase =>
    (data.points.bodies.nodeAt f.name (pos, phase)).map (·.2)
  return (!nodes.isEmpty, nodes.any fun j => (rd.view.contributes j).any fun a =>
    a.write && a.path.root == .refParam "r")

-- The assignment's own node contributes the write, and no node of the loop
-- statement does.
#guard writesParameter [0, 0, 0] == some (true, true)
#guard writesParameter [0] == some (true, false)
#guard (writesParameter [0, 0]).any fun found => !found.2

end Kernel.ReadProgram.Fixtures
