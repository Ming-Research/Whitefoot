import Fixtures.ProgramStates
import Whitefoot.ReadProgram.Parallel.Defs

/-! An unrelated reference survives a window write [REF-2]. Each branch
that chooses the window gives it length two [STATE-4]. -/

namespace Kernel.ReadProgram.Fixtures.WindowParameters

local instance : DecidableEq Ty := Ty.decEq

private def traceWrites (label : String) (r : Parallel)
    (answers : Nat → Nat → Query Ty → Bool) : IO Unit := do
  let ps := r.calls.points
  letI := r.built.typeSys
  for (body, k) in ps.bodies.prog.zipIdx do
    let name := (ps.bodies.parts[k]?.map Prod.fst).getD ""
    let some f := r.calls.functions.fn? name | continue
    let pass := (analyzeBody r.calls.cells (answers k) body).pass
    for (node, j) in body.nodes.zipIdx do
      let some (some st) := pass.ins[j]? | continue
      let o := r.calls.nodeStates name j
      let rows := f.boundary.rowCovers
      for ev in node.evs do
        let writes := match ev with
          | .call _ _ ws _ _ => ws
          | .pop p _ => [p]
          | _ => []
        for w in writes.flatMap (Kernel.resolve st) do
          let .path p := w | continue
          let covers := rows.map fun (_, cp) => (cp.steps, (o.resolve cp).isSome, o.covers cp p)
          let targets := st.holders.flatMap (·.targets)
          for t in targets do
            let .path q := t | continue
            if p.root == q.root then continue else pure ()
            let c : Ctx Ty := { tc := r.calls.cells, pr := answers k, body, node := j }
            let why := (answers k j (.apart p q), reachedApart c w t, mayProperPrefixAt c w t)
            IO.println s!"{label} {j} {reprStr (p.root, p.steps.map StepR.tag, q.root, covers, why)}"

private def answersFor (r : Parallel) : Nat → Nat → Query Ty → Bool :=
  let ps := r.calls.points
  letI := r.built.typeSys
  fun k j q =>
    let name := (ps.bodies.parts[k]?.map Prod.fst).getD ""
    (r.calls.functions.fn? name).any fun f =>
      ((r.calls.nodeStates name j).withRow f.boundary).pr q

private def check (label text : String) : IO Unit := do
  let src := bundle text
  let .ok r := readParallel given src | throw (IO.userError s!"{label}: unread body")
  traceWrites label r (answersFor r)
  let issues := checkOwnership r.calls.cells (answersFor r) r.calls.points.bodies.prog
  let states := refused src
  unless r.unread.isEmpty && issues.isEmpty && states.isEmpty do
    throw (IO.userError s!"{label}: {reprStr (r.unread.map (·.form))} {reprStr issues} {states}")

private def mainText := "
fn main() -> result: unit pure {
  return unit;
}
"

private def once (name : String) (other : Bool) :=
  "fn " ++ name ++ "(" ++ (if other then "v: &u64, " else "") ++
  "w: &Slots<u64, 2>) -> result: u64 " ++ (if other then "reads(v), " else "") ++
  "writes(w.last), writes(w.len) contract {
  requires 1_u64 <= w^.len;
} {
  let x = take_back(window: w);
  return " ++ (if other then "v^" else "x") ++ ";
}
"

#eval check "single" (once "once" false ++ mainText)
#eval check "other in main" (once "main" true)
#eval check "other in once" (once "once" true ++ mainText)

#eval check "other element" ("fn one(rows: &Slots<u64, 4>, other: &Slots<u64, 4>, i: u64, lo: u64, hi: u64) -> result: u64 reads(other[i]), writes(rows[lo..hi]) contract {
  requires lo <= hi;
  requires hi <= rows^.len;
  requires i < other^.len;
} {
  fill(part: &rows^[lo..hi]);
  let first = other^[i];
  return first;
}

fn fill(part: &[u64]) -> result: unit writes(part) {
  for (k in 0_u64..part^.len) {
    set part^[k] = 9_u64;
  }
  return unit;
}
" ++ mainText)

private def drain (choose looped : Bool) :=
  (if choose then "fn drain(a: &Slots<u64, 2>, b: &Slots<u64, 2>, flag: Bool) -> result: unit writes(a.last), writes(a.len), writes(b.last), writes(b.len) contract {
  requires a^.len == 2_u64;
  requires b^.len == 2_u64;
} {
  let p = a;
  if flag {
    set p = b;
  }
" else "fn drain(p: &Slots<u64, 2>) -> result: unit writes(p.last), writes(p.len) contract {
  requires p^.len == 2_u64;
} {
") ++ (if looped then "  for (
    i in 0_u64..2_u64,
    invariant left: p^.len + i == 2_u64
  ) {
    let x = take_back(window: p);
  }
" else "  invariant full: p^.len == 2_u64;
  let x = take_back(window: p);
  let y = take_back(window: p);
") ++ "  return unit;
}
" ++ mainText

#eval check "direct loop" (drain false true)
#eval check "direct local" (drain false false)
#eval check "rebound local" (drain true false)
#eval check "rebound loop" (drain true true)

end Kernel.ReadProgram.Fixtures.WindowParameters
