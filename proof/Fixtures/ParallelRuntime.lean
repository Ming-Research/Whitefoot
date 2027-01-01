import Fixtures.ParallelLaws
import Whitefoot.Walk

namespace ParallelRuntime
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures
open ParallelLaws

def prog (body : String) := bundle ("fn main() -> result: unit pure {
" ++ body ++ "  return unit;
}
")
def inner := prog "  for (
    i in 1_u64..3_u64
  ) {
    for (
      j in 3_u64..5_u64
    ) {
      let x = j;
      let y = i;
    }
  }
"
def flat := prog "  let a = 1_u64;
  for (
    i in 1_u64..3_u64
  ) {
    let x = i;
  }
  let c = a;
"
def leading := prog "  invariant first: 0_u64 <= 1_u64;
  invariant second: 1_u64 <= 2_u64;
  let x = 1_u64;
  let y = 2_u64;
"
def dead := prog "  invariant first: 0_u64 <= 1_u64;
  return unit;
"

def walkPoints (r : Parallel) := Id.run do
  let code : Started SiteCode := ⟨r.code, {}, EntryStart.formed_empty⟩
  let mut m := Machine.start code
  let mut missing := []
  let mut live := []
  for _ in [:120] do
    if m.ended.isSome then break
    for st in m.strands do
      if st.pending.isEmpty then
        if let .run := st.mode then
          if let some f := st.frames.head? then
            let pt := f.point
            let check := points r pt
            let entry := (pt.pos,pt.phase,check,m.members.all fun x => !x.2.taken)
            live := entry :: live
            if (r.memberEnd pt).isNone && !(check.any fun (_,a,b,c,d) => a == b && c && d) then
              missing := entry :: missing
    let some nxt := (nextMachines code ({} : Env) m).head? | break
    m := nxt
  return (m.ended.isSome,live.length,missing.eraseDups)

def results (src : SourceProgram) := (readParallel given src).toOption.map fun r =>
  (r.unread.length, r.code.sites.map (·.first),expectedViews (testViews r) && entriesRelated r, alternateState r, walkPoints r)
def graph (src : SourceProgram) := do
  let r ← (readParallel given src).toOption
  let b := (← r.calls.readings.lookup "main").view
  return (r.unread.length, b.entry,b.statements,b.returnSink, (List.range b.vertices).map b.succ,
    fn11Check b)
def two := prog "  invariant first: 0_u64 <= 1_u64;
  invariant second: 1_u64 <= 2_u64;
"

-- Each invariant leads to its written successor. Only the block enters the first one.
#guard graph loneReturn == some (0, 2, [0], 1, [[1],[],[0],[]], none)
#guard graph firstInvariant == some (0, 2, [4,0], 1, [[1],[],[4],[],[0]], none)
#guard graph two == some (0, 2, [4,5,0], 1, [[1],[],[4],[],[5],[0]], none)
#guard graph firstStep == some (0, 4, [6,0,1], 3, [[1],[2],[3],[],[6],[],[0]], none)
#guard (graph dead).any fun (_,_,_,_,_,failure) => failure == some (.unreachable 2)

-- Walk one in-order execution per source with a formed empty entry.
#guard results leading == some (0,[[2]],true,true,true,7,[])
#guard results flat == some (0,[[0],[1]],true,true,true,17,
  [([1],19,some (6,19,19,false,false),true)])
#guard results inner == some (0,[[0],[0,0,0],[0,0,0,0,0]],true,true,true,49,
  [([0],19,some (12,19,19,false,false),true),
   ([0,0,0],19,some (10,19,19,false,false),true),
   ([0,0,0,0,1],18,some (9,18,18,false,false),true)])
#guard [pair,echo].all fun src => (results src).any fun (n,_,checks,_,ended,_,missing) =>
  n == 0 && checks && ended && missing.isEmpty

open ArrivalValues
example {R : Reader} {src : SourceProgram} {node atNode heads}
    (sites : ReaderSites R src node atNode heads) {env : Env} {start : EntryStart}
    {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)} {val : Machine SourcePt → Frame SourcePt → Valuation} {s y f i j}
    (_ordered : NoneTaken m) (_run : RunningFrame (R.started src start received) env m s y f)
    (point : node f.point = some (i,j)) (missing : R.stateAt src (SPt.of f.point) = none) :
    ¬ Observed sites m prior val s f i j point := by
  rintro ⟨st, state, _⟩
  rw [missing] at state
  contradiction

end ParallelRuntime
