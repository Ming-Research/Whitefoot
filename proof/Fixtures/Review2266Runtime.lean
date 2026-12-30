import Fixtures.ParallelLaws
import Whitefoot.Walk

namespace Review2266Runtime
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
  (r.unread.length, r.code.sites.map (·.first),(testViews r).all id, alternateState r, walkPoints r)
def graph (src : SourceProgram) := do
  let r ← (readParallel given src).toOption
  let b := (← r.calls.readings.lookup "main").view
  return (r.unread.length, b.entry,b.statements,b.returnSink, (List.range b.vertices).map b.succ,
    fn11Check b)
def two := prog "  invariant first: 0_u64 <= 1_u64;
  invariant second: 1_u64 <= 2_u64;
"

-- Invariant 4 has no path to return 0. The return leads into the block.
#guard graph firstInvariant == some (0, 0, [4,0], 1, [[1,2],[],[4],[],[1]], none)
#guard graph two == some (0, 0, [4,5,0], 1, [[1,2],[],[4],[],[5],[1]], none)
#guard graph firstStep == some (0, 0, [6,0,1], 3, [[1,4],[2],[3],[],[6],[],[1]], none)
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
    {received : start.Formed} {m : Machine SourcePt} {prior val s y f i j}
    (ordered : NoneTaken m) (run : RunningFrame (R.started src start received) env m s y f)
    (point : node f.point = some (i,j)) (missing : R.stateAt src (SPt.of f.point) = none) :
    ¬ PrefixReads sites env start received m prior val := by
  intro reads
  obtain ⟨st, state, _⟩ := reads.frames ordered s y f i j run point
  rw [missing] at state
  contradiction

-- Freeze only the old occurrence equation to test its incompatibility.
theorem oldEquation {r : Parallel} {st : State r.input.chapterSetting} {args : List String}
    {op : String} {inv : Inventory} {bs : List Bound} {o : Occurrence}
    (row : r.params.rowReading st op args = some (.occurrence inv bs o))
    (different : o.ctx.itvs ≠ o.consts.map constItv) :
    ¬ ∃ ownTy : MT → Option Ty, ∀ s name xs inv' bs' occ,
        r.params.rowReading s name xs = some (.occurrence inv' bs' occ) →
        readOccurrence ownTy s name xs = some occ := by
  rintro ⟨_,raw⟩
  exact different (readOccurrence_spec (raw st op args inv bs o row)).2.2.2.2.2.2

end Review2266Runtime
