import Fixtures.ProgramFilesDefs

/-! # The call and operands a host row reads [GRAM-13, WIN-3, SHARE-2] -/

namespace ProgramReader
open Kernel Kernel.ReadProgram

/-- Each call of a result list has its own row. -/
def listedHosts := files "fn main(first: &std::time::Clock, second: &std::time::Clock) -> (x: std::time::Instant, y: std::time::Instant) writes(first), writes(second) {
  return std::time::now(clock: first), std::time::now(clock: second);
}
"

/-- The owner of the index ends before the row of the call. -/
def heldOffset := files "struct Slot {
  file: std::fs::ReadFile;
  at: u64;
}

fn main(pool: &[std::io::HandleFactory], slot: Slot) -> result: Result<unit, std::io::IoError> writes(pool) waits contract {
  requires slot.at < pool^.len;
} {
  let x = std::fs::close_read(factory: &pool[slot.at], file: move slot.file);
  return x;
}
"

/-- The bounds of the written run are read from the object held. -/
def heldState := files "fn main(error: &std::io::IoError, destination: &[u8]) -> result: u64 reads(error), writes(destination) waits {
  let owner = shared_new::<u64>(value: 0_u64);
  let n = 0_u64;
  atomic s = &owner {
    if s^ <= destination^.len {
      let r = std::io::error_copy_description(error: error, destination: destination, start: s^, end: s^);
      match r {
        Ok(value: next) => {
          set n = next;
        }
        Err(error: e) => {
        }
      }
    }
  }
  return n;
}
"

/-- Each iteration names a clock of an array declared outside it. -/
def outerPlace := files "fn main(clocks: Array<std::time::Clock, 2>) -> result: unit pure {
  for (i in 0_u64..2_u64) {
    let t = std::time::now(clock: &clocks[i]);
  }
  return unit;
}
"

abbrev HostRead := StrandId × SPos × Nat × List String × Option Bool

/-- Whether the reader recovers the call of each strand that stands before
a host row, with the names it reads and the order of the written places. -/
def hostReads (a : Reader) (p : SourceProgram) (m : Machine SourcePt) : List HostRead :=
  m.strands.filterMap fun st => do
    let f ← st.frames.head?
    let .ok store _ (.host fn _ _ _ writes _) :=
      execRow st.reach (Code.rowAt (a.code p) f.point f.act) m.store [] | none
    let roots := a.hostArguments p f.point f.act store
    let (sig, _, _) ← a.declaration p fn
    let targets := hostTargets? (a.setting p) roots (((a.setting p).rowWrites sig.fn).map Prod.fst)
    return (st.id, f.point.pos, f.point.phase, roots.map (·.name),
      targets.map fun ts => decide (ts.map Prod.fst = writes))

def hostRows (a : Reader) (p : SourceProgram) (env : Env) : Nat → Machine SourcePt → List HostRead
  | 0, _ => []
  | n+1, m => hostReads a p m ++ match pick (a.code p) env m with
    | some m => hostRows a p env n m
    | none => []

def starting (args : List (String × Held)) (refs : List String) (caller : List (String × Owned)) : EntryStart :=
  { args := boundArgs refs args, caller }

def clocksAt : EntryStart := starting [("first", .ref (callerPlace "a")), ("second", .ref (callerPlace "b"))]
  ["first", "second"] [("a", .unit), ("b", .unit)]

def slotAt : EntryStart := starting
  [("pool", .range (callerPlace "p").run [(callerPlace "p").below [0], (callerPlace "p").below [1]]),
   ("slot", .owned (.agg false 0 (Parts.ofList [some .unit, some (.int 64 false 1)])))]
  ["pool"] [("p", .agg false 0 (Parts.ofList [some .unit, some .unit]))]

def stateAt : EntryStart := starting
  [("error", .ref (callerPlace "e")), ("destination", .range (callerPlace "b").run [])]
  ["error", "destination"] [("e", .unit), ("b", .unit)]

def clockArray : EntryStart :=
  starting [("clocks", .owned (.agg false 0 (Parts.ofList [some .unit, some .unit])))] [] []

def observed (p : SourceProgram) (start : EntryStart) (out : Held) : List HostRead :=
  (hostRows (R p) p { inputs := { hostOutcome := fun _ _ => out } } 60 ((R p).startOf p start)).eraseDups

#eval [listedHosts, heldOffset, heldState, outerPlace].map fun p =>
  (p.binds, p.records.map record, (R p).readable p, checksPass (R p) p)
#eval observed listedHosts clocksAt (.owned (.agg false 0 (Parts.ofList [some (.int 64 false 1)])))
#eval observed heldOffset slotAt (.owned .unit)
#eval observed heldState stateAt (.owned .unit)
#eval observed outerPlace clockArray (.owned (.agg false 0 (Parts.ofList [some (.int 64 false 1)])))

end ProgramReader
