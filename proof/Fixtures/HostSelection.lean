import Fixtures.ProgramFilesDefs

/-! # The call and operands a host row reads [GRAM-13, WIN-3, SHARE-2] -/

namespace ProgramReader
open Kernel Kernel.ReadProgram

/-- Each call of a result list has its own row. -/
def listedHosts := files "fn main(first: &std::time::Clock, second: &std::time::Clock) -> (x: std::time::Instant, y: std::time::Instant) writes(first), writes(second) {
  return std::time::now(clock: first), std::time::now(clock: second);
}
"

/-- The bounds of the written run are read from the object held. -/
def heldState := files "fn main(owner: Shared<u64>, error: &std::io::IoError, destination: &[u8]) -> result: u64 reads(error), writes(destination) waits {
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
a host row, with the names it reads and the order of the written places. The
reader's own fields would read the whole program again at each use. -/
def hostReads (r : Parallel) (m : Machine SourcePt) : List HostRead :=
  m.strands.filterMap fun st => do
    let f ← st.frames.head?
    let .ok store _ (.host fn _ _ _ writes _) :=
      execRow st.reach (Code.rowAt r.code f.point f.act) m.store [] | none
    let roots := r.hostRoots f.point f.act store
    let (sig, _, _) ← declarationOf? r.built r.outer r.input.chapterSetting some fn
    let targets := hostTargets? r.input.chapterSetting roots ((r.input.chapterSetting.rowWrites sig.fn).map Prod.fst)
    return (st.id, f.point.pos, f.point.phase, roots.map (·.name),
      targets.map fun ts => decide (ts.map Prod.fst = writes))

def hostRows (r : Parallel) (env : Env) : Nat → Machine SourcePt → List HostRead
  | 0, _ => []
  | n+1, m => hostReads r m ++ match pick r.code env m with
    | some m => hostRows r env n m
    | none => []

def starting (args : List (String × Held)) (refs : List String) (caller : List (String × Owned)) : EntryStart :=
  { args := boundArgs refs args, caller }

def clocksAt : EntryStart := starting [("first", .ref (callerPlace "a")), ("second", .ref (callerPlace "b"))]
  ["first", "second"] [("a", .unit), ("b", .unit)]

def stateAt : EntryStart := { starting
  [("owner", .owned (.handle ([], 0))), ("error", .ref (callerPlace "e")),
   ("destination", .range (callerPlace "b").run [])] ["error", "destination"] [("e", .unit), ("b", .unit)] with
  objects := [⟨.shared, 1, .int 64 false 0, fun _ => []⟩] }

def clockArray : EntryStart :=
  starting [("clocks", .owned (.agg false 0 (Parts.ofList [some .unit, some .unit])))] [] []

def observed (p : SourceProgram) (start : EntryStart) (out : Held) : List HostRead :=
  let r := project (inputs p none 64) p
  (hostRows r { inputs := { hostOutcome := fun _ _ => out } } 60 (startWith r.code start)).eraseDups

/-- Fail with what was found. -/
def expect {α : Type} [BEq α] [Repr α] (got want : α) : IO Unit :=
  unless got == want do throw (IO.userError s!"found {repr got}")

/-- `R p`, with the reading of a program its fields ask for given by `read`. -/
def readBy (read : SourceProgram → Parallel) (p : SourceProgram) : Reader :=
  { R p with
    invariantFailures := fun q => let r := read q; r.built.invariantFailures ++
      (r.memberFailures.getD [] ++ (r.constantFailures.getD [] ++ r.waitFailures)) ++ r.contractFailures
    source := fun q => (read q).code.base.source
    params := fun q => (read q).code.base.params
    sites := fun q => (read q).code.sites
    typing := fun q => (read q).typing
    OverlapPlace := SitePlace
    judges := fun q => (read q).judges
    views := fun q => (read q).views
    certified := fun q => (read q).certified
    setting := fun q => (read q).input.chapterSetting
    stateParams := fun q => (read q).params
    derives := fun q => (read q).derive
    bindings := fun q => let r := read q; bindingsOf r.built r.outer r.code.base.params
    history := fun _ => ValidityDigest.ofTrace
    BodyTy := Ty
    bodyTyEq := Ty.decEq
    cells := fun q => (read q).calls.cells
    bodies := fun q => (read q).calls.points.bodies.prog
    ownType := fun _ => MT.ownedTy?
    answers := fun q => (read q).proves
    bodyTypes := fun q => (read q).built.typeSys
    Clause := RelClause
    clauseReads := inferInstanceAs (ContractReads RelClause)
    functions := fun q => (read q).calls.functions
    nodeStates := fun q => (read q).calls.nodeStates
    layout := fun q => let r := read q; r.calls.points.layout r.built r.outer
    declaration := fun q => let r := read q; declarationOf? r.built r.outer r.input.chapterSetting some
    hostArguments := fun q => (read q).hostRoots
    inputTy := fun q => (read q).inputType }

theorem readBy_project (p : SourceProgram) : readBy (project (inputs p none 64)) p = R p := rfl

deriving instance DecidableEq for SourceProgram

/-- `read`, with its result `r` at `p` kept. -/
def kept (read : SourceProgram → Parallel) (p : SourceProgram) (r : Parallel) (q : SourceProgram) : Parallel :=
  match withPtrEqDecEq q p fun _ => inferInstanceAs (Decidable (q = p)) with
  | .isTrue _ => r
  | .isFalse _ => read q

theorem kept_eq (read : SourceProgram → Parallel) (p : SourceProgram) : kept read p (read p) = read := by
  funext q
  unfold kept
  split
  · exact (congrArg read ‹q = p›).symm
  · rfl

/-- The reader `R p`, which reads `p` once. Each field of `reader` reads the
whole program again at every use. -/
def readOnce (p : SourceProgram) : Reader :=
  let read := project (inputs p none 64)
  let r := read p
  readBy (kept read p r) p

theorem readOnce_eq (p : SourceProgram) : readOnce p = R p :=
  (congrArg (readBy · p) (kept_eq (project (inputs p none 64)) p)).trans (readBy_project p)

#eval expect ([listedHosts, heldState, outerPlace].map fun p => functionChecks (readOnce p) p)
  [true, true, true]

-- The second row of the list reads the second call.
#eval expect ((observed listedHosts clocksAt (.owned (.agg false 0 (Parts.ofList [some (.int 64 false 1)])))).map (·.2.2.2))
  [(["clock"], some true), (["clock"], some true)]

-- The object's state is read while the block holds it.
#eval expect ((observed heldState stateAt (.owned .unit)).map (·.2.2.2))
  [(["error", "destination", "start", "end"], some true)]

-- A member's row reads the array where it was declared.
#eval expect ((observed outerPlace clockArray
  (.owned (.agg false 0 (Parts.ofList [some (.int 64 false 1)])))).map (·.2.2.2)).eraseDups
  [(["clock"], some true)]

end ProgramReader
