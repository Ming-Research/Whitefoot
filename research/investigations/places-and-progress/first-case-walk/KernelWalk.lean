import Whitefoot.FirstCaseProbe

/-!
# A measurement for item #1175's research, not a check

This file has the kernel follow every interleaving of the first concurrent
case with the checks a proof of its safety and progress would make, and
reports the clock between its theorems as error messages, so that one run of
the proof check returns the kernel's cost. The question, the comparison and
the rejection criterion are in
`research/investigations/places-and-progress/FIRST-CASE-PROOF.md`, where the
file is kept once its numbers are in.
-/

namespace FirstCaseWalkKernel

open Kernel

/-- Fail with a text and the clock, so that the check's summary shows it. -/
def stamp (tag : String) : IO Unit := do
  throw (IO.userError s!"{tag} at {← IO.monoMsNow} ms")

/-- Whether one of the five orders puts event `a` before a later event `b`
of one trace (`direct`, by events instead of indices). -/
def directE (a b : Event) : Bool :=
  a.strand == b.strand ||
    (match a.kind with
     | .start c => b.strand == c
     | _ => false) ||
    (match b.kind with
     | .join c => a.strand == c
     | _ => false) ||
    (a.shared && b.shared) ||
    (match a.kind, b.kind with
     | .atomicEnd o, .atomicEffect o' => o == o'
     | .handleEnd o, .endOfLife o' _ => o == o'
     | _, _ => false)

/-- Whether two events are conflicting accesses (`conflict`, by events). -/
def conflictE (a b : Event) : Bool :=
  match a.kind, b.kind with
  | .access x, .access y => a.strand != b.strand && x.overlaps y && (x.writes || y.writes)
  | _, _ => false

/-- For each later event in order, whether `a` happens before it, `seen`
holding the later events found so far that `a` happens before. -/
def reachE (a : Event) : List Event → List Event → List Bool
  | _, [] => []
  | seen, e :: es =>
    let hit := directE a e || seen.any (directE · e)
    hit :: reachE a (if hit then e :: seen else seen) es

/-- Whether a trace has a race, the happens-before of an event computed only
where a later event conflicts with it. -/
def racesE : List Event → Bool
  | [] => false
  | a :: rest =>
    (rest.any (conflictE a) &&
      ((rest.zip (reachE a [] rest)).any fun (e, hit) => conflictE a e && !hit)) || racesE rest

/-- Whether a strand of the machine is stuck. -/
def stuckAt (c : SourceCodeK) (env : Env) (m : Machine SourcePt) : Bool :=
  m.strands.any fun st =>
    match stepStrand c env m st.id with
    | .stop (.stuck _) => true
    | _ => false

/-- Whether the next step of a strand reads the environment beyond its
orders and exhaustion: an overlap site, a host call or an input. -/
def usesEnv (c : SourceCodeK) (m : Machine SourcePt) (s : StrandId) : Bool :=
  match m.strand? s with
  | none => false
  | some st =>
    if st.completed || !st.pending.isEmpty then false
    else
      match st.mode, st.frames with
      | .host _ _, _ => true
      | .run, f :: _ =>
        match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
        | .ok _ _ (.overlap _ _ _) => true
        | .ok _ _ (.host _ _) => true
        | .ok _ _ (.hostNow _ _) => true
        | .ok _ _ (.input _ _) => true
        | _ => false
      | _, _ => false

/-- Whether a machine ended with status 0. -/
def endedZero (m : Machine SourcePt) : Bool :=
  match m.ended with
  | some h => h == .owned (exitStatusValue 0)
  | none => false

/-- Whether every interleaving from `m` has been followed for `fuel` steps:
true whatever the machines are, so its evaluation costs the steps alone. -/
def walk (c : SourceCodeK) (env : Env) : Nat → Machine SourcePt → Bool
  | 0, _ => true
  | fuel + 1, m =>
    m.strands.all fun st =>
      match stepBy c env m st.id with
      | some m' => walk c env fuel m'
      | none => true

/-- Whether every machine of every interleaving from `m` passes `node`, and
every machine at which no strand steps passes `leaf`, within `fuel` steps. -/
def walkWith (c : SourceCodeK) (env : Env) (node leaf : Machine SourcePt → Bool) :
    Nat → Machine SourcePt → Bool
  | 0, _ => false
  | fuel + 1, m =>
    node m &&
      (let next := m.strands.filterMap fun st => stepBy c env m st.id
       if next.isEmpty then leaf m else next.all fun m' => walkWith c env node leaf fuel m')

/-- The checks of safety at every machine: no stuck strand, and no step that
reads the environment. -/
def safeNode (m : Machine SourcePt) : Bool :=
  !stuckAt firstCaseCode firstCaseEnv m && !(m.strands.any fun st => usesEnv firstCaseCode m st.id)

/-- The checks of progress where no strand steps: the execution ended with
status 0 after the events in their order. -/
def doneLeaf (m : Machine SourcePt) : Bool :=
  endedZero m && eventsInOrder m.trace.toList firstCaseOrder

/-- The longest trace among the machines at which no strand steps. -/
def longest (c : SourceCodeK) (env : Env) : Nat → Machine SourcePt → Nat
  | 0, m => m.trace.size
  | fuel + 1, m =>
    (m.strands.filterMap fun st => stepBy c env m st.id).foldl
      (fun n m' => max n (longest c env fuel m')) m.trace.size

-- The three walks hold natively, and `racesE` agrees with `races` on the
-- interpreter's own execution.
#guard walk firstCaseCode firstCaseEnv 40 (Machine.start firstCaseCode)
#guard walkWith firstCaseCode firstCaseEnv safeNode doneLeaf 40 (Machine.start firstCaseCode)
#guard walkWith firstCaseCode firstCaseEnv (fun _ => true) (fun m => !racesE m.trace.toList) 40
  (Machine.start firstCaseCode)
#guard walkWith firstCaseCode firstCaseEnv (fun _ => true) (fun m => !races m.trace) 40
  (Machine.start firstCaseCode)

set_option Elab.async false

#eval stamp s!"K0 start, longest trace {longest firstCaseCode firstCaseEnv 40 (Machine.start firstCaseCode)} events,"

theorem walkFull : walk firstCaseCode firstCaseEnv 40 (Machine.start firstCaseCode) = true := by
  decide +kernel

#eval stamp "K1 after the plain walk of every interleaving"

theorem walkSafe :
    walkWith firstCaseCode firstCaseEnv safeNode doneLeaf 40 (Machine.start firstCaseCode) = true := by
  decide +kernel

#eval stamp "K2 after the walk with the stuck, environment, status and order checks"

theorem walkRaces :
    walkWith firstCaseCode firstCaseEnv (fun _ => true) (fun m => !racesE m.trace.toList) 40
      (Machine.start firstCaseCode) = true := by
  decide +kernel

#eval stamp "K3 after the walk with the race check at each end"

end FirstCaseWalkKernel
