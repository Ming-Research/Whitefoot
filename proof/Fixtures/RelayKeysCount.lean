import Whitefoot.WaitingChildKept
import Whitefoot.MachineKeyProof

/-!
# A measurement for item #1209's research, not a check

The question, comparison and criterion are in
`research/investigations/places-and-progress/FIRST-CASE.md`, "The relay
program: distinct states". This file gathers natively the distinct machines
of the relay case's interleavings, each with its trace reduced to its external
history and its step counts reset (`Machine.forget`), and checks along the
whole walk that a step taken from the reduced machine records the events the
step itself does. `RelayKeysKernel.lean` has the kernel check the set.
-/

namespace RelayKeys

open Kernel

abbrev M := Machine SourcePt

def env0 : Env := ({} : Env).unordered

/-- The code's own headers and walks put back in a stored machine. -/
def fix : M → M := Machine.fixUp (atomicHeaderAt relayParams relaySource) Owned.handles

/-- Add the machines met for the first time. -/
def addNew (sf : List M × List M) (xs : List M) : List M × List M :=
  xs.foldl (fun sf x =>
    let x := x.forget
    if sf.1.any (·.sameKeyB x) then sf else (x :: sf.1, sf.2 ++ [x])) sf

/-- The machines met from `todo` in at most as many steps as the fuel. -/
def gather : Nat → List M → List M → Option (List M)
  | _, seen, [] => some seen
  | 0, _, _ :: _ => none
  | n + 1, seen, m :: todo =>
    let sf := addNew (seen, todo) (nextMachines relayCode env0 (fix m))
    gather n sf.1 sf.2

/-- Whether `S` holds the start, and at each of its machines the walk's test
holds and every step stays in `S`. -/
def closed (S : List M) : Bool :=
  S.all (fun k =>
    let m := fix k
    relayNode m && (nextMachines relayCode env0 m).all fun x => S.any (·.sameKeyB x.forget)) &&
  S.any (·.sameKeyB (Machine.start relayCode).forget)

def closes (fuel : Nat) : Bool :=
  match gather fuel [(Machine.start relayCode).forget] [(Machine.start relayCode).forget] with
  | some S => closed S
  | none => false

/-- Whether a step of each strand from the reduced machine agrees with the
step from the machine, its events included. -/
def sameEvents (m : M) : Bool :=
  m.strands.all fun st =>
    match stepBy relayCode env0 m st.id, stepBy relayCode env0 m.forget st.id with
    | some x, some y => x.forget.sameKeyB y.forget && stepEvents m x == stepEvents m.forget y
    | none, none => true
    | _, _ => false

-- Machines met, steps leaving them, waiting-child machines whose root context
-- steps, and those whose step writes the state.
#eval show IO Unit from do
  let s := (Machine.start relayCode).forget
  match gather 20000 [s] [s] with
  | none => IO.println "relay keys: past 20000"
  | some S =>
    let ms := S.map fix
    let edges := (ms.map fun m => (nextMachines relayCode env0 m).length).sum
    let waits := ms.filter fun m =>
      (guardValue m [0]).isSome && (stepBy relayCode env0 m []).isSome
    let writes := waits.filter fun m =>
      (stepBy relayCode env0 m []).any fun x => writesStateB (stepEvents m x) ([], 0)
    IO.println s!"relay keys: {S.length}, edges {edges}, waiting {waits.length}, writing {writes.length}, closed {closed S}"

#eval IO.println s!"relay events alike along the walk: {walk relayCode env0 sameEvents (fun (_ : Unit) _ => ()) (fun _ _ => true) relayWalkSteps () (Machine.start relayCode)}"

#guard closes 1000

/-! ## The states level by level -/

/-- The machines `xs` with their traces reduced and counts reset, one of each
state. -/
def distinct (xs : List M) : List M :=
  xs.foldl (fun S x => let x := x.forget; if S.any (·.sameKeyB x) then S else x :: S) []

/-- Whether the walk's test holds at each machine of the level `L` and of the
levels after it, each the distinct machines one step from the last, until a
level is empty. With `cut`, running out of fuel passes, to time a prefix. -/
def levels (cut : Bool) : Nat → List M → Bool
  | _, [] => true
  | 0, _ :: _ => cut
  | n + 1, L =>
    let ms := L.map fix
    ms.all relayNode && levels cut n (distinct (ms.flatMap (nextMachines relayCode env0)))

def start : List M := [(Machine.start relayCode).forget]

def levelSizes : Nat → List M → List Nat
  | 0, _ | _, [] => []
  | n + 1, L => L.length :: levelSizes n (distinct ((L.map fix).flatMap (nextMachines relayCode env0)))

#eval
  let sizes := levelSizes 100 start
  IO.println s!"relay levels: {sizes.length}, sizes {sizes}, states {sizes.sum}, pairs {(sizes.map fun n => n * n).sum}"

#guard levels false 100 start

/-- A state with the number of steps the root context has taken on the way.
States with different numbers are not compared, so one may be kept twice. -/
abbrev L := Nat × M

/-- The states one step of a strand from `l`, each with its number. -/
def nextL (l : L) : List L :=
  let m := fix l.2
  m.strands.filterMap fun st =>
    (stepBy relayCode env0 m st.id).map fun x => (if st.id.isEmpty then l.1 + 1 else l.1, x.forget)

def distinctL (xs : List L) : List L :=
  xs.foldl (fun S x => if S.any (fun y => Nat.beq y.1 x.1 && y.2.sameKeyB x.2) then S else x :: S) []

def levelsL (node : M → Bool) : Nat → List L → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, ls => (ls.all fun l => node (fix l.2)) && levelsL node n (distinctL (ls.flatMap nextL))

def startL : List L := [(0, (Machine.start relayCode).forget)]

def levelSizesL : Nat → List L → List Nat
  | 0, _ | _, [] => []
  | n + 1, ls => ls.length :: levelSizesL n (distinctL (ls.flatMap nextL))

#eval
  let sizes := levelSizesL 100 startL
  IO.println s!"relay numbered levels: {sizes.length}, sizes {sizes}, states {sizes.sum}"

#guard levelsL relayNode 100 startL

private theorem relay_walks (src : Source) : relayParams.Walks src Owned.handles where
  create := by
    intro path k w eq
    simp only [relayParams, firstCaseParams] at eq
    repeat' split at eq
    all_goals cases eq
    rename_i h
    exact Prelude.objectOp_create h
  release := by
    intro pt act gone e he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    rfl
  remaining := by simp [relayParams, firstCaseParams]
  resultRelease := by simp [relayParams, firstCaseParams]

theorem relay_codeFixed :
    CodeFixed relayCode (atomicHeaderAt relayParams relaySource) Owned.handles :=
  codeFixed_of_rows (sourceRowsFixed relayCode (relay_walks _))

end RelayKeys
