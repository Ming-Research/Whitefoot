import Whitefoot.RelayWalk
import Whitefoot.MachineKey

/-! What the fifth comparison's modules share, with few imports. A
measurement for item #1209. -/

namespace RelayDefs

open Kernel

abbrev M := Machine SourcePt

def env0 : Env := ({} : Env).unordered

def fix : M → M := Machine.fixUp (atomicHeaderAt relayParams relaySource) Owned.handles

/-- A small number for a root. -/
def rootCode : Root → Nat
  | .binding a _ => 1 + 4 * a.1.length + a.2
  | .state o => 32 + o.2
  | .word o => 40 + o.2
  | .frozen o => 48 + o.2
  | .constant _ => 0

/-- A number read off a state: the order of its store's roots and the
running frames' depths. Equal states have equal numbers. -/
def print (m : M) : Nat :=
  m.strands.foldl (fun h st => h * 8 + st.frames.length)
    (m.store.roots.foldl (fun h e => h * 64 + rootCode e.1) 1)

/-- A state with the root context's number of steps on the way and its own
number. States that differ in either are not compared. -/
structure L where
  steps : Nat
  print : Nat
  m : M

def L.of (n : Nat) (m : M) : L := { steps := n, print := RelayDefs.print m, m := m }

def nextL (l : L) : List L :=
  let m := fix l.m
  m.strands.filterMap fun st =>
    (stepBy relayCode env0 m st.id).map fun x => L.of (if st.id.isEmpty then l.steps + 1 else l.steps) x.forget

def L.meets (x y : L) : Bool := Nat.beq x.steps y.steps && Nat.beq x.print y.print

def distinctL (xs : List L) : List L :=
  xs.foldl (fun S x => if S.any (fun y => y.meets x && y.m.sameKeyB x.m) then S else x :: S) []

def levelsL (node : M → Bool) : Nat → List L → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, ls => (ls.all fun l => node (fix l.m)) && levelsL node n (distinctL (ls.flatMap nextL))

def startL : List L := [L.of 0 (Machine.start relayCode).forget]

/-- States kept, comparisons made and those that found the state. -/
def tally : Nat → List L → Nat × Nat × Nat
  | 0, _ | _, [] => (0, 0, 0)
  | n + 1, ls =>
    let next := ls.flatMap nextL
    let ds := distinctL next
    let made := (next.map fun x => (ds.filter (·.meets x)).length).sum
    let r := tally n ds
    (ls.length + r.1, made + r.2.1, (next.length - ds.length) + r.2.2)

#eval IO.println s!"relay printed levels: states, comparisons at most, merges {tally 100 startL}"

#guard levelsL relayNode 100 startL

def stamp (tag : String) : IO Unit := do
  let status ← IO.FS.readFile "/proc/self/status"
  IO.println s!"relay kernel {tag} at {← IO.monoMsNow} ms; {(status.splitOn "\n").filter (·.startsWith "VmHWM")}"

end RelayDefs
