import Whitefoot.FactsWalk
import Whitefoot.FirstCaseState
import Whitefoot.FirstCaseDivision
import Whitefoot.WalkClosure

/-!
# A measurement for item #1175's research, not a check

Measurement 5 of `research/investigations/places-and-progress/FIRST-CASE-PROOF.md`,
which has its question, comparison and criterion. This file walks every
interleaving of the first case and of the guarded division variant natively,
carries the facts walk's records and witnesses along each path, and counts the
nodes, the distinct keys and the distinct transitions. It reports them as
error messages, so that one run of the proof check returns the numbers.

A key is the machine with its trace reduced to its external history and its
step counts kept, compared by every field but the atomic headers' tests and
the walks, which the code fixes; the arrival records read as a list, an entry
by strand and activation in the order of its first arrival, each with its
entry store, its latest point and the edge each join took, in the order of
the first time it took one; and the witnesses. The list records are kept
beside the walk's own records, and every node checks that they agree.
-/

namespace ClosureCountProbe

open Kernel

deriving instance DecidableEq for Wit

/-- Every order open and no exhaustion. -/
def env0 : Env := ({} : Env).unordered

/-- What the facts walk reads of a source of the first case's kind. -/
def specOf (src : Source) : FactsSpec firstCaseStateSetting :=
  { src, sym := srcCode firstCaseParams (stateParamsOf firstCaseParams src) src, derives := firstCaseDerives,
    hist := fun _ => (), referent := referentBinding }

/-- One activation's arrival record as data. -/
structure LRec where
  entry : Store
  last : SourcePt
  took : List (String × Nat)
  deriving DecidableEq

/-- The records as a list. -/
abbrev LRecs := List ((StrandId × ActId) × LRec)

/-- `arrivalStep` over the list records. -/
def lStep (F : FactsSpec firstCaseStateSetting) (w : LRecs) (a : StepArrival SourcePt) (m : Machine SourcePt) :
    LRecs :=
  let here := a.frame.point
  let key := (a.strand, a.frame.act)
  match w.lookup key with
  | none => w ++ [(key, { entry := m.store, last := here, took := [] })]
  | some r =>
    let took : List (String × Nat) :=
      match F.sym.joinOf here with
      | some j =>
        match (F.sym.preds here).findIdx? (· == r.last) with
        | some i =>
          if r.took.any (·.1 == j) then r.took.map fun (x, k) => if x == j then (x, i) else (x, k)
          else r.took ++ [(j, i)]
        | none => r.took.filter (·.1 != j)
      | none => r.took
    w.map fun (k, r') => if k == key then (k, { entry := r.entry, last := here, took }) else (k, r')

/-- What the probe carries along a path. -/
structure Carry where
  prev : Machine SourcePt
  fn : ArrivalState SourcePt
  lst : LRecs
  wits : List (ActId × Wit)

/-- The carry after the arrivals `as` into `m`. -/
def carryFrom (F : FactsSpec firstCaseStateSetting) (fn : ArrivalState SourcePt) (lst : LRecs)
    (wits : List (ActId × Wit)) (as : List (StepArrival SourcePt)) (m : Machine SourcePt) : Carry :=
  { prev := m, fn := arrivalsInto F.sym.joinOf F.sym.preds fn as m,
    lst := as.foldl (fun w a => lStep F w a m) lst, wits := (witsAfter F m wits as).1 }

/-- Whether the list records agree with the walk's records at every entry. -/
def agrees (k : Carry) : Bool :=
  k.lst.all fun ((s, act), r) =>
    match k.fn s act with
    | some r' => r'.entry == r.entry && r'.last == r.last && r.took.all fun (j, i) => r'.took j == some i
    | none => false

/-- Atomic statements compared by target, `seen`, next point and the
header's other fields, joins by their cells' places. -/
def modeSame : Mode SourcePt → Mode SourcePt → Bool
  | .run, .run => true
  | .joining ids cs next, .joining ids' cs' next' =>
    ids == ids' && cs.map (·.cell) == cs'.map (·.cell) && next == next'
  | .host d n, .host d' n' => d == d' && n == n'
  | .atomic t h seen next, .atomic t' h' seen' next' =>
    t == t' && h.readOnly == h'.readOnly && h.words == h'.words && seen == seen' && next == next'
  | _, _ => false

/-- Pending steps compared with a release's place only. -/
def pendingSame : Pending → Pending → Bool
  | .release p _, .release p' _ => p == p'
  | .endOfLife o r, .endOfLife o' r' => o == o' && r == r'
  | _, _ => false

/-- Strands compared field by field, modes and pending steps as above. -/
def strandSame (x y : Strand SourcePt) : Bool :=
  x.id == y.id && x.frames == y.frames && modeSame x.mode y.mode &&
    listSameB pendingSame x.pending y.pending && x.holding == y.holding &&
    x.readOnly == y.readOnly && x.completed == y.completed && x.member == y.member &&
    x.starter == y.starter && x.redirect == y.redirect && x.within == y.within &&
    x.withinReadOnly == y.withinReadOnly && x.resultTo == y.resultTo && x.result == y.result &&
    x.steps == y.steps

/-- Machines compared with the trace reduced to its history and the walks to
their objects. -/
def machineSame (m n : Machine SourcePt) : Bool :=
  m.store == n.store && m.objects == n.objects && listSameB strandSame m.strands n.strands &&
    history m.trace == history n.trace && m.record == n.record && m.ended == n.ended &&
    m.shared == n.shared && m.hostDone == n.hostDone && m.ends == n.ends &&
    m.walks.map (·.1) == n.walks.map (·.1) && m.origins == n.origins && m.members == n.members

/-- Two lists alike as sets of entries with distinct keys. -/
def sameSet {α : Type} [BEq α] (l l' : List α) : Bool :=
  l.length == l'.length && l.all (l'.contains ·)

/-- A key: the machine, the list records and the witnesses. -/
structure Key where
  m : Machine SourcePt
  lst : LRecs
  wits : List (ActId × Wit)

/-- Keys alike, the lists compared in order. -/
def keySame (a b : Key) : Bool := machineSame a.m b.m && a.lst == b.lst && a.wits == b.wits

/-- Keys alike, the lists compared as sets. -/
def keySameSet (a b : Key) : Bool := machineSame a.m b.m && sameSet a.lst b.lst && sameSet a.wits b.wits

/-- What the walk counts. -/
structure Tally where
  nodes : Nat := 0
  depth : Nat := 0
  out : Bool := false
  machines : Array (Machine SourcePt) := #[]
  keys : Array Key := #[]
  keysSet : Array Key := #[]
  transitions : Array (Nat × StrandId) := #[]
  disagree : Nat := 0
  cellJoins : Nat := 0

/-- The index of the first element alike, or none. -/
def indexBy {α : Type} (same : α → α → Bool) (xs : Array α) (x : α) : Option Nat :=
  xs.findIdx? (same x)

/-- Add an element unless one alike is there, with its index. -/
def insertBy {α : Type} (same : α → α → Bool) (xs : Array α) (x : α) : Array α × Nat :=
  match indexBy same xs x with
  | some i => (xs, i)
  | none => (xs.push x, xs.size)

/-- Whether a strand of a machine joins with cells. -/
def hasCellJoin (m : Machine SourcePt) : Bool :=
  m.strands.any fun st =>
    match st.mode with
    | .joining _ (_ :: _) _ => true
    | _ => false

/-- Walk every interleaving from `m`, at most `fuel` steps deep. -/
def tally (c : SourceCodeK) (F : FactsSpec firstCaseStateSetting) : Nat → Nat → Carry → Machine SourcePt → Tally → Tally
  | 0, _, _, _, t => { t with out := true }
  | fuel + 1, d, k, m, t =>
    let key : Key := { m, lst := k.lst, wits := k.wits }
    let (machines, _) := insertBy machineSame t.machines m
    let (keys, ki) := insertBy keySame t.keys key
    let (keysSet, _) := insertBy keySameSet t.keysSet key
    let steps := m.strands.filterMap fun st => (stepBy c env0 m st.id).map (st.id, ·)
    let transitions := steps.foldl (fun ts (s, _) => if ts.contains (ki, s) then ts else ts.push (ki, s))
      t.transitions
    let t : Tally :=
      { t with nodes := t.nodes + 1, depth := max t.depth d, machines, keys, keysSet, transitions,
               disagree := t.disagree + (if agrees k then 0 else 1),
               cellJoins := t.cellJoins + (if hasCellJoin m then 1 else 0) }
    steps.foldl (fun t (_, m') =>
      let as := stepArrivals k.prev m'
      tally c F fuel (d + 1) (carryFrom F k.fn k.lst k.wits as m') m' t) t

/-- The tally of a code of the first case's kind. -/
def tallyOf (c : SourceCodeK) : Tally :=
  let F := specOf c.source
  let m := Machine.start c
  tally c F 40 0 (carryFrom F (fun _ _ => none) [] [] (startArrivals m) m) m {}

/-- A tally as text. -/
def report (name : String) (t : Tally) : String :=
  s!"{name}: nodes={t.nodes} depth={t.depth} out={t.out} machines={t.machines.size} " ++
    s!"keys={t.keys.size} keysAsSets={t.keysSet.size} transitions={t.transitions.size} " ++
    s!"disagree={t.disagree} cellJoinNodes={t.cellJoins}"

/-- Fail with a text, so that the check's summary shows it. -/
def say (text : String) : IO Unit := throw (IO.userError text)

#eval say (report "first case" (tallyOf firstCaseCode))
#eval say (report "guarded division" (tallyOf guardedDivisionCode))

end ClosureCountProbe
