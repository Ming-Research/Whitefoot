import Fixtures.MemberProbe.Programs
import Whitefoot.ConcurrencyProof.CellSteps

/-! # What two conditions of an accumulated cell are for [PAR-4]

A sum that its members also read is no cell. A code that lists it as one all the
same ends in order as the source does, and with its members overlapped with other
values (`Forced`).

A constant a member writes marks its binding only where the site lists that as a
cell. The row then writes and does nothing else, since the member's copy holds no
value yet; a constant written to any other binding reads the old value and owes
its release (`firstRows`). -/

namespace CellControls

open Kernel DerivedSites MemberProbe

/-! ## A cell the judgment refuses -/

/-- A code with sites whose launches list one cell, whatever the judgment says:
the binding `root` of `main`, summed. -/
structure Forced where
  base : SiteCode
  root : String

def Forced.cells (c : Forced) : List Cell :=
  ((OpFamily.ofSpelling? "+wrap").bind fun
    | .op o => (CellBy.op o (.int 64 false)).family?
    | _ => none).toList.map fun family => { cell := .binding ([], 0) c.root, family }

def relist (cells : List Cell) : Row SourcePt → Row SourcePt
  | .read p k => .read p fun h => relist cells (k h)
  | .consume p k mark => .consume p (fun h => relist cells (k h)) mark
  | .write p v n => .write p v (relist cells n)
  | .claim p u k => .claim p u fun h => relist cells (k h)
  | .outside why => .outside why
  | .finish c =>
    match c with
    | .overlap ms _ next => .finish (.overlap ms cells next)
    | c => .finish c

instance : Code Forced SourcePt where
  entry c := Code.entry c.base
  rowAt c pt act := relist c.cells (Code.rowAt c.base pt act)

/-- Each iteration adds its number to the sum, then writes the sum to its own
element. -/
def readSum : Source := summing [array "a" 4] [add, "    set a[i] = s;"]

def forced : Forced :=
  ⟨⟨codeOf readSum, [{ fn := "main", first := [2], form := .loop }]⟩, binderName "s" [1]⟩

/-- Whether each schedule ended normally, together with the last values of
the array and sum. A stuck machine can already have written both values. -/
def ends (env : Env) : List (Option (Bool × List (Option Held))) :=
  let ps := Watching.ofSource readSum [("a", [0], cells []), ("s", [1], u64V 0)]
  let start := Machine.start forced
  picks.map fun pick =>
    (along forced env.unordered pick (fun _ => true) ps fuel true (last ps ps.none start) start).map
      fun (_, vs, m) => (m.ended.isSome, vs.values)

#eval show IO Unit from do
  unless forced.cells.length == 1 do throw <| IO.userError "the sum has no family"
  unless (ends {}).all (· == some (true, [some (cells [10, 11, 13, 16]), some (u64V 16)])) do
    throw <| IO.userError s!"in order it ends otherwise: {reprStr (ends {})}"

#eval show IO Unit from do
  unless (ends taking).all (· == some (true, [some (cells [0, 1, 2, 3]), some (u64V 16)])) do
    throw <| IO.userError s!"overlapped it ends otherwise: {reprStr (ends taking)}"

/-! ## A mark and an assignment of a constant -/

/-- What the first row of a member's statement at `p` accesses, a write or not
and by the binding's name, and whether it owes a release of the old value. -/
abbrev FirstRow := List (Bool × String) × Bool

def rowNow (c : SiteCode) (p : SPos) (m : Machine SourcePt) : List FirstRow :=
  m.strands.filterMap fun st =>
    match st.mode, st.pending, st.frames with
    | .run, [], f :: _ =>
      if f.point.pos == p && f.point.phase == 0 && f.point.inside.isSome then
        match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
        | .ok _ evs ctl =>
          some ((RowEvent.accesses evs).filterMap fun a =>
              match a.place.root with
              | .binding _ x => some (a.writes, x)
              | _ => none,
            (Varied.owes st ctl).any fun
              | .release q _ => q.root == .binding f.act displacedName
              | _ => false)
        | .stuck _ => none
      else none
    | _, _, _ => none

/-- The first rows an execution runs of a statement. -/
def firstRows (c : SiteCode) (env : Env) (p : SPos) : List FirstRow :=
  let rec go : Nat → Machine SourcePt → List FirstRow
    | 0, _ => []
    | n + 1, m => rowNow c p m ++ match (nextMachines c env.unordered m)[0]? with
      | some m' => go n m'
      | none => []
  (go fuel (Machine.start c)).eraseDups

/-- One member writes 7 to `s` and reads it again, so `s` is no cell; the other
marks `z`, its own copy of it where the two overlap. -/
def marked : SiteCode := siteCodeOf (codeOf (beside ["    set s = 7_u64;", "    set y = s;"] ["  set z = 2_u64;"]))

#eval show IO Unit from do
  let s := binderName "s" [1]
  let z := binderName "z" [4]
  let sites := (marked.sites.filter (·.first == [5])).map fun x =>
    (x.cells marked.base.params marked.base.source).map (·.root)
  unless sites == [[z]] do throw <| IO.userError s!"the site's cells: {sites}"
  for (what, env, marks) in [("in order", ({} : Env), z), ("overlapped", taking, copyPrefix ++ "0")] do
    let written := firstRows marked env [5, 0, 0]
    let mark := firstRows marked env [6]
    unless written == [([(false, s), (true, displacedName), (true, s)], true)] do
      throw <| IO.userError s!"{what}, the assignment of a constant: {written}"
    unless mark == [([(true, marks)], false)] do throw <| IO.userError s!"{what}, the mark: {mark}"

end CellControls
