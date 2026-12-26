import Fixtures.ConcurrencyPremises
import Whitefoot.ArrayRows
import Whitefoot.OverlapCase
import Whitefoot.SourceSites
import Whitefoot.Walk

/-! # Members that run rows of the source in an activation of their own

A member that is not a call runs the rows the source gives its statements,
each binding declared outside it named in the activation it belongs to
(`MemberRows.lean`). Here adjacent statements and the iterations of counted
loops run so (`SiteCode`), under the choice that takes no site and the one that
takes every site, and each end is compared with that of the code without sites.
-/

namespace MemberProbe

open Kernel Probe.ConcurrencyPremises

def params : RowParams :=
  { overlapCaseParams with subscript := fun _ _ => some directSubscript }

def sourceOf (lines : List String) : SourceCodeK :=
  { source := readSource (.node "program" (judgedItems (linesBytes lines))), params }

def mainOf (body : List String) : SourceCodeK :=
  sourceOf (["fn main() -> status: std::process::ExitStatus pure {"] ++ body ++
    ["  return std::process::exit_status(code: 0_u8);", "}"])

def run (first : SPos) (count : Nat) : SourceSite := { fn := "main", first, count }
def loop (first : SPos) : SourceSite := { fn := "main", first, form := .loop }

def u64V (n : Int) : Held := .owned (.int 64 false n)
def cells (vs : List Int) : Held := .owned (Owned.fullArray (vs.map fun n => .int 64 false n))
def main (n : String) (p : SPos) : Place := Place.binding ([], 0) (binderName n p)

/-- The machine after its first step, with an array in the first binding. The
fragment's table has no array operation, so the store is given one here. -/
def startOf {C : Type} [Code C SourcePt] (c : C) (array : Option (List Int)) : Option (Machine SourcePt) :=
  match array with
  | none => some (Machine.start c)
  | some vs => (stepBy c {} (Machine.start c) []).map fun m =>
      { m with store := m.store.setRoot (main "a" [0]).root (some (cells vs)) }

/-- The last values some places held before their scope ended. -/
def last (ps : List Place) (old : List (Option Held)) (m : Machine SourcePt) : List (Option Held) :=
  (ps.zip old).map fun (p, h) => (m.store.get? p).or h

/-- One schedule that takes the first strand it can, for a message. -/
def follow {C : Type} [Code C SourcePt] (c : C) (env : Env) : Nat → Machine SourcePt → String
  | 0, _ => "out of steps"
  | n + 1, m =>
    match (nextMachines c env m).head? with
    | some m' => follow c env n m'
    | none => s!"ended {m.ended.isSome}; stopped at " ++
        toString (m.strands.map fun st =>
          (st.id, (st.frames.head?.map fun fr => (fr.act, reprStr fr.point,
            match execRow {} (Code.rowAt c fr.point fr.act) m.store [] with
            | .stuck why => why
            | .ok _ _ _ => "a row that executes")).getD (([], 0), "no frame", "")))

/-- One schedule: `pick` chooses among the next machines by the steps left. -/
def along {C : Type} [Code C SourcePt] (c : C) (env : Env) (pick : Nat → Nat → Nat)
    (node : Machine SourcePt → Bool) (watch : List Place) (expected : List Held) :
    Nat → List (Option Held) → Machine SourcePt → Bool
  | 0, _, _ => false
  | n + 1, vs, m =>
    node m &&
      let ms := nextMachines c env m
      match ms[pick n ms.length]? with
      | some m' => along c env pick node watch expected n (last watch vs m') m'
      | none => m.ended.isSome && vs == expected.map some

/-- The end under each of three schedules: the first strand that can step, the
last one, and the two in turn. -/
def runs {C : Type} [Code C SourcePt] (c : C) (env : Env) (array : Option (List Int)) (fuel : Nat)
    (local? : Bool) (watch : List Place) (expected : List Held) : List Bool :=
  match startOf c array with
  | none => []
  | some m =>
    let picks : List (Nat → Nat → Nat) := [fun _ _ => 0, fun _ k => k - 1, fun n k => if n % 2 == 0 then 0 else k - 1]
    picks.map fun pick => along c env.unordered pick
      (fun m => !local? || (rowsStayLocalAt c env.unordered m && soloRowsAt c env.solo m))
      watch expected fuel (last watch (watch.map fun _ => none) m) m

def allHold (bs : List Bool) : Bool := bs == [true, true, true]

def check (name : String) (base : SourceCodeK) (sites : List SourceSite) (array : Option (List Int)) (fuel : Nat)
    (watch : List Place) (expected : List Held) : IO (List String) := do
  let c : SiteCode := ⟨base, sites⟩
  let told (what : String) {C : Type} [Code C SourcePt] (c : C) (env : Env) : List String :=
    if allHold (runs c env array fuel true watch expected) then []
    else [s!"{name}, {what}: without the locality tests {runs c env array fuel false watch expected}; " ++
      ((startOf c array).map (follow c env.unordered fuel)).getD "no start"]
  return told "source" base {} ++ told "in order" c {} ++ told "taken" c overlapTaken

def twoSets := mainOf ["  let x = 0_u64;", "  let y = 0_u64;", "  set x = 1_u64;", "  set y = 2_u64;"]
def twoLets := mainOf ["  let x = 1_u64;", "  let y = x;", "  let z = x;"]
def twoIfs := mainOf ["  let x = 0_u64;", "  let y = 0_u64;",
  "  if 0_u64 == 0_u64 {", "    let k = 5_u64;", "    set x = k;", "  }",
  "  if 0_u64 == 0_u64 {", "    let k = 6_u64;", "    set y = k;", "  }"]
def twoLoops := mainOf ["  let x = 0_u64;", "  let y = 0_u64;",
  "  for (i in 0_u64..2_u64) {", "    set x = i;", "  }",
  "  for (i in 0_u64..2_u64) {", "    set y = i;", "  }"]
def sameCell := mainOf ["  let a = 0_u64;", "  for (i in 0_u64..2_u64) {", "    set a[0_u64] = i;", "  }"]
def sameSet := mainOf ["  let x = 0_u64;", "  set x = 1_u64;", "  set x = 2_u64;"]
def fill := mainOf ["  let a = 0_u64;", "  for (i in 0_u64..2_u64) {", "    set a[i] = 7_u64;", "  }"]
def twoInScope := mainOf ["  let x = 0_u64;", "  let y = 0_u64;", "  if 0_u64 == 0_u64 {", "    let k = 5_u64;",
  "    set x = k;", "    set y = k;", "  }"]
def nested := mainOf ["  let a = 0_u64;", "  let x = 0_u64;", "  for (i in 0_u64..2_u64) {", "    set a[i] = 7_u64;", "  }",
  "  set x = 3_u64;"]
def empty := mainOf ["  let x = 4_u64;", "  for (i in 2_u64..2_u64) {", "    set x = i;", "  }"]
def computed := mainOf ["  let a = 0_u64;", "  for (i in 0_u64..2_u64) {", "    let k = i + 1_u64;",
  "    set a[k] = i;", "  }"]

#eval show IO Unit from do
  let all := [
    ← check "two sets" twoSets [run [2] 2] none 40 [main "x" [0], main "y" [1]] [u64V 1, u64V 2],
    ← check "two lets" twoLets [run [1] 2] none 40 [main "y" [1], main "z" [2]] [u64V 1, u64V 1],
    ← check "two conditionals" twoIfs [run [2] 2] none 60 [main "x" [0], main "y" [1]] [u64V 5, u64V 6],
    ← check "two loops" twoLoops [run [2] 2] none 80 [main "x" [0], main "y" [1]] [u64V 1, u64V 1],
    -- The run's last statement ends the block's scope.
    ← check "a run that ends a scope" twoInScope [run [2, 0, 1] 2] none 60 [main "x" [0], main "y" [1]] [u64V 5, u64V 5],
    -- A loop that is a site and itself a member of a run.
    ← check "a site inside a member" nested [run [2] 2, loop [2]] (some [0, 0]) 80 [main "a" [0], main "x" [1]]
      [cells [7, 7], u64V 3],
    ← check "a loop over an empty range" empty [loop [1]] none 40 [main "x" [0]] [u64V 4],
    ← check "a loop over the binder" fill [loop [1]] (some [0, 0]) 60 [main "a" [0]] [cells [7, 7]],
    ← check "a loop over a computed offset" computed [loop [1]] (some [0, 0, 0]) 60 [main "a" [0]]
      [cells [0, 0, 1]]]
  let c : SiteCode := ⟨sameSet, [run [1] 2]⟩
  -- Two members that write one place: a schedule ends with the first's.
  let apart := if allHold (runs c overlapTaken none 40 false [main "x" [0]] [u64V 2]) then
      ["two sets of one binding end alike under these schedules"] else []
  let d : SiteCode := ⟨sameCell, [loop [1]]⟩
  let ends (what : String) (env : Env) (vs : List Int) (expected : Bool) : List String :=
    if allHold (runs d env (some [0, 0]) 60 false [main "a" [0]] [cells vs]) == expected then []
    else [s!"iterations that write one element, {what}: ended otherwise"]
  let problems := all.flatten ++ apart ++ ends "in order" {} [1, 0] true ++ ends "taken" overlapTaken [1, 0] false
  unless problems.isEmpty do throw <| IO.userError (" | ".intercalate problems)

end MemberProbe
