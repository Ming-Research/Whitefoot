import Fixtures.FirstCaseCorners
import Whitefoot.WalkSafe
import Whitefoot.RaceByEvents

/-!
# Probe for item #1220: a candidate first case of automatic overlap

Temporary. One run of the `proof` check reports what the last command of this
file prints, and the file is removed after it. It asks three things of a
candidate program, two adjacent calls that each write one local binding
through a reference:

- whether the construct rows of `Whitefoot/Rows.lean` already run it in order
  to status 0, with the first concurrent case's parameters;
- whether the same rows with the two call statements made one overlap site
  run it to status 0 under both choices of the implementation;
- how many machines a walk of every interleaving passes under each choice,
  its longest sequence of steps, and whether any machine has a stuck strand
  or any final a race.

The overlap site here wraps the code and is not the design: it evaluates the
arguments of both calls in the row that reaches the site, as the fixtures of
`Fixtures/Concurrency.lean` do by hand.
-/

namespace ParProbe

open Kernel FirstCaseCorners

/-- The candidate program's lines. -/
def lines : List String := [
  "fn store(slot: &u64, value: u64) -> result: unit writes(slot) {",
  "  set slot^ = value;",
  "  return unit;",
  "}",
  "",
  "fn main() -> status: std::process::ExitStatus pure {",
  "  let left = 0_u64;",
  "  let right = 0_u64;",
  "  store(slot: &left, value: 3_u64);",
  "  store(slot: &right, value: 5_u64);",
  "  let sum = left +wrap right;",
  "  if sum == 8_u64 {",
  "    return std::process::exit_status(code: 0_u8);",
  "  }",
  "  return std::process::exit_status(code: 1_u8);",
  "}"
]

/-- A source's code with one run of adjacent call statements of one block
made an overlap site: `count` statements from the position `first` of the
function `fn`. -/
structure SiteCode where
  base : SourceCodeK
  fn : String
  first : SPos
  count : Nat

/-- The row of a site: the arguments of each member's call in order, then the
site with each callee's entry and its arguments. -/
def siteMembers (prm : Params) (src : Source) (f : SourceFn) (act : ActId) (next : Option SourcePt) :
    List SPos → List (SourcePt × List (String × Held)) → Row SourcePt
  | [], ms =>
    match next with
    | some n => .finish (.overlap ms.reverse [] n)
    | none => .outside "a site whose run falls through"
  | p :: ps, ms =>
    match posInfo f p with
    | none => .outside "no statement at a member's position"
    | some pi =>
      match pi.stmt.kids with
      | call :: _ =>
        match callOf prm src (.node "expr" [call]) with
        | some (g, as) =>
          withArgs prm src act pi.scope pi.fuel as fun args =>
            siteMembers prm src f act next ps ((entryOf g, args) :: ms)
        | none => .outside "a member that is no call of a function of the source"
      | [] => .outside "a member with no call"

instance : Code SiteCode SourcePt where
  entry c := c.base.source.entryPt
  rowAt c pt act :=
    if pt.fn == c.fn && pt.pos == c.first && pt.phase == 0 then
      match c.base.source.fn? c.fn with
      | some f =>
        let b := c.first.dropLast
        let i := c.first.getLast?.getD 0
        let last := b ++ [i + c.count - 1]
        siteMembers c.base.params c.base.source f act
          ((followingWith f.body last).map fun q => ({ fn := c.fn, pos := q.1.1, phase := q.1.2 } : SourcePt))
          ((List.range c.count).map fun k => b ++ [i + k]) []
      | none => .outside "no function of the site"
    else sourceRowOf c.base.params c.base.source posInfo pt act

/-- The choice that takes every site. -/
def taken : Env := { overlap := fun _ _ => true }

/-- The candidate's code with its two calls one site. -/
def code? : Option SiteCode :=
  (codeFor (textOf lines) firstCaseParams).map fun base =>
    { base, fn := "main", first := [2], count := 2 }

/-- Whether a run ended with status 0. -/
def endsZero (o : Outcome SourcePt) : Bool :=
  match o with
  | .ended h _ => Fixture.statusOf h == some 0
  | _ => false

/-- What a walk of every interleaving passes. -/
structure Tally where
  machines : Nat := 0
  longest : Nat := 0
  finals : Nat := 0
  stuck : Nat := 0
  badFinals : Nat := 0
  members : Nat := 0
  deriving Repr, Inhabited

/-- Follow every step of every strand from `m`, counting. -/
partial def tally (c : SiteCode) (env : Env) (m : Machine SourcePt) (depth : Nat) (t : Tally) : Tally :=
  let t := { t with machines := t.machines + 1, longest := max t.longest depth,
                    stuck := t.stuck + (if noneStuck c env m then 0 else 1) }
  let next := nextMachines c env m
  if next.isEmpty then
    let good := (match m.ended with
      | some h => Fixture.statusOf h == some 0
      | none => false) && !racesE m.trace.toList
    { t with finals := t.finals + 1, badFinals := t.badFinals + (if good then 0 else 1),
             members := max t.members m.members.length }
  else next.foldl (fun t m' => tally c env m' (depth + 1) t) t

-- The rows as they are run the candidate in order to status 0.
#guard endsWith (runText (textOf lines) firstCaseParams) 0

-- With the site, the choice that overlaps nothing ends with status 0.
#guard (code?.map fun c => endsZero (Kernel.run c {} 4000)) == some true

-- With the site taken, the interpreter's run ends with status 0.
#guard (code?.map fun c => endsZero (Kernel.run c taken 4000)) == some true

-- The numbers, reported as this command's error.
#eval (do
  match code? with
  | none => throw (IO.userError "par probe: the text derives no tree")
  | some c =>
    let a := tally c {} (Machine.start c) 0 {}
    let b := tally c taken (Machine.start c) 0 {}
    throw (IO.userError s!"par probe: in order {reprStr a}; taken {reprStr b}") : IO Unit)

end ParProbe
