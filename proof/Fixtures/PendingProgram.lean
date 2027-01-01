import Fixtures.MemberProbe.Programs
import Whitefoot.SourceSiblings

/-! # A write beside a call that has entered and not yet accessed [PAR-1, PAR-4]

`Pending.program` launches a counted loop, and each iteration launches a call of
`put` beside an assignment. `Pending.schedule` runs the call to its entry, and
then the assignment, while `put` has made no access through its parameter. -/

namespace MemberProbe.CopyCases

open Kernel DerivedSites

/-- Identify the statement from the actual member's launch and index.
An iteration containing a call is not itself a call member. -/
def callAt (c : SiteCode) (pt : SourcePt) (index : Nat) : Option Bool := do
  let site ← c.siteAt pt
  if site.form != .run then return false
  let f ← c.base.source.fn? site.fn
  let pos ← site.positions[index]?
  let info ← posInfo f pos
  return c.wholeCall site.fn info.stmt

def isCall (c : SiteCode) (m : Machine SourcePt) (k : MemberKey) : Option Bool := do
  let (_, pt) ← m.launches.find? (fun entry => entry.1 == (k.origin, k.site))
  callAt c pt k.index

namespace Pending

def program : Program :=
  { name := "a sibling writes between entry to put and its first access"
    source := programOf (putFn ++ [
      "fn work(a: &Array<u64, 2>, b: &Array<u64, 2>) -> result: unit writes(a), writes(b) {"] ++
      times 2 ["    put(s: &a^[i], v: i);", "    set b^[i] = 7_u64;"] ++
      ["  return unit;", "}", "fn main() -> result: u64 pure {", array "a" 2, array "b" 2,
       "  work(a: &a, b: &b);", "  return 0_u64;", "}"])
    watch := [("a", [0], cells [0, 1]), ("b", [1], cells [7, 7])]
    among := [([0], 1, .loop), ([0, 0, 0], 2, .run)] }

def code : Started SiteCode := ⟨program.code, {}, EntryStart.formed_empty⟩

def waiting (m : Machine SourcePt) (y : StrandId) : Bool :=
  (m.strand? y).any fun st => st.frames.head?.any fun f => f.point.fn == "put"

/-- Prefer a call member up to entry, then its assignment sibling. -/
def pick (m : Machine SourcePt) : StrandId :=
  let ready := (strandSteps code taking.unordered m).map Prod.fst
  let calls := m.members.filter fun (_, k) => isCall code.code m k == some true
  let beside := ready.find? fun z => m.members.any fun (w, l) => z == w && calls.any fun (y, k) =>
    k.origin == l.origin && k.site == l.site && y != z && waiting m y
  let enter := ready.find? fun y => !waiting m y && calls.any fun (z, _) => z == y
  beside.getD (enter.getD (ready.headD []))

def schedule : Nat → Machine SourcePt
  | 0 => Machine.start code
  | n + 1 =>
    let m := schedule n
    (stepBy code taking.unordered m (pick m)).getD m

theorem prefix_run {p : Nat}
    (active : ∀ i, i < p → (stepBy code taking.unordered (schedule i) (pick (schedule i))).isSome = true) :
    RunTo code taking.unordered schedule p := by
  refine ⟨rfl, fun i lt => ⟨.strand (pick (schedule i)), ?_⟩⟩
  obtain ⟨u, step⟩ := Option.isSome_iff_exists.mp (active i lt)
  simp only [stepAt, schedule, step, Option.getD_some]

end Pending

end MemberProbe.CopyCases
