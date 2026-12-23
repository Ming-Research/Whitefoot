import Whitefoot.OverlapCase
import Fixtures.Concurrency

/-!
# Which site an origin reaches depends on the execution

A site's view is given by the origin that reaches it and how many sites that
origin reached before (`Views`). The two programs here show that this key
names a site only together with the execution: a function called before a
site of its caller runs its own site first, whatever their order in the
source, and an input selects which of two sites is reached first.
-/

namespace Probe.SiteViews

open Kernel Probe Probe.Concurrency

section Launches

variable {C P : Type} [Code C P]

/-- The sites the root's origin reaches in one execution that overlaps
nothing: how many it reached before, and how many members it launches. -/
def launches (c : C) (env : Env) : Nat → Machine P → List (Nat × Nat)
  | 0, _ => []
  | n + 1, m =>
    let here := m.strands.filterMap fun st =>
      match st.mode, st.pending, st.frames with
      | .run, [], f :: _ =>
        match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
        | .ok _ _ (.overlap members _ _) => some ((m.counts f.origin).sites, members.length)
        | _ => none
      | _, _, _ => none
    here ++ match pick c env m with
      | some m' => launches c env n m'
      | none => []

end Launches

/-- `main` calls `helper`, whose site has two members, before its own site of
three; `main` comes first in the source. -/
def calledSite : Source :=
  readSource (.node "program" (judgedItems (linesBytes [
    "fn store(slot: &u64, value: u64) -> result: unit writes(slot) {",
    "  set slot^ = value;",
    "  return unit;",
    "}",
    "",
    "fn main() -> status: std::process::ExitStatus pure {",
    "  let a = 0_u64;",
    "  let b = 0_u64;",
    "  let c = 0_u64;",
    "  helper();",
    "  let d = 0_u64;",
    "  store(slot: &a, value: 1_u64);",
    "  store(slot: &b, value: 2_u64);",
    "  store(slot: &c, value: 3_u64);",
    "  return std::process::exit_status(code: 0_u8);",
    "}",
    "",
    "fn helper() -> result: unit pure {",
    "  let x = 0_u64;",
    "  let y = 0_u64;",
    "  store(slot: &x, value: 4_u64);",
    "  store(slot: &y, value: 5_u64);",
    "  return unit;",
    "}"])))

def calledSiteCode : SiteCode := siteCodeOf { source := calledSite, params := overlapCaseParams }

/-- How many members the view of the root's `n`-th site has. -/
def viewCount (n : Nat) : Option Nat :=
  match calledSiteCode.views [] n with
  | .run ms => some ms.length
  | _ => none

#eval calledSiteCode.sites
#eval launches calledSiteCode {} 200 (Machine.start calledSiteCode)

-- The views give the root's first site three members and its second two; the
-- execution launches two and then three.
#guard [viewCount 0, viewCount 1] == [some 3, some 2]
#guard launches calledSiteCode {} 200 (Machine.start calledSiteCode) == [(0, 2), (1, 3)]

/-- A site of two members or a site of three, as an input selects. -/
def inputSite : Script := ⟨[
  [ fun a => .finish (.input (v a "x") (0, 1)),
    fun a => .read (v a "x") fun x => .finish (.goto (0, match x with
      | .owned (.int _ _ 0) => 2
      | _ => 3)),
    fun _ => .finish (.overlap [((1, 0), []), ((1, 0), [])] [] (0, 4)),
    fun _ => .finish (.overlap [((1, 0), []), ((1, 0), []), ((1, 0), [])] [] (0, 4)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun _ => .finish (.ret []) ]
]⟩

/-- The inputs whose every value is `n`. -/
def inputOf (n : Int) : Env := { inputs := { inputValue := fun _ _ => .owned (u8 n) } }

-- The same key names a site of two members under one input and of three
-- under another, so no run's view given by the key alone fits both.
#guard launches inputSite (inputOf 0) 40 (Machine.start inputSite) == [(0, 2)]
#guard launches inputSite (inputOf 1) 40 (Machine.start inputSite) == [(0, 3)]

end Probe.SiteViews
