import Fixtures.ReadBodyLaunches

/-!
# A call member runs while another strand stands at a launch (#2259)

The evidence of one history is stated where every member is a call
(`Machine.CallsOnly`). Such a machine can still have a ready strand that is
about to launch members of another kind: its frame is the function's own until
the row has run. That row has no reading by the nodes of the body
(`MemberControl.read`), so `RowsRealize` is false there, while the row of a run
of calls has one.

The program starts `work`, whose body begins with a run of two `let`s, and then
makes two calls that are a run. The machines are taken with every member in
order.
-/

namespace Kernel.ReadBodies.Fixtures.StandingLaunch

open Kernel
open Kernel.Modules.Fixtures.Forms (headText)
open OwnFixture (expectNone)

local instance standingTyDecEq : DecidableEq Ty := Ty.decEq

def text : String := headText ++
  "fn quiet() -> result: unit pure { return unit; } " ++
  "fn work() -> r: u8 pure waits { let a = 1_u8; let b = 2_u8; return a; } " ++
  "fn main() -> status: ExitStatus pure waits { let q = spawn work(); quiet(); quiet(); let t = q; " ++
  "return exit_status(code: 0_u8); }"

/-- `Machine.CallsOnly`, decided. -/
def callsOnly (c : SiteCode) (m : Machine SourcePt) : Bool :=
  m.strands.all fun st => st.frames.all fun f =>
    (match f.point.caller with
      | none | some (.call _) => true
      | _ => false) && !c.between f.point

/-- The frame a strand runs next. -/
def runs (st : Strand SourcePt) : Option (Frame SourcePt) :=
  match st.pending, st.mode, st.frames with
  | [], .run, f :: _ => if st.completed then none else some f
  | _, _, _ => none

/-- The members a strand's next row launches, and whether the body's nodes read
the launch. -/
def launches (c : SiteCode) (r : ReadBodies Ty) (m : Machine SourcePt) (st : Strand SourcePt) :
    Option (List SourcePt × Bool) := do
  let f ← runs st
  let .ok store _ (.overlap ms cells next) := execRow st.reach (Code.rowAt c f.point f.act) m.store [] | none
  let (fn, j) ← c.nodeOf r f.point
  let b ← r.prog[fn]?
  let node ← b.nodes[j]?
  let nodes : NodeMap SourcePt Ty := { node := c.nodeOf r, memberEnd := c.memberEndNode r }
  let started := (m.counts f.origin).started
  let seen := MemberControl.read store b fn nodes f st.frames.tail started node (.overlap ms cells next)
  return (ms.map (·.1), seen.isSome)

/-- The strand steps alone until `stop` holds. -/
def until_ (c : SiteCode) (env : Env) (pick : StrandId → Bool) (stop : Machine SourcePt → Bool) :
    Nat → Machine SourcePt → Except String (List (Machine SourcePt))
  | 0, _ => .error "the strand does not get there"
  | n + 1, m =>
    if stop m then .ok [m] else
      match (strandSteps c env m).find? fun (s, _) => pick s with
      | none => .error "the strand has no step"
      | some (_, m') => (until_ c env pick stop n m').map (m :: ·)

/-- A strand that runs a call member. -/
def atMember (st : Strand SourcePt) : Bool := (runs st).any (·.point.callAct?.isSome)

def faults : List String := Id.run do
  let some inp := inputsFrom text | return ["no program"]
  let plain ← match readBodies inp with
    | .error us => return [showUnread us]
    | .ok plain => pure plain
  let c := siteCodeOf { source := inp.src, params := plain.params inp.tc inp.prm }
  let sites := c.sites.map fun s => (s.fn, s.first, s.count, s.form)
  unless sites.contains ("work", [0], 2, .run) && sites.contains ("main", [1], 2, .run) do
    return [s!"the sites {reprStr sites}"]
  let r ← match readLaunched inp c.sites with
    | .error us => return [showUnread us]
    | .ok r => pure r
  let env : Env := {}
  let first ← match until_ c env (· == []) (fun m => m.strands.any atMember) 60 (Machine.start c) with
    | .error why => return ["the member: " ++ why]
    | .ok ms => pure ms
  let some now := first.getLast? | return ["no machine"]
  let called := first.flatMap fun m => m.strands.filterMap (launches c r m)
  let stands := fun (m : Machine SourcePt) => m.strands.any fun st =>
    (launches c r m st).any fun (ms, _) => ms.any (·.inside.isSome)
  let more ← match until_ c env (· != []) stands 60 now with
    | .error why => return ["the launch: " ++ why]
    | .ok ms => pure ms
  let some last := more.getLast? | return ["no machine"]
  return (if (first ++ more).all (callsOnly c) then [] else ["a member that is no call ran"]) ++
    (if last.ended.isNone && last.strands.any atMember then [] else ["no call member runs there"]) ++
    (if called.any (·.2) then [] else ["the run of calls is not read either"]) ++
    (if last.strands.all fun st => (launches c r last st).all fun (_, seen) => !seen then []
      else ["the launch of the two `let`s is read"])

#eval expectNone "a strand at a launch beside a running call member" faults

end Kernel.ReadBodies.Fixtures.StandingLaunch
