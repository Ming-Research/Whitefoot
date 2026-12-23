import Fixtures.ExchangeCounterexamples

/-!
# The exchange statements at states of code that is not safe (#1873)

`Good` asks that no execution of the code has a race or a stuck strand. Each
script here breaks that, and the forms of the exchange statements are decided
at every state its executions reach, with the host's termination left out as
`terminationClear` says.
-/

namespace Probe.ExchangeUnsafe

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples
  Probe.ConcurrencyLemmas Probe.ExchangeCounterexamples

abbrev M := Machine Pt

/-- The host's termination has not come at the places the two steps' host
effects take. -/
def terminationClear (u : Env) (m ma mb : M) : Bool :=
  (List.range (((stepEvents m ma).filter Event.host).length + ((stepEvents m mb).filter Event.host).length)).all
    fun i => !terminatesBy u (m.hostDone + i)

/-- `StepsExchangeDiamond` at one machine, of two steps before the host's
termination. -/
def diamondClear (c : Script) (u : Env) (m : M) : Bool :=
  let steps := stepsFrom c u m
  steps.all fun (a, ma) => steps.all fun (b, mb) =>
    a == b || !terminationClear u m ma mb || !independentB (stepLabelOf m ma a) (stepLabelOf m mb b) ||
      match stepAt c u ma b, stepAt c u mb a with
      | some mab, some mba =>
        labelAlikeB (stepLabelOf ma mab b) (stepLabelOf m mb b) && labelAlikeB (stepLabelOf mb mba a) (stepLabelOf m ma a) &&
          alikeB mab mba
      | _, _ => false

/-- A step adds to each count of ordered effects the number of its events of
that kind; the end by the host's termination is one of both. -/
def countsAt (c : Script) (u : Env) (m : M) : Bool :=
  (stepsFrom c u m).all fun (_, n) =>
    let k (p : Event → Bool) := ((stepEvents m n).filter p).length
    n.shared == m.shared + k Event.shared && n.hostDone == m.hostDone + k Event.host &&
      n.ends == m.ends + k Event.ending

/-- Every frame's activation exists, and one a step begins is a frame's of its
strand or of one it starts. -/
def framesLive (m : M) : Bool :=
  m.strands.all fun st => st.frames.all fun f => m.store.acts.contains f.act

def begunByFrames (c : Script) (u : Env) (m : M) : Bool :=
  (stepsFrom c u m).all fun (s, n) => n.store.acts.all fun act =>
    m.store.acts.contains act || n.strands.any fun st =>
      (st.id == s.concerns || (m.strand? st.id).isNone) && st.frames.any (·.act == act)

/-- What fails of the statements at the states of `c`, by name, with the
number of states and whether the code is safe. -/
def report (name : String) (c : Script) (env : Env) (fuel : Nat) : String :=
  let u := env.unordered
  let ms := statesOf c u fuel
  let bad (what : String) (p : M → Bool) := (ms.filter fun m => !p m).length |> fun k => if k == 0 then "" else s!" {what}:{k}"
  s!"PROBE {name} states {ms.length} pairs {independentPairs c u fuel} safe {Probe.Determinism.safe c u fuel}" ++
    bad "diamond" (diamondClear c u) ++ bad "sequence" (sequenceAt c u) ++ bad "respects" (respectsAt c u) ++
    bad "repeats" (frameRepeatsAt c u) ++ bad "reads" (readsKeptAt c u) ++ bad "counts" (countsAt c u) ++
    bad "live" framesLive ++ bad "begun" (begunByFrames c u)

/-- The root puts a handle of one object in another of kind `kind`, and gives
each of two members a handle of the outer one. -/
def nestedRoot (kind : ObjKind) : List (ActId → Row Pt) :=
  [ fun a => .finish (.create kind Owned.handles (u8 7) (v a "p") (0, 1)),
    fun a => .consume (v a "p") fun h =>
      match h with
      | .owned x => .finish (.create kind Owned.handles x (v a "o") (0, 2))
      | _ => .outside "not a value",
    fun a => .read (v a "o") (handleOf fun o => .finish (.share o (v a "o2") (0, 3))),
    fun a => .consume (v a "o") fun h => .consume (v a "o2") fun k =>
      .finish (.overlap [((1, 0), [("h", h)]), ((2, 0), [("h", k)])] [] (0, 4)),
    fun _ => .finish (.ret [(statusOwned 0)]) ]

/-- Both members release their handles; the first then has no defined step. -/
def nestedStuck : Script := ⟨[
  nestedRoot .shared,
  [ fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (1, 1)),
    fun a => .read (v a "missing") fun _ => .finish (.ret []) ],
  [ fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (2, 1)),
    fun _ => .finish (.ret []) ] ]⟩

#eval IO.println (report "stuckMember" stuckMember takeAll 14)
#eval IO.println (report "lateRelease" lateRelease takeAll 14)
#eval IO.println (report "nestedStuck" nestedStuck takeAll 18)
#eval IO.println (report "foreignBinding" foreignBinding {} 14)
#eval IO.println (report "racing" racing {} 14)
#eval IO.println (report "hiddenStuck" Probe.Determinism.hiddenStuck {} 12)
#eval IO.println (report "racingEnd" Probe.Determinism.racingEnd {} 12)
#eval IO.println (report "shareBesideLastEnd" Probe.Determinism.shareBesideLastEnd {} 12)
#eval IO.println (report "exhaustBesideEnd" Probe.Determinism.exhaustBesideEnd {} 12)
#eval IO.println (report "silentBind" Probe.Determinism.silentBind {} 12)
#eval IO.println (report "boundThenRead" Probe.Determinism.boundThenRead {} 12)
#eval IO.println (report "lateStuck" lateStuck takeAll 14)
#eval IO.println (report "nestedLateStuck" nestedLateStuck takeAll 14)
#eval IO.println (report "twoStuckSites" twoStuckSites takeAll 14)
#eval IO.println (report "memberEnds" memberEnds takeAll 14)
#eval IO.println (report "memberCreates" memberCreates takeAll 14)
#eval IO.println (report "guardForeign" guardForeign takeAll 14)
#eval IO.println (report "guardBesideStatement" guardBesideStatement {} 20)
#eval IO.println (report "foreignScopeEnd" foreignScopeEnd {} 14)
#eval IO.println (report "oneHostEffect" twoHosts oneHostEffect 16)
#eval IO.println (report "localWrite" localWrite takeAll 16)
#eval IO.println (report "reduction" reduction takeAll 16)

end Probe.ExchangeUnsafe
