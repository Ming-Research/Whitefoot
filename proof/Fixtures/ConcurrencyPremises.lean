import Fixtures.Concurrency
import Fixtures.Determinism

/-!
# The premises of part L12's statements, decided on any code

`Whitefoot/Concurrency.lean` states each premise another part gives of the
execution at hand: of its trace, or of a machine it passes through and the
step it takes there. Each has a form in `Whitefoot/PremiseForms.lean` that
decides it on one machine, sound by `Whitefoot/PremiseFormsProof.lean`:
`coveredInB` (`CoveredIn`), `sitesAtChoice` (`SitesFaithfulIn`), here
`sitesFaithfulAt` under the choice that takes every site, `rowsStayLocalAt`
(`RowsStayLocalIn`), `handlesCountedAt` (`HandlesCountedIn`) and
`cellsHoldAt`, the part of `CellsLawfulIn` that names no law; `copyNamesAt`
(`CopiesUnnamedIn`) runs on the scripts that accumulate. The laws of a
row are shown by a theorem, `addCodesLawful`, for the fixtures' lawful row.

The `#guard`s run each form on the accurate scripts of
`Fixtures/Concurrency.lean` under the choice that overlaps nothing and the one
that takes every site: a premise of the machine at hand on every final
`explore` gives, a premise of the machines an execution left on every machine
an execution passes through (`passed`), and `OrdersCover` under orders that
name effects. A premise no accurate script meets, at a final or in the middle
of an execution, fails the build. `ConcurrencyCounterexamples.lean` shows each
form false on the instance it answers. The forms read any code whose points
have an equality and views over any place type (`SitesOf`);
`Fixtures/OverlapCaseTrees.lean` runs them on the first case of automatic
overlap, whose views name places of the source.
-/

namespace Probe.ConcurrencyPremises

open Kernel Probe Probe.Concurrency

variable {C P Q : Type} [Code C P] [BEq P]

/-! ## The forms -/

/-- Every machine an execution under `env` passes through from `m` within
`fuel` steps, one entry for each sequence of steps, each of a strand or of
the host. -/
def passed (c : C) (env : Env) : Nat → Machine P → List (Machine P)
  | 0, m => [m]
  | n + 1, m =>
    m :: ((Probe.Determinism.sources m).filterMap fun a => stepAt c env m a).flatMap fun m' =>
      passed c env n m'

/-- The machines an execution of `c` under `env` passes through. -/
def machinesOf (c : C) (env : Env) (fuel : Nat := 40) : List (Machine P) :=
  passed c env fuel (Machine.start c)

/-- The scripts' sites, whose views name constant paths. -/
abbrev Sites := SitesOf Path'

/-- A site considered for overlap, including the partner condition. -/
def sitesFaithfulAt (J : Judges Q) (S : SitesOf Q) (c : C) (m : Machine P) : Bool :=
  sitesAtChoice takeAll J S c m

/-- The premises of the machines an execution left but the one of members'
first frames, at every machine an execution of `c` under `env` passes
through. -/
def premisesBesideFirstFrames (J : Judges Q) (S : SitesOf Q) (c : C) (env : Env) (fuel : Nat := 40) : Bool :=
  (machinesOf c env fuel).all fun m =>
    sitesAtChoice env J S c m && rowsStayLocalAt c env m && handlesCountedAt m && cellsHoldAt c m

/-- The premise of members' first frames (`firstFrameChecks`, `FirstFrameTailsIn`)
at every machine an execution of `c` under `env` passes through. -/
def firstFramesHold (S : SitesOf Q) (c : C) (env : Env) (fuel : Nat := 40) : Bool :=
  (machinesOf c env fuel).all (firstFrameChecks S c)

/-- Each premise of the machines an execution left, at every machine an
execution of `c` under `env` passes through, and `CoveredIn` at every final,
of which there is one at least. It leaves out that no step names a member's
copy (`copiesUnnamed`), since the instances that premise answers show every
other one with this. -/
def premisesHold (J : Judges Q) (S : SitesOf Q) (c : C) (env : Env) (fuel : Nat := 40) : Bool :=
  premisesBesideFirstFrames J S c env fuel && firstFramesHold S c env fuel &&
    ((explore c env 80 (Machine.start c)).map fun ms => !ms.isEmpty && ms.all (coveredInB S)) == some true

/-- No step names a member's copy of a cell (`CopiesUnnamedIn`): `copyNamesAt`
at every machine an execution of `c` under `env` passes through. -/
def copiesUnnamed (c : C) (env : Env) (fuel : Nat := 40) : Bool :=
  (machinesOf c env fuel).all (copyNamesAt c)

/-- The premises that read no view, where a script has no site. -/
def localPremisesHold (c : C) (env : Env) (fuel : Nat := 40) : Bool :=
  (machinesOf c env fuel).all fun m => rowsStayLocalAt c env m && handlesCountedAt m

/-- The place a constant path of the root's activation stands for: a binding,
a part of one, or a part of the first shared object's state. -/
def rootPlace : Path' → Option Place
  | ["S", i] => i.toNat?.map fun k => ⟨.state ([], 0), [k]⟩
  | [n] => some (v ([], 0) n)
  | [n, i] => i.toNat?.map (at' ([], 0) n)
  | _ => none

/-- One site, at the root's first, whose members' views are `views`, and
whose places stand for the root's (`rootPlace`). -/
def oneSite (views : List (Member Path')) : Sites :=
  { view := fun o n => if o.isEmpty && n == 0 then .run views else .run [],
    place := fun _ _ _ q => rootPlace q }

/-! ## The accurate scripts -/

/-- Each member's own part of `A`. -/
def ownParts : List (Member Path') := [{ accesses := [wr ["A", "0"]] }, { accesses := [wr ["A", "1"]] }]

#guard premisesHold pathJudges (oneSite ownParts) localWrite {}
#guard premisesHold pathJudges (oneSite ownParts) localWrite takeAll

#guard premisesHold pathJudges (oneSite reductionViews) reduction {}
#guard premisesHold pathJudges (oneSite reductionViews) reduction takeAll

#guard premisesHold pathJudges (oneSite [{ accesses := [] }, { accesses := [wr ["A", "1"]] }]) stuckMember {}
#guard premisesHold pathJudges (oneSite [{ accesses := [] }, { accesses := [wr ["A", "1"]] }]) stuckMember
  takeAll

#guard premisesHold pathJudges (oneSite ownParts) twoHosts memberOrder
#guard premisesHold pathJudges (oneSite ownParts) twoHosts { memberOrder with overlap := fun _ _ => true }

/-- The views of `hostAccumulate`: each member accumulates `C` and writes its
own part of `A`. -/
def hostAccumulateViews : List (Member Path') :=
  [{ accesses := accumulatorView.accesses ++ [wr ["A", "0"]] },
   { accesses := accumulatorView.accesses ++ [wr ["A", "1"]] }]

#guard premisesHold (pathJudges (identities := ["add"])) (oneSite hostAccumulateViews) hostAccumulate
  hostsInOrder
#guard premisesHold (pathJudges (identities := ["add"])) (oneSite hostAccumulateViews) hostAccumulate
  { hostsInOrder with overlap := fun _ _ => true }

/-- A member that accumulates `C` through `tens`. -/
def tensView : Member Path' :=
  { accesses := [{ use := .cellRead 0 true, place := some ["C"] },
                 { use := .opWrite 0 "tens" true true, place := some ["C"] }] }

/-- The two sites of `nestedAccumulation`: the root's, and the one its first
member's origin reaches, each accumulating `C`. -/
def nestedSites : Sites :=
  { view := fun o n => if (o.isEmpty || o == [0]) && n == 0 then .run [tensView, tensView] else .run [],
    place := fun _ _ _ q => rootPlace q }

#guard premisesHold pathJudges nestedSites nestedAccumulation {}
#guard premisesHold pathJudges nestedSites nestedAccumulation takeAll

-- The scripts that accumulate name no member's copy. The nested one lists its
-- cell by the source's name at both sites; `copyListed`
-- (`ConcurrencyCounterexamples.lean`) lists the copy instead.
#guard copiesUnnamed reduction {}
#guard copiesUnnamed reduction takeAll
#guard copiesUnnamed hostAccumulate hostsInOrder
#guard copiesUnnamed hostAccumulate { hostsInOrder with overlap := fun _ _ => true }
#guard copiesUnnamed nestedAccumulation {}
#guard copiesUnnamed nestedAccumulation takeAll

#guard premisesHold pathJudges (oneSite [{ accesses := [wr ["S", "0"]] }, { accesses := [wr ["S", "1"]] }])
  siteInStatement {}
#guard premisesHold pathJudges (oneSite [{ accesses := [wr ["S", "0"]] }, { accesses := [wr ["S", "1"]] }])
  siteInStatement takeAll

-- Statements, guards, a start with a binding and a close that gives a state.
#guard localPremisesHold consumer {}
#guard localPremisesHold (guardOnWord true) {}
#guard localPremisesHold closeInStatement {}
#guard localPremisesHold bindingJoin {}

/-- Orders of `twoHosts`'s effects that name each one, the end of the
execution's among them [EXEC-7]: in member order, and with the second
member's first. -/
def memberOrderCovered : Env :=
  { inputs := { hostOutcome := outcomes, hostOrder := [[0], [1], []], firstEnd := [[]] } }
def secondFirstCovered : Env :=
  { inputs := { hostOutcome := outcomes, hostOrder := [[1], [0], []], firstEnd := [[]] } }

-- `OrdersCover` holds of the finals of `twoHosts` taken under each, and not
-- under `memberOrder`, which names the two members' host effects and not the
-- end of the execution, itself a host effect.
#guard (explore twoHosts { memberOrderCovered with overlap := fun _ _ => true } 80
    (Machine.start twoHosts)).map
  (fun ms => !ms.isEmpty && ms.all (Probe.Determinism.covers memberOrderCovered)) == some true
#guard (explore twoHosts { secondFirstCovered with overlap := fun _ _ => true } 80
    (Machine.start twoHosts)).map
  (fun ms => !ms.isEmpty && ms.all (Probe.Determinism.covers secondFirstCovered)) == some true
#guard (explore twoHosts { memberOrder with overlap := fun _ _ => true } 80 (Machine.start twoHosts)).map
    (fun ms => ms.all fun m => !Probe.Determinism.covers memberOrder m) == some true

/-! ## The laws of the fixtures' lawful row -/

/-- The values of type `u8` in the fixtures: integer codes of eight bits,
unsigned. -/
def u8Values (x : Owned) : Prop := ∃ n, x = u8 n

/-- `addCodes` is lawful at `u8`, with identity 0, as `CellsLawfulIn` asks of
a cell it accumulates. It is not lawful over every value (`addCodes` keeps
its first operand when the other is no code), which is why the laws are
stated at a type. -/
theorem addCodesLawful : (AccRow.mk addCodes (u8 0)).Lawful u8Values := by
  refine ⟨⟨0, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rintro a b ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨p + q, rfl⟩
  · rintro a b c ⟨p, rfl⟩ ⟨q, rfl⟩ ⟨s, rfl⟩
    show u8 (p + q + s) = u8 (p + (q + s))
    rw [Int.add_assoc]
  · rintro a b ⟨p, rfl⟩ ⟨q, rfl⟩
    show u8 (p + q) = u8 (q + p)
    rw [Int.add_comm]
  · rintro a ⟨p, rfl⟩
    show u8 (0 + p) = u8 p
    rw [Int.zero_add]

end Probe.ConcurrencyPremises
