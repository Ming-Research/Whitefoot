import Fixtures.Concurrency
import Fixtures.Determinism

/-!
# The premises of part L12's statements, decided on any code

`Whitefoot/Concurrency.lean` states each premise another part gives of the
execution at hand: of its trace, or of a machine it passes through and the
step it takes there. Each has a form here that decides it on one machine:
`coveredInB` (`CoveredIn`), `sitesFaithfulAt` (`SitesFaithfulIn`),
`rowsStayLocalAt` (`RowsStayLocalIn`), `handlesCountedAt` (`HandlesCountedIn`)
and `cellsHoldAt`, the part of `CellsLawfulIn` that names no law. The laws of
a row are shown by a theorem, `addCodesLawful`, for the fixtures' lawful row.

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

/-- A code's sites as the judgment reads them: the view of each site, by
the origin that reaches it and that origin's count of sites, and the one
concrete place each place of a member's view stands for (`Denotes`). -/
structure SitesOf (Q : Type) where
  view : StrandId → Nat → SiteView Q
  place : StrandId → Nat → Nat → Q → Option Place

/-- The scripts' sites, whose views name constant paths. -/
abbrev Sites := SitesOf Path'

/-- The view's path covers the given concrete place, or is unresolved. -/
def pathCoversB (S : SitesOf Q) (k : MemberKey) (u : FootAccess Q) (p : Place) : Bool :=
  match u.place with
  | none => true
  | some q => (S.place k.origin k.site k.index q).any (·.covers p)

/-- Both the execution and the solo checks use this form of `AccessCovered`. -/
def accessCoveredB (S : SitesOf Q) (m : Machine P) (y : StrandId) (k : MemberKey) (a : Access) : Bool :=
  ownRootB y a.place.root ||
    (m.members.all fun (z, l) =>
      !(l.origin == k.origin && l.site == k.site) || !ownRootB z a.place.root) &&
    ((S.view k.origin k.site).member k.index).accesses.any fun u =>
      !u.own && (!a.writes || u.use.writes) && pathCoversB S k u a.place

/-- Check each program access at its trace index, including when the same
access occurs more than once. Only the machine release follows an end of life. -/
def memberCoveredB (S : SitesOf Q) (m : Machine P) (y : StrandId) (k : MemberKey) : Bool :=
  m.trace.toList.zipIdx.all fun (e, i) =>
    match e.kind with
    | .access a => !y.isPrefixOf e.origin || accessCoveredB S m y k a || m.objectReleaseAt i
    | _ => true

/-- `CoveredIn` decided over the events of one machine. -/
def coveredInB (S : SitesOf Q) (m : Machine P) : Bool :=
  m.members.all fun (y, k) => memberCoveredB S m y k

/-- The row checks of `SitesFaithfulIn` at one machine: at each strand's site, (1) the code
lists the cells the view accumulates, with families of the same kind, each at
the place the view's uses of it stand for; and (2) at each waiting step, every
member the strand executes for has a view that may wait. Members are tried by
their place below 8, more than any script has. -/
def siteChecks (fits : StrandId → Nat → SiteView Q → Nat → Bool)
    (J : Judges Q) (S : SitesOf Q) (c : C) (m : Machine P) : Bool :=
  m.strands.all fun st =>
    match st.mode, st.pending, st.frames with
    | .run, [], f :: _ =>
      match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
      | .ok _ _ ctl =>
        let n := (m.counts f.origin).sites
        let sv := S.view f.origin n
        (match ctl with
         | .overlap members cells _ =>
           fits f.origin n sv members.length &&
             (List.range (cells.length + 4)).all
               (fun i => (sv.acc J i).isSome == decide (i < cells.length)) &&
             (List.range cells.length).all fun i =>
               match cells[i]? with
               | some cl =>
                 (match sv.acc J i, cl.family with
                  | some (.op _), .op _ _ => true
                  | some (.mark _), .mark _ => true
                  | _, _ => false) &&
                   (List.range 8).all fun k =>
                     (sv.member k).accesses.all fun u =>
                       u.use.cell? != some i ||
                         (match u.place with
                          | some q =>
                            match S.place f.origin n k q with
                            | some x => x == cl.cell
                            | none => true
                          | none => false)
               | none => true
         | _ => true) &&
          (!ctl.waits || m.members.all fun (y, k) =>
            !y.isPrefixOf f.origin || ((S.view k.origin k.site).member k.index).mayWait)
      | .stuck _ => true
    | _, _, _ => true

/-- Check actual launches, external word effects and confinement of
locally created cells at this prefix. -/
def sitesAtChoice (env : Env) (J : Judges Q) (S : SitesOf Q) (c : C) (m : Machine P) : Bool :=
  siteChecks (fun o n sv count => sv.fitsLaunch (env.overlap o n) count) J S c m &&
    wordCallsIn J S.view m

/-- A site considered for overlap, including the partner condition. -/
def sitesFaithfulAt (J : Judges Q) (S : SitesOf Q) (c : C) (m : Machine P) : Bool :=
  sitesAtChoice takeAll J S c m

/-- Whether place `p` is one a frame of activation `act` may name, its
references read in `stores` (`LocalTo`). -/
def localB (stores : List Store) (act : ActId) (redirect : List (Place × Place)) (p : Place) : Bool :=
  match p.root with
  | .binding a _ =>
    a == act || redirect.any (fun x => x.2.covers p) ||
      stores.any fun s => s.roots.any fun (r, h) =>
        (match r with
         | .binding a' _ => a' == act
         | _ => false) && h.places.any (·.covers p)
  | _ => true

def handleSourceB (m : Machine P) (seen : List ObjId) (p : Place) : Bool :=
  match p.root with
  | .frozen o | .word o => seen.contains o && m.liveRoot o p.root
  | _ => true

/-- Accumulate handles read from local sources in order. A frozen field
can supply another handle only after its own handle has been read. The
row or guard also checks locality of each binding (`HandleSources`). -/
def readHandles? (m : Machine P) (holding : List ObjId) :
    List Access → List ObjId → Option (List ObjId)
  | [], seen => some seen
  | a :: rest, seen =>
    let source : Bool := match a.place.root with
      | .binding _ _ | .frozen _ => true
      | .state o => holding.contains o
      | _ => false
    let found :=
      if source && a.kind == .read && !a.claim then
        ((m.store.get? a.place).map Held.handleList).getD []
      else []
    if handleSourceB m seen a.place then readHandles? m holding rest (found ++ seen) else none

/-- The frame's selections in the store before the row (`RowSources`). -/
def rowSourcesB (env : Env) (m : Machine P) (st : Strand P) (f : Frame P)
    (evs : List RowEvent) (ctl : Control P) : Bool :=
  ctl.receivesValue env m f.origin && evs.all (RowEvent.validOrigin f.act) &&
    ((readHandles? m st.reach.holding (RowEvent.accesses evs) []).any fun seen =>
      ctl.guardWords.all (handleSourceB m seen) &&
        match ctl with
        | .share o _ _ => seen.contains o
        | .atomicBegin o _ _ => seen.contains o && m.liveRoot o (.state o)
        | _ => true) &&
    (RowEvent.places evs ++ ctl.places ++ ctl.passes.flatMap Held.places).all
      (localB [m.store] f.act st.reach.redirect)

/-- Locations selected by a successful row or host delivery of this strand. -/
def rowLocalB (c : C) (env : Env) (m : Machine P) (st : Strand P) : Bool :=
  match st.mode, st.pending, st.frames with
  | .host k _ writes _ none, _, _ =>
    (stepAt c env m (.host st.id)).isNone || env.inputs.hostValues st.origin k writes
  | .run, [], f :: _ =>
    match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
    | .ok _ evs ctl => (stepBy c env m st.id).isNone || rowSourcesB env m st f evs ctl
    | .stuck _ => true
  | _, _, _ => true

/-- `RowsStayLocalIn` at one machine. Check the frame of each enabled row,
the next guard word on every attempt and the reads of the guard test. -/
def rowsStayLocalAt (c : C) (env : Env) (m : Machine P) : Bool :=
  m.strands.all fun st =>
    match st.mode, st.pending, st.frames with
    | .atomic o h seen _, _, f :: _ =>
      if seen.length == h.words.length then
        match evalTest [o] (h.test (seen.map (·.1))) m.store [] with
        | .ok (_, reads) =>
            ((stepBy c env m st.id).isNone || (readHandles? m [o] reads []).isSome) &&
            reads.all fun r => localB [m.store] f.act st.reach.redirect r.place
        | .error _ => true
      else match h.words[seen.length]? with
        | some p => !st.pending.isEmpty || (stepBy c env m st.id).isNone ||
            m.guardWordSource f.act p
        | none => true
    | _, _, _ => rowLocalB c env m st

/-- `HandlesCountedIn` at one machine. -/
def handlesCountedAt (m : Machine P) : Bool :=
  m.objects.all fun (o, ob) => !ob.live || ob.handles == handlesHeld m o

/-- The part of `CellsLawfulIn` that names no law: at each strand's site,
each cell of an operation holds a value as the strand reaches it. -/
def cellsHoldAt (c : C) (m : Machine P) : Bool :=
  m.strands.all fun st =>
    match st.mode, st.pending, st.frames with
    | .run, [], f :: _ =>
      match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
      | .ok s' _ (.overlap _ cells _) =>
        cells.all fun cl =>
          match cl.family, s'.get? (st.reached cl.cell) with
          | .op _ _, some (.owned _) => true
          | .op _ _, _ => false
          | .mark _, _ => true
      | _ => true
    | _, _, _ => true

/-- Each premise of the machines an execution left, at every machine an
execution of `c` under `env` passes through, and `CoveredIn` at every final,
of which there is one at least. -/
def premisesHold (J : Judges Q) (S : SitesOf Q) (c : C) (env : Env) (fuel : Nat := 40) : Bool :=
  (machinesOf c env fuel).all (fun m =>
      sitesAtChoice env J S c m && rowsStayLocalAt c env m && handlesCountedAt m && cellsHoldAt c m) &&
    ((explore c env 80 (Machine.start c)).map fun ms => !ms.isEmpty && ms.all (coveredInB S)) == some true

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
