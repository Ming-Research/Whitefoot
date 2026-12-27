import Whitefoot.Concurrency
import Whitefoot.WalkChoice
import Whitefoot.WalkTests

/-!
# Forms that decide part L12's premises at one machine

Each premise of part L12's statements that `Concurrency.lean` states of the
machines an execution passes through has a form here that decides it at one
machine, over any code and views over any place type (`SitesOf`):
`coveredInB` (`CoveredIn`), `siteChecks` and `sitesAtChoice` (the clauses of
`SitesFaithfulIn` at one machine), `rowsStayLocalAt` (`RowsStayLocalIn`),
`handlesCountedAt` (`HandlesCountedIn`), `frozenHoldsNoSharedAt`
(`FrozenHoldsNoShared`), `membersEndNoOutsideSharedAt`
(`MembersEndNoOutsideShared`), `cleanupOwnedAt` (`CleanupOwned`), `cellsHoldAt` and `noCellsAt` (the
part of `CellsLawfulIn` a machine decides), `copyNamesAt` (`CopyNamesApart`),
`soloLocations` (`SoloRow`), `membersReturnedB` (`MembersReturned`),
`resourcesB` (`MemberResources`), `firstFrameChecks` (`FirstFrameTailsIn`) and
`ordersWithin` (`OrdersCover`).
`PremiseFormsProof.lean` proves each sound: a form that is true at a machine
gives its proposition there.

A form decides its proposition exactly where a finite check can, and
otherwise is a stronger check, which its doc names: `siteChecks` fails a loop
or certified view that lists a cell, since the place a loop's iteration
stands for at every iteration is no finite check; `noCellsAt` asks that no
site lists a cell, since a cell's laws at its type are not decided by a
machine; `ordersWithin` asks that there is no object, and `resourcesB` that
no root holds a handle.

`premisesAt` gathers the forms the per-machine premises take, with the test
`walk_safe_choice` reads (`checkedAt`) and three that let a walk under one
environment speak of every environment that chooses alike at one key: only
the root strand reads the choice, at that key (`rootChoosesAt`); no strand
reads an input (`readsNoInput`); and every machine either has its members
done or has a step no order blocks (`doneOrInnerStepB`). `PremiseWalk.lean`
carries a walk whose test at each machine is `premisesAt` to every machine an
execution under such an environment reaches.

The fixtures `Fixtures/ConcurrencyPremises.lean`, `ConcurrencyLemmas.lean`
and the files on them run these forms on hand-written codes, and
`Fixtures/OverlapCaseTrees.lean` on the first case of automatic overlap.
Nothing here formalizes a sentence of the specification: these are forms of
part L12's premises, for part L14's first case of automatic overlap.
-/

namespace Kernel

variable {C P Q : Type} [Code C P]

/-! ## The sites a form reads -/

/-- A code's sites as the forms read them: the view of each site, by the
origin that reaches it and that origin's count of sites, and the one concrete
place each place of a member's view stands for. -/
structure SitesOf (Q : Type) where
  view : StrandId → Nat → SiteView Q
  place : StrandId → Nat → Nat → Q → Option Place

/-- Which concrete place each place of a view stands for, as `Denotes`
reads it: the one `place` gives. The forms read no position words, so what
they decide covered is covered by a place. -/
def SitesOf.denotes (S : SitesOf Q) : Denotes Q := fun o n =>
  { place := fun k q x => S.place o n k q = some x, words := fun _ _ _ => False, found := fun _ _ _ _ => False }

/-! ## The effect cover -/

/-- The view's path covers the given concrete place, or is unresolved. -/
def pathCoversB (S : SitesOf Q) (k : MemberKey) (u : FootAccess Q) (p : Place) : Bool :=
  match u.place with
  | none => true
  | some q => (S.place k.origin k.site k.index q).any (·.covers p)

/-- `AccessCovered` decided where the view's places have no words
(`SitesOf.denotes`): the access is of the member's own storage, or no member
of its site owns the root and the member's view has a non-private access
whose place covers it, a write for a write. -/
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
  m.members.all fun (y, k) => !k.taken || memberCoveredB S m y k

/-! ## The sites -/

/-- The members of a view as the judgment reads its cells: a run's
statements, or a loop's one iteration (`SiteView.acc`). -/
def SiteView.footMembers : SiteView Q → List (Member Q)
  | .run ms => ms
  | .loop it => [it]
  | .certified l => [l.iteration]

/-- The cells the uses of a view's members name; the view accumulates no
other (`SiteView.acc_none`). -/
def SiteView.cellsNamed (sv : SiteView Q) : List Nat :=
  sv.footMembers.flatMap fun x => x.accesses.filterMap (·.use.cell?)

/-- Whether each use of cell `i` in member `k`'s view stands for one of the
cell's places: it has a place, and the place it stands for, if any, is one. -/
def memberCellPlaced (S : SitesOf Q) (o : StrandId) (n k : Nat) (mem : Member Q) (i : Nat)
    (cell : CellPlaces) : Bool :=
  mem.accesses.all fun u =>
    u.use.cell? != some i ||
      (match u.place with
       | some q =>
         match S.place o n k q with
         | some x => cell.isPart x
         | none => true
       | none => false)

/-- The row checks of `SitesFaithfulIn` at one machine, at the site of each
strand that runs a row there: (1) the view fits the launch (`fits`); (2) the
code lists exactly the cells the view accumulates: the view accumulates each
cell the code lists, and no cell a use of the view names beyond them; (3)
each listed cell's family is of the kind the view accumulates it by, and each
use of it by a run's member stands for a place the cell stands for, a loop's
iteration standing for one at each of its iterations, which no finite check
decides, so a loop or certified view that lists a cell fails; and (4) at each
waiting step, every member the strand executes for has a view that may
wait. -/
def siteChecks (fits : StrandId → Nat → SiteView Q → Nat → Bool)
    (J : Judges Q) (S : SitesOf Q) (c : C) (m : Machine P) : Bool :=
  m.strands.all fun st =>
    match st.mode, st.pending, st.frames with
    | .run, [], f :: _ =>
      match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
      | .ok _ _ ctl =>
        (match ctl with
         | .overlap members cells _ =>
           fits f.origin (m.counts f.origin).sites (S.view f.origin (m.counts f.origin).sites)
               members.length &&
             (List.range cells.length).all
               (fun i => ((S.view f.origin (m.counts f.origin).sites).acc J i).isSome) &&
             (S.view f.origin (m.counts f.origin).sites).cellsNamed.all
               (fun i => decide (i < cells.length) ||
                 ((S.view f.origin (m.counts f.origin).sites).acc J i).isNone) &&
             (List.range cells.length).all fun i =>
               match cells[i]? with
               | some cl =>
                 (match (S.view f.origin (m.counts f.origin).sites).acc J i, cl.family with
                  | some (.op _), .op _ _ => true
                  | some (.mark _), .mark _ => true
                  | _, _ => false) &&
                   (match S.view f.origin (m.counts f.origin).sites with
                    | .run ms => (List.range ms.length).all fun k =>
                        memberCellPlaced S f.origin (m.counts f.origin).sites k
                          (ms.getD k { accesses := [] }) i cl.places
                    | _ => false)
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

-- spec PAR-1 dc35131b6545d3cd
/-- The row check of `FirstFrameTailsIn` at one machine: a strand whose
running frame is the first frame of a member, the frame of its activation
`(y, 0)`, makes a self-tail transfer only where that member's view has a row
that leaves it [PAR-1]. A strand whose frame is no member's first is not asked
for its row. -/
def firstFrameChecks (S : SitesOf Q) (c : C) (m : Machine P) : Bool :=
  m.strands.all fun st =>
    match st.mode, st.pending, st.frames with
    | .run, [], f :: _ =>
      !(m.members.any fun (y, _) => f.act == (y, 0)) ||
        (match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
         | .ok _ _ ctl =>
           !ctl.isTail || m.members.all fun (y, k) =>
             f.act != (y, 0) || ((S.view k.origin k.site).member k.index).leaves
         | .stuck _ => true)
    | _, _, _ => true

/-! ## The places a step names -/

/-- Whether place `p` is one a frame of activation `act` may name, its
references read in `stores` (`LocalTo`): a binding's place of the
activation, one under a member's copy, or one under a place that what a
binding of the activation holds selects. -/
def localB (stores : List Store) (act : ActId) (redirect : List (CellPlaces × Place)) (p : Place) : Bool :=
  match p.root with
  | .binding a _ =>
    a == act || redirect.any (fun x => x.2.covers p) ||
      stores.any fun s => s.roots.any fun (r, _) =>
        match r with
        | .binding a' _ => a' == act && (s.root? r).any fun h => h.places.any (·.covers p)
        | _ => false
  | _ => true

/-- Whether a frozen value's or a word's place is reached through a handle
read before it (`seen`) and its object lives (`HandleSource`). -/
def handleSourceB (m : Machine P) (seen : List ObjId) (p : Place) : Bool :=
  match p.root with
  | .frozen o | .word o => seen.contains o && m.liveRoot o p.root
  | _ => true

/-- Whether a read of a place with root `r` is one a handle may be selected
by: of a binding, a frozen value or the state of an object the strand holds
(`holding`). -/
def readSourceB (holding : List ObjId) : Root → Bool
  | .binding _ _ | .frozen _ => true
  | .state o => holding.contains o
  | _ => false

/-- The handles a read gives its strand: those its place holds, for a read
the source `ReadIn` names, with no claim and no update mark, of a source
`readSourceB` admits; none for any other access. -/
def readFound (m : Machine P) (holding : List ObjId) (a : Access) : List ObjId :=
  if readSourceB holding a.place.root && a == { kind := .read, place := a.place } then
    ((m.store.get? a.place).map Held.handleList).getD []
  else []

/-- Accumulate handles read from local sources in order. A frozen field
can supply another handle only after its own handle has been read. The row
or guard also checks locality of each binding (`HandleSources`). -/
def readHandles? (m : Machine P) (holding : List ObjId) :
    List Access → List ObjId → Option (List ObjId)
  | [], seen => some seen
  | a :: rest, seen =>
    if handleSourceB m seen a.place then readHandles? m holding rest (readFound m holding a ++ seen) else none

/-- The frame's selections in the store before the row (`RowSources`). -/
def rowSourcesB (env : Env) (m : Machine P) (st : Strand P) (f : Frame P)
    (evs : List RowEvent) (ctl : Control P) : Bool :=
  ctl.receivesValue env m f.origin && evs.all (RowEvent.validOrigin f.act) &&
    ((readHandles? m st.reach.holding (RowEvent.accesses evs) []).any fun seen =>
      ctl.guardWords.all (handleSourceB m seen) &&
        match ctl with
        | .share o _ _ => seen.contains o
        | .atomicBegin o h _ => (h.held o).all fun i => seen.contains i && m.liveRoot i (.state i)
        | _ => true) &&
    (RowEvent.places evs ++ ctl.places ++
      ctl.passes.flatMap (Held.sources m.store (ctl.argumentReads m f evs))).all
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
        match evalTest (h.held o) (h.test (seen.map (·.1))) m.store [] with
        | .ok (_, reads) =>
            ((stepBy c env m st.id).isNone || (readHandles? m (h.held o) reads []).isSome) &&
            reads.all fun r => localB [m.store] f.act st.reach.redirect r.place
        | .error _ => true
      else match h.words[seen.length]? with
        | some p => !st.pending.isEmpty || (stepBy c env m st.id).isNone ||
            m.guardWordSource f.act p
        | none => true
    | _, _, _ => rowLocalB c env m st

/-! ## Handles and cells -/

/-- `HandlesCountedIn` at one machine. -/
def handlesCountedAt (m : Machine P) : Bool :=
  m.objects.all fun (o, ob) => !ob.live || ob.handles == handlesHeld m o

/-- `FrozenHoldsNoShared` at one machine. -/
def frozenHoldsNoSharedAt (m : Machine P) : Bool :=
  m.store.roots.all fun (r, h) =>
    match r with
    | .frozen _ | .word _ => !m.holdsShared h
    | _ => true

/-- `MembersEndNoOutsideShared` at one step, of source `s` from `m₀` to
`m₁`. -/
def membersEndNoOutsideSharedAt (m₀ m₁ : Machine P) (s : StepSource) : Bool :=
  (m₁.members.all fun (y, k) =>
    !k.taken || decide ((y, k) ∈ m₀.members) || m₁.store.roots.all fun (r, h) =>
      match r with
      | .binding a _ => a != (y, 0) || !m₁.holdsShared h
      | _ => true) &&
  m₀.members.all fun (y, k) =>
    !k.taken || !y.isPrefixOf (m₀.originOf s.concerns) ||
      (m₁.trace.toList.drop m₀.trace.size).all fun e =>
        match e.kind with
        | .access a => !a.writes || ownRootB y a.place.root || !(m₀.store.get? a.place).any m₀.holdsShared
        | _ => true

/-- `StoredHandlesLive` decided. -/
def storedHandlesLiveB (m : Machine P) : Bool :=
  m.store.roots.all fun h => h.2.handleList.all fun o => (m.obj? o).any Obj.live

/-- What `MemberResources` says of the step a strand owes next, decided where
the walk of a release lists the value's handles in their own order. -/
def pendingOwnedB (m : Machine P) (st : Strand P) : Bool :=
  match st.pending with
  | .release p walk :: _ =>
    (match m.store.get? p with
     | some (.owned v) => walk v == v.handles
     | _ => true) &&
    m.objects.all fun (o, ob) =>
      ob.live || p.root != ob.kind.root o || (m.store.root? p.root).isSome
  | .endOfLife o r :: _ =>
    r.isNone && (m.obj? o).any fun ob =>
      ob.live && ob.handles == 0 && (m.walk? o).isSome && (m.store.root? (ob.kind.root o)).isSome
  | _ => true

/-- `CleanupOwned.objects` of object `o` with record `ob`, decided as
`pendingOwnedB` decides a walk. -/
def objectOwnedB (m : Machine P) (o : ObjId) (ob : Obj) : Bool :=
  decide (ob.kind = .shared) || !ob.live ||
    match m.walk? o, m.store.root? (ob.kind.root o) with
    | some walk, some (.owned v) => walk v == v.handles
    | _, _ => false

/-- `CleanupOwned` at one machine. -/
def cleanupOwnedAt (m : Machine P) : Bool :=
  storedHandlesLiveB m && (m.objects.all fun (o, ob) => objectOwnedB m o ob) &&
    m.strands.all fun st => st.pending.all fun x =>
      !m.cleanupEntry x || pendingOwnedB m { st with pending := [x] }

/-- The part of `CellsLawfulIn` that names no law: at each strand's site,
each cell of an operation that is one place holds a value as the strand
reaches it. -/
def cellsHoldAt (c : C) (m : Machine P) : Bool :=
  m.strands.all fun st =>
    match st.mode, st.pending, st.frames with
    | .run, [], f :: _ =>
      match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
      | .ok s' _ (.overlap _ cells _) =>
        cells.all fun cl => cl.elements.isSome ||
          match cl.family, s'.get? (st.reached cl.cell) with
          | .op _ _, some (.owned _) => true
          | .op _ _, _ => false
          | .mark _, _ => true
      | _ => true
    | _, _, _ => true

/-- No site a running strand reaches lists a cell: a stronger check than
`CellsLawfulIn`, whose laws of a cell's family at its type no machine
decides. -/
def noCellsAt (c : C) (m : Machine P) : Bool :=
  m.strands.all fun st =>
    match st.mode, st.pending, st.frames with
    | .run, [], f :: _ =>
      match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
      | .ok _ _ (.overlap _ cells _) => cells.isEmpty
      | _ => true
    | _, _, _ => true

/-! ## A member run alone -/

/-- Whether strand `y`'s next step at `m` is not defined. -/
def stuckB (c : C) (env : Env) (m : Machine P) (y : StrandId) : Bool :=
  match stepStrand c env m y with
  | .stop (.stuck _) => true
  | _ => false

/-- Each running strand's row whose execution is defined is defined alike
with its operands checked against the copies' names (`CopyNamesApart`): the
checked row, when defined, is the row's own execution
(`execRow_of_checkCopyNames`). -/
def copyNamesAt (c : C) (m : Machine P) : Bool :=
  m.strands.all fun st =>
    match st.mode, st.pending, st.frames with
    | .run, [], f :: _ =>
      match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
      | .stuck _ => true
      | .ok _ _ _ =>
        match execRow st.reach (Code.rowAt c f.point f.act).checkCopyNames m.store [] with
        | .ok _ _ _ => true
        | .stuck _ => false
    | _, _, _ => true

/-- The isolated row and its original operands. Checking the names
preserves every operation on a valid path and stops on a copy name. -/
def soloLocations (c : C) (env : Env) (m : Machine P) (st : Strand P) : Bool :=
  match st.mode, st.pending, st.frames with
  | .run, [], f :: _ =>
    match execRow st.reach (Code.rowAt c f.point f.act).checkCopyNames m.store [] with
    | .ok _ evs ctl =>
      let accesses := RowEvent.accesses evs
      !ctl.waits && rowSourcesB env m st f evs ctl &&
        (accesses.all fun a => match a.place.root with
          | .word _ => m.privateWord st.id a.place.root
          | .state o => st.reach.holding.contains o
          | _ => true) &&
        match ctl with
        | .atomicEnd _ => false
        | _ => true
    | .stuck _ => false
  | _, _, _ => true

/-- Every strand but the root's passes `soloLocations`: a stronger check
than `SoloRow` of a member, which a member's strand needs at each machine of
its run alone. -/
def soloRowsAt (c : C) (env : Env) (m : Machine P) : Bool :=
  m.strands.all fun st => st.id.isEmpty || soloLocations c env m st

/-! ## Finals, resources and orders -/

/-- Whether every member a machine reached has returned (`MembersReturned`). -/
def membersReturnedB (m : Machine P) : Bool :=
  m.strands.all fun st => st.frames.all fun f => m.members.all fun (y, _) => !y.isPrefixOf f.origin

/-- Whether some strand has a step, with every order open, whose effects
are all inner: no order blocks it (`stepBy_some_of_inner`). -/
def innerStepB (c : C) (env : Env) (m : Machine P) : Bool :=
  m.strands.any fun st =>
    match stepStrand c env m st.id with
    | .next _ effs => effs.all (· == .inner)
    | _ => false

/-- No strand is still joining a member of a taken site
(`Machine.Settled`). -/
def sitesJoinedB (m : Machine P) : Bool :=
  m.strands.all fun st => m.members.all fun (y, k) => !k.taken || !st.mode.joins y

/-- Every taken member has completed and is joined, every member has
returned and no strand owes a step, or some strand has a step no order blocks, so that the machine is final under
no environment whose trusted base reports no exhaustion. -/
def doneOrInnerStepB (c : C) (env : Env) (m : Machine P) : Bool :=
  (membersCompleteTest m && membersReturnedB m && sitesJoinedB m && m.strands.all (·.pending.isEmpty)) ||
    innerStepB c env m

/-- No root holds a handle, and what each strand owes next is its own
(`pendingOwnedB`): a stronger check than `MemberResources` of every strand. -/
def resourcesB (m : Machine P) : Bool :=
  m.store.roots.all (·.2.handleList.isEmpty) && m.strands.all (pendingOwnedB m)

/-- The machine took at most `shared` shared effects, `host` host effects
and `ends` ends, and has no object: orders of those lengths cover it
(`OrdersCover`), a stronger check where it has an object. -/
def ordersWithin (shared host ends : Nat) (m : Machine P) : Bool :=
  decide (m.shared ≤ shared) && decide (m.hostDone ≤ host) && decide (m.ends ≤ ends) && m.objects.isEmpty

/-! ## The machines a walk stands for -/

/-- Only the root strand reads the implementation's choice, and at `k`:
each strand that runs a row ending with an overlap site is the root and
reaches the site at the key `k` (`SitesFaithfulIn` reads the choice there),
and no member of a site is the root. -/
def rootChoosesAt (c : C) (k : StrandId × Nat) (m : Machine P) : Bool :=
  (m.strands.all fun st =>
    match st.mode, st.pending, st.frames with
    | .run, [], f :: _ =>
      match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
      | .ok _ _ (.overlap _ _ _) => st.id.isEmpty && decide ((f.origin, (m.counts f.origin).sites) = k)
      | _ => true
    | _, _, _ => true) &&
    m.members.all fun x => !x.1.isEmpty

/-- No strand reads an input of the execution, whatever its state: none
waits for a host outcome, and no row at a strand's running frame ends with
a host call completing at once or an input. -/
def readsNoInput (c : C) (m : Machine P) : Bool :=
  m.strands.all fun st =>
    (match st.mode with
     | .host .. => false
     | _ => true) && !rowReadsInputs c m st

/-- The per-machine forms that read the walk's environment and the views, before
the check of members' first frames, which stands apart from them
(`firstFrameChecks`). -/
def premisesAtBase (c : C) (J : Judges Q) (S : SitesOf Q) (e₀ : Env) (k : StrandId × Nat)
    (m : Machine P) : Bool :=
  checkedAt c e₀ k m && rootChoosesAt c k m && readsNoInput c m && sitesAtChoice e₀ J S c m &&
    rowsStayLocalAt c e₀.unordered m && handlesCountedAt m && noCellsAt c m && coveredInB S m &&
    copyNamesAt c m && soloRowsAt c e₀.unordered m && doneOrInnerStepB c e₀.unordered m && resourcesB m

/-- Every per-machine form at one machine, for a walk under the environment
`e₀` with every order open that reads the choice only at the key `k`. -/
def premisesAt (c : C) (J : Judges Q) (S : SitesOf Q) (e₀ : Env) (k : StrandId × Nat)
    (m : Machine P) : Bool :=
  premisesAtBase c J S e₀ k m && firstFrameChecks S c m

end Kernel
