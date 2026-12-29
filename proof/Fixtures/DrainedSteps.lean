import Whitefoot.CleanupTransfers
import Fixtures.DrainedStepsForms

/-!
# Cleanup that moves between strands, decided on scripts

`Whitefoot/CleanupTransfers.lean` states how steps and drained steps answer
each other, and `Whitefoot/Concurrency.lean` the two premises on handles of
shared objects. Each has a form in `Fixtures/DrainedStepsForms.lean` or in
`Whitefoot/PremiseForms.lean`, and `#guard`s run it at every state that has not ended of every execution of a
script with every order open, one state of each class of `Machine.Alike`. A
script whose clauses are read meets `CleanupPremises`. The section on what the
exchange needs shows the form false under a comparison that sees who cleaned up,
where the last end of a shared object's handles exchanges, where a claim
exchanges with a read of another part of its word, and of a script with a race.
-/

namespace Probe.DrainedSteps

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples
  Probe.ConcurrencyLemmas Probe.CleanupTransfer

variable {C P Q : Type} [Code C P] [BEq P]

/-! ## The clauses hold

Each script with members takes its site. -/

#guard cleanupTransfersHold flatRelease takeAll
#guard cleanupTransfersHold nestedRelease takeAll
#guard cleanupTransfersHold hostAfter takeAll
#guard cleanupTransfersHold besideFlat takeAll
#guard cleanupTransfersHold besideNested takeAll
#guard cleanupTransfersHold cutBeforeFirst takeAll
#guard cleanupTransfersHold cutBeforeJoin takeAll
#guard cleanupTransfersHold cutInCleanup takeAll
#guard cleanupTransfersHold cutBeside takeAll
#guard cleanupTransfersHold sharesInside takeAll
#guard cleanupTransfersHold sharesInsideStuck takeAll
#guard cleanupTransfersHold sharesBesideStatement takeAll
#guard cleanupTransfersHold sharedFirst takeAll
-- Two shared objects one of which holds the other: their cleanup stays with
-- its strand, and two ends exchange unless one is the last.
#guard cleanupTransfersHold nestedStuck takeAll
#guard cleanupTransfersHold closesSee takeAll
#guard cleanupTransfersHold frozenLastHandle {}
#guard cleanupTransfersHold closeDuringStatement {}
#guard cleanupTransfersHold twoHandlesInOne {}
#guard cleanupTransfersHold twoClaims {}
#guard cleanupTransfersHold (guardOnWord true) {}
#guard cleanupTransfersHold lateRelease takeAll
#guard cleanupTransfersHold lateBesideState takeAll
-- The other scripts of `ConcurrencyLemmas.lean`, most without an object.
#guard cleanupTransfersHold localWrite takeAll
#guard cleanupTransfersHold reduction takeAll
#guard cleanupTransfersHold nestedAccumulation takeAll
#guard cleanupTransfersHold siteInStatement takeAll
#guard cleanupTransfersHold stuckMember takeAll
#guard cleanupTransfersHold twoHosts { secondFirstCovered with overlap := fun _ _ => true }
#guard cleanupTransfersHold hostAccumulate accumulateCovered
#guard cleanupTransfersHold hostBetween betweenCovered
#guard cleanupTransfersHold consumer {}
#guard cleanupTransfersHold closeInStatement {}
#guard cleanupTransfersHold bindingJoin {}

-- The clauses are read of ends that `StepLabel.Independent` keeps in order:
-- of a frozen object's, and of a shared object's that are not the last.
#guard [flatRelease, nestedRelease, besideFlat, besideNested, sharesInside, sharesBesideStatement].all fun c =>
  exchangesBeyondIndependent bothEnd c takeAll

/-! ## The premises on shared handles -/

#guard premisesOf (oneSite noAccess) flatRelease
#guard premisesOf (oneSite noAccess) nestedRelease
#guard premisesOf (oneSite noAccess) hostAfter
#guard premisesOf (oneSite noAccess) besideFlat
#guard premisesOf (oneSite noAccess) besideNested
#guard premisesOf (oneSite noAccess) sharedFirst
#guard premisesOf contextSite cutBeforeFirst
#guard premisesOf contextSite cutBeforeJoin
#guard premisesOf contextSite cutInCleanup
#guard premisesOf contextSite cutBeside
#guard premisesOf (oneSite readsShared) sharesInside
#guard premisesOf (oneSite readsShared) sharesInsideStuck
#guard premisesOf (oneSite readsShared) sharesBesideStatement
#guard (pathJudges).runPermits readsShared
#guard premisesOf (oneSite ownParts) localWrite
#guard premisesOf (oneSite reductionViews) reduction
#guard premisesOf (oneSite [{ accesses := [] }, { accesses := [wr ["A", "1"]] }]) stuckMember
-- The scripts whose members make host calls, under the outcomes their
-- premises are read at.
#guard membersEndNoShared twoHosts { secondFirstCovered with overlap := fun _ _ => true }
#guard membersEndNoShared hostBetween betweenCovered
#guard membersEndNoShared hostAccumulate accumulateCovered

-- A member that is handed a handle of a shared object is excluded: the
-- permission refuses its site once the release of such a handle is an access
-- of the member (`lateRelease`'s second member ends the last handle, so its
-- cleanup writes the state). Nothing else of the premises excludes `closesSee`.
-- A member of `nestedStuck` is stuck, which `ChoiceFaithful` excludes too.
#guard [closesSee, nestedStuck].all fun c =>
  viewsHold pathJudges (oneSite noAccess) c takeAll && (openStates c takeAll).all frozenHoldsNoSharedAt
#guard [closesSee, nestedStuck, lateRelease].all fun c => !membersEndNoShared c takeAll

/-- A member that releases what the reference it is handed reaches, a binding
of the root that holds a handle of a shared object. -/
def endsThrough : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 7) (v a "s") (0, 1)),
    fun a => .finish (.overlap [((1, 0), [("r", .ref (v a "s"))]), ((2, 0), [])] [] (0, 2)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .finish (.scopeExit [] [(p, Owned.handles)] (1, 1))
      | _ => .outside "not a reference",
    fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.ret []) ] ]⟩

-- The second clause: the member's own bindings hold no such handle, and its
-- release consumes a place outside its storage that does.
#guard !membersEndNoShared endsThrough takeAll

/-- A frozen object holds the one handle of a shared object. -/
def frozenHoldsShared : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 7) (v a "s") (0, 1)),
    fun a => .consume (v a "s") fun h =>
      match h with
      | .owned x => .finish (.create .frozen Owned.handles x (v a "o") (0, 2))
      | _ => .outside "not a value",
    fun _ => .finish (.ret [(statusOwned 0)]) ] ]⟩

#guard !(openStates frozenHoldsShared {}).all frozenHoldsNoSharedAt

/-! ## What the exchange needs -/

-- Under `Machine.Alike` the two orders of two ends differ: the cleanup's
-- events are the other strand's.
#guard !exchangeOver (mayExchangeB true) alikeB flatRelease
#guard !exchangeOver (mayExchangeB true) alikeB nestedRelease
-- An end that is a shared object's last does not exchange with another: a
-- close that is the last receives the state, and one that is not does not.
#guard exchangeOver (mayExchangeB true) alikeButCleanupB closesSee
#guard !exchangeOver (mayExchangeB false) alikeButCleanupB closesSee
#guard !exchangeOver (mayExchangeB false) alikeButCleanupB closeDuringStatement {}
-- A read of a frozen root that nothing orders before the release: the last
-- end and the read are independent, and the read is not defined after the
-- drain. The script fails two premises, that of races and that a read of a
-- frozen root follows one of a live handle (`RowsStayLocalIn`), so it does not
-- show which of the two the exchange needs.
#guard (openStates racyRead {}).any fun m => races m.trace
#guard (openStates racyRead {}).any fun m => !rowsStayLocalAt racyRead (Env.unordered {}) m
#guard !exchangeOver (mayExchangeB true) alikeButCleanupB racyRead {}

/-- The root releases the last handle of a shared object, whose walk names no
object, and then that of a frozen one, which holds no handle but whose walk
names the first object, a frozen one that context `[0]` has the handle of. -/
def buriedCleanup : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 5) (v a "g") (0, 1)),
    fun a => .consume (v a "g") fun h => .finish (.start (1, 0) [("g", h)] none (0, 2)),
    fun a => .finish (.create .shared (fun _ => [([9], 9)]) (u8 8) (v a "s") (0, 3)),
    fun a => .finish (.create .frozen (fun _ => [inner]) (u8 7) (v a "f") (0, 4)),
    fun a => .consume (v a "s") fun h => .consume (v a "f") fun k =>
      match h, k with
      | .owned x, .owned y =>
        .write (v a "x") (.owned (Owned.agg false 0 (.full x (.full y .nil)))) (.finish (.goto (0, 5)))
      | _, _ => .outside "not values",
    fun a => .finish (.scopeExit [] [(v a "x", Owned.handles)] (0, 6)),
    fun _ => .finish (.join (0, 7)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "g") (handleOf fun o => .finish (.share o (v a "g2") (1, 1))),
    fun a => .finish (.scopeExit [] [(v a "g", Owned.handles), (v a "g2", Owned.handles)] (1, 2)),
    fun _ => .finish (.ret []) ] ]⟩

-- The shared object's release is not defined, so the frozen one's cleanup is
-- never the root's next step and no premise on that step speaks of it. The
-- drain does it, ends the context's handle, and the context's share is no step
-- of the drained machine. `CleanupOwned` excludes the script.
#guard cleanupPremisesAtHeadB buriedCleanup {}
#guard (openStates buriedCleanup {}).any fun m =>
  m.ended.isNone && !projectsAt Machine.drain buriedCleanup (Env.unordered {}) m
#guard !(openStates buriedCleanup {}).all cleanupOwnedAt

/-- The root's guard reads one part of a word of two parts, and context `[0]`,
which has a handle of it too, claims the other. -/
def claimsOtherPart : Script := ⟨[
  [ fun a => .finish (.create .word Owned.handles (pair 0 0) (v a "w") (0, 1)),
    fun a => .finish (.create .shared Owned.handles (u8 0) (v a "s") (0, 2)),
    fun a => .read (v a "w") (handleOf fun o => .finish (.share o (v a "w2") (0, 3))),
    fun a => .consume (v a "w2") fun h => .finish (.start (1, 0) [("w", h)] none (0, 4)),
    fun a => .read (v a "s") (handleOf fun o => .read (v a "w") (handleOf fun w =>
      .finish (.atomicBegin o { words := [⟨.word w, [1]⟩], test := fun _ => .result true } (0, 5)))),
    fun _ => .finish (.atomicEnd (0, 6)),
    fun _ => .finish (.join (0, 7)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "w") (handleOf fun o =>
      .claim ⟨.word o, [0]⟩ (claimWith 1) fun _ => .finish (.goto (1, 1))),
    fun a => .finish (.scopeExit [] [(v a "w", Owned.handles)] (1, 2)),
    fun _ => .finish (.ret []) ] ]⟩

-- The two places do not overlap, but the guard's read records the word's count
-- of claims, which the claim raises.
#guard cleanupTransfersHold claimsOtherPart {}
#guard !exchangeOver (placesMayExchangeB true) alikeButCleanupB claimsOtherPart {}

/-- Not a drain: the owed cleanup is taken off the queues and never done. -/
def forgets (m : Machine Pt) : Machine Pt :=
  { m with strands := m.strands.map fun st =>
      { st with pending := st.pending.filter fun p => !m.cleanupEntry p } }

-- With it the first three clauses fail, and the fourth form tells it from the
-- drained machine.
#guard (openStates flatRelease takeAll).any fun m =>
  m.ended.isNone && !expandsAt forgets flatRelease takeAll.unordered m
#guard (openStates flatRelease takeAll).any fun m =>
  m.ended.isNone && !finishesAt forgets flatRelease takeAll.unordered m
#guard (openStates flatRelease takeAll).any fun m =>
  m.ended.isNone && !projectsAt forgets flatRelease takeAll.unordered m
#guard (openStates flatRelease takeAll).any fun m =>
  m.ended.isNone && !drainedRespectsAt flatRelease takeAll.unordered m.drain (forgets m)

/-! ## The serial order of a taken site's members -/

#guard [flatRelease, nestedRelease, hostAfter, besideFlat, besideNested, cutBeforeFirst, cutBeforeJoin,
  cutInCleanup, cutBeside, sharesInside, sharesInsideStuck, sharesBesideStatement, sharedFirst, localWrite,
  reduction, nestedAccumulation, siteInStatement, stuckMember].all fun c => serialByExchanges (mayExchangeB true) c
#guard serialByExchanges (mayExchangeB true) twoHosts { secondFirstCovered with overlap := fun _ _ => true }
#guard serialByExchanges (mayExchangeB true) hostBetween betweenCovered
#guard serialByExchanges (mayExchangeB true) hostAccumulate accumulateCovered
-- The scripts `MembersEndNoOutsideShared` excludes: the second member's end
-- comes before the first's, which is the last. No exchange brings those back.
#guard [closesSee, nestedStuck].all fun c => !serialByExchanges (mayExchangeB true) c

-- Independent steps alone do not give the serial order of two members that
-- end handles of one object. The ends' exchanges give it, but not where the
-- members take further handles of it beside a close or a statement.
#guard [flatRelease, nestedRelease, sharesInside].all fun c => !serialByExchanges onlyIndependent c
#guard [flatRelease, nestedRelease, besideFlat].all fun c => serialByExchanges onlyEnds c
#guard [sharesInside, sharesBesideStatement].all fun c => !serialByExchanges onlyEnds c

/-! ## A drained machine no execution reaches -/

/-- Context `[0]` ended the last handles of both objects and owes the shared
one's cleanup before the frozen one's. -/
def sharedStandsFirst (m : Machine Pt) : Bool :=
  (m.strand? [0]).any fun st =>
    match st.pending with
    | [.endOfLife o _, .endOfLife o' _] => o == inner && o' == outer
    | _ => false

-- Draining does the frozen object's cleanup and leaves the shared one's,
-- which no execution does with that strand's steps, and the clauses hold
-- there (`cleanupTransfersHold`).
#guard
  let all := openStates sharedFirst takeAll
  let ms := all.filter sharedStandsFirst
  !ms.isEmpty && ms.all fun m =>
    let d := { m.drain with strands := m.drain.strands.map Strand.untimed }
    all.all fun n => !alikeB d { n with strands := n.strands.map Strand.untimed }

/-! ## Machines whose lists name a strand or a root twice

`Machine.AlikeButCleanup` compares a strand and a root by their first entries,
so a machine no step makes, with a further entry behind the first, is
equivalent to a drained one. The steps see that entry: an atomic statement's
point asks every strand in the list whether it holds the object, and the end
of an activation names every binding in the store's list. So
`DrainedStepsRespect` and `CleanupExpands` speak of machines that list no name
twice (`Machine.Distinct`). -/

/-- `d` with a further entry for context `[0]`, behind its own, that holds
the root context's first object. -/
def hiddenHolder (d : Machine Pt) : Machine Pt :=
  { d with strands := d.strands ++ [{ id := [0], frames := [], holding := [([], 0)] }] }

/-- `d` with each entry of the store listed twice. -/
def rootsTwice (d : Machine Pt) : Machine Pt :=
  { d with store := { d.store with roots := d.store.roots ++ d.store.roots } }

/-- `CleanupExpands` at `m`, for the drained steps from a machine `d`
equivalent to its drained form. -/
def expandsFrom (c : Script) (u : Env) (m d : Machine Pt) : Bool :=
  (drainedSteps c u d).all fun (l, d') =>
    let m₁ := cleanedBy c u l.source.concerns 60 m
    match steppedFrom Machine.drain c u m₁ l.source with
    | some (l', d'') => drainedLabelAlikeB l' l && alikeButCleanupB d'' d'
    | none => false

-- The script meets the premises. Where the root is about to take effect, its
-- step is defined at the drained machine and not at the equivalent one.
#guard cleanupPremisesB closeDuringStatement {}
#guard (openStates closeDuringStatement {}).any fun m =>
  let d := m.drain
  m.ended.isNone && (d.strand? [0]).isSome && alikeButCleanupB d (hiddenHolder d) &&
    distinctB d && !distinctB (hiddenHolder d) &&
    !drainedRespectsAt closeDuringStatement (Env.unordered {}) d (hiddenHolder d)
-- A join from the equivalent machine names the bindings of the context's
-- activation twice, which no step of the execution does.
#guard (openStates closeDuringStatement {}).any fun m =>
  let d := m.drain
  m.ended.isNone && alikeButCleanupB d (rootsTwice d) && distinctB d && !distinctB (rootsTwice d) &&
    expandsFrom closeDuringStatement (Env.unordered {}) m d &&
    !expandsFrom closeDuringStatement (Env.unordered {}) m (rootsTwice d)

end Probe.DrainedSteps
