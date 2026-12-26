import Whitefoot.HandlePremiseForms
import Fixtures.CleanupTransfer
import Fixtures.EntryArguments

/-!
# The premises on handles, against the conclusions they are for

`HandlesNotMade`, `CreationsListHandles`, `ViewsTellHandles` and
`LaunchValuesCovered` (`Whitefoot/HandlePremises.lean`) on scripts. The
accepted scripts meet all four at the views and places at which
`choiceHoldsB` holds of them, and the three conclusions of `HandlesFaithful`
with them. Each other script fails one premise, and the conclusion that
premise is for.
-/

namespace Probe.HandlePremises

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples
  Probe.ConcurrencyLemmas Probe.CleanupTransfer

variable {C P Q : Type} [Code C P] [BEq P]

/-- Whether `ok` holds at every machine every execution under `env`, and of
every one that overlaps nothing, passes; `false` when one takes more than 60
steps. -/
def everyMachine (c : C) (env : Env) (ok : Env → Machine P → Bool) : Bool :=
  [env, env.inOrder].all fun e =>
    let levels := Probe.Determinism.levels c e 61 [Machine.start c]
    (levels.getLast?.getD []).isEmpty && levels.all fun ms => ms.all (ok e)

def notMadeB (c : C) (env : Env) : Bool := everyMachine c env (handlesNotMadeAt c)

def creationsB (c : C) (env : Env) : Bool := everyMachine c env fun _ => creationsListAt c

def viewsTellB (J : Judges Q) (S : SitesOf Q) (c : C) (env : Env) : Bool :=
  everyMachine c env fun e m => (stepsFrom c e m).all fun (_, m') => viewsTellAt J S m m'

def launchesB (J : Judges Q) (S : SitesOf Q) (c : C) (env : Env) : Bool :=
  everyMachine c env fun e => launchCoveredAt c e J S

def frozenB (c : C) (env : Env) : Bool := everyMachine c env fun _ => frozenHoldsNoSharedAt

def cleanupB (c : C) (env : Env) : Bool := everyMachine c env fun _ => cleanupOwnedAt

def membersB (c : C) (env : Env) : Bool :=
  everyMachine c env fun e m => (stepsFrom c e m).all fun (s, m') => membersEndNoOutsideSharedAt m m' s

/-- The four premises and `ChoiceFaithful`'s, at the same views and places,
with the three conclusions. -/
def accepted (J : Judges Q) (S : SitesOf Q) (c : C) (env : Env) : Bool :=
  notMadeB c env && creationsB c env && viewsTellB J S c env && launchesB J S c env &&
    choiceHoldsB J S c env && frozenB c env && cleanupB c env && membersB c env

/-! ## Accepted -/

#guard accepted pathJudges (oneSite readsShared) sharesInside (sharedEnds [[2], [0], [1]])
#guard accepted pathJudges (oneSite readsShared) sharesInside (sharedEnds [[2], [1], [0]])
#guard accepted pathJudges (oneSite noAccess) besideFlat (endsBy [] [[0], [2], [1]])
#guard accepted pathJudges (oneSite noAccess) besideNested (endsBy [[0], [2], [1]] [[0], [1]])

/-- A site inside the first member of another: the inner member `[0, 0]` takes
a further handle from the outermost frame's binding and ends it, as the
second outer member `[1]` does with one of its own. -/
def nestedShares : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 7) (v a "s") (0, 1)),
    fun a => .finish (.overlap [((1, 0), [("r", .ref (v a "s"))]), ((2, 0), [("r", .ref (v a "s"))])] [] (0, 2)),
    fun a => .finish (.scopeExit [] [(v a "s", Owned.handles)] (0, 3)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "r") fun r => .finish (.overlap [((3, 0), [("r", r)]), ((4, 0), [])] [] (1, 1)),
    fun _ => .finish (.ret []) ],
  sharesAndEnds 2 fun _ => .finish (.ret []),
  sharesAndEnds 3 fun _ => .finish (.ret []),
  [ fun _ => .finish (.ret []) ] ]⟩

/-- The outer site reads `s` in both members, the inner one in its first. -/
def nestedSites : Sites :=
  { view := fun o n =>
      if n == 0 && o.isEmpty then .run readsShared
      else if n == 0 && o == [0] then .run [{ accesses := [rd ["s"]] }, { accesses := [] }]
      else .run [],
    place := fun _ _ _ q => rootPlace q }

#guard accepted pathJudges nestedSites nestedShares (endsBy [] [[1], [0, 0], []])
#guard accepted pathJudges nestedSites nestedShares (endsBy [] [[0, 0], [1], []])

/-- A context returns the handle it was given, and the binding of its
statement receives it at the join. -/
def returnsHandle : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "s") (0, 1)),
    fun a => .consume (v a "s") fun h => .finish (.start (1, 0) [("h", h)] (some (v a "got")) (0, 2)),
    fun a => .finish (.joinOne (v a "got") (0, 3)),
    fun a => .finish (.scopeExit [] [(v a "got", Owned.handles)] (0, 4)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .consume (v a "h") fun h =>
      match h with
      | .owned x => .finish (.ret [x])
      | _ => .outside "not a value" ] ]⟩

#guard accepted pathJudges (oneSite noAccess) returnsHandle (endsBy [] [[]])
-- Between the return and the join the store holds no handle of the object:
-- the context's result does.
#guard (machinesOf returnsHandle (endsBy [] [[]])).any fun m =>
  (storeHandles m.store).isEmpty && handlesHeld m inner == 1

/-! ## A row that copies a handle (`HandlesNotMade`) -/

/-- The second row writes the handle `s` holds to `t` as well, so the release
of `s` ends the object while `t` names it. -/
def copiesHandle : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "s") (0, 1)),
    fun a => .read (v a "s") fun h => .write (v a "t") h (.finish (.goto (0, 2))),
    fun a => .finish (.scopeExit [] [(v a "s", Owned.handles)] (0, 3)),
    fun _ => .finish (.goto (0, 4)),
    fun a => .read (v a "missing") fun _ => .finish (.ret [(statusOwned 0)]) ] ]⟩

def copyEnds : Env := endsBy [] [[]]

#guard !notMadeB copiesHandle copyEnds && creationsB copiesHandle copyEnds
#guard !cleanupB copiesHandle copyEnds

/-! ## Creations (`CreationsListHandles`) -/

/-- An object of kind `kind` made with the handle of a shared or a frozen one,
its walk `walk`, and its one handle released. -/
def wraps (kind : ObjKind) (walk : Owned → List ObjId) : Script := ⟨[
  [ fun a => .finish (.create kind Owned.handles (u8 7) (v a "p") (0, 1)),
    fun a => .consume (v a "p") fun h =>
      match h with
      | .owned x => .finish (.create .frozen walk x (v a "o") (0, 2))
      | _ => .outside "not a value",
    fun a => .finish (.scopeExit [] [(v a "o", Owned.handles)] (0, 3)),
    fun _ => .finish (.ret [(statusOwned 0)]) ] ]⟩

def wrapEnds : Env := endsBy [[]] [[]]

#guard accepted pathJudges (oneSite noAccess) (wraps .frozen Owned.handles) wrapEnds
-- A frozen object made with a handle of a shared one.
#guard !creationsB (wraps .shared Owned.handles) wrapEnds && notMadeB (wraps .shared Owned.handles) wrapEnds
#guard !frozenB (wraps .shared Owned.handles) wrapEnds
-- A walk that leaves the value's handle out.
#guard !creationsB (wraps .frozen fun _ => []) wrapEnds && notMadeB (wraps .frozen fun _ => []) wrapEnds
#guard !cleanupB (wraps .frozen fun _ => []) wrapEnds

/-! ## The objects an entry receives (`CreationsListHandles.start`) -/

/-- The objects of `wraps` before the entry runs, which receives the handle of
the outer one. -/
def heldBefore (kind : ObjKind) (walk : Owned → List ObjId) : EntryStart :=
  { args := [("o", .owned (.handle outer))]
    objects := [⟨kind, 1, u8 7, Owned.handles⟩, ⟨.frozen, 1, .handle inner, walk⟩] }

/-- The entry releases the handle it receives. -/
def releasesReceived : Script := ⟨[
  [ fun a => .finish (.scopeExit [] [(v a "o", Owned.handles)] (0, 1)),
    fun _ => .finish (.ret [(statusOwned 0)]) ] ]⟩

def received : Started Script :=
  ⟨releasesReceived, heldBefore .frozen Owned.handles, OwnFixture.EntryArguments.formed_of_check (by decide +kernel)⟩

def receivedOfShared : Started Script :=
  ⟨releasesReceived, heldBefore .shared Owned.handles, OwnFixture.EntryArguments.formed_of_check (by decide +kernel)⟩

def receivedShort : Started Script :=
  ⟨releasesReceived, heldBefore .frozen fun _ => [], OwnFixture.EntryArguments.formed_of_check (by decide +kernel)⟩

#guard accepted pathJudges (oneSite noAccess) received wrapEnds
-- The frozen object holds a handle of a shared one.
#guard !creationsB receivedOfShared wrapEnds && notMadeB receivedOfShared wrapEnds
#guard !frozenB receivedOfShared wrapEnds
-- Its walk leaves the handle out.
#guard !creationsB receivedShort wrapEnds && notMadeB receivedShort wrapEnds
#guard !cleanupB receivedShort wrapEnds

/-! ## Views (`ViewsTellHandles`) -/

/-- The first member moves the root's one handle of a shared object out of the
binding `s` through a reference, and releases it. -/
def movesOutside : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 7) (v a "s") (0, 1)),
    fun a => .finish (.overlap [((1, 0), [("r", .ref (v a "s"))]), ((2, 0), [])] [] (0, 2)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .consume p fun h => .write (v a "t") h (.finish (.goto (1, 1)))
      | _ => .outside "not a reference",
    fun a => .finish (.scopeExit [] [(v a "t", Owned.handles)] (1, 2)),
    fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.ret []) ] ]⟩

/-- The first member's view with one write, resolved to `s` or not. -/
def movesView (p : Option Path') : Sites :=
  oneSite [{ accesses := [{ use := .write, place := p }] }, { accesses := [] }]

/-- Judges whose `holdsHandle` is true of `s` and of a place not resolved. -/
def tellingJudges : Judges Path' :=
  { pathJudges with holdsHandle := fun p => p == some ["s"] || p == none }

def movesEnds : Env := endsBy [] [[0]]

#guard [some ["s"], none].all fun p =>
  !viewsTellB pathJudges (movesView p) movesOutside movesEnds &&
    choiceHoldsB pathJudges (movesView p) movesOutside movesEnds && notMadeB movesOutside movesEnds &&
    creationsB movesOutside movesEnds && launchesB pathJudges (movesView p) movesOutside movesEnds
#guard !membersB movesOutside movesEnds
-- Judges that tell the handle meet the premise, and refuse the site.
#guard [some ["s"], none].all fun p =>
  viewsTellB tellingJudges (movesView p) movesOutside movesEnds &&
    !((movesView p).view [] 0).permits tellingJudges

/-! ## Launches (`LaunchValuesCovered`) -/

#guard !launchesB pathJudges (oneSite noAccess) nestedStuck stuckEnv && !membersB nestedStuck stuckEnv
#guard !launchesB pathJudges (oneSite noAccess) closesSee closesEnv && !membersB closesSee closesEnv
#guard !launchesB pathJudges releaseSites lateRelease releaseCovered && !membersB lateRelease releaseCovered

/-- The members of `nestedStuck`, each with the consumption of the handle the
launching row gives it. -/
def givenViews : Sites :=
  oneSite [{ accesses := [wr ["o"]] }, { accesses := [wr ["o2"]] }]

/-- Judges whose `holdsHandle` is true of the two bindings and of a place not
resolved. -/
def givenJudges : Judges Path' :=
  { pathJudges with holdsHandle := fun p => p == some ["o"] || p == some ["o2"] || p == none }

-- The views that name the handles meet the premise, and refuse the site.
#guard launchesB givenJudges givenViews nestedStuck stuckEnv && !(givenViews.view [] 0).permits givenJudges

end Probe.HandlePremises
