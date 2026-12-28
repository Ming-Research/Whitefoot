import Fixtures.OwnershipStuckRows
import Fixtures.StopSites

/-!
# Every reason of chapter 7's stops a strand (#1878)

For each reason `stopTable` gives chapter 7 there is a code whose run from
the start stops with exactly it, at a site `stopSites` lists for it, except
for the three only a hand-written machine can meet
(`MachineStopsExcluded`): their machines owe an end of life the machine never
owes. So no reason is excluded because nothing gives it. The last part runs
the accepted cases and finds that every row they take attempts its node's
accesses (`attempts_of_realized`).
-/

namespace OwnStops

open Kernel OwnFixture OwnStuck

/-- A code given by the row at each of its points, for an activation. -/
structure Script where
  rows : List (ActId → Row Nat)

instance : Code Script Nat where
  entry _ := 0
  rowAt c p act := (c.rows.getD p fun _ => .outside "no row") act

/-- The reason and the site the first stuck strand stops with. -/
def stuckIn {C P : Type} [Code C P] (c : C) (m : Machine P) : Option (String × StopSite) :=
  m.strands.findSome? fun st =>
    match stepStrand c ({} : Env) m st.id with
    | .stop (.stuck why) => (siteAt c m st.id).map (why, ·)
    | _ => none

/-- The reason and site a code's run from the start stops with. -/
def runStop {C P : Type} [Code C P] (c : C) : Nat → Machine P → Option (String × StopSite)
  | 0, _ => none
  | n + 1, m => stuckIn c m <|> (pick c ({} : Env) m).bind (runStop c n)

def stop {C P : Type} [Code C P] (c : C) : Option (String × StopSite) := runStop c 60 (Machine.start c)

/-! ## The codes -/

/-- The root activation's binding, and the first object it creates. -/
def b (x : String) : Place := Place.binding ([], 0) x
def o : ObjId := ([], 0)
def state (path : List Nat := []) : Place := ⟨.state o, path⟩

/-- A row that ends with a control and does nothing before. -/
def does (c : Control Nat) : ActId → Row Nat := fun _ => .finish c

/-- A row that writes one binding of its activation. -/
def writes (x : String) (v : Owned) (c : Control Nat) : ActId → Row Nat :=
  fun act => .write (Place.binding act x) (.owned v) (.finish c)

/-- Create the object, its state one field, with its handle in `x`. -/
def creates (next : Nat) : ActId → Row Nat := does (.create .shared Owned.handles (strct [u 1]) (b "x") next)

/-- Release the bindings, in order. -/
def releases (xs : List String) (next : Nat) : ActId → Row Nat :=
  does (.scopeExit [] (xs.map fun x => (b x, Owned.handles)) next)

/-- A second binding with the object's handle, which no share counted. -/
def forges (next : Nat) : ActId → Row Nat := writes "y" (.handle o) (.goto next)

/-- Close both bindings' handles inside an atomic statement on the object.
The creation and the statement count two handles, so the second close ends
the last, and the object's state goes to `dest`. -/
def closesInside (inside : ActId → Row Nat) (dest : Place) : Script :=
  ⟨[creates 1, forges 2, does (.atomicBegin o {} 3), inside, does (.close (b "x") (b "z") 5),
    does (.close (b "y") dest 6), releases [] 6]⟩

/-- The reasons of the steps after a row, each with the code that gives it. -/
def scripts : List (String × StopSite × Script) :=
  [("a share of an object every handle of which has ended", .share,
      ⟨[creates 1, releases ["x"] 2, does (.share o (b "y") 3)]⟩),
   ("a share of no object", .share, ⟨[does (.share o (b "y") 1)]⟩),
   ("the end of a handle of no object", .release, ⟨[writes "x" (.handle o) (.goto 1), releases ["x"] 2, releases [] 2]⟩),
   ("the end of a handle of an object that has none", .release,
      ⟨[creates 1, forges 2, releases ["x", "y"] 3, releases [] 3]⟩),
   ("a close whose place does not admit the state's write", .close,
      ⟨[creates 1, does (.close (b "x") ⟨.constant "k", []⟩ 2)]⟩),
   ("a close of a place that holds no handle", .close,
      ⟨[writes "x" (u 1) (.goto 1), does (.close (b "x") (b "y") 2)]⟩),
   ("a close whose place does not exist", .endOfLife,
      ⟨[creates 1, does (.close (b "x") ((b "y").below [0]) 2), releases [] 2]⟩),
   ("a close whose place names no part", .endOfLife, closesInside (does (.goto 4)) (state [0])),
   ("the end of life of an object whose root holds no value", .endOfLife,
      closesInside (fun _ => .consume state fun _ => .finish (.goto 4)) (b "z")),
   (whyReturnReleaseWork, .ret,
      ⟨[does (.call 1 [] [] 2), writes "x" (boxed (u 1)) (.ret [])]⟩),
   (whyResultReleaseWork, .ret, ⟨[does (.call 1 [] [] 2), does (.ret [boxed (u 1)])]⟩),
   ("a release of a place whose root does not admit its consumption", .scopeExit,
      ⟨[does (.scopeExit [] [(⟨.constant "k", []⟩, Owned.handles)] 1)]⟩),
   ("a release of a place whose root does not admit its consumption", .tail,
      ⟨[does (.tail 1 [] [(⟨.constant "k", []⟩, Owned.handles)])]⟩),
   ("a release of a place that holds no value", .release, ⟨[releases ["x"] 1, releases [] 1]⟩),
   (whyTailRelease, .tailDrop, ⟨[writes "x" (boxed (u 1)) (.tail 1 [] []), releases [] 1]⟩)]

/-- The reasons of rows and guards, each with the lowered program that gives
it (`OwnershipStuckRows.lean`). -/
def lowerings : List (String × StopSite × Lowered) :=
  [(noRead, .row, readsMissing), (noConsumption, .row, consumesMissing),
   (whyReturnRef, .row, returnsReference), (whyWriteUndefined, .row, storesReference),
   ("a claim of a place that names no part", .row, claimsField),
   ("a claim of a place that does not exist, holds no value or does not admit it", .row, claimsFresh),
   ("a guard reads a place that does not exist, holds no value or does not admit it", .guard,
      guardReading "missing")]

/-- A machine whose root strand owes the object's end of life. -/
def owesEnd (objects : List (ObjId × Obj)) : Machine Nat :=
  { objects, strands := [{ id := [], frames := [], pending := [.endOfLife o none] }] }

/-- The reasons no execution meets, each with a machine that does. -/
def machines : List (String × StopSite × Machine Nat) :=
  [("the end of life of no object", .endOfLife, owesEnd []),
   ("a second end of life of an object", .endOfLife,
      owesEnd [(o, { kind := .shared, handles := 0, live := false })]),
   ("the end of life of an object whose creation gave no walk", .endOfLife,
      owesEnd [(o, { kind := .shared, handles := 0 })])]

/-- The entries whose stop is not the one expected, with the stop. -/
def misfits {A : Type} (stopOf : A → Option (String × StopSite)) (es : List (String × StopSite × A)) :
    List (String × Option String) :=
  es.filterMap fun (why, site, a) =>
    if stopOf a == some (why, site) then none else some (why, (stopOf a).map (·.1))

#eval expectEq "stops of scripts" (misfits stop scripts) []
#eval expectEq "stops of lowered programs" (misfits stop lowerings) []
#eval expectEq "stops of machines" (misfits (stuckIn (⟨[]⟩ : Script)) machines) []

-- A code expected to stop with another reason is found.
#eval expectEq "another reason expected"
  (misfits stop [("a share of an object every handle of which has ended", StopSite.share,
    (⟨[does (.share o (b "y") 1)]⟩ : Script))])
  [("a share of an object every handle of which has ended", some "a share of no object")]

/-- Every stop above, by reason and site. -/
def met : List (String × StopSite) :=
  scripts.map (fun e => (e.1, e.2.1)) ++ lowerings.map (fun e => (e.1, e.2.1)) ++ machines.map fun e => (e.1, e.2.1)

-- They are chapter 7's twenty-four reasons, each at a site the table lists, one
-- of them at two.
#guard StopSitesTest.difference StopSitesTest.owned (met.map (.exact ·.1)) == []
#guard (met.map (·.1)).eraseDups.length == 24 && met.length == 25
#guard met.all fun (why, site) => stopSites.any fun e => e.why == why && e.site == site

/-! ## The rows of the accepted cases attempt their nodes' accesses -/

/-- The points of a run at which a frame's row does not attempt its node's
accesses, under the numbers the run gave the captured symbols. -/
def unattempted (L : Lowered) : Nat → Machine Pt → Vals → List Pt
  | 0, _, _ => []
  | n + 1, m, vals =>
    if m.ended.isSome then [] else
    let now := stepVals L m vals
    let here := m.strands.filterMap fun st =>
      if attemptsAt L { m with strands := [st] } fun act => valOf now act then none
      else st.frames.head?.map (·.point)
    here ++ ((pick L ({} : Env) m).map fun m' => unattempted L n m' now).getD []

def unattemptedRuns : List String :=
  acceptedRuns.filterMap fun (n, c, _) =>
    let bad := unattempted c.low 400 (Machine.start c.low) []
    if bad.isEmpty then none else some s!"{n}: {bad.take 4}"

#eval expectNone "accepted cases with a row that attempts another access" unattemptedRuns
#eval expectEq "a row that attempts another access" (unattempted readsMissing 1 (Machine.start readsMissing) [])
  [(0, 0)]

end OwnStops
