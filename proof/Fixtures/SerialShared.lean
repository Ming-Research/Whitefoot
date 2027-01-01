import Whitefoot.ConcurrencyProof.SerialShared
import Fixtures.SerialOwed

/-!
# The shared statements between adjacent levels, decided on scripts

`Whitefoot/ConcurrencyProof/SerialShared.lean` states what the seven parts use
of a site put back on its starter's stack. `sharedReport` walks the pairs of
machines `levelReport` walks and asks each statement at every pair and at every
serial step from it. It gives what each was asked of, so a guard also says
that a statement was not met for want of a case, or the first failure. The last
guards make one input of the member's comparisons wrong and ask for the failure.
-/

namespace Probe.SerialShared

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples
  Probe.ConcurrencyLemmas Probe.MemberSteps Probe.NestingLevels

variable {C P : Type} [Code C P] [BEq P]

deriving instance DecidableEq for Kernel.HeldShape

/-! ## Regions -/

def targetsB (b : MemberSite P) (r : Root) : Bool :=
  b.cells.any fun cl => (b.starter.reached cl.cell).root == r

def actRegionB (o : LevelSite P) (a : ActId) : Bool :=
  o.ids.any (·.isPrefixOf a.1) || o.site.cells.any fun cl =>
    match (o.site.starter.reached cl.cell).root with
    | .binding a' _ => a' == a
    | _ => false

def regionB (o : LevelSite P) : Root → Bool
  | .binding a _ => actRegionB o a
  | r => targetsB o.site r

def outsideB (o : LevelSite P) (s : StrandId) : Bool :=
  s != o.site.starter.id && !o.ids.any (·.isPrefixOf s)

/-- Whether two stores hold the same at the roots and activations admitted. -/
def storesAt (root : Root → Bool) (act : ActId → Bool) (s t : Store) : Bool :=
  ((s.roots ++ t.roots).map (·.1)).all (fun r =>
      !root r || Probe.ConcurrencyLemmas.heldSame (s.root? r) (t.root? r)) &&
    (s.acts ++ t.acts).all fun a => !act a || s.acts.contains a == t.acts.contains a

/-- `LevelSite.SameLowered` decided. -/
def sameLoweredB (o : LevelSite P) (r r' : Machine P) : Bool :=
  storesAt (regionB o) (actRegionB o) r.store r'.store &&
    strandOptSame (r.strand? o.site.starter.id) (r'.strand? o.site.starter.id)

/-- `LevelSite.SameAt` decided. -/
def sameAtB (o : LevelSite P) (n n' : Machine P) : Bool :=
  sameLoweredB o n n' && o.ids.all fun z => strandOptSame (n.strand? z) (n'.strand? z)

/-! ## The statements at a pair and a step -/

/-- What `LowerLocal` says of the rest of the machine. -/
def lowerLocalB (n : Machine P) (o : LevelSite P) : Bool :=
  (o.lower n).any fun r =>
    storesAt (!regionB o ·) (!actRegionB o ·) n.store r.store &&
      (n.strands ++ r.strands).all fun x => x.id == o.site.starter.id ||
        strandOptSame (n.strand? x.id) (r.strand? x.id)

/-- The regions of the sites `os` are apart at every root and activation of
the store. -/
def apartB (n : Machine P) (os : List (LevelSite P)) : Bool :=
  (n.store.roots.map (·.1)).all (fun r => (os.filter (regionB · r)).length ≤ 1) &&
    n.store.acts.all fun a => (os.filter (actRegionB · a)).length ≤ 1

/-- `Machine.LevelAt` decided at the stores and the strands. -/
def levelAtB (L : Nat) (m n : Machine P) (os : List (LevelSite P)) : Bool :=
  let bare := fun (x : Option (Strand P)) => x.map Strand.bare
  os.all (fun o => (o.lower n).any fun r =>
      storesAt (regionB o) (actRegionB o) r.store m.store &&
        strandOptSame (bare (m.strand? o.site.starter.id)) (bare (r.strand? o.site.starter.id))) &&
    storesAt (fun r => !os.any (regionB · r)) (fun a => !os.any (actRegionB · a)) n.store m.store &&
    (m.strands ++ n.strands).all fun x =>
      if n.levelMember L x.id then (m.strand? x.id).isNone
      else os.any (·.site.starter.id == x.id) || strandOptSame (bare (m.strand? x.id)) (bare (n.strand? x.id))

/-- What `OutsideKeepsOpen` says of a step of `n` to `n'`, but for `Open`. -/
def keepsOpenB (n n' : Machine P) (o : LevelSite P) : Bool :=
  sameAtB o n n' && (o.lower n).any fun r => (o.lower n').any (sameLoweredB o r)

/-- Whether two controls are of one kind and name the same places and values. -/
def controlSameB (a b : Control P) : Bool :=
  a.serialKind == b.serialKind && a.places == b.places && a.passes == b.passes

def sameEvents (a b : List RowEvent) : Bool := a.map RowEvent.toEvKind == b.map RowEvent.toEvKind

/-- The row a strand is to execute, from `s`. -/
def rowOf (c : C) (x : Strand P) (s : Store) : Option (Store × List RowEvent × Control P) :=
  match x.pending, x.mode, x.frames with
  | [], .run, f :: _ =>
    match execRow x.reach (Code.rowAt c f.point f.act) s [] with
    | .ok s' evs ctl => some (s', evs, ctl)
    | .stuck _ => none
  | _, _, _ => none

/-- `OutsideRow` decided for strand `x` of `n`. -/
def outsideRowB (c : C) (m n : Machine P) (os : List (LevelSite P)) (x : Strand P) : Bool :=
  match rowOf c x n.store with
  | none => true
  | some (above, evs, ctl) =>
    ((m.strand? x.id).bind fun y => rowOf c y m.store).any fun (below, evs', ctl') =>
      sameEvents evs evs' && controlSameB ctl ctl' &&
        storesAt (fun r => !os.any (regionB · r)) (fun a => !os.any (actRegionB · a)) above below &&
        os.all fun o => storesAt (regionB o) (actRegionB o) n.store above &&
          storesAt (regionB o) (actRegionB o) m.store below

/-! ### Two stores beside each other -/

/-- The paths of a value: each part, a vacant one included. -/
partial def pathsOf : Owned → List Path
  | .agg _ _ ps => [] :: ps.toList.zipIdx.flatMap fun (w, i) => under i w
  | .keyed s => [] :: (s.cells 0).flatMap fun (i, _) => under i (s.get i)
  | _ => [[]]
where
  under (i : Nat) : Option Owned → List Path
    | some w => (pathsOf w).map (i :: ·)
    | none => [[i]]

/-- The places under the roots of a store. -/
def placesOf (s : Store) : List Place :=
  s.roots.flatMap fun (r, h) => match h with
    | .owned w => (pathsOf w).map (Place.mk r)
    | _ => [⟨r, []⟩]

/-- `PlaceProjects` decided. -/
def projectsB (s : Store) (p : Place) (t : Store) (q : Place) : Bool :=
  s.placeExists p == t.placeExists q && Probe.ConcurrencyLemmas.heldSame (s.get? p) (t.get? q)

/-- `MemberSite.Beside` decided. -/
def besideB (b : MemberSite P) (z : StrandId) (base : Store) (acts : List ActId) (log : List Access)
    (freed : Option Root) (below alone : Store) : Bool :=
  let copyOf : Root → Bool
    | .binding a name => a == (z, 0) && name.startsWith copyPrefix
    | _ => false
  let own : Root → Bool
    | .binding a _ => acts.contains a
    | _ => false
  (((List.range b.cells.length).zip b.cells).all fun (i, cl) =>
      projectsB below (b.starter.reached cl.cell) alone (copyPlace (z, 0) i)) &&
    storesAt (fun r => own r && !copyOf r) acts.contains below alone &&
    below.roots.all (fun (r, _) => !copyOf r) &&
    log.all (fun x => projectsB below (b.onStack z x.place) alone x.place) &&
    (placesOf below ++ placesOf base).all (fun p => own p.root || freed == some p.root ||
      (log.any fun x => x.writes && (b.onStack z x.place).covers p) || below.observe p == base.observe p) &&
    storesAt (fun _ => false) (!acts.contains ·) below base

/-- The relation of a site put back between whole stores: `below` is what the
site put back leaves where `n` holds `above` and the run `varied` holds
`alone`, and what `m` holds at the other sites. A row's stores need not be so
related before its control. -/
def placedB (m n : Machine P) (os : List (LevelSite P)) (o : LevelSite P) (x : Strand P)
    (above alone below : Store) : Bool :=
  let others := os.filter (·.site.starter.id != o.site.starter.id)
  (o.reduced { n with store := above }).any (fun r =>
      storesAt (fun r => !others.any (regionB · r)) (fun a => !others.any (actRegionB · a))
        (({ o with varied := { o.varied with store := alone } } : LevelSite P).inPlace x r.store) below) &&
    others.all fun q => storesAt (regionB q) (actRegionB q) m.store below

/-- `MemberStands` decided: `y` is the starter's record below and `v` the
member's in the run `varied`. -/
def standsB (n : Machine P) (o : LevelSite P) (x : Strand P) (later : List (Strand P)) (y v : Strand P) : Bool :=
  let same := Probe.Determinism.listSame Probe.Determinism.frameSame
  let owed := Probe.Determinism.listSame Probe.Determinism.pendingSame
  same y.frames (x.frames ++ later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames) &&
    Probe.Determinism.modeSame y.mode x.mode && owed y.pending (x.pending.map (Pending.onStack o.site x.id)) &&
    y.reach.holding == x.reach.holding && y.reach.readOnly == x.reach.readOnly &&
    Probe.Determinism.listSame Probe.Determinism.redirectSame y.reach.redirect o.site.starter.reach.redirect &&
    same x.frames v.frames && v.completed == x.completed &&
    Probe.Determinism.listSame Probe.Determinism.redirectSame v.reach.redirect x.reach.redirect &&
    owed (x.pending.filter (Pending.programPlace n)) (v.pending.filter (Pending.programPlace o.varied)) &&
    v.pending.head?.all (Pending.programPlace o.varied)

/-- What a statement was asked of: a step above or below of a source outside an
open site, two sites open at once, or a running member's next step, a row, a
program release or a drop, or the cleanup of an object; and the site put back
after a member's whole step, a row that calls, one that returns to a caller, one
that reaches a site or another, a release, a drop or a cleanup the runs do not owe, and after which the
runs have done a cleanup that the member still owes (`ahead`). -/
inductive Asked where
  | outsideStep
  | outsideBelow
  | twoOpen
  | row
  | owed
  | cleanup
  | afterRow
  | afterCall
  | afterReturn
  | afterLaunch
  | afterRelease
  | afterDrop
  | afterCleanup
  | ahead
  deriving DecidableEq, Repr

/-- A change of what a member's step of these kinds is compared with. It shows
that a wrong one is refused. -/
structure Bend (P : Type) where
  /-- The site and the machine below that the step starts from. -/
  start : List Asked → LevelSite P → Machine P → LevelSite P × Machine P := fun _ o m => (o, m)
  /-- The store the starter's step leaves. -/
  below : List Asked → Store → Store := fun _ s => s
  /-- The run compared with the starter after a whole step, from the one beside
  the step and the one after the cleanup it does. -/
  beside : Machine P → Machine P → Machine P := fun v _ => v
  /-- The site whose relation is asked for after a whole step. -/
  after : LevelSite P → LevelSite P := id
  /-- Whether a row's stores are compared whole, as of a site put back. -/
  whole : Bool := false

/-- The accesses of the step from `u` to `v`. -/
def accessesOf (u v : Machine P) : List Access :=
  (stepEvents u v).filterMap fun e => match e.kind with
    | .access a => some a
    | _ => none

/-- The statement about the running member's next step, and whether it
holds. -/
def memberB (c : C) (bend : Bend P) (m n : Machine P) (os : List (LevelSite P)) (o : LevelSite P)
    (x y v : Strand P) : List Asked × Bool :=
  match x.pending with
  | [] =>
    match rowOf c x n.store with
    | none => ([], true)
    | some (above, _, ctl) =>
      ([.row], match rowOf c v o.varied.store, rowOf c y m.store with
        | some (alone, evs', ctl'), some (left, evs, ctl'') =>
          let below := bend.below [.row] left
          sameEvents evs (evs'.map (RowEvent.onStack o.site x.id)) && controlSameB ctl' ctl'' &&
            ctl'.serialKind == ctl.serialKind &&
              if bend.whole then placedB m n os o x above alone below
              else besideB o.site x.id m.store x.activations (RowEvent.accesses evs') none below alone
        | _, _ => false)
  | q :: _ =>
    if q.programPlace n then
      ([.owed], v.pending.head?.any (Probe.Determinism.pendingSame q) &&
        match q with
        | .release p _ =>
          let p' := o.site.onStack x.id p
          (m.cleanupObject? p').isNone &&
            Probe.ConcurrencyLemmas.heldSame (m.store.get? p') (o.varied.store.get? p) &&
            match o.varied.store.put p none, m.store.put p' none with
            | some alone, some below => besideB o.site x.id m.store x.activations
                [{ kind := .consume, place := p }] none (bend.below [.owed] below) alone
            | _, _ => false
        | .drop a =>
          storesAt (fun
            | .binding a' name => a' == a && !name.startsWith copyPrefix
            | _ => false) (· == a) o.varied.store m.store
        | .endOfLife _ _ => false)
    else
      let object := match q with
        | .endOfLife d _ => some d
        | .release p _ => n.cleanupObject? p
        | .drop _ => none
      ([.cleanup], Probe.Determinism.pendingSame (q.onStack o.site x.id) q && object.any fun d =>
        m.obj? d == n.obj? d && [Root.state d, .frozen d, .word d].all fun r =>
          !os.any (regionB · r) && Probe.ConcurrencyLemmas.heldSame (m.store.root? r) (n.store.root? r))

/-- Whether strand `z` of `u` owes a step of an object's cleanup next. -/
def owesCleanupB (u : Machine P) (z : StrandId) : Bool :=
  (u.strand? z).any fun t => t.pending.head?.any fun q => !q.programPlace u

/-- `u` after the cleanup steps strand `z` owes in its run alone. -/
def cleaned (c : C) (env : Env) (z : StrandId) : Nat → Machine P → Machine P
  | 0, u => u
  | k + 1, u => if owesCleanupB u z then ((stepBy c env.solo u z).map (cleaned c env z k)).getD u else u

/-- The kind of the site put back after a step of the member with record `x`. -/
def afterKind (c : C) (n : Machine P) (x : Strand P) : Asked :=
  match x.pending with
  | [] => match rowOf c x n.store with
    | some (_, _, .call _ _ _ _) => .afterCall
    | some (_, _, .ret _) => .afterReturn
    | some (_, _, .overlap _ _ _) => .afterLaunch
    | _ => .afterRow
  | q :: _ => if !q.programPlace n then .afterCleanup else match q with
    | .drop _ => .afterDrop
    | _ => .afterRelease

/-- `MemberLevelRebuilt` decided at the step of the member with record `x`,
which `memberB` asked about: its kinds, whether its premises hold with the runs
`MemberRunsExtend` describes, and whether its conclusion does. A step after
which the member has completed is not asked of. -/
def rebuiltB (c : C) (env : Env) (L : Nat) (bend : Bend P) (m n : Machine P) (os : List (LevelSite P))
    (o : LevelSite P) (x : Strand P) (later : List (Strand P)) (y : Strand P) :
    Option (List Asked × Bool × Bool) := do
  let n' ← stepBy c (env.below (L + 1)) n x.id
  let x' ← n'.strand? x.id
  guard (!x'.completed)
  let stay := owesCleanupB n x.id
  let ran := fun (u : Machine P) => if stay then u else (stepBy c env.solo u x.id).getD u
  let varied₁ := ran o.varied
  let actual := cleaned c env x.id 9 (ran o.actual)
  let varied := cleaned c env x.id 9 varied₁
  let kinds := afterKind c n x :: if owesCleanupB varied₁ x.id then [.ahead] else []
  let s := o.site.starter.id
  let left ← stepBy c (env.below L) m s
  let m' := { left with store := bend.below kinds left.store }
  let y' ← m'.strand? s
  let freed := match x.pending with
    | .release p _ :: _ => (n.cleanupObject? p).map fun _ => p.root
    | _ => none
  let stacked := { y with
    frames := x'.frames ++ later.flatMap Strand.frames ++ (Strand.goto o.site.starter o.site.next).frames
    pending := x'.pending.map (Pending.onStack o.site x.id)
    windows := y'.windows }
  let members := n'.members.map fun (w, k) => (w, { k with taken := k.taken && k.origin.length != L })
  let premises := !owesCleanupB actual x.id && varied.trace.toList == actual.trace.toList &&
    strandOptSame (varied.strand? x.id) (actual.strand? x.id) &&
    besideB o.site x.id m.store (x.activations ++ x'.activations) (accessesOf o.varied varied₁) freed
      m'.store (bend.beside varied₁ varied).store &&
    freed.all (fun r => !os.any (regionB · r) &&
      Probe.ConcurrencyLemmas.heldSame (m'.store.root? r) (n'.store.root? r)) &&
    strandOptSame (some y'.bare) (some stacked.bare) &&
    (m'.strands ++ m.strands).all (fun t => t.id == s || strandOptSame (m'.strand? t.id) (m.strand? t.id)) &&
    m'.members.all members.contains && members.all m'.members.contains
  let os' := os.map fun q => if q.site.starter.id == s then
    bend.after { o with actual, varied, lowerWindows := some y'.windows } else q
  let carried := (n'.strand? s).any fun upper => carriesWindowsB upper y' x'
  let conclusion := carried && positionB n' actual x' && levelAtB L m' n' os' && os'.all fun q =>
    match (q.split n').2, q.reduced n' with
    | z :: _, some r => copiesFit q.site r q.varied z.id
    | [], some _ => true
    | _, none => false
  return (kinds, premises, conclusion)

/-- The failure of a member's step of kinds `what`. -/
def memberFails (what : List Asked) : String := s!"the member's {repr what}"

/-- The failure of the site put back after a step of kinds `what`, whose
premises hold. -/
def rebuiltFails (what : List Asked) : String := s!"the site after {repr what}"

/-- What was asked at a pair, or the name of a statement that fails there. -/
def pairShared (c : C) (env : Env) (L : Nat) (bend : Bend P) (p : Pair P) : Except String (List Asked) := do
  let m := p.low
  let n := p.high
  let some os := (openChoices c env m n p.launches).find? fun os =>
      os.all (fun o => (o.lower n).isSome) && levelHoldsB L m n (n.lowered os)
    | throw "no sites"
  unless os.all (lowerLocalB n) do throw "LowerLocal"
  unless apartB n os do throw "SitesApart"
  unless levelAtB L m n os do throw "RelatedByRegion"
  let mut asked : List Asked := if os.length ≥ 2 then [.twoOpen] else []
  for (s, n') in serialFrom c (env.below (L + 1)) n do
    for o in os do
      if s != .terminate && outsideB o s.concerns then
        asked := .outsideStep :: asked
        unless keepsOpenB n n' o do throw "OutsideKeepsOpen"
  for (s, m') in serialFrom c (env.below L) m do
    if s != .terminate && os.all (outsideB · s.concerns) then
      for o in os do
        asked := .outsideBelow :: asked
        unless sameLoweredB o m m' do throw "OutsideKeepsBelow"
  if n.ended.isNone then
    for x in n.strands do
      if !x.completed && serialOk n (.strand x.id) && os.all (outsideB · x.id) then
        unless outsideRowB c m n os x do throw "OutsideRow"
    for o in os do
      match (o.split n).2, m.strand? o.site.starter.id with
      | x :: later, some y =>
        let some v := o.varied.strand? x.id | throw "no run"
        unless standsB n o x later y v do throw "MemberStands"
        let what := (memberB c bend m n os o x y v).1
        let (o', m') := bend.start what o m
        asked := what ++ asked
        unless (memberB c bend m' n os o' x y v).2 do throw (memberFails what)
        if serialOk n (.strand x.id) then
          if let some (kinds, premises, conclusion) := rebuiltB c env L bend m n os o x later y then
            asked := kinds ++ asked
            unless premises do throw (memberFails kinds)
            unless conclusion do throw (rebuiltFails kinds)
      | _, _ => pure ()
  return asked.eraseDups

/-- `pairShared` at every pair reached from `ps`. -/
def sharedPairs (c : C) (env : Env) (L : Nat) (bend : Bend P) : Nat → List (Pair P) → List Asked → Except String (List Asked)
  | 0, ps, met => if ps.isEmpty then .ok met else .error "out of fuel"
  | k + 1, ps, met => do
    if ps.isEmpty then return met
    let mut met := met
    for p in ps do
      met := (met ++ (← pairShared c env L bend p)).eraseDups
    let next := ps.flatMap fun p =>
      (serialFrom c (env.below (L + 1)) p.high).flatMap fun (s, n') => (matchStep c env L p s n').2
    let ps' := next.foldl (fun acc p =>
      if acc.any fun q => Probe.Determinism.same p.low q.low && Probe.Determinism.same p.high q.high
      then acc else acc ++ [p]) []
    sharedPairs c env L bend k ps' met

def sharedReport (c : C) (env : Env) (L : Nat) (bend : Bend P := {}) (fuel : Nat := 60) :
    Except String (List Asked) :=
  sharedPairs c env L bend fuel [{ low := Machine.start c, high := Machine.start c, launches := [] }] []

/-- Whether every shared statement holds of `c` between the levels `L + 1` and
`L`, each of `kinds` being asked. -/
def sharedHolds (c : C) (env : Env) (L : Nat) (kinds : List Asked) : Bool :=
  match sharedReport c env L with
  | .ok met => kinds.all met.contains
  | .error _ => false

-- Two open sites of one level, in two contexts.
#guard sharedHolds twoContexts takeAll 1 [.twoOpen, .outsideStep, .outsideBelow, .row]
#guard sharedHolds NestingLevels.twoSites takeAll 1 [.twoOpen, .outsideStep, .outsideBelow, .row]
-- A launch the two levels treat differently beside an open site, and one they
-- treat alike.
#guard sharedHolds siteBesideContext takeAll 1 [.outsideStep, .row]
#guard sharedHolds siteBesideContext takeAll 0 [.outsideStep, .outsideBelow, .row]
-- A member's launch, after which the site is put back, a cell without its value, a mark, an operation, and the
-- state of a held object.
#guard sharedHolds launchWhileTaken takeAll 0 [.row, .afterLaunch]
#guard sharedHolds launchWhileTaken takeAll 1 [.row]
#guard sharedHolds takenCell takeAll 0 [.row]
#guard sharedHolds carriedRead takeAll 0 [.row]
#guard sharedHolds nestedAdd endsCovered 1 [.row]
#guard sharedHolds siteInStatement takeAll 0 [.row]
#guard sharedHolds hostAccumulate takeAll 0 [.row]
-- Releases of a cell, of a member's own place and of an object's last handle,
-- the drop of a replaced activation, and the same beside a context.
#guard sharedHolds SerialOwed.markRelease takeAll 0 [.row, .owed]
#guard sharedHolds SerialOwed.releaseKept takeAll 0 [.row, .owed]
#guard sharedHolds SerialOwed.tailRelease takeAll 0 [.owed, .cleanup]
-- The site put back after each kind of step: a call and a return to a caller,
-- the releases and drops above, and a cleanup the runs do not owe.
#guard sharedHolds carriedRead takeAll 0 [.afterRow, .afterCall, .afterReturn]
#guard sharedHolds SerialOwed.releaseKept takeAll 0 [.afterRow, .afterRelease]
#guard sharedHolds SerialOwed.tailRelease takeAll 0 [.afterCall, .afterRelease, .afterDrop, .afterCleanup]
#guard sharedHolds tailMarkNested takeAll 0 [.row, .owed]
#guard sharedHolds CleanupTransfer.nestedRelease takeAll 0 [.owed, .cleanup]
#guard sharedHolds (SerialOwed.besideContext .frozen) takeAll 0 [.outsideStep, .outsideBelow, .owed, .cleanup]
#guard sharedHolds (SerialOwed.besideContext .shared) takeAll 0 [.outsideStep, .outsideBelow, .owed, .cleanup]
-- A waiting host call produced while a site is open.
#guard sharedHolds hostBetween takeAll 0 [.outsideStep, .row]

/-! ## Wrong results are refused

Each script below passes above. One input of the comparison of one kind of
step is made wrong, and the walk has to fail at that kind. -/

/-- Whether the walk with `bend` fails with `failure`. -/
def failsWith (bend : Bend P) (c : C) (L : Nat) (failure : String) : Bool :=
  match sharedReport c takeAll L bend with
  | .ok _ => false
  | .error e => e == failure

/-- Whether the walk with `bend` fails at a member's step of kind `kind`. -/
def refusedAt (bend : Bend P) (c : C) (L : Nat) (kind : Asked) : Bool :=
  failsWith bend c L (memberFails [kind])

/-- At steps of kind `kind`, the member's actual run, whose copies start at the
launch, in place of the one that starts from the values in order. -/
def actualRun (kind : Asked) : Bend P :=
  { start := fun what o m => if what == [kind] then ({ o with varied := o.actual }, m) else (o, m) }

/-- One handle too many of each object below. -/
def moreHandles : Bend P :=
  { start := fun _ o m =>
      (o, { m with objects := m.objects.map fun (i, ob) => (i, { ob with handles := ob.handles + 1 }) }) }

/-- After steps of kind `kind`, `x` at place `p` of the starter's store. -/
def otherBelow (kind : Asked) (p : Place) (x : Owned) : Bend P :=
  { below := fun what s => if what == [kind] then (s.put p (some (.owned x))).getD s else s }

-- The value a row takes from the cell, and the one a release ends, are those
-- of the run in order.
#guard refusedAt (actualRun .row) takenCell 0 .row
#guard refusedAt (actualRun .owed) SerialOwed.releaseKept 0 .owed
#guard refusedAt moreHandles SerialOwed.tailRelease 0 .cleanup
-- A kind of step the script does not have is not met, though every statement
-- holds of it.
#guard [Asked.owed, .cleanup, .twoOpen, .outsideStep].all fun kind => !sharedHolds takenCell takeAll 0 [.row, kind]

/-! ## The stores between a row and its control -/

/-- Each member's row copies the cell's value to its own part of `A` and adds
its `x` to the cell, and the row's control writes a host outcome over that part
of `A`. The two runs alone agree at `A` after the step and not before the
control. -/
def carriedOver : Script := ⟨[
  [ fun a => .write (v a "C") (.owned (u8 7)) (.write (v a "A") (.owned (pair 0 0)) (.finish (.goto (0, 1)))),
    fun a => .finish (.overlap
      [((1, 0), [("c", .ref (v a "C")), ("r", .ref (at' a "A" 0)), ("x", .owned (u8 3))]),
       ((1, 0), [("c", .ref (v a "C")), ("r", .ref (at' a "A" 1)), ("x", .owned (u8 4))])]
      [{ cell := v a "C", family := addFamily }] (0, 2)),
    fun a => exitWith (v a "C") ],
  [ fun a => .read (v a "x") fun x => .read (v a "c") fun c => .read (v a "r") fun r =>
      match x, c, r with
      | .owned d, .ref cp _, .ref rp _ => .read cp fun w =>
          .write rp w (writeCombined addCodes cp d (.host "write" [] false rp [] (1, 1)) w)
      | _, _, _ => .outside "not a reference",
    fun _ => .finish (.ret []) ]
]⟩

-- The premises a machine decides hold of it, its member's runs alone from the
-- identity and from the cell's value compare, and the parts' steps match.
#guard choiceHoldsB addJudges (oneSite ConcurrencyPremises.hostAccumulateViews) carriedOver takeAll
#guard (contributed carriedOver (u8 0)).map (·.2) == some (true, some (renderHeld (.owned (u8 3)))) &&
  (contributed carriedOver (u8 7)).map (·.2) == some (true, some (renderHeld (.owned (u8 10)))) &&
  (contributed carriedOver (u8 0)).map (·.1) == (contributed carriedOver (u8 7)).map (·.1)
#guard partsHold carriedOver takeAll 0 [.rows, .calls, .launch, .join]
-- After the row and before its control the stores are not those of a site put
-- back, which another script's are. They are beside each other, and after the
-- whole step the site put back holds.
#guard refusedAt { whole := true } carriedOver 0 .row
#guard (sharedReport takenCell takeAll 0 { whole := true }).toOption.isSome
#guard sharedHolds carriedOver takeAll 0 [.row, .afterRow]
-- A place no write covers is as it was: the part of `A` that the other member
-- writes.
#guard refusedAt (otherBelow .row (at' ([], 0) "A" 1) (u8 5)) carriedOver 0 .row
#guard refusedAt (otherBelow .afterRow (at' ([], 0) "A" 1) (u8 5)) carriedOver 0 .afterRow
-- What the member took from the cell, after it launches with the cell empty.
#guard refusedAt (otherBelow .afterLaunch (v ([0], 0) "t") (u8 9)) launchWhileTaken 0 .afterLaunch
-- After the step the site is put back with the run from the values in order.
#guard failsWith { after := fun o => { o with varied := o.actual } } takenCell 0 (rebuiltFails [.afterRow])

/-! ## A cell beside what its member writes -/

/-- The cell is the first part of `C`. The first member adds to it and writes
the second part in one row. -/
def besideOwnCell : Script := ⟨[
  [ fun a => .write (v a "C") (.owned (pair 5 1)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      [((1, 0), [("c", .ref (at' a "C" 0)), ("r", .ref (at' a "C" 1))]), ((2, 0), [("c", .ref (at' a "C" 0))])]
      [{ cell := at' a "C" 0, family := addFamily }] (0, 2)),
    fun a => exitWith (at' a "C" 0) ],
  [ fun a => .read (v a "c") fun c => .read (v a "r") fun r =>
      match c, r with
      | .ref p _, .ref q _ => .write q (.owned (u8 9)) (.read p (writeCombined addCodes p (u8 3) (.goto (1, 1))))
      | _, _ => .outside "not a reference",
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "c") fun c =>
      match c with
      | .ref p _ => .read p (writeCombined addCodes p (u8 4) (.goto (2, 1)))
      | _ => .outside "not a reference",
    fun _ => .finish (.ret []) ]
]⟩

#guard choiceHoldsB addJudges
  (oneSite [{ accesses := partView.accesses ++ [wr ["C", "1"]] }, partView]) besideOwnCell takeAll
#guard sharedHolds besideOwnCell takeAll 0 [.row, .afterRow]
-- The other part of `C`.
#guard refusedAt (otherBelow .afterRow (at' ([], 0) "C" 1) (u8 2)) besideOwnCell 0 .afterRow

/-! ## A run that cleans up an object before the member does -/

/-- One member creates an object of kind `kind` and `body` goes on from it, with
its handle in `h`. -/
def ownObject (kind : ObjKind) (body : List (ActId → Row Pt)) : Script := ⟨[
  [ fun _ => .finish (.overlap [((1, 0), []), ((2, 0), [])] [] (0, 1)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  (fun a => .finish (.create kind Owned.handles (u8 7) (v a "h") (1, 1))) :: body,
  [ fun _ => .finish (.ret []) ]
]⟩

/-- The member releases the last handle. -/
def releaseOwn (kind : ObjKind) : Script := ownObject kind
  [ fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (1, 2)),
    fun _ => .finish (.ret []) ]

/-- One row of the member reads the object's value and closes its last handle. -/
def readAndClose : Script := ownObject .frozen
  [ fun a => .read (v a "h") (handleOf fun o => .read ⟨.frozen o, []⟩ fun _ =>
      .finish (.close (v a "h") (v a "x") (1, 2))),
    fun _ => .finish (.ret []) ]

#guard [ObjKind.frozen, .word, .shared].all fun kind =>
  choiceHoldsB pathJudges (oneSite CleanupTransfer.noAccess) (releaseOwn kind) takeAll &&
    sharedHolds (releaseOwn kind) takeAll 0 [.afterRelease, .ahead, .cleanup, .afterCleanup]
/-- The view of a member that reads the value of its object, and may wait or
not. -/
def readsOwn (waits : Bool) : List (Member Path') :=
  [{ accesses := [{ use := .read, place := none }], mayWait := waits }, { accesses := [] }]

-- A row that closes a handle waits, and a member that may wait has no
-- permission. So the script meets the machine's premises only with a view that
-- is not permitted. It still decides the statement.
#guard choiceHoldsB pathJudges (oneSite (readsOwn true)) readAndClose takeAll
#guard !(pathJudges).runPermits (readsOwn true) && (pathJudges).runPermits (readsOwn false)
#guard !choiceHoldsB pathJudges (oneSite (readsOwn false)) readAndClose takeAll
#guard sharedHolds readAndClose takeAll 0 [.row, .afterRow, .ahead, .afterCleanup]
-- The run is compared where the member's row left it. After its cleanup the
-- object's root is empty, and below it is not.
#guard failsWith { beside := fun _ v => v } readAndClose 0 (memberFails [.afterRow, .ahead])
-- The root of an object cleaned up is empty in both machines.
#guard refusedAt (otherBelow .afterCleanup ⟨.frozen ([0], 0), []⟩ (u8 7)) readAndClose 0 .afterCleanup

/-! ## A member that ends its starter's atomic statement -/

/-- The root holds an object while the members of a site add to `C`. A member
that reads other than 0 from `C` ends its row in the end of an atomic statement,
which it did not begin, and one that reads 0 goes on. The script does not meet
`MemberSite.Contributions`: from the cell's value the member's row ends in
`.atomicEnd`. -/
def endsStarters : Script := ⟨[
  [ fun a => .write (v a "C") (.owned (u8 7)) (.finish (.goto (0, 1))),
    fun a => .finish (.create .shared Owned.handles (u8 0) (v a "s") (0, 2)),
    fun a => .read (v a "s") (handleOf fun o => .finish (.atomicBegin o {} (0, 3))),
    fun a => .finish (.overlap
      [((1, 0), [("c", .ref (v a "C")), ("x", .owned (u8 3))]), ((1, 0), [("c", .ref (v a "C")), ("x", .owned (u8 4))])]
      [{ cell := v a "C", family := addFamily }] (0, 4)),
    fun _ => .finish (.atomicEnd (0, 5)),
    fun a => exitWith (v a "C") ],
  [ fun a => .read (v a "x") fun x => .read (v a "c") fun c =>
      match x, c with
      | .owned d, .ref p _ => .read p fun w =>
          writeCombined addCodes p d (if w == .owned (u8 0) then .goto (1, 1) else .atomicEnd (1, 1)) w
      | _, _ => .outside "not a reference",
    fun _ => .finish (.ret []) ]
]⟩

-- The premises `choiceHoldsB` decides hold of it, and the member's runs alone
-- from the identity and from the cell's value leave one record and one trace: a
-- strand that holds no object ends none. Below, the starter ends its own handle,
-- which the member does not. So the comparison of the runs does not refuse the
-- script, and the clause on the controls does (`EndsNoStatement`): the member's
-- first row from 0 goes on, and from 7 it ends a statement.
#guard choiceHoldsB addJudges (oneSite [accumulatorView, accumulatorView]) endsStarters takeAll
#guard (contributed endsStarters (u8 0) 5).map (·.2) == some (true, some (renderHeld (.owned (u8 3)))) &&
  (contributed endsStarters (u8 7) 5).map (·.2) == some (true, some (renderHeld (.owned (u8 10)))) &&
  (contributed endsStarters (u8 0) 5).map (·.1) == (contributed endsStarters (u8 7) 5).map (·.1)
#guard [(u8 0, false), (u8 7, true)].all fun (held, ends) =>
  ((afterSteps endsStarters takeAll (List.replicate 5 [])).bind fun m => (m.strand? [0]).bind fun x =>
    rowOf endsStarters x (m.store.setRoot (copyPlace ([0], 0) 0).root (some (.owned held)))).any fun (_, _, ctl) =>
      (match ctl with | .atomicEnd _ => true | _ => false) == ends
#guard match levelReport endsStarters takeAll 0 with
  | .ok _ => false
  | .error e => e.startsWith "ordered effects"

end Probe.SerialShared
