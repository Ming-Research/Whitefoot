import Whitefoot.ConcurrencyProof.SerialShared
import Fixtures.SerialOwed

/-!
# The shared statements between adjacent levels, decided on scripts

`Whitefoot/ConcurrencyProof/SerialShared.lean` states what the seven parts use
of a site put back on its starter's stack. `sharedReport` walks the pairs of
machines `levelReport` walks and asks each statement at every pair and at every
serial step from it. It gives how often each was asked, so a guard also says
that a statement was not met for want of a case, or the first failure. The last
guards make one input of the member's comparisons wrong and ask for the failure.
-/

namespace Probe.SerialShared

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples
  Probe.ConcurrencyLemmas Probe.MemberSteps Probe.NestingLevels

variable {C P : Type} [Code C P] [BEq P]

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

/-- `Machine.Placed` decided. -/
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
    y.reach.redirect == o.site.starter.reach.redirect &&
    same x.frames v.frames && v.completed == x.completed && v.reach.redirect == x.reach.redirect &&
    owed (x.pending.filter (Pending.programPlace n)) (v.pending.filter (Pending.programPlace o.varied)) &&
    v.pending.head?.all (Pending.programPlace o.varied)

/-- What a statement was asked of: a step above or below of a source outside an
open site, two sites open at once, or a running member's next step, a row, a
program release or a drop, or the cleanup of an object. -/
inductive Asked where
  | outsideStep
  | outsideBelow
  | twoOpen
  | row
  | owed
  | cleanup
  deriving DecidableEq, Repr

/-- The statement about the running member's next step, and whether it
holds. -/
def memberB (c : C) (m n : Machine P) (os : List (LevelSite P)) (o : LevelSite P) (x y v : Strand P) :
    List Asked × Bool :=
  match x.pending with
  | [] =>
    match rowOf c x n.store with
    | none => ([], true)
    | some (above, _, ctl) =>
      ([.row], match rowOf c v o.varied.store, rowOf c y m.store with
        | some (alone, evs', ctl'), some (below, evs, ctl'') =>
          sameEvents evs (evs'.map (RowEvent.onStack o.site x.id)) && controlSameB ctl' ctl'' &&
            ctl'.serialKind == ctl.serialKind && placedB m n os o x above alone below
        | _, _ => false)
  | q :: _ =>
    if q.programPlace n then
      ([.owed], v.pending.head?.any (Probe.Determinism.pendingSame q) &&
        match q with
        | .release p _ =>
          let p' := o.site.onStack x.id p
          (m.cleanupObject? p').isNone &&
            Probe.ConcurrencyLemmas.heldSame (m.store.get? p') (o.varied.store.get? p) &&
            match n.store.put p none, o.varied.store.put p none, m.store.put p' none with
            | some above, some alone, some below => placedB m n os o x above alone below
            | none, _, _ => true
            | _, _, _ => false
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

/-- A change of what a member's step of these kinds is compared with, the site
or the machine below. It shows that a wrong one is refused. -/
abbrev Bend (P : Type) := List Asked → LevelSite P → Machine P → LevelSite P × Machine P

/-- The failure of a member's step of kinds `what`. -/
def memberFails (what : List Asked) : String := s!"the member's {repr what}"

/-- What was asked at a pair, or the name of a statement that fails there. -/
def pairShared (c : C) (env : Env) (L : Nat) (bend : Bend P) (p : Pair P) : Except String (List Asked) := do
  let m := p.low
  let n := p.high
  let some os := (openChoices c env n p.launches).find? fun os =>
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
        let what := (memberB c m n os o x y v).1
        let (o', m') := bend what o m
        asked := what ++ asked
        unless (memberB c m' n os o' x y v).2 do throw (memberFails what)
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

def sharedReport (c : C) (env : Env) (L : Nat) (bend : Bend P := fun _ o m => (o, m)) (fuel : Nat := 60) :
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
-- A member's launch, a cell without its value, a mark, an operation, and the
-- state of a held object.
#guard sharedHolds launchWhileTaken takeAll 0 [.row]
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
#guard sharedHolds tailMarkNested takeAll 0 [.row, .owed]
#guard sharedHolds CleanupTransfer.nestedRelease takeAll 0 [.owed, .cleanup]
#guard sharedHolds (SerialOwed.besideContext .frozen) takeAll 0 [.outsideStep, .outsideBelow, .owed, .cleanup]
#guard sharedHolds (SerialOwed.besideContext .shared) takeAll 0 [.outsideStep, .outsideBelow, .owed, .cleanup]
-- A waiting host call produced while a site is open.
#guard sharedHolds hostBetween takeAll 0 [.outsideStep, .row]

/-! ## Wrong results are refused

Each script below passes above. One input of the comparison of one kind of
step is made wrong, and the walk has to fail at that kind. -/

/-- Whether the walk with `bend` fails at a member's step of kind `kind`. -/
def refusedAt (bend : Bend P) (c : C) (L : Nat) (kind : Asked) : Bool :=
  match sharedReport c takeAll L bend with
  | .ok _ => false
  | .error e => e == memberFails [kind]

/-- At steps of kind `kind`, the member's actual run, whose copies start at the
launch, in place of the one that starts from the values in order. -/
def actualRun (kind : Asked) : Bend P := fun what o m =>
  if what == [kind] then ({ o with varied := o.actual }, m) else (o, m)

/-- One handle too many of each object below. -/
def moreHandles : Bend P := fun _ o m =>
  (o, { m with objects := m.objects.map fun (i, ob) => (i, { ob with handles := ob.handles + 1 }) })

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
-- The last clause of `MemberRowLowers`, which relates the whole stores between
-- the row and its control by `Machine.Placed`, does not hold of it.
#guard refusedAt (fun _ o m => (o, m)) carriedOver 0 .row

end Probe.SerialShared
