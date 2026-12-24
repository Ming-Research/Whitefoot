import Whitefoot.ConcurrencyProof.SerialBack
import Fixtures.CleanupTransfer
import Fixtures.MemberOrigins

/-!
# The seven parts between adjacent levels, decided on scripts

`Whitefoot/ConcurrencyProof/SerialLevels.lean` relates a serial execution of
a choice one level of nesting down with one of the level above, and seven
statements say how the steps of either side match. `levelReport` walks every
pair of machines the two sides reach together from the start of a script: it
takes each serial step above, asks its part for the step below, and asks
`SerialBack` at each pair. It gives the kinds of step it met, so a guard also
says that a part's steps were taken, or the first failure.
-/

namespace Probe.NestingLevels

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples
  Probe.ConcurrencyLemmas Probe.MemberSteps

variable {C P Q : Type} [Code C P] [BEq P]

/-- A launch at a differing site, with its members' strands. -/
abbrev Launch (P : Type) := MemberSite P × List StrandId

/-- The launch a step makes at a site that an origin of length `L` reached
and whose permission is taken. -/
def launchOf (c : C) (L : Nat) (n n' : Machine P) : StepSource → Option (Launch P)
  | .strand s =>
    match n.strand? s, n'.strand? s with
    | some st, some st' =>
      match st.pending, st.mode, st.frames, st'.mode with
      | [], .run, f :: _, .joining ids _ _ =>
        match execRow st.reach (Code.rowAt c f.point f.act) n.store [] with
        | .ok store _ (.overlap entries cells next) =>
          if f.origin.length == L then
            some ({ before := n, starter := st, frame := f, entries, cells, next, store, start := n' }, ids)
          else none
        | _ => none
      | _, _, _, _ => none
    | _, _ => none
  | _ => none

/-- The launches with the one of a step, which replaces an earlier one of the
same starter. -/
def withLaunch (c : C) (L : Nat) (ls : List (Launch P)) (n n' : Machine P) (s : StepSource) : List (Launch P) :=
  match launchOf c L n n' s with
  | some l => l :: ls.filter (·.1.starter.id != l.1.starter.id)
  | none => ls

/-- What `MemberPosition` and `MemberControl` ask of strand `z` of `n` and of
the run alone at `u`, but for the storage `membersMatched` compares. -/
def positionB (n u : Machine P) (z : Strand P) : Bool :=
  match u.strand? z.id with
  | some t =>
    Probe.Determinism.listSame Probe.Determinism.frameSame z.frames t.frames &&
      z.completed == t.completed && z.redirect == t.redirect &&
      Probe.Determinism.listSame Probe.Determinism.pendingSame
        (z.pending.filter (Pending.programPlace n)) (t.pending.filter (Pending.programPlace u)) &&
      n.origins.all fun (o, k) => !z.id.isPrefixOf o || Probe.Determinism.countsSame k (u.counts o)
  | none => false

/-- The records `LevelSite.Open` admits for a launch whose starter still
waits at its join in `n`: one for each position of the running member. -/
def openAt (c : C) (env : Env) (n : Machine P) (l : Launch P) : List (LevelSite P) :=
  let site := l.1
  let base : LevelSite P := { site, ids := l.2, actual := site.start, varied := site.start }
  match (base.split n).2, base.reduced n with
  | [], some _ => [base]
  | z :: later, some r =>
    let copies := (List.range site.cells.length).zip site.cells |>.foldl (fun s (i, cl) =>
      s.setRoot (copyPlace (z.id, 0) i).root (r.store.get? (site.starter.reached cl.cell))) site.start.store
    let us := alone c env.solo z.id 30 site.start
    let vs := alone c env.solo z.id 30 { site.start with store := copies }
    if later.all fun x => strandOptSame (site.start.strand? x.id) (some x) then
      (us.zip vs).filterMap fun (u, v) =>
        if positionB n u z && strandOptSame (v.strand? z.id) (u.strand? z.id) &&
            v.trace.toList == u.trace.toList then
          some { base with actual := u, varied := v }
        else none
    else []
  | _, none => []

/-- Every choice of records for the sites whose starters wait in `n`. A site
with no member may be left out. -/
def openChoices (c : C) (env : Env) (n : Machine P) (ls : List (Launch P)) : List (List (LevelSite P)) :=
  (ls.filter fun l => (n.strand? l.1.starter.id).any fun st =>
    match st.mode with
    | .joining ids _ next => ids == l.2 && next == l.1.next
    | _ => false).foldl (fun acc l =>
      (openAt c env n l).flatMap (fun o => acc.map (· ++ [o])) ++ if l.2.isEmpty then acc else []) [[]]

/-- `Machine.LevelShared` decided. An object's walk is a function the code
fixes: only whether there is one is compared. -/
def levelSharedB (m n : Machine P) : Bool :=
  ((m.objects ++ n.objects).map (·.1)).all (fun o =>
      m.obj? o == n.obj? o && (m.walk? o).isSome == (n.walk? o).isSome) &&
    ((m.origins ++ n.origins).map (·.1)).all (fun o => Probe.Determinism.countsSame (m.counts o) (n.counts o)) &&
    (history m.trace).map Event.proj == (history n.trace).map Event.proj &&
    heldSame m.ended n.ended && m.endedByHost == n.endedByHost &&
    m.shared == n.shared && m.hostDone == n.hostDone && m.ends == n.ends && m.record == n.record

/-- `Machine.LevelHolds` decided. -/
def levelHoldsB (m r : Machine P) : Bool :=
  let bare := fun (st : Strand P) => { st with steps := 0 }
  sameStoreTest m.store r.store &&
    m.store.acts.all (r.store.acts.contains ·) && r.store.acts.all (m.store.acts.contains ·) &&
    ((m.strands ++ r.strands).map (·.id)).all (fun s =>
      strandOptSame ((m.strand? s).map bare) ((r.strand? s).map bare)) &&
    m.members.all (r.members.contains ·) && r.members.all (m.members.contains ·)

/-- `LevelRelated` decided, the launches being those of `n`'s execution. -/
def relatedB (c : C) (env : Env) (L : Nat) (ls : List (Launch P)) (m n : Machine P) : Bool :=
  levelSharedB m n && (openChoices c env n ls).any fun os =>
    (n.strands.all fun st => n.members.all fun (z, _) =>
      !n.levelMember L z || !st.mode.joins z || os.any (·.site.starter.id == st.id)) &&
      match n.lower L os with
      | some r => levelHoldsB m r
      | none => false

/-- `SiteReady` decided. -/
def siteReadyB (L : Nat) (n : Machine P) (s : StrandId) : Bool :=
  (n.strand? s).any fun st => !st.completed && st.pending.isEmpty &&
    match st.mode with
    | .joining ids _ _ => ids.any (n.levelMember L) && (waitingAtJoin n ids).isNone
    | _ => false

def noneReady (L : Nat) (n : Machine P) : Bool := n.strands.all fun st => !siteReadyB L n st.id

/-- The machines of two serial executions at adjacent levels, and the
launches of the upper one at the sites that differ. -/
structure Pair (P : Type) where
  low : Machine P
  high : Machine P
  launches : List (Launch P)

/-- The serial steps from `m`. -/
def serialFrom (c : C) (env : Env) (m : Machine P) : List (StepSource × Machine P) :=
  (stepsFrom c env m).filter fun (s, _) => serialOk m s

/-- The kind of a serial step above and the pairs its part gives: at a ready
differing site only the pair with the same machine below, at another join
that or a step below, and for every other kind a step below. -/
def matchStep (c : C) (env : Env) (L : Nat) (p : Pair P) (s : StepSource) (n' : Machine P) :
    SerialKind × List (Pair P) :=
  let kind := serialKind c p.high s
  let launches := withLaunch c L p.launches p.high n' s
  let ready := siteReadyB L p.high s.concerns
  let stay := if kind == .join && relatedB c env L launches p.low n' then [p.low] else []
  let moved := if ready then [] else
    ((serialFrom c (env.below L) p.low).map (·.2)).filter fun m' => relatedB c env L launches m' n'
  (kind, (stay ++ moved).map fun m' => { low := m', high := n', launches })

/-- The pair after the joins that leave the machine below as it is. -/
def joined (c : C) (env : Env) (L : Nat) : Nat → Pair P → Pair P
  | 0, p => p
  | k + 1, p =>
    match (serialFrom c (env.below (L + 1)) p.high).find? fun (s, n') =>
        serialKind c p.high s == .join && relatedB c env L p.launches p.low n' with
    | some (_, n') => joined c env L k { p with high := n' }
    | none => p

/-- The first part of `SerialJoin` at a pair: each ready differing site is
joined by a serial step. -/
def readyJoins (c : C) (env : Env) (L : Nat) (p : Pair P) : Bool :=
  p.high.ended.isSome || p.high.strands.all fun st => !siteReadyB L p.high st.id ||
    (serialOk p.high (.strand st.id) &&
      (stepAt c (env.below (L + 1)) p.high (.strand st.id)).any (relatedB c env L p.launches p.low))

/-- The three parts of `SerialBack` at a pair. -/
def backB (c : C) (env : Env) (L : Nat) (p : Pair P) : Bool × Bool × Bool :=
  let lo := env.below L
  let hi := env.below (L + 1)
  let m := p.low
  let n := p.high
  let q := joined c env L 6 p
  let steps := (serialFrom c lo m).all fun (_, m') =>
    (serialFrom c hi q.high).any fun (s, n') =>
      relatedB c env L (withLaunch c L q.launches q.high n' s) m' n' && (n'.ended.isNone || noneReady L n')
  let returned := !(Probe.Determinism.isFinal c lo m && membersReturnedB m && (n.ended.isNone || noneReady L n)) ||
    (relatedB c env L q.launches m q.high && Probe.Determinism.isFinal c hi q.high &&
      membersReturnedB q.high && sameStoreTest m.store q.high.store)
  let ends := !noSerialStepB c hi n n ||
    (noSerialStepB c lo m m &&
      (n.objects.all fun (o, _) => n.strands.any (·.holding.contains o) ||
        (!m.strands.any (·.holding.contains o) &&
          heldSame (m.store.root? (.state o)) (n.store.root? (.state o)))) &&
      (!settledB n || (settledB m && sameStoreTest m.store n.store)))
  (steps, returned, ends)

/-- The pairs from `ps` on, each once, walked level by level. Gives the kinds
met with the number of steps of each, or what failed first. -/
def walkPairs (c : C) (env : Env) (L : Nat) : Nat → List (Pair P) → List SerialKind → Except String (List SerialKind)
  | 0, ps, met => if ps.isEmpty then .ok met else .error "out of fuel"
  | k + 1, ps, met =>
    if ps.isEmpty then .ok met else
    let bad := ps.findSome? fun p =>
      if !readyJoins c env L p then some s!"a ready join, {p.high.trace.size} events" else
      match backB c env L p with
      | (true, true, true) => none
      | b => some s!"back {b}, {p.high.trace.size} events"
    match bad with
    | some e => .error e
    | none =>
      let next := ps.flatMap fun p =>
        (serialFrom c (env.below (L + 1)) p.high).map fun (s, n') => (p, matchStep c env L p s n')
      match next.find? (·.2.2.isEmpty) with
      | some (p, kind, _) => .error s!"{reprStr kind} not matched, {p.high.trace.size} events"
      | none =>
        let ps' := (next.flatMap (·.2.2)).foldl (fun acc p =>
          if acc.any fun q => Probe.Determinism.same p.low q.low && Probe.Determinism.same p.high q.high
          then acc else acc ++ [p]) []
        walkPairs c env L k ps' (met ++ next.map (·.2.1)).eraseDups

/-- The kinds of the serial steps of `c` at level `L + 1` of `env`'s choice,
where each part holds at every pair of machines, or the first failure. -/
def levelReport (c : C) (env : Env) (L : Nat) (fuel : Nat := 60) : Except String (List SerialKind) :=
  let start : Pair P := { low := Machine.start c, high := Machine.start c, launches := [] }
  if relatedB c env L [] start.low start.high then walkPairs c env L fuel [start] []
  else .error "the start"

/-- Whether every part holds of `c` between the levels `L + 1` and `L`, some
steps of each of `kinds` being met. -/
def partsHold (c : C) (env : Env) (L : Nat) (kinds : List SerialKind) : Bool :=
  match levelReport c env L with
  | .ok met => kinds.all met.contains
  | .error _ => false

/-- Two members each call a function that first reads the cell they
accumulate into a binding of its own and adds to it in its next step: in
order that binding holds what the members before left in the cell, and taken
what the member's own copy held. -/
def carriedRead : Script := ⟨[
  [ fun a => .write (v a "C") (.owned (u8 7)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      [((1, 0), [("c", .ref (v a "C")), ("x", .owned (u8 3))]),
       ((1, 0), [("c", .ref (v a "C")), ("x", .owned (u8 4))])]
      [{ cell := v a "C", family := addFamily }] (0, 2)),
    fun a => exitWith (v a "C") ],
  [ fun a => .read (v a "c") fun c => .read (v a "x") fun x =>
      .finish (.call (2, 0) [("c", c), ("x", x)] [] (1, 1)),
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "c") fun c =>
      match c with
      | .ref cp _ => .read cp fun w => .write (v a "t") w (.finish (.goto (2, 1)))
      | _ => .outside "not a reference",
    fun a => .read (v a "t") fun t => .read (v a "x") fun x => .read (v a "c") fun c =>
      match t, x, c with
      | .owned w, .owned d, .ref cp _ => .write cp (.owned (addCodes w d)) (.finish (.ret []))
      | _, _, _ => .outside "not a value" ]
]⟩

#guard (finals carriedRead takeAll).map (·.ended) == [some (renderHeld (status 14))]
#guard (finals carriedRead {}).map (·.ended) == [some (renderHeld (status 14))]

/-- A site with no member, before one with members. -/
def emptySite : Script := ⟨[
  [ fun a => .write (v a "C") (.owned (u8 7)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap [] [{ cell := v a "C", family := addFamily }] (0, 2)),
    fun _ => .finish (.overlap [((1, 0), []), ((1, 0), [])] [] (0, 3)),
    fun a => exitWith (v a "C") ],
  [ fun _ => .finish (.ret []) ]
]⟩

/-! ## The parts on the scripts

Each guard walks both sides of one script between two adjacent levels. The
kinds it names are the parts whose steps it takes; `SerialBack` is asked at
each pair of every script. -/

-- Accumulation at two levels of nesting: at level 1 the outer member takes the
-- inner site or executes it in order, its cell being that member's own copy.
#guard partsHold nestedAdd endsCovered 1 [.rows, .calls, .launch, .join]
#guard partsHold nestedAdd endsCovered 0 [.rows, .calls, .launch, .join]
#guard partsHold nested takeAll 1 [.rows, .calls, .launch, .join]
#guard partsHold nested takeAll 0 [.rows, .calls, .launch, .join]
-- An accumulation in the step of a host call, and one through a temporary of a
-- function the member calls.
#guard partsHold hostAccumulate takeAll 0 [.rows, .calls, .launch, .join]
#guard partsHold carriedRead takeAll 0 [.rows, .calls, .launch, .join]
-- A mark, with a tail transfer in a called function and the drop it owes.
#guard partsHold tailMarkNested takeAll 0 [.rows, .calls, .owed, .launch, .join]
-- The held state of an atomic statement around a site.
#guard partsHold siteInStatement takeAll 0 [.rows, .calls, .launch, .join]
#guard partsHold callInMember { takeAll with inputs := { inputValue := byOrigin } } 0
  [.rows, .calls, .launch, .join]
#guard partsHold emptySite takeAll 0 [.rows, .calls, .launch, .join]
-- Releases, and the cleanup of an object that holds a handle of another.
#guard partsHold CleanupTransfer.flatRelease takeAll 0 [.rows, .calls, .owed, .launch, .join]
#guard partsHold CleanupTransfer.nestedRelease takeAll 0 [.rows, .calls, .owed, .launch, .join]
-- Contexts, the end of the execution at every machine another strand is in, and
-- a waiting host call produced while a site is open. Level 1 of `cutBeforeJoin`
-- differs from level 2 at the context's site, and level 0 treats every site as
-- level 1 does.
#guard partsHold CleanupTransfer.cutBeforeJoin takeAll 1 [.rows, .calls, .launch, .join, .others]
#guard partsHold CleanupTransfer.cutBeforeJoin takeAll 0 [.rows, .calls, .launch, .others]
#guard partsHold hostBetween takeAll 0 [.rows, .calls, .launch, .join, .others]
#guard partsHold MemberOrigins.outsideProduction MemberOrigins.valueWrite 0 [.rows, .calls, .launch, .join, .others]
-- The first member never returns, so no join is taken.
#guard partsHold stuckMember takeAll 0 [.rows, .launch]
-- The walk refuses the member that names its copy and the member whose steps
-- depend on the cell's value, which the premises exclude.
#guard !partsHold copyWrite takeAll 0 []
#guard !partsHold divergentCell firstHost 0 []

/-! ## A member between the steps of one contribution (#1861) -/

/-- The first member takes the cell's value into a temporary in one step and
writes it back with 1 added in the next. Between the two the cell holds no
value in order, and the member's copy none when taken. -/
def takenCell : Script := besideCell
  [ fun a => .read (v a "c") fun c =>
      match c with
      | .ref p _ => .consume p fun x => .write (v a "t") x (.finish (.goto (1, 1)))
      | _ => .outside "not a reference",
    fun a => .read (v a "t") fun t => .read (v a "c") fun c =>
      match t, c with
      | .owned w, .ref p _ => .write p (.owned (addCodes w (u8 1))) (.finish (.ret []))
      | _, _ => .outside "not a value" ]

/-- The first member writes a reference where the cell is, a part of `C`,
before it writes the cell's value with 1 added. The copy is a whole binding and
takes the reference; a part of a value cannot hold one. -/
def refInCell : Script := ⟨[
  [ fun a => .write (v a "C") (.owned (.agg false 1 (.full (u8 5) .nil))) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap [((1, 0), [("c", .ref (at' a "C" 0))]), ((2, 0), [])]
      [{ cell := at' a "C" 0, family := addFamily }] (0, 2)),
    fun a => exitWith (at' a "C" 0) ],
  [ fun a => .read (v a "c") fun c =>
      match c with
      | .ref p _ => .read p fun x => .write (v a "t") x (.write p (.ref (v a "t")) (.finish (.goto (1, 1))))
      | _ => .outside "not a reference",
    fun a => .read (v a "t") fun t => .read (v a "c") fun c =>
      match t, c with
      | .owned w, .ref p _ => .write p (.owned (addCodes w (u8 1))) (.finish (.ret []))
      | _, _ => .outside "not a value" ],
  [ fun _ => .finish (.ret []) ]
]⟩

def cellSites : Sites := oneSite [accumulatorView, accumulatorView]

/-- `accumulatorView` of the part of `C` that `refInCell` lists. -/
def partView : Member Path' :=
  { accesses := accumulatorView.accesses.map fun u => { u with place := some ["C", "0"] } }

def partSites : Sites := oneSite [partView, partView]

/-- The first member's run alone from the launch after two steps of the root,
its copy holding `x`: what it shows, whether it returned, and its copy. -/
def contributed (c : Script) (x : Owned) : Option (List Event × Bool × Option String) :=
  (afterSteps c takeAll [[], []]).map fun m =>
    let start := { m with store := m.store.setRoot (copyPlace ([0], 0) 0).root (some (.owned x)) }
    let last := runStrand c takeAll.solo [0] 20 start
    (last.trace.toList, (last.strand? [0]).any (·.completed),
      (last.store.get? (copyPlace ([0], 0) 0)).map renderHeld)

-- The premises that have a decidable form hold of both.
#guard premisesHold addJudges cellSites takenCell takeAll
#guard obligationsSoundB addJudges cellSites takenCell takeAll 8
#guard (machinesOf takenCell takeAll).all (copyNamesAt takenCell)
#guard premisesHold addJudges partSites refInCell takeAll
#guard obligationsSoundB addJudges partSites refInCell takeAll 8
#guard (machinesOf refInCell takeAll).all (copyNamesAt refInCell)
-- The runs alone from 0 and from 5 make the same events, return and add 1.
#guard [takenCell, refInCell].all fun c =>
  (contributed c (u8 0)).map (·.1) == (contributed c (u8 5)).map (·.1) &&
    (contributed c (u8 0)).map (·.2) == some (true, some (renderHeld (.owned (u8 1)))) &&
    (contributed c (u8 5)).map (·.2) == some (true, some (renderHeld (.owned (u8 6))))
-- The results of `takenCell` agree; those of `refInCell` do not.
#guard (finals takenCell takeAll).map (·.ended) == [some (renderHeld (status 6))]
#guard (finals takenCell {}).map (·.ended) == [some (renderHeld (status 6))]
#guard (finals refInCell takeAll).map (·.ended) == [some (renderHeld (status 6))]
#guard (finals refInCell {}).map (·.ended) == [none]
-- `SerialRows` fails of the second: in order the row that writes the reference
-- is not defined, which no premise excludes.
#guard (match levelReport refInCell takeAll 0 with | .error e => (e.splitOn "rows not matched").length == 2 | _ => false)

-- Trial: with no strand stuck under a smaller choice, the second is excluded.
#guard partsHold takenCell takeAll 0 [.rows, .calls, .launch, .join]
#guard (machinesOf takenCell takeAll).all fun m => m.strands.all fun st => !stuckB takenCell takeAll m st.id
#guard (machinesOf takenCell {}).all fun m => m.strands.all fun st => !stuckB takenCell {} m st.id
#guard (machinesOf refInCell takeAll).all fun m => m.strands.all fun st => !stuckB refInCell takeAll m st.id
#guard !(machinesOf refInCell {}).all fun m => m.strands.all fun st => !stuckB refInCell {} m st.id

end Probe.NestingLevels
