import Whitefoot.ConcurrencyProof.SerialBack
import Fixtures.CleanupTransfer
import Fixtures.MemberOrigins

/-!
# The seven parts between adjacent levels, decided on scripts

`Whitefoot/ConcurrencyProof/SerialLevels.lean` relates a serial execution of
a choice one level of nesting down with one of the level above, and seven
statements say how the steps of either side match. `levelReport` walks every
pair of machines the two sides reach together from the start of a script: it
takes each serial step above, asks its part for the step of the source below
that `StepSource.under` names, and asks `SerialBack` at each pair. It gives
the kinds of step it met, so a guard also says that a part's steps were
taken, or the first failure.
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
      z.completed == t.completed && Probe.Determinism.listSame Probe.Determinism.redirectSame z.redirect t.redirect &&
      Probe.Determinism.listSame Probe.Determinism.pendingSame
        (z.pending.filter (Pending.programPlace n)) (t.pending.filter (Pending.programPlace u)) &&
      t.pending.head?.all (Pending.programPlace u) &&
      n.origins.all fun (o, k) => !z.id.isPrefixOf o || Probe.Determinism.countsSame k (u.counts o)
  | none => false

/-- Whether each copy of member `z` in the run `v` holds what can be put into
its cell in the reduced machine `r`. -/
def copiesFit (site : MemberSite P) (r v : Machine P) (z : StrandId) : Bool :=
  ((List.range site.cells.length).zip site.cells).all fun (i, cl) =>
    (r.store.put (site.starter.reached cl.cell) (v.store.get? (copyPlace (z, 0) i))).isSome

/-- The records `LevelSite.Open` admits for a launch whose starter still
waits at its join in `n`: one for each position of the running member. With
`fits` false they need not meet the clause on what the copies hold. -/
def openAt (fits : Bool) (c : C) (env : Env) (n : Machine P) (l : Launch P) : List (LevelSite P) :=
  let site := l.1
  let parts := joinedParts site.start.store [] 0 site.cells
  let base : LevelSite P := { site, parts, ids := l.2, actual := site.start, varied := site.start }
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
            v.trace.toList == u.trace.toList && (!fits || copiesFit site r v z.id) then
          some { base with actual := u, varied := v }
        else none
    else []
  | _, none => []

/-- Check the lower member's pending entries against the upper waiting
frames before using the lower list to reconstruct the starter. -/
def carriesWindowsB (starter lower child : Strand P) : Bool :=
  lower.windows.filter (ReplayPlaces.outsideWindow child.id) == starter.windows &&
    lower.windows.all fun e =>
      ReplayPlaces.outsideWindow child.id e ||
        (child.frames.zip child.frames.tail).any fun (f, g) =>
          f.origin == g.origin && e.1 == g.act

/- The starter's entry must survive alongside the member's temporary
entry. Only a waiting activation of the same origin can receive it. -/
#guard
  let starter : Strand Nat := { id := [], frames := [], windows := [(([], 0), [])] }
  let top : Frame Nat := { point := 1, act := ([0], 1), origin := [0] }
  let caller : Frame Nat := { point := 0, act := ([0], 0), origin := [0] }
  let child : Strand Nat := { id := [0], frames := [top, caller] }
  let lower := { starter with windows := (caller.act, []) :: starter.windows }
  carriesWindowsB starter lower child &&
    !carriesWindowsB starter { lower with windows := [(caller.act, [])] } child &&
    !carriesWindowsB starter { lower with windows := (top.act, []) :: starter.windows } child &&
    !carriesWindowsB starter lower { child with frames := [caller] } &&
    !carriesWindowsB starter lower { child with frames := [{ top with origin := [0, 1] }, caller] } &&
    carriesWindowsB starter starter { child with frames := [caller] }

def withWindows (m n : Machine P) (o : LevelSite P) : Option (LevelSite P) := do
  let z :: _ := (o.split n).2 | return o
  let upper ← n.strand? o.site.starter.id
  let lower ← m.strand? o.site.starter.id
  guard (carriesWindowsB upper lower z)
  return { o with lowerWindows := some lower.windows }

/-- Every choice of records for the sites whose starters wait in `n`. A site
with no member may be left out. -/
def openChoices (c : C) (env : Env) (m n : Machine P) (ls : List (Launch P)) : List (List (LevelSite P)) :=
  (ls.filter fun l => (n.strand? l.1.starter.id).any fun st =>
    match st.mode with
    | .joining ids _ next => ids == l.2 && next == l.1.next
    | _ => false).foldl (fun acc l =>
      ((openAt true c env n l).filterMap (withWindows m n)).flatMap (fun o => acc.map (· ++ [o])) ++
        if l.2.isEmpty then acc else []) [[]]

/-- A value of two handles, which two orders of ending them tell apart. -/
def twoHandles : Owned := .agg false 2 (.full (.handle ([], 0)) (.full (.handle ([], 1)) .nil))

/-- `Machine.LevelShared` decided. An object's walk is a function: two are
compared at `twoHandles`. -/
def levelSharedB (m n : Machine P) : Bool :=
  ((m.objects ++ n.objects).map (·.1)).all (fun o =>
      m.obj? o == n.obj? o && (m.walk? o).map (· twoHandles) == (n.walk? o).map (· twoHandles)) &&
    ((m.origins ++ n.origins).map (·.1)).all (fun o => Probe.Determinism.countsSame (m.counts o) (n.counts o)) &&
    (history m.trace).map Event.proj == (history n.trace).map Event.proj &&
    (m.ended == n.ended) && m.endedByHost == n.endedByHost &&
    m.shared == n.shared && m.hostDone == n.hostDone && m.ends == n.ends && m.record == n.record

/-- `Merged` decided, by a comparison `same`. -/
def mergedB {α : Type} (same : α → α → Bool) (base : α) (parts : List α) (v : α) : Bool :=
  let changed := parts.filter fun x => !same x base
  if changed.isEmpty then same v base else changed.all (same v ·)

/-- `Machine.LevelHolds` decided. -/
def levelHoldsB (L : Nat) (m n : Machine P) (rs : List (Machine P)) : Bool :=
  let all := m :: n :: rs
  let members := n.members.map fun (y, k) => (y, { k with taken := k.taken && k.origin.length != L })
  (all.flatMap (·.store.roots.map (·.1))).eraseDups.all (fun r =>
      mergedB heldSame (n.store.root? r) (rs.map (·.store.root? r)) (m.store.root? r)) &&
    (all.flatMap (·.store.acts)).eraseDups.all (fun a =>
      mergedB (· == ·) (n.store.acts.contains a) (rs.map (·.store.acts.contains a)) (m.store.acts.contains a)) &&
    (all.flatMap (·.strands.map (·.id))).eraseDups.all (fun s =>
      if n.levelMember L s then (m.strand? s).isNone
      else mergedB strandOptSame ((n.strand? s).map Strand.bare) (rs.map fun r => (r.strand? s).map Strand.bare)
        ((m.strand? s).map Strand.bare)) &&
    m.members.all (members.contains ·) && members.all (m.members.contains ·)

/-- `LevelRelated` decided, the launches being those of `n`'s execution. -/
def relatedB (c : C) (env : Env) (L : Nat) (ls : List (Launch P)) (m n : Machine P) : Bool :=
  levelSharedB m n && (openChoices c env m n ls).any fun os =>
    (n.strands.all fun st => n.members.all fun (z, _) =>
      !n.levelMember L z || !st.mode.joins z || os.any (·.site.starter.id == st.id)) &&
      os.all (fun o => (o.lower n).isSome) && levelHoldsB L m n (n.lowered os)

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

/-- `Machine.AtJoin` decided. -/
def atJoinB (m : Machine P) (s : StrandId) : Bool :=
  (m.strand? s).any fun st => match st.mode with
    | .joining _ _ _ => true
    | _ => false

/-- `Machine.JoinReady` decided. -/
def joinReadyB (n : Machine P) (s : StrandId) : Bool :=
  n.ended.isNone && (n.strand? s).any fun st => !st.completed && st.pending.isEmpty &&
    match st.mode with
    | .joining ids _ _ => (waitingAtJoin n ids).isNone
    | _ => false

/-- The kind of a serial step above and the pairs its part gives: the pair
with the same machine below at a join where the strand below waits at none,
and otherwise the step of the source below. -/
def matchStep (c : C) (env : Env) (L : Nat) (p : Pair P) (s : StepSource) (n' : Machine P) :
    SerialKind × List (Pair P) :=
  let kind := serialKind c p.high s
  let launches := withLaunch c L p.launches p.high n' s
  let below := s.under L p.high
  let low := if kind == .join && !atJoinB p.low s.concerns then [p.low]
    else if serialOk p.low below then (stepAt c (env.below L) p.low below).toList else []
  (kind, (low.filter fun m' => relatedB c env L launches m' n').map fun m' => { low := m', high := n', launches })

/-- The second part of `SerialStepsMatch` at a pair: a member of a differing
site that is not late takes the ordered effects its starter takes below. -/
def effectsMatch (c : C) (env : Env) (L : Nat) (p : Pair P) : Bool :=
  p.high.strands.all fun z => !(p.high.levelMember L z.id && serialOk p.high (.strand z.id)) ||
    match stepStrand c (env.below (L + 1)) p.high z.id with
    | .next _ e =>
      match stepStrand c (env.below L) p.low (StepSource.under L p.high (.strand z.id)).concerns with
      | .next _ e' => e == e'
      | _ => false
    | _ => true

/-- The pair after the joins that leave the machine below as it is. -/
def joined (c : C) (env : Env) (L : Nat) : Nat → Pair P → Pair P
  | 0, p => p
  | k + 1, p =>
    match (serialFrom c (env.below (L + 1)) p.high).find? fun (s, n') =>
        serialKind c p.high s == .join && relatedB c env L p.launches p.low n' with
    | some (_, n') => joined c env L k { p with high := n' }
    | none => p

/-- The first part of `SerialJoin` at a pair: each ready join of a strand that
waits at none below is a serial step. -/
def readyJoins (c : C) (env : Env) (L : Nat) (p : Pair P) : Bool :=
  p.high.strands.all fun st => !joinReadyB p.high st.id || atJoinB p.low st.id ||
    (serialOk p.high (.strand st.id) &&
      (stepAt c (env.below (L + 1)) p.high (.strand st.id)).any (relatedB c env L p.launches p.low))

/-- The three parts of `SerialBack` at a pair, a step below being matched by one
above of a source it is under, which is how the proof finds it. -/
def backB (c : C) (env : Env) (L : Nat) (p : Pair P) : Bool × Bool × Bool :=
  let lo := env.below L
  let hi := env.below (L + 1)
  let m := p.low
  let n := p.high
  let q := joined c env L 6 p
  let steps := (serialFrom c lo m).all fun (s₀, m') =>
    (serialFrom c hi q.high).any fun (s, n') => s.under L q.high == s₀ &&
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
      if !effectsMatch c env L p then some s!"ordered effects, {p.high.trace.size} events" else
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

#guard (finals carriedRead takeAll).map (·.ended) == [some [renderHeld (status 14)]]
#guard (finals carriedRead {}).map (·.ended) == [some [renderHeld (status 14)]]

/-- A site with no member, before one with members. -/
def emptySite : Script := ⟨[
  [ fun a => .write (v a "C") (.owned (u8 7)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap [] [{ cell := v a "C", family := addFamily }] (0, 2)),
    fun _ => .finish (.overlap [((1, 0), []), ((1, 0), [])] [] (0, 3)),
    fun a => exitWith (v a "C") ],
  [ fun _ => .finish (.ret []) ]
]⟩

/-- A site of the root that accumulates into `C`, beside a context that starts
one of its own, whose waiting host call writes its `p`: each binds the result
of the context it started. The contexts' starts and joins and the host's
steps fall between any two steps of the site. -/
def contextBesideSite : Script := ⟨[
  [ fun a => .write (v a "C") (.owned (u8 7)) (.finish (.goto (0, 1))),
    fun a => .finish (.start (2, 0) [] (some (v a "d")) (0, 2)),
    fun a => .finish (.overlap
      [((1, 0), [("c", .ref (v a "C")), ("x", .owned (u8 3))]),
       ((1, 0), [("c", .ref (v a "C")), ("x", .owned (u8 4))])]
      [{ cell := v a "C", family := addFamily }] (0, 3)),
    fun a => .finish (.joinOne (v a "d") (0, 4)),
    fun a => exitWith (v a "C") ],
  [ fun a => .read (v a "c") fun c => .read (v a "x") fun x =>
      match c, x with
      | .ref cp _, .owned d => .read cp fun w =>
          match w with
          | .owned w => .write cp (.owned (addCodes w d)) (.finish (.ret []))
          | _ => .outside "not a value"
      | _, _ => .outside "not a reference and a value" ],
  [ fun a => .finish (.start (3, 0) [("p", .owned (u8 0))] (some (v a "r")) (2, 1)),
    fun a => .finish (.joinOne (v a "r") (2, 2)),
    fun _ => .finish (.ret [u8 1]) ],
  [ fun a => .finish (.host "read" [] true (v a "status") [v a "p"] (3, 1)),
    fun _ => .finish (.ret [u8 2]) ]
]⟩

#guard (finals contextBesideSite MemberOrigins.valueWrite).map (·.ended) == [some [renderHeld (status 14)]]

/-- `valueWrite`, the host terminating the execution once `n` host effects
have taken effect. -/
def terminatedAfter (n : Nat) : Env :=
  let e := MemberOrigins.valueWrite
  { e with inputs := { e.inputs with termination := some (n, status 9) } }

/-- A context that accumulates two members' values into a binding of its own. -/
def addingContext (body : Nat) : List (ActId → Row Pt) :=
  [ fun a => .write (v a "C") (.owned (u8 7)) (.finish (.goto (body, 1))),
    fun a => .finish (.overlap [((3, 0), [("c", .ref (v a "C"))]), ((3, 0), [("c", .ref (v a "C"))])]
      [{ cell := v a "C", family := addFamily }] (body, 2)),
    fun _ => .finish (.ret []) ]

/-- One member of `addingContext`. -/
def addingMember : List (ActId → Row Pt) :=
  [ fun a => .read (v a "c") fun c =>
      match c with
      | .ref cp _ => .read cp fun w =>
        match w with
        | .owned x => .write cp (.owned (addCodes x (u8 3))) (.finish (.ret []))
        | _ => .outside "not a value"
      | _ => .outside "not a reference" ]

/-- Two contexts that each reach a site, so one launches while the other's
site is open. -/
def twoSites : Script := ⟨[
  [ fun _ => .finish (.start (1, 0) [] none (0, 1)), fun _ => .finish (.start (1, 0) [] none (0, 2)),
    fun _ => .finish (.join (0, 3)), fun _ => .finish (.ret []) ],
  addingContext 1, [], addingMember ]⟩

/-- A site of the root and one of a context, at two levels of nesting: each
is reached while the other is open. -/
def siteBesideContext : Script := ⟨[
  [ fun _ => .finish (.start (1, 0) [] none (0, 1)),
    fun _ => .finish (.overlap [((2, 0), []), ((2, 0), [])] [] (0, 2)),
    fun _ => .finish (.join (0, 3)), fun _ => .finish (.ret []) ],
  addingContext 1, [ fun _ => .finish (.ret []) ], addingMember ]⟩

/-- A mark of a cell that holds no value before the site. -/
def vacantMark : Script := ⟨[
  [ fun a => .finish (.overlap [((1, 0), [("c", .ref (v a "C"))]), ((2, 0), [])]
      [{ cell := v a "C", family := .mark (u8 9) }] (0, 1)),
    fun a => exitWith (v a "C") ],
  [ fun a => .read (v a "c") fun c =>
      match c with
      | .ref p _ => .write p (.owned (u8 9)) (.finish (.ret []))
      | _ => .outside "not a reference" ],
  [ fun _ => .finish (.ret []) ]
]⟩

/-- A member takes the cell's value out, reaches a site of its own and writes
the value back with 1 added, so the inner launch finds the cell empty. -/
def launchWhileTaken : Script := ⟨[
  [ fun a => .write (v a "C") (.owned (u8 5)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap [((1, 0), [("c", .ref (v a "C"))]), ((2, 0), [])]
      [{ cell := v a "C", family := addFamily }] (0, 2)),
    fun a => exitWith (v a "C") ],
  [ fun a => .read (v a "c") fun c =>
      match c with
      | .ref p _ => .consume p fun x => .write (v a "t") x (.finish (.goto (1, 1)))
      | _ => .outside "not a reference",
    fun _ => .finish (.overlap [((2, 0), []), ((2, 0), [])] [] (1, 2)),
    fun a => .read (v a "t") fun t => .read (v a "c") fun c =>
      match t, c with
      | .owned w, .ref p _ => .write p (.owned (addCodes w (u8 1))) (.finish (.ret []))
      | _, _ => .outside "not a value" ],
  [ fun _ => .finish (.ret []) ]
]⟩

/-- Two contexts that each reach a site whose two members add to a cell of
the context's own and return the cell's value: both sites are open at once, at
one level of nesting, so a join of one is taken beside the other. -/
def twoContexts : Script :=
  let context (n k : Nat) : List (ActId → Row Pt) :=
    [ fun a => .write (v a "C") (.owned (u8 k)) (.finish (.overlap
        [((3, 0), [("c", .ref (v a "C")), ("x", .owned (u8 1))]),
         ((3, 0), [("c", .ref (v a "C")), ("x", .owned (u8 2))])]
        [{ cell := v a "C", family := addFamily }] (n, 1))),
      fun a => .read (v a "C") fun w =>
        match w with
        | .owned w => .finish (.ret [w])
        | _ => .outside "not a value" ]
  ⟨[
  [ fun a => .finish (.start (1, 0) [] (some (v a "x")) (0, 1)),
    fun a => .finish (.start (2, 0) [] (some (v a "y")) (0, 2)),
    fun a => .finish (.joinOne (v a "x") (0, 3)),
    fun a => .finish (.joinOne (v a "y") (0, 4)),
    fun a => .read (v a "x") fun x => .read (v a "y") fun y =>
      match x, y with
      | .owned x, .owned y => .write (v a "z") (.owned (addCodes x y)) (.finish (.goto (0, 5)))
      | _, _ => .outside "not a value",
    fun a => exitWith (v a "z") ],
  context 1 10, context 2 20,
  [ fun a => .read (v a "c") fun c => .read (v a "x") fun x =>
      match c, x with
      | .ref cp _, .owned d => .read cp fun w =>
        match w with
        | .owned w => .write cp (.owned (addCodes w d)) (.finish (.ret []))
        | _ => .outside "not a value"
      | _, _ => .outside "not a reference" ]
]⟩

#guard (finals twoContexts takeAll).map (·.ended) == [some [renderHeld (status 36)]]
#guard (finals twoContexts {}).map (·.ended) == [some [renderHeld (status 36)]]

/-- Two contexts that go on for ever. -/
def twoLoops : Script := ⟨[
  [ fun _ => .finish (.start (1, 0) [] none (0, 1)), fun _ => .finish (.goto (0, 1)) ],
  [ fun _ => .finish (.goto (1, 0)) ]
]⟩

/-- Every site taken, the first member's host effect first and the host's
termination after it. -/
def terminatedBetween : Env :=
  { inputs := { hostOutcome := outcomes, hostOrder := [[0], [1]], firstEnd := [[]],
                termination := some (1, status 9) },
    overlap := fun _ _ => true }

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
-- Starts, joins of one binding and the host's steps, its termination among
-- them, at every machine of a site that accumulates.
#guard partsHold contextBesideSite MemberOrigins.valueWrite 0 [.rows, .calls, .launch, .join, .others]
#guard partsHold contextBesideSite (terminatedAfter 0) 0 [.rows, .calls, .launch, .join, .others]
#guard partsHold contextBesideSite (terminatedAfter 2) 0 [.rows, .calls, .launch, .join, .others]
-- A launch while a differing site of another context is open: at that level, and
-- at the level below, whose sites both sides take.
#guard partsHold twoSites takeAll 1 [.rows, .calls, .launch, .join, .others]
#guard partsHold siteBesideContext takeAll 1 [.rows, .calls, .launch, .join, .others]
#guard partsHold siteBesideContext takeAll 0 [.rows, .calls, .launch, .join, .others]
-- A launch at a cell that holds no value before the site.
#guard partsHold vacantMark takeAll 0 [.calls, .launch, .join]
-- A launch in a member that took the value of the cell its own site lists out.
#guard partsHold launchWhileTaken takeAll 0 [.rows, .calls, .launch, .join]
#guard partsHold launchWhileTaken takeAll 1 [.rows, .calls, .launch, .join]
-- Two sites of one level open at once, in two contexts whose results the root
-- joins: each join is taken beside the other's open site.
#guard partsHold twoContexts takeAll 1 [.rows, .calls, .launch, .join, .others]
-- Two contexts that each repeat a row that changes nothing: after the step of
-- one above, a step of the other below also leaves related machines, since
-- `LevelRelated` leaves out how many steps a strand took. So `SerialStepsMatch`
-- names the source below.
#guard (afterSources twoLoops takeAll [.strand []]).any fun m =>
  match stepAt twoLoops (takeAll.below 1) m (.strand [0]), stepAt twoLoops (takeAll.below 0) m (.strand []) with
  | some n', some m' => relatedB twoLoops takeAll 0 [] m n' && relatedB twoLoops takeAll 0 [] m' n'
  | _, _ => false
-- The host's termination takes the place after the first member's host effect,
-- so the second member's host call, which does not wait, is never in turn at
-- either level: both executions end there, before the join.
#guard partsHold twoHosts terminatedBetween 0 [.rows, .calls, .launch, .others]
#guard (statesOf twoHosts terminatedBetween 30).any fun m =>
  (match stepStrand twoHosts terminatedBetween m [1] with
    | .next _ e => e.contains .host
    | _ => false) &&
  (stepAt twoHosts terminatedBetween m (.strand [1])).isNone && (stepAt twoHosts terminatedBetween m .terminate).isSome
-- The first member never returns, so no join is taken.
#guard partsHold stuckMember takeAll 0 [.rows, .launch]
-- The walk refuses the member that names its copy and the member whose steps
-- depend on the cell's value, which the premises exclude.
#guard !partsHold copyWrite takeAll 0 []
#guard !partsHold divergentCell firstHost 0 []

/-! ## A member between the steps of one contribution -/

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

/-- The first member's run alone from the launch after `steps` steps of the
root, its copy holding `x`: what it shows, whether it returned, and its copy. -/
def contributed (c : Script) (x : Owned) (steps : Nat := 2) : Option (List Event × Bool × Option String) :=
  (afterSteps c takeAll (List.replicate steps [])).map fun m =>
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
#guard (finals takenCell takeAll).map (·.ended) == [some [renderHeld (status 6)]]
#guard (finals takenCell {}).map (·.ended) == [some [renderHeld (status 6)]]
#guard (finals refInCell takeAll).map (·.ended) == [some [renderHeld (status 6)]]
#guard (finals refInCell {}).map (·.ended) == [none]
#guard partsHold takenCell takeAll 0 [.rows, .calls, .launch, .join]
-- No strand is stuck under either choice of `takenCell`. In order the row of
-- `refInCell` that writes the reference is, though taken none is, so
-- `ChoiceFaithful` does not hold of it.
#guard neverStuck takenCell takeAll && neverStuck takenCell {}
#guard neverStuck refInCell takeAll && !neverStuck refInCell {}

/-- The machines the serial executions of `c` reach from those given, each
with its launches by origins of length 0. -/
def withLaunches (c : Script) : Nat → List (Machine Pt × List (Launch Pt)) → List (Machine Pt × List (Launch Pt))
  | 0, ms => ms
  | k + 1, ms =>
    if ms.isEmpty then [] else
    ms ++ withLaunches c k (ms.flatMap fun (n, ls) =>
      (serialFrom c takeAll n).map fun (s, n') => (n', withLaunch c 0 ls n n' s))

/-- Whether some machine of `c` has a site that is open but for what a copy
holds, which cannot be put into its cell. -/
def copyMisfits (c : Script) : Bool :=
  (withLaunches c 30 [(Machine.start c, [])]).any fun (n, ls) => ls.any fun l =>
    (openAt true c takeAll n l).isEmpty && !(openAt false c takeAll n l).isEmpty

-- While the copy of `refInCell` holds the reference its site is not open. An
-- empty copy fits the cell of `takenCell`.
#guard copyMisfits refInCell
#guard !copyMisfits takenCell

end Probe.NestingLevels
