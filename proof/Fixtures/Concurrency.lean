import Whitefoot.PremiseForms
import Fixtures.Examples

/-!
# Scripts that drive the machine through chapter 12

Each overlap instance runs under the choice that overlaps nothing and under a
choice that takes its sites, through every interleaving of its strands
(`explore`), and each `#guard` fails the build when the machine or a
judgment of `Permission.lean` gives another outcome. The judgments read
views over constant paths (`Path'`), with a derivation that proves two
paths disjoint exactly when neither is a prefix of the other (`pathJudges`),
which is sound for such paths. `explore` and the tests of its results read
any code whose points have an equality; `Fixtures/OverlapCaseTrees.lean` runs
them on the first case of automatic overlap too.
-/

namespace Probe.Concurrency

open Kernel Probe

variable {C P : Type} [Code C P] [BEq P]

/-! ## The explorer -/

mutual
/-- A value written out, to compare stores. -/
partial def renderOwned : Owned → String
  | .int b s n => s!"i{b}{if s then "s" else "u"}:{n}"
  | .float w b => s!"f{w}:{b}"
  | .unit => "()"
  | .handle (s, n) => s!"h{s}.{n}"
  | .agg h t ps => s!"[{if h then "heap " else ""}{t}|{renderParts ps}]"
  | .keyed entries => "keys[" ++ renderEntries entries ++ "]"

partial def renderEntries : Sparse → String
  | .nil (.map numbers) => if numbers then "numbers" else ""
  | .nil (.filled w) => "else " ++ renderParts w.parts
  | .cell gap ps rest => s!"{gap}({renderParts ps})" ++ renderEntries rest

/-- An aggregate's parts written out. -/
partial def renderParts : Parts → String
  | .nil => ""
  | .vacant r => "_," ++ renderParts r
  | .full x r => renderOwned x ++ "," ++ renderParts r
end

/-- What a root holds, written out. -/
def renderHeld : Held → String
  | .owned x => renderOwned x
  | .ref p _ => s!"ref {reprStr p}"
  | .range b es _ => s!"range {reprStr b} {reprStr es}"

/-- A host execution event's kind, written out as the history shows it
(`EvKind.observed`). -/
def renderKind : EvKind → String
  | .hostCall fn args k => s!"call {fn} {args.map renderOwned} {k}"
  | .hostProduce k v ws => s!"produce {k} {renderHeld v} {ws.map renderHeld}"
  | .hostResume k => s!"resume {k}"
  | .hostNow fn args k v ws accs =>
    s!"now {fn} {args.map renderOwned} {k} {renderHeld v} {ws.map renderHeld} {reprStr accs}"
  | .ended => "ended"
  | .hostTermination v => s!"termination {renderHeld v}"
  | _ => "not a host event"

/-- What a final machine shows: its end, every root's value in one order,
and its history as an execution that overlaps nothing gives it. -/
structure Seen where
  ended : Option String
  store : List String
  history : List String
  deriving BEq, Repr

/-- What a machine shows. -/
def seen (m : Machine P) : Seen :=
  { ended := m.ended.map renderHeld,
    store := ((m.store.roots.map fun (r, h) => s!"{reprStr r}={renderHeld h}").toArray.qsort
      (fun a b => decide (a < b))).toList,
    history := (history m.trace).map fun e => s!"{reprStr e.proj.1} {renderKind e.proj.2}" }

/-- The final machines of every interleaving from `m`: each step of a
strand or of the host the inputs allow is tried, and a machine where none is
allowed is final. `none` when some interleaving is longer than `fuel`
steps. -/
def explore (c : C) (env : Env) : Nat → Machine P → Option (List (Machine P))
  | 0, _ => none
  | fuel + 1, m =>
    let sources := m.strands.flatMap (fun st => [StepSource.strand st.id, StepSource.host st.id]) ++ [StepSource.terminate]
    let next := sources.filterMap fun a => stepAt c env m a
    if next.isEmpty then some [m]
    else
      next.foldl
        (fun acc m' =>
          match acc, explore c env fuel m' with
          | some xs, some ys => some (xs ++ ys)
          | _, _ => none)
        (some [])

/-- What the finals of every interleaving show, each once; `[]` when the
search ran out of fuel. -/
def finals (c : C) (env : Env) (fuel : Nat := 80) : List Seen :=
  match explore c env fuel (Machine.start c) with
  | some ms => (ms.map seen).eraseDups
  | none => []

/-- Whether the trace of the interpreter's run is free of races. One
interleaving is enough for the instances below: their members make no shared
effect and start no strand of each other, so no order of [EXEC-4] relates two
members' accesses in any interleaving, and a conflict between them shows in
every trace. -/
def raceFree (c : C) (env : Env) : Bool :=
  !races (traceOf (run c env))

/-- Every interleaving of both choices ends alike, with one final, and the
choice that takes the sites has no race. -/
def sameUnderBoth (c : C) (taken : Env) (base : Env := {}) : Bool :=
  let a := finals c base
  a.length == 1 && a == finals c taken && raceFree c taken

/-- The choice that takes every overlap site. -/
def takeAll : Env := { overlap := fun _ _ => true }

/-- The final machine of one run. -/
def machineOf : Outcome P → Machine P
  | .ended _ m => m
  | .stopped _ m => m
  | .outOfFuel m => m

/-! ## Judgment views over constant paths -/

/-- A constant path of the views: a root's name, then its steps. -/
abbrev Path' := List String

/-- The judgment of a certificate's steps in the fixtures: each step forms,
none repeats another, and each is derived, stating no relation the
fixtures' derivation reads. Part L10's probes (`Fixtures/Certificates.lean`)
judge steps themselves; these probe how a separation certificate's verdict
is reached once its steps hold. -/
def holdingSteps : StepJudge where
  form us := .ok (us.zipIdx.map fun (_, i) =>
    { index := i, derived := .rel (.cmp .le (.lit 64 true 0) (.lit 64 true 0)), key := toString i })
  derive fs := .ok (fs.map (·.derived))

/-- The derivation of the fixtures: two constant paths are proved disjoint
when neither is a prefix of the other, which the basis decides, and the
listed pairs, which a loop's binder separates through a fact, are proved too
but not by the basis; a member's obligations are proved unless `unproved`
says they are not. -/
def pathJudges (separated : List (Path' × Path') := []) (identities : List String := ["tens"])
    (unproved : Member Path' → Bool := fun _ => false) : Judges Path' :=
  let sep : Path' → Path' → Derived := fun p q =>
    if separated.contains (p, q) then .proved
    else if p.isPrefixOf q || q.isPrefixOf p then .unproved else .proved
  { separate := sep, obligations := fun m => if unproved m then .unproved else .proved,
    separateWith := fun _ => sep, steps := fun _ => holdingSteps,
    basis := fun p q => !(p.isPrefixOf q || q.isPrefixOf p),
    identity := fun _ row => identities.contains row,
    body := fun _ _ => [], callees := [], next := fun _ => [], oneWord := fun _ => false, nodes := [],
    holdsHandle := fun _ => false }

/-- A write of a path. -/
def wr (p : Path') : FootAccess Path' := { use := .write, place := some p }

/-- A read of a path. -/
def rd (p : Path') : FootAccess Path' := { use := .read, place := some p }

/-! ### What a callee's body leaves a cell (PAR-4) -/

/-- Judges whose callee `mark` writes one mark, reads the old value and reads
a measure, which `reached` says its writes may change, and whose `forward`
passes the referent on to `mark`. -/
def markingJudges (reached : Bool) (second : String := "k") : Judges Path' :=
  { (pathJudges) with
    body := fun f x => match f, x.param with
      | "mark", "p" => [.measureRead reached, .oldRead true, .mark "k" true]
      | "forward", "p" => [.call "mark" "p"]
      | "both", "p" => [.mark second true, .call "mark" "p"]
      | "swapped", "p" => [.call "swapped" "q"]
      | "swapped", "q" => [.mark "k" true]
      | "empty", "p" => []
      | "alsoEmpty", "p" => [.call "empty" "p", .mark "k" true]
      | "alsoCycle", "p" => [.mark "k" true, .call "alsoCycle" "p"]
      | "missing", "p" => [.mark "k" true, .call "absent" "p"]
      | "absent", "p" => [.mark "k" true]
      | "cycle", "p" => [.call "cycle" "p"]
      | _, _ => [.other],
    callees := [("mark", "p"), ("forward", "p"), ("both", "p"), ("swapped", "p"), ("swapped", "q"), ("cycle", "p"),
      ("empty", "p"), ("alsoEmpty", "p"), ("alsoCycle", "p"), ("missing", "p")] }

/-- An iteration that passes the one cell to `callee`. -/
def callsOn (callee : String) : Member Path' :=
  { accesses := [{ use := .cellRead 0 true, place := some ["C"] }, { use := .callWrite 0 callee "p", place := some ["C"] }] }

#guard (markingJudges false).loopPermits (callsOn "mark")
#guard (markingJudges false).loopPermits (callsOn "forward")
#guard (markingJudges false).loopPermits (callsOn "both")
-- A function that passes one reference on to itself as its other parameter
-- comes back to no parameter; one that passes it on as the same one does.
#guard (markingJudges false).loopPermits (callsOn "swapped")
#guard !(markingJudges false).loopPermits (callsOn "cycle")
#guard !(markingJudges false).loopPermits (callsOn "empty")
#guard (markingJudges false).loopPermits (callsOn "alsoEmpty")
#guard !(markingJudges false).loopPermits (callsOn "alsoCycle")
#guard !(markingJudges false).loopPermits (callsOn "missing")
-- A write that may change the measure read, and two marks of one cell.
#guard !(markingJudges true).loopPermits (callsOn "mark")
#guard !(markingJudges true).loopPermits (callsOn "forward")
#guard !(markingJudges false "j").loopPermits (callsOn "both")

/-- Two `u8` codes as an aggregate of two parts. -/
def pair (p q : Int) : Owned := Owned.agg false 0 (.full (u8 p) (.full (u8 q) .nil))

/-- A part of a binding of the root's first activation. -/
def at' (a : ActId) (name : String) (i : Nat) : Place := ⟨.binding a name, [i]⟩

/-- Exit with the two codes of `A` as tens and units. -/
def exitTens (a : ActId) : Row Pt :=
  .read (at' a "A" 0) fun x => .read (at' a "A" 1) fun y =>
    match x, y with
    | .owned (.int _ _ p), .owned (.int _ _ q) => .finish (.ret [(statusOwned (p * 10 + q))])
    | _, _ => .outside "not a code"

/-- Write `x` through the reference `r` of the activation. -/
def writeThrough (a : ActId) (x : Held) (next : Pt) : Row Pt :=
  .read (v a "r") fun r =>
    match r with
    | .ref p _ => .write p x (.finish (.goto next))
    | _ => .outside "not a reference"

/-! ## The instances -/

/-- Two members each write their own part of `A`, through a reference. -/
def localWrite : Script := ⟨[
  [ fun a => .write (v a "A") (.owned (pair 0 0)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      [((1, 0), [("r", .ref (at' a "A" 0)), ("x", .owned (u8 1))]),
       ((1, 0), [("r", .ref (at' a "A" 1)), ("x", .owned (u8 2))])] [] (0, 2)),
    exitTens ],
  [ fun a => .read (v a "x") fun x => writeThrough a x (1, 1),
    fun _ => .finish (.ret []) ]
]⟩

#guard (pathJudges).runPermits [{ accesses := [wr ["A", "0"]] }, { accesses := [wr ["A", "1"]] }]
#guard sameUnderBoth localWrite takeAll
#guard (finals localWrite takeAll).map (·.ended) == [some (renderHeld (status 12))]

/-- Two members both read `X` and write what they read to their own part of
`A`. -/
def readRead : Script := ⟨[
  [ fun a => .write (v a "X") (.owned (u8 5)) (.finish (.goto (0, 1))),
    fun a => .write (v a "A") (.owned (pair 0 0)) (.finish (.goto (0, 2))),
    fun a => .finish (.overlap
      [((1, 0), [("r", .ref (at' a "A" 0)), ("x", .ref (v a "X"))]),
       ((1, 0), [("r", .ref (at' a "A" 1)), ("x", .ref (v a "X"))])] [] (0, 3)),
    exitTens ],
  [ fun a => .read (v a "x") fun x =>
      match x with
      | .ref p _ => .read p fun y => writeThrough a y (1, 1)
      | _ => .outside "not a reference",
    fun _ => .finish (.ret []) ]
]⟩

#guard (pathJudges).runPermits
  [{ accesses := [rd ["X"], wr ["A", "0"]] }, { accesses := [rd ["X"], wr ["A", "1"]] }]
#guard sameUnderBoth readRead takeAll
#guard (finals readRead takeAll).map (·.ended) == [some (renderHeld (status 55))]

/-- The views of `reduction` (`Examples.lean`): each member reads `C[0]` only
as the old value of its accumulation through `tens`, and the first marks
`M[0]`. -/
def reductionViews : List (Member Path') :=
  [ { accesses := [{ use := .cellRead 0 true, place := some ["C", "0"] },
                   { use := .opWrite 0 "tens" true true, place := some ["C", "0"] },
                   { use := .markWrite 1 "true" true, place := some ["M", "0"] }] },
    { accesses := [{ use := .cellRead 0 true, place := some ["C", "0"] },
                   { use := .opWrite 0 "tens" true true, place := some ["C", "0"] }] } ]

#guard (pathJudges).runPermits reductionViews
#guard sameUnderBoth reduction takeAll
#guard (finals reduction takeAll).map (·.ended) == [some (renderHeld (status 134))]

-- Without the row's accumulation identity the members only write `C[0]`, a
-- pair of writes of one place, and the judgment refuses them.
#guard !(pathJudges (identities := [])).runPermits reductionViews

/-- Take an input value into the place the reference `r` of the activation
names. -/
def inputThrough (a : ActId) (next : Pt) : Row Pt :=
  .read (v a "r") fun r =>
    match r with
    | .ref p _ => .finish (.input p next)
    | _ => .outside "not a reference"

/-- Two members each take an input value, keyed by the member's origin, into
their own part of `A`. -/
def memberInput : Script := ⟨[
  [ fun a => .write (v a "A") (.owned (pair 0 0)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      [((1, 0), [("r", .ref (at' a "A" 0))]), ((1, 0), [("r", .ref (at' a "A" 1))])] [] (0, 2)),
    exitTens ],
  [ fun a => inputThrough a (1, 1),
    fun _ => .finish (.ret []) ]
]⟩

/-- Input values that tell origins apart: an origin's digits, each plus one,
in base 4, plus the count. -/
def byOrigin : StrandId → Nat → Held :=
  fun o n => .owned (u8 (Int.ofNat (o.foldl (fun acc d => acc * 4 + d + 1) 0 + n)))

#guard sameUnderBoth memberInput { takeAll with inputs := { inputValue := byOrigin } }
  { inputs := { inputValue := byOrigin } }
-- Member `[0]` takes 1 and member `[1]` takes 2 under both choices.
#guard (finals memberInput { inputs := { inputValue := byOrigin } }).map (·.ended) ==
  [some (renderHeld (status 12))]

/-- Two members each create a frozen object and store its handle in their own
part of `A`; the object's identity is the member origin's. -/
def memberCreate : Script := ⟨[
  [ fun a => .write (v a "A") (.owned (pair 0 0)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      [((1, 0), [("r", .ref (at' a "A" 0))]), ((1, 0), [("r", .ref (at' a "A" 1))])] [] (0, 2)),
    fun a => .read (at' a "A" 0) fun x => .read (at' a "A" 1) fun y =>
      match x, y with
      | .owned (.handle (p, _)), .owned (.handle (q, _)) =>
        .finish (.ret [(statusOwned (Int.ofNat (p.headD 9 * 10 + q.headD 9)))])
      | _, _ => .outside "not a handle" ],
  [ fun a => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .finish (.create .frozen Owned.handles (u8 7) p (1, 1))
      | _ => .outside "not a reference",
    fun _ => .finish (.ret []) ]
]⟩

#guard sameUnderBoth memberCreate takeAll
-- The objects are `([0], 0)` and `([1], 0)` under both choices.
#guard (finals memberCreate takeAll).map (·.ended) == [some (renderHeld (status 1))]

/-- An outer site of two members, the first of which reaches an inner site of
two members; every innermost member takes an input value. -/
def nested : Script := ⟨[
  [ fun a => .write (v a "A") (.owned (Owned.agg false 0 (.full (u8 0) (.full (u8 0) (.full (u8 0) .nil)))))
      (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      [((1, 0), [("r0", .ref (at' a "A" 0)), ("r1", .ref (at' a "A" 1))]),
       ((3, 0), [("r", .ref (at' a "A" 2))])] [] (0, 2)),
    fun a => .read (at' a "A" 0) fun x => .read (at' a "A" 1) fun y => .read (at' a "A" 2) fun z =>
      match x, y, z with
      | .owned (.int _ _ p), .owned (.int _ _ q), .owned (.int _ _ r) =>
        .finish (.ret [(statusOwned (p * 100 + q * 10 + r))])
      | _, _, _ => .outside "not a code" ],
  [ fun a => .read (v a "r0") fun r0 => .read (v a "r1") fun r1 =>
      .finish (.overlap [((2, 0), [("r", r0)]), ((2, 0), [("r", r1)])] [] (1, 1)),
    fun _ => .finish (.ret []) ],
  [ fun a => inputThrough a (2, 1),
    fun _ => .finish (.ret []) ],
  [ fun a => inputThrough a (3, 1),
    fun _ => .finish (.ret []) ]
]⟩

/-- The inner site, reached by origin `[0]`, taken; the outer site, reached by
the root, not. -/
def innerOnly : Env := { overlap := fun o _ => !o.isEmpty, inputs := { inputValue := byOrigin } }

-- The inner members are `[0, 0]` and `[0, 1]` and take 5 and 6 whether or not
-- the outer site is taken, and the outer second member `[1]` takes 2.
#guard sameUnderBoth nested { takeAll with inputs := { inputValue := byOrigin } } innerOnly
#guard sameUnderBoth nested innerOnly { inputs := { inputValue := byOrigin } }
#guard (finals nested innerOnly).map (·.ended) == [some (renderHeld (status 562))]

/-- Accumulate the value `x` into the cell the reference `c` names, through
`tens`. -/
def accumulateX (a : ActId) (next : Pt) : Row Pt :=
  .read (v a "x") fun x => .read (v a "c") fun r =>
    match x, r with
    | .owned d, .ref p _ => .read p fun old =>
      match old with
      | .owned w => .write p (.owned (tens w d)) (.finish (.goto next))
      | _ => .outside "not a cell"
    | _, _ => .outside "not a reference"

/-- Both sites accumulate into C. The first outer member launches two
children contributing 1 and 2. Its sibling contributes 3. -/
def nestedAccumulationWith (initial : Int) (family : Family) (body : ActId → Pt → Row Pt) : Script := ⟨[
  [ fun a => .write (v a "C") (.owned (u8 initial)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      [((1, 0), [("c", .ref (v a "C"))]), ((2, 0), [("c", .ref (v a "C")), ("x", .owned (u8 3))])]
      [{ cell := v a "C", family }] (0, 2)),
    fun a => .read (v a "C") fun x => .finish (.ret [(match x with
      | .owned (.int _ _ c) => statusOwned c
      | _ => statusOwned 0)]) ],
  [ fun a => .read (v a "c") fun c =>
      match c with
      | .ref p _ => .finish (.overlap [((2, 0), [("c", c), ("x", .owned (u8 1))]),
                                     ((2, 0), [("c", c), ("x", .owned (u8 2))])]
          [{ cell := p, family }] (1, 1))
      | _ => .outside "not a reference",
    fun _ => .finish (.ret []) ],
  [ fun a => body a (2, 1),
    fun _ => .finish (.ret []) ]
]⟩

/-- Decimal digits expose the order of reduction. The inner join writes
12 to the outer member's copy and the outer join leaves 123 in C. -/
def nestedAccumulation := nestedAccumulationWith 0 (.op (u8 0) tens) accumulateX

#guard sameUnderBoth nestedAccumulation takeAll
#guard (finals nestedAccumulation takeAll).map (·.ended) == [some (renderHeld (status 123))]

/-- A site of two members in the block of an atomic statement, each writing
its own element of the object's state through a reference; the members reach
the state through the statement their starter executes [SHARE-3]. -/
def siteInStatement : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (pair 0 0) (v a "s") (0, 1)),
    fun a => .read (v a "s") (handleOf fun o => .finish (.atomicBegin o {} (0, 2))),
    fun a => .read (v a "s") (handleOf fun o => .finish (.overlap
      [((1, 0), [("r", .ref ⟨.state o, [0]⟩), ("x", .owned (u8 1))]),
       ((1, 0), [("r", .ref ⟨.state o, [1]⟩), ("x", .owned (u8 2))])] [] (0, 3))),
    fun a => .read (v a "s") (handleOf fun o => .read ⟨.state o, [0]⟩ fun x => .read ⟨.state o, [1]⟩ fun y =>
      match x, y with
      | .owned (.int _ _ p), .owned (.int _ _ q) =>
        .write (v a "seen") (.owned (u8 (p * 10 + q))) (.finish (.atomicEnd (0, 4)))
      | _, _ => .outside "not a code"),
    fun a => .read (v a "seen") fun x => .finish (.ret [(match x with
      | .owned (.int _ _ c) => statusOwned c
      | _ => statusOwned 0)]) ],
  [ fun a => .read (v a "x") fun x => writeThrough a x (1, 1),
    fun _ => .finish (.ret []) ]
]⟩

#guard sameUnderBoth siteInStatement takeAll
#guard (finals siteInStatement takeAll).map (·.ended) == [some (renderHeld (status 12))]

/-- Each member calls a function that takes an input value into the member's
part of `A`: the callee's activation executes for the member [WAIT-2], so the
input is keyed by the member's origin under both choices. -/
def callInMember : Script := ⟨[
  [ fun a => .write (v a "A") (.owned (pair 0 0)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      [((1, 0), [("r", .ref (at' a "A" 0))]), ((1, 0), [("r", .ref (at' a "A" 1))])] [] (0, 2)),
    exitTens ],
  [ fun a => .read (v a "r") fun r => .finish (.call (2, 0) [("r", r)] [] (1, 1)),
    fun _ => .finish (.ret []) ],
  [ fun a => inputThrough a (2, 1),
    fun _ => .finish (.ret []) ]
]⟩

#guard sameUnderBoth callInMember { takeAll with inputs := { inputValue := byOrigin } }
  { inputs := { inputValue := byOrigin } }
#guard exitOf (run callInMember { inputs := { inputValue := byOrigin } }) == some 12

/-- Four zero codes. -/
def fourZeros : Owned :=
  Owned.agg false 0 (.full (u8 0) (.full (u8 0) (.full (u8 0) (.full (u8 0) .nil))))

/-- The root reaches two sites in turn, each of two members that take an
input value into their own part of `A`. -/
def twoSites : Script := ⟨[
  [ fun a => .write (v a "A") (.owned fourZeros) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      [((1, 0), [("r", .ref (at' a "A" 0))]), ((1, 0), [("r", .ref (at' a "A" 1))])] [] (0, 2)),
    fun a => .finish (.overlap
      [((1, 0), [("r", .ref (at' a "A" 2))]), ((1, 0), [("r", .ref (at' a "A" 3))])] [] (0, 3)),
    fun a => .read (at' a "A" 0) fun w => .read (at' a "A" 1) fun x =>
      .read (at' a "A" 2) fun y => .read (at' a "A" 3) fun z =>
      .finish (.ret [(match w, x, y, z with
        | .owned (.int _ _ p), .owned (.int _ _ q), .owned (.int _ _ r), .owned (.int _ _ s) =>
          statusOwned (p * 1000 + q * 100 + r * 10 + s)
        | _, _, _, _ => statusOwned 0)]) ],
  [ fun a => inputThrough a (1, 1),
    fun _ => .finish (.ret []) ]
]⟩

/-- The choice that takes only the root's second site. -/
def secondSiteOnly : Env :=
  { overlap := fun o n => o.isEmpty && n == 1, inputs := { inputValue := byOrigin } }

#guard sameUnderBoth twoSites secondSiteOnly { inputs := { inputValue := byOrigin } }
#guard exitOf (run twoSites secondSiteOnly) == some 1234
-- The first site, not taken, still counts: the second is site 1, and only its
-- members are recorded as taken.
#guard (machineOf (run twoSites secondSiteOnly)).members.map (fun (o, k) => (o, k.site, k.taken)) ==
  [([0], 0, false), ([1], 0, false), ([2], 1, true), ([3], 1, true)]

/-! ## What the statements take of a site

Each instance below is one the statements of `Concurrency.lean` leave out by
a premise or a condition, with the machine's behavior that makes it needed. -/

/-- `PermissionKeepsInOrder` (a) decided over one instance's interleavings:
every final that overlaps nothing and in which every member returned is a
final of the choice `env` makes, with the same store, end and history, and
some final is. -/
def inOrderFinalsMatched (c : C) (env : Env) : Bool :=
  match explore c env.inOrder 80 (Machine.start c) with
  | some ms =>
    let a := (ms.filter membersReturnedB).map seen
    let b := finals c env
    !a.isEmpty && !b.isEmpty && a.all fun f => b.contains f
  | none => false

/-- The observables of each final [EXEC-7]: the way it ends and its
history. -/
def observablesOf (c : C) (env : Env) : List (Option String × List String) :=
  ((finals c env).map fun s => (s.ended, s.history)).eraseDups

#guard inOrderFinalsMatched localWrite takeAll
#guard inOrderFinalsMatched reduction takeAll
#guard inOrderFinalsMatched nestedAccumulation takeAll

/-- The first member reads a binding its activation does not have, so its
first step is not defined; the second writes its own part of `A`. -/
def stuckMember : Script := ⟨[
  [ fun a => .write (v a "A") (.owned (pair 0 0)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      [((2, 0), []), ((1, 0), [("r", .ref (at' a "A" 1)), ("x", .owned (u8 2))])] [] (0, 2)),
    exitTens ],
  [ fun a => .read (v a "x") fun x => writeThrough a x (1, 1),
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "missing") fun _ => .finish (.goto (2, 1)),
    fun _ => .finish (.ret []) ]
]⟩

#guard (pathJudges).runPermits [{ accesses := [] }, { accesses := [wr ["A", "1"]] }]
-- Neither choice ends, and neither has a host event; taken, the second member
-- runs and writes `A[1]` while the first is stuck, so the stores differ: the
-- final that overlaps nothing has the first member's frame left on the root
-- strand, and (a) is stated of finals whose members all returned.
#guard observablesOf stuckMember {} == observablesOf stuckMember takeAll
#guard observablesOf stuckMember {} == [(none, [])]
#guard (finals stuckMember {}).map (·.store) != (finals stuckMember takeAll).map (·.store)
#guard (explore stuckMember {} 80 (Machine.start stuckMember)).map
  (fun ms => ms.all fun m => !membersReturnedB m) == some true

/-- The sum of two codes: an operation with an accumulation identity, `0`. -/
def addCodes : Owned → Owned → Owned
  | .int b s p, .int _ _ q => .int b s (p + q)
  | acc, _ => acc

/-- Exit with the code a place holds. -/
def exitWith (p : Place) : Row Pt :=
  .read p fun x => .finish (.ret [(match x with
    | .owned (.int _ _ c) => statusOwned c
    | _ => statusOwned 0)])

/-- Write `op old d` to `p`, from the value `old` read from it. -/
def writeCombined (op : Owned → Owned → Owned) (p : Place) (d : Owned) (next : Control Pt) :
    Held → Row Pt
  | .owned w => .write p (.owned (op w d)) (.finish next)
  | _ => .outside "not a cell"

/-- Accumulate `x` into the cell the reference `c` names, by `op`. -/
def accumulateBy (op : Owned → Owned → Owned) (a : ActId) (next : Pt) : Row Pt :=
  .read (v a "x") fun x => .read (v a "c") fun c =>
    match x, c with
    | .owned d, .ref p _ => .read p (writeCombined op p d (.goto next))
    | _, _ => .outside "not a reference"

/-- Two members accumulate 3 and 4 into `C` at a site whose code lists the
cells `cells`. -/
def accumulateInto (cells : ActId → List Cell) : Script := ⟨[
  [ fun a => .write (v a "C") (.owned (u8 0)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      [((1, 0), [("c", .ref (v a "C")), ("x", .owned (u8 3))]),
       ((1, 0), [("c", .ref (v a "C")), ("x", .owned (u8 4))])] (cells a) (0, 2)),
    fun a => exitWith (v a "C") ],
  [ fun a => accumulateBy addCodes a (1, 1),
    fun _ => .finish (.ret []) ]
]⟩

/-- Each member's view: it reads `C` only as its accumulation's old value and
accumulates by `add`. -/
def accumulatorView : Member Path' :=
  { accesses := [{ use := .cellRead 0 true, place := some ["C"] },
                 { use := .opWrite 0 "add" true true, place := some ["C"] }] }

#guard (pathJudges (identities := ["add"])).runPermits [accumulatorView, accumulatorView]
-- The view accumulates cell 0. With the code listing it, both choices end
-- with 7 and no race.
#guard ((SiteView.run [accumulatorView, accumulatorView]).acc (pathJudges (identities := ["add"])) 0).isSome
#guard sameUnderBoth (accumulateInto fun a => [{ cell := v a "C", family := .op (u8 0) addCodes }]) takeAll
#guard exitOf (run (accumulateInto fun a => [{ cell := v a "C", family := .op (u8 0) addCodes }]) takeAll) ==
  some 7
-- With the code listing no cell, the members reach `C` itself and race when
-- taken: `SitesFaithfulIn` (1) leaves this code out, its view accumulating a
-- cell the code does not list.
#guard !raceFree (accumulateInto fun _ => []) takeAll

/-- The first member makes a waiting host call and writes its outcome to its
own part of `A`; the second writes its own part. -/
def waitingMember : Script := ⟨[
  [ fun a => .write (v a "A") (.owned (pair 0 0)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      [((2, 0), [("r", .ref (at' a "A" 0))]), ((1, 0), [("r", .ref (at' a "A" 1)), ("x", .owned (u8 2))])]
      [] (0, 2)),
    exitTens ],
  [ fun a => .read (v a "x") fun x => writeThrough a x (1, 1),
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .finish (.host "read" [] true p [] (2, 1))
      | _ => .outside "not a reference",
    fun _ => .finish (.ret []) ]
]⟩

/-- Host outcomes of code 1. -/
def outcomeOne : Env := { inputs := { hostOutcome := fun _ _ => .owned (u8 1) } }

-- In order the waiting call completes and the execution ends with 12; taken,
-- the member stops at its waiting call [PAR-1]. A view that says the member
-- may wait is refused, so `SitesFaithfulIn` (2) leaves out the view that says
-- it does not.
#guard (finals waitingMember outcomeOne).map (·.ended) == [some (renderHeld (status 12))]
#guard (finals waitingMember { outcomeOne with overlap := fun _ _ => true }).map (·.ended) == [none]
#guard (pathJudges).runPermits [{ accesses := [wr ["A", "0"]] }, { accesses := [wr ["A", "1"]] }]
#guard !(pathJudges).runPermits [{ accesses := [wr ["A", "0"]], mayWait := true }, { accesses := [wr ["A", "1"]] }]

/-- Judges under which the paths below `H` hold a shared handle, and a place
that is not resolved may. -/
def handleJudges : Judges Path' :=
  { pathJudges with holdsHandle := fun p => p.all fun q => q.head? == some "H" }

/-- The write of a binding its member defines. -/
def defining (p : Path') : FootAccess Path' := { wr p with defines := true }

-- A member that writes or consumes an outside place that holds a shared
-- handle has no permission, whatever its sibling does and in a loop whose
-- iterations are apart too [PAR-1, PAR-2].
#guard !(handleJudges).runPermits [{ accesses := [wr ["H", "0"]] }, { accesses := [] }]
#guard !(handleJudges).runPermits [{ accesses := [] }, { accesses := [{ use := .consume, place := some ["H"] }] }]
#guard !(handleJudges).loopPermits { accesses := [wr ["H", "0"]] }

-- A write or consumption whose place is not resolved may be of such a place,
-- and has no pair with a sibling that accesses nothing; a read ends no handle.
#guard !(handleJudges).runPermits [{ accesses := [] }, { accesses := [{ use := .consume, place := none }] }]
#guard !(handleJudges).runPermits [{ accesses := [{ use := .write, place := none }] }, { accesses := [] }]
#guard (handleJudges).runPermits [{ accesses := [] }, { accesses := [{ use := .read, place := none }] }]

-- What a member reads, or creates and ends itself, leaves it its permission.
#guard (handleJudges).runPermits [{ accesses := [rd ["H"]] }, { accesses := [rd ["H"], wr ["A"]] }]
#guard (handleJudges).loopPermits { accesses := [{ wr ["H", "0"] with own := true }] }

-- A member that defines a binding holding a handle keeps its permission
-- beside a member that leaves the binding alone, and the write still meets a
-- member that reads it.
#guard (handleJudges).runPermits [{ accesses := [defining ["H", "0"]] }, { accesses := [defining ["H", "1"]] }]
#guard !(handleJudges).runPermits [{ accesses := [defining ["H", "0"]] }, { accesses := [rd ["H", "0"]] }]

/-- Two members put 3 and 4 into `C`, which starts at `start`, each by
`body`, at a site that lists `C` as a cell of `addCodes`. -/
def putInto (start : Int) (body : ActId → Pt → Row Pt) : Script := ⟨[
  [ fun a => .write (v a "C") (.owned (u8 start)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      [((1, 0), [("c", .ref (v a "C")), ("x", .owned (u8 3))]),
       ((1, 0), [("c", .ref (v a "C")), ("x", .owned (u8 4))])]
      [{ cell := v a "C", family := .op (u8 0) addCodes }] (0, 2)),
    fun a => exitWith (v a "C") ],
  [ fun a => body a (1, 1),
    fun _ => .finish (.ret []) ]
]⟩

/-- Write `x` to the cell the reference `c` names, its old value unread. -/
def overwrite (a : ActId) (next : Pt) : Row Pt :=
  .read (v a "x") fun x => .read (v a "c") fun c =>
    match c with
    | .ref p _ => .write p x (.finish (.goto next))
    | _ => .outside "not a reference"

-- Accumulating, the members leave `C` as `addCodes` with one contribution, 7,
-- from 0 and from 5, as `CellsAccumulate` asks; overwriting, they leave 4 from
-- both, which no contribution gives. With a view that calls the write an
-- accumulation, the judgment permits it, and taken the copies give 7 where
-- the members executed in order give 4.
#guard exitOf (run (putInto 0 (accumulateBy addCodes))) == some 7
#guard exitOf (run (putInto 5 (accumulateBy addCodes))) == some 12
#guard exitOf (run (putInto 0 overwrite)) == some 4
#guard exitOf (run (putInto 5 overwrite)) == some 4
#guard exitOf (run (putInto 0 overwrite) takeAll) == some 7

/-! ## Host effects of independent members -/

/-- Two members each make a host call that does not wait and write its
outcome to their own part of `A`. -/
def twoHosts : Script := ⟨[
  [ fun a => .write (v a "A") (.owned (pair 0 0)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      [((1, 0), [("r", .ref (at' a "A" 0))]), ((1, 0), [("r", .ref (at' a "A" 1))])] [] (0, 2)),
    exitTens ],
  [ fun a => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .finish (.host "write" [] false p [] (1, 1))
      | _ => .outside "not a reference",
    fun _ => .finish (.ret []) ]
]⟩

/-- Host outcomes by origin: member `[k]` is given `k + 1`. -/
def outcomes : StrandId → Nat → Held := fun o _ => .owned (u8 (Int.ofNat (o.headD 8 + 1)))

/-- The host effects in member order, and member 2's first. -/
def memberOrder : Env := { inputs := { hostOutcome := outcomes, hostOrder := [[0], [1]] } }
def secondFirst : Env := { inputs := { hostOutcome := outcomes, hostOrder := [[1], [0]] } }

#guard (pathJudges).runPermits [{ accesses := [wr ["A", "0"]] }, { accesses := [wr ["A", "1"]] }]
-- In member order both choices end with one store and one history.
#guard sameUnderBoth twoHosts { memberOrder with overlap := fun _ _ => true } memberOrder
-- With member 2's host effect first, the choice that overlaps nothing does
-- not end: member 1 executes first, in order, and its host effect is not in
-- turn.
#guard (finals twoHosts secondFirst).map (·.ended) == [none]

/-- Whether origins `x` and `y` execute for different members of one site
`m` took (`Apart`). -/
def apartB (m : Machine P) (x y : StrandId) : Bool :=
  let keys := fun z => m.members.filterMap fun (o, k) => if o.isPrefixOf z then some k else none
  (keys x).any fun k => (keys y).any fun k' =>
    k.taken && k'.taken && k.origin == k'.origin && k.site == k'.site && k.index != k'.index

/-- Whether origin `x` executes for a member of a site `m` took and origin
`y` outside it (`OutsideMember`). -/
def outsideB (m : Machine P) (x y : StrandId) : Bool :=
  m.members.any fun (z, k) => k.taken && z.isPrefixOf x && !z.isPrefixOf y && y != k.origin

/-- Whether the places of origins `x` and `y` in an order may be exchanged
(`Exchangeable`). -/
def exchangeableB (m : Machine P) (x y : StrandId) : Bool :=
  outsideB m x y || outsideB m y x

/-- Whether two host events' accesses overlap with a write (`HostConflict`). -/
def hostConflictB (a b : EvKind) : Bool :=
  a.hostAccesses.any fun x => b.hostAccesses.any fun y => x.overlaps y && (x.writes || y.writes)

/-- Whether the events `h`, by at most `fuel` exchanges of adjacent events
that `HostOrderAdmits` allows, come to the history `target` as it shows. -/
def admitsB (m : Machine P) : Nat → List Event → List (StrandId × EvKind) → Bool
  | 0, h, target => h.map Event.proj == target
  | fuel + 1, h, target =>
    h.map Event.proj == target ||
      (List.range (h.length - 1)).any fun i =>
        match h[i]?, h[i + 1]? with
        | some a, some b =>
          exchangeableB m a.origin b.origin && !hostConflictB a.kind b.kind &&
            admitsB m fuel (h.take i ++ b :: a :: h.drop (i + 2)) target
        | _, _ => false

/-- `HostOrderAdmits` decided for the fixtures' short histories. -/
def admits (m : Machine P) (h₀ h : List Event) : Bool :=
  admitsB m (h.length * h.length) h (h₀.map Event.proj)

/-- The run of the taken choice with member 2's host effect first. -/
def swappedRun : Machine Pt := machineOf (run twoHosts { secondFirst with overlap := fun _ _ => true })
/-- The run that overlaps nothing in member order. -/
def inOrderRun : Machine Pt := machineOf (run twoHosts memberOrder)

-- The taken choice ends with member 2's host effect first: its history comes
-- from the in-order run's by one exchange of independent members' host
-- effects, and its store is that run's.
#guard swappedRun.ended.isSome
#guard (history swappedRun.trace).map Event.proj != (history inOrderRun.trace).map Event.proj
#guard admits swappedRun (history inOrderRun.trace) (history swappedRun.trace)
#guard (seen swappedRun).store == (seen inOrderRun).store

/-- Each member accumulates its `x` into `C` and, in the same step, makes a
host call that does not wait, its outcome written to its own part of `A`. The
host events' accesses reach `C` in order and each member's copy when taken. -/
def hostAccumulate : Script := ⟨[
  [ fun a => .write (v a "C") (.owned (u8 0)) (.finish (.goto (0, 1))),
    fun a => .write (v a "A") (.owned (pair 0 0)) (.finish (.goto (0, 2))),
    fun a => .finish (.overlap
      [((1, 0), [("c", .ref (v a "C")), ("r", .ref (at' a "A" 0)), ("x", .owned (u8 3))]),
       ((1, 0), [("c", .ref (v a "C")), ("r", .ref (at' a "A" 1)), ("x", .owned (u8 4))])]
      [{ cell := v a "C", family := .op (u8 0) addCodes }] (0, 3)),
    fun a => exitWith (v a "C") ],
  [ fun a => .read (v a "x") fun x => .read (v a "c") fun c => .read (v a "r") fun r =>
      match x, c, r with
      | .owned d, .ref cp _, .ref rp _ => .read cp (writeCombined addCodes cp d (.host "write" [] false rp [] (1, 1)))
      | _, _, _ => .outside "not a reference",
    fun _ => .finish (.ret []) ]
]⟩

/-- The host effects in member order, and member 2's first, taking the site. -/
def hostsInOrder : Env := { inputs := { hostOrder := [[0], [1]] } }
def hostsReversed : Env := { inputs := { hostOrder := [[1], [0]] }, overlap := fun _ _ => true }

#guard (pathJudges (identities := ["add"])).runPermits
  [{ accesses := accumulatorView.accesses ++ [wr ["A", "0"]] },
   { accesses := accumulatorView.accesses ++ [wr ["A", "1"]] }]
-- Both choices end alike, with one store and one history as it shows: the
-- accesses a host event carries are no part of it.
#guard sameUnderBoth hostAccumulate { hostsInOrder with overlap := fun _ _ => true } hostsInOrder
#guard observablesOf hostAccumulate hostsInOrder ==
  observablesOf hostAccumulate { hostsInOrder with overlap := fun _ _ => true }
#guard exitOf (run hostAccumulate hostsInOrder) == some 7
/-- The taken choice with member 2's host effect first. -/
def accumulateSwapped : Machine Pt := machineOf (run hostAccumulate hostsReversed)
-- Its history comes to the in-order one's by one exchange: the members'
-- accumulations reach their own copies, so their host events do not
-- conflict.
#guard accumulateSwapped.ended.isSome
#guard admits accumulateSwapped (history (machineOf (run hostAccumulate hostsInOrder)).trace)
  (history accumulateSwapped.trace)
#guard (seen accumulateSwapped).store == (seen (machineOf (run hostAccumulate hostsInOrder))).store

/-! ## Controls -/

/-- Two members write one cell `C`. -/
def twoWriters : Script := ⟨[
  [ fun a => .write (v a "C") (.owned (u8 0)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      [((1, 0), [("r", .ref (v a "C")), ("x", .owned (u8 1))]),
       ((1, 0), [("r", .ref (v a "C")), ("x", .owned (u8 2))])] [] (0, 2)),
    fun a => .read (v a "C") fun x => .finish (.ret [(match x with
      | .owned (.int _ _ c) => statusOwned c
      | _ => statusOwned 0)]) ],
  [ fun a => .read (v a "x") fun x => writeThrough a x (1, 1),
    fun _ => .finish (.ret []) ]
]⟩

#guard !(pathJudges).runPermits [{ accesses := [wr ["C"]] }, { accesses := [wr ["C"]] }]
-- Forced to overlap, the writes race and the end depends on the interleaving.
#guard (finals twoWriters takeAll).length == 2
#guard !raceFree twoWriters takeAll
#guard (finals twoWriters {}).length == 1

/-- Two members' host effects through one state `S`: the first writes it in
the step of its host call, the second reads it in its own. -/
def sharedHosts : Script := ⟨[
  [ fun a => .write (v a "S") (.owned (u8 0)) (.finish (.goto (0, 1))),
    fun a => .write (v a "A") (.owned (pair 0 0)) (.finish (.goto (0, 2))),
    fun a => .finish (.overlap
      [((1, 0), [("r", .ref (at' a "A" 0)), ("s", .ref (v a "S"))]),
       ((2, 0), [("r", .ref (at' a "A" 1)), ("s", .ref (v a "S"))])] [] (0, 3)),
    exitTens ],
  [ fun a => .read (v a "s") fun s => .read (v a "r") fun r =>
      match s, r with
      | .ref sp _, .ref p _ => .write sp (.owned (u8 1)) (.finish (.host "write" [] false p [] (1, 1)))
      | _, _ => .outside "not a reference",
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "s") fun s => .read (v a "r") fun r =>
      match s, r with
      | .ref sp _, .ref p _ => .read sp fun _ => .finish (.host "write" [] false p [] (2, 1))
      | _, _ => .outside "not a reference",
    fun _ => .finish (.ret []) ]
]⟩

#guard !(pathJudges).runPermits
  [{ accesses := [wr ["S"], wr ["A", "0"]] }, { accesses := [rd ["S"], wr ["A", "1"]] }]
/-- Forced to overlap with member 2's host effect first. -/
def sharedSwapped : Machine Pt :=
  machineOf (run sharedHosts { secondFirst with overlap := fun _ _ => true })
-- Its history exchanges two host effects whose accesses overlap with a write,
-- which `HostOrderAdmits` refuses.
#guard sharedSwapped.ended.isSome
#guard !admits sharedSwapped (history (machineOf (run sharedHosts memberOrder)).trace)
  (history sharedSwapped.trace)

/-! ## The place a close gives the state to

[EXEC-2]: a frozen object's value admits reads only, and a shared object's
state admits writes only within a statement that may write it; [SHARE-1]:
nothing a frozen value holds changes; [SHARE-2]: a statement on a read-only
handle writes nothing of its state. -/

/-- The last handle of a shared object holding 7 is closed with a frozen
object's part as the place that receives the state. -/
def closeIntoFrozen : Script := ⟨[[
  fun a => .finish (.create .frozen Owned.handles (pair 0 0) (v a "f") (0, 1)),
  fun a => .finish (.create .shared Owned.handles (u8 7) (v a "s") (0, 2)),
  fun a => .read (v a "f") (handleOf fun fo => .finish (.close (v a "s") ⟨.frozen fo, [0]⟩ (0, 3))),
  fun a => .read (v a "f") (handleOf fun fo => exitWith ⟨.frozen fo, [0]⟩)
]]⟩

-- The close is not defined, and the frozen value is the one it was created
-- with.
#guard stuckAt (run closeIntoFrozen) []
#guard ((machineOf (run closeIntoFrozen)).store.root? (.frozen ([], 0))).map renderHeld ==
  some (renderOwned (pair 0 0))

/-- In a statement on a read-only handle, the last handle of another object
holding 7 is closed with a part of the statement's state as the place that
receives that object's state. -/
def closeInReadOnly : Script := ⟨[[
  fun a => .finish (.create .shared Owned.handles (pair 0 0) (v a "s") (0, 1)),
  fun a => .finish (.create .shared Owned.handles (u8 7) (v a "t") (0, 2)),
  fun a => .read (v a "s") (handleOf fun o => .finish (.atomicBegin o { readOnly := true } (0, 3))),
  fun a => .read (v a "s") (handleOf fun o => .finish (.close (v a "t") ⟨.state o, [0]⟩ (0, 4))),
  fun _ => .finish (.atomicEnd (0, 5)),
  fun _ => .finish (.ret [(statusOwned 0)])
]]⟩

-- The close is not defined, and the state is the one it was created with.
#guard stuckAt (run closeInReadOnly) []
#guard ((machineOf (run closeInReadOnly)).store.root? (.state ([], 0))).map renderHeld ==
  some (renderOwned (pair 0 0))

/-- The same close in a statement on a handle that may write the state gives
it the closed object's state. -/
def closeInStatement : Script := ⟨[[
  fun a => .finish (.create .shared Owned.handles (pair 0 0) (v a "s") (0, 1)),
  fun a => .finish (.create .shared Owned.handles (u8 7) (v a "t") (0, 2)),
  fun a => .read (v a "s") (handleOf fun o => .finish (.atomicBegin o {} (0, 3))),
  fun a => .read (v a "s") (handleOf fun o => .finish (.close (v a "t") ⟨.state o, [0]⟩ (0, 4))),
  fun a => .read (v a "s") (handleOf fun o => .read ⟨.state o, [0, 0]⟩ fun x =>
    .write (v a "seen") x (.finish (.atomicEnd (0, 5)))),
  fun a => exitWith (v a "seen")
]]⟩

#guard exitOf (run closeInStatement) == some 7

/-! ## Separation certificates -/

/-- An iteration that writes `out` at the binder, which a fact separates. -/
def placedWrite : Member Path' := { accesses := [wr ["out", "k"]] }

-- With steps, a certificate whose obligation the derivation proves only
-- through a fact holds and is not redundant: its basis, which forms no
-- instance, does not decide it [PRF-1].
#guard (pathJudges [(["out", "k"], ["out", "k"])]).certificate
  { iteration := placedWrite, steps := [.named "placed" [.name "k"]], location := "apart(i, j)" } == none
-- Without the fact the obligation is not proved, and the certificate rejects.
#guard ((pathJudges).certificate
  { iteration := placedWrite, steps := [.named "placed" [.name "k"]], location := "apart(i, j)" }).map (·.rule) ==
  some "PAR-3"
-- An iteration that writes only storage it creates leaves no pair to separate,
-- so its basis decides the obligation and steps are redundant; with no steps
-- the certificate asks the derivation to prove it, and holds.
def ownWrite : Member Path' := { accesses := [rd ["in"], { use := .write, place := some ["tmp"], own := true }] }
#guard ((pathJudges).certificate
  { iteration := ownWrite, steps := [.named "placed" [.name "k"]], location := "apart(i, j)" }).map (·.rule) ==
  some "PRF-1"
#guard (pathJudges).certificate { iteration := ownWrite, steps := [], location := "apart(i, j)" } == none

/-! ## Guards and joins -/

/-- Whether a guard's test reads a nonzero `u8` from the object's state. -/
def nonzero (o : ObjId) : Atomic :=
  { test := fun _ => .read ⟨.state o, []⟩ fun x =>
      .result (match x with
        | .owned (.int _ _ n) => n != 0
        | _ => false) }

/-- The root waits in a guarded statement until context `[0]`'s statement has
stored 9 in the shared object, then exits with what it reads. -/
def consumer : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 0) (v a "s") (0, 1)),
    fun a => .read (v a "s") (handleOf fun o => .finish (.share o (v a "s2") (0, 2))),
    fun a => .consume (v a "s2") fun h => .finish (.start (1, 0) [("h", h)] none (0, 3)),
    fun a => .read (v a "s") (handleOf fun o => .finish (.atomicBegin o (nonzero o) (0, 4))),
    fun a => .read (v a "s") (handleOf fun o => .read ⟨.state o, []⟩ fun x =>
      .write (v a "seen") x (.finish (.atomicEnd (0, 5)))),
    fun _ => .finish (.join (0, 6)),
    fun a => .read (v a "seen") fun x => .finish (.ret [(match x with
      | .owned (.int _ _ c) => statusOwned c
      | _ => statusOwned 0)]) ],
  [ fun a => .read (v a "h") (handleOf fun o => .finish (.atomicBegin o {} (1, 1))),
    fun a => .read (v a "h") (handleOf fun o =>
      .write ⟨.state o, []⟩ (.owned (u8 9)) (.finish (.atomicEnd (1, 2)))),
    fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (1, 3)),
    fun _ => .finish (.ret []) ]
]⟩

-- In every interleaving the guard holds where the statement takes effect, so
-- the root reads 9.
#guard (finals consumer {} 60).map (·.ended) == [some (renderHeld (status 9))]

/-- A guard that reads a one-word cell `w` and holds when the value read is 1;
context `[0]` claims the cell from 0 to 1, or, when `claims` is false, does
nothing with it. -/
def guardOnWord (claims : Bool) : Script := ⟨[
  [ fun a => .finish (.create .word Owned.handles (u8 0) (v a "w") (0, 1)),
    fun a => .finish (.create .shared Owned.handles (u8 0) (v a "s") (0, 2)),
    fun a => .read (v a "w") (handleOf fun o => .finish (.share o (v a "w2") (0, 3))),
    fun a => .consume (v a "w2") fun h => .finish (.start (1, 0) [("w", h)] none (0, 4)),
    fun a => .read (v a "s") (handleOf fun o => .read (v a "w") (handleOf fun wo =>
      .finish (.atomicBegin o
        { words := [⟨.word wo, []⟩],
          test := fun vs => .result (match vs with
            | [.owned (.int _ _ n)] => n == 1
            | _ => false) } (0, 5)))),
    fun _ => .finish (.atomicEnd (0, 6)),
    fun _ => .finish (.join (0, 7)),
    fun _ => .finish (.ret [(statusOwned 1)]) ],
  [ fun a => .read (v a "w") (handleOf fun o =>
      if claims then .claim ⟨.word o, []⟩ (claimWith 1) fun _ => .finish (.goto (1, 1))
      else .finish (.goto (1, 1))),
    fun a => .finish (.scopeExit [] [(v a "w", Owned.handles)] (1, 2)),
    fun _ => .finish (.ret []) ]
]⟩

/-- The root's read of the word is a shared effect, the claim the next, and
then the root's point. -/
def claimBetween : Env := { inputs := { sharedOrder := [[], [0], [], []] } }

/-- The root's reads of the one-word cell. -/
def wordReads (m : Machine Pt) : Nat :=
  (m.trace.toList.filter fun e =>
    e.strand == [] &&
      match e.kind with
      | .access a => a.kind == .read && (match a.place.root with
        | .word _ => true
        | _ => false)
      | _ => false).length

-- The guard reads 0, the claim makes the word 1 before the point, and the
-- test is false with the value read; the claim changed the word, so the
-- guard reads it again, sees 1, and the statement takes effect.
#guard exitOf (run (guardOnWord true) claimBetween) == some 1
#guard wordReads (machineOf (run (guardOnWord true) claimBetween)) == 2
-- In every interleaving the statement takes effect, after the claim.
#guard (finals (guardOnWord true) {} 60).map (·.ended) == [some (renderHeld (status 1))]
-- With no claim the guard stays false and the root waits at its statement.
#guard (match run (guardOnWord false) with
  | .stopped ss _ => ss.any fun (s, x) => s == [] && (match x with
    | .waits (.atomic _) => true
    | _ => false)
  | _ => false)

/-- The root starts context `[0]` as the right-hand side of a binding
statement whose binding is `x`, and joins it at the statement that names
`x`. -/
def bindingJoin : Script := ⟨[
  [ fun a => .finish (.start (1, 0) [] (some (v a "x")) (0, 1)),
    fun a => .finish (.joinOne (v a "x") (0, 2)),
    fun a => .read (v a "x") fun x => .finish (.ret [(match x with
      | .owned (.int _ _ c) => statusOwned c
      | _ => statusOwned 0)]) ],
  [ fun _ => .finish (.ret [(u8 5)]) ]
]⟩

#guard (finals bindingJoin {}).map (·.ended) == [some (renderHeld (status 5))]

/-- Each member starts a context with its handle of one shared object and
joins it: the first's context waits for the state to be nonzero, the
second's stores 1. -/
def spawnInMembers : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 0) (v a "s") (0, 1)),
    fun a => .read (v a "s") (handleOf fun o => .finish (.share o (v a "s1") (0, 2))),
    fun a => .read (v a "s") (handleOf fun o => .finish (.share o (v a "s2") (0, 3))),
    fun a => .consume (v a "s1") fun h₁ => .consume (v a "s2") fun h₂ =>
      .finish (.overlap [((1, 0), [("h", h₁)]), ((2, 0), [("h", h₂)])] [] (0, 4)),
    fun _ => .finish (.ret [(statusOwned 1)]) ],
  [ fun a => .consume (v a "h") fun h => .finish (.start (3, 0) [("h", h)] none (1, 1)),
    fun _ => .finish (.join (1, 2)),
    fun _ => .finish (.ret []) ],
  [ fun a => .consume (v a "h") fun h => .finish (.start (4, 0) [("h", h)] none (2, 1)),
    fun _ => .finish (.join (2, 2)),
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "h") (handleOf fun o => .finish (.atomicBegin o (nonzero o) (3, 1))),
    fun _ => .finish (.atomicEnd (3, 2)),
    fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (3, 3)),
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "h") (handleOf fun o => .finish (.atomicBegin o {} (4, 1))),
    fun a => .read (v a "h") (handleOf fun o =>
      .write ⟨.state o, []⟩ (.owned (u8 1)) (.finish (.atomicEnd (4, 2)))),
    fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (4, 3)),
    fun _ => .finish (.ret []) ]
]⟩

-- In order the first member joins a context that waits for the second
-- member's context, which never starts: the execution does not end. Taken,
-- both contexts run and it ends. Each member starts and joins, a waiting step,
-- so `SitesFaithfulIn` (2) asks views that may wait, which the judgment refuses.
#guard (finals spawnInMembers {}).map (·.ended) == [none]
#guard exitOf (run spawnInMembers takeAll) == some 1
#guard (pathJudges).runPermits [{ accesses := [] }, { accesses := [] }]
#guard !(pathJudges).runPermits [{ accesses := [], mayWait := true }, { accesses := [], mayWait := true }]

end Probe.Concurrency
