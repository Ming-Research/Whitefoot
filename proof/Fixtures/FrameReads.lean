import Fixtures.ConcurrencyLemmas

/-!
# What a step reads, and when two steps depend on each other (#825)

`ReadsAgree` and `StepLabel.Independent` as #514 first stated them leave out
part of what a step reads. Each instance here is two machines of one code
that the first form of `ReadsAgree` admits and at which one step differs
(`leftOut`), or two steps that the first form of independence admits and that
do not exchange (`mistaken`); the forms of `ConcurrencyLemmas.lean` admit
neither. #824 found the return's instance, #826 the join's two, and #832 more
pairs of steps (`Fixtures/ExchangeCounterexamples.lean`). Then the corrected
forms are compared over every two states of small scripts
(`repeatsAcross`). An enumeration within a bound is no proof.
-/

namespace Probe.FrameReads

open Kernel Probe Probe.Concurrency Probe.ConcurrencyLemmas

/-! ## The first forms -/

/-- `ReadsAgree` as #514 first stated it: it compares the bindings of the
running activation and of those the step begins or ends without which have
left scope, and names nothing a guard's test read. -/
def firstReadsAgree (env : Env) (m n m' : Machine Pt) (s : StrandId) : Bool :=
  let evs := stepEvents m m'
  let bindingsSame (act : ActId) : Bool :=
    ((m.store.roots ++ n.store.roots).filter fun (r, _) =>
        match r with
        | .binding a _ => a == act
        | _ => false).all fun (r, _) => heldSame (n.store.root? r) (m.store.root? r)
  heldSame n.ended m.ended && n.record == m.record && strandOptSame (n.strand? s) (m.strand? s) &&
    Probe.Determinism.countsSame (n.counts (m.originOf s)) (m.counts (m.originOf s)) &&
    (match m.strand? s with
     | some st =>
       ((match st.mode with
         | .joining ids _ _ => ids
         | _ => []) ++ st.frames.flatMap (·.children)).all (fun t => strandOptSame (n.strand? t) (m.strand? t)) &&
         (match st.frames with
          | f :: _ => bindingsSame f.act
          | [] => true)
     | none => true) &&
    ((m.store.acts ++ m'.store.acts).all fun act =>
      m.store.acts.contains act == m'.store.acts.contains act ||
        (n.store.acts.contains act == m.store.acts.contains act && bindingsSame act)) &&
    (evs.all fun e =>
      (match e.kind with
       | .access a => placeSame n m a.place
       | _ => true) &&
      e.objects.all fun o =>
        n.obj? o == m.obj? o && (n.walk? o).isSome == (m.walk? o).isSome &&
          (n.strands.any fun x => x.id != s && x.holding.contains o) ==
            (m.strands.any fun x => x.id != s && x.holding.contains o)) &&
    (List.range (evs.filter Event.host).length).all fun i =>
      terminatesBy env (n.hostDone + i) == terminatesBy env (m.hostDone + i)

/-- `StepLabel.Independent` as #514 first stated it: of a guard's test it
says only that the other step claims no word, and it says nothing of the
bindings a step ends the scope of. -/
def firstIndependent (x y : StepLabel) : Bool :=
  let sx := x.source.concerns
  let sy := y.source.concerns
  let noClaim (l : List Event) : Bool := l.all fun e =>
    match e.kind with
    | .access a => !a.claim
    | _ => true
  sx != sy &&
  x.events.all (fun e => y.events.all fun e' =>
    match e.kind, e'.kind with
    | .access a, .access b => !a.overlaps b || (!a.writes && !b.writes)
    | _, _ => true) &&
  x.events.all (fun e => e.kind != .start sy && e.kind != .join sy && !e.ending) &&
  y.events.all (fun e => e.kind != .start sx && e.kind != .join sx && !e.ending) &&
  x.events.all (fun e => y.events.all fun e' =>
    match e.kind.objectUse, e'.kind.objectUse with
    | some (o, b), some (o', b') => o != o' || (b && b')
    | _, _ => true) &&
  (x.guard.isNone || noClaim y.events) && (y.guard.isNone || noClaim x.events)

/-- Whether source `s`'s step at `m` is of the class `cls` and is not taken
alike at `n`, a machine that agrees with `m` on what the step reads by the
first form and not by `ReadsAgree`. -/
def leftOut (cls : StepClass) (c : Script) (m n : Option (Machine Pt)) (s : StepSource) : Option Bool := do
  let u := Env.unordered {}
  let m ← m
  let n ← n
  let m' ← stepAt c u m s
  pure (sourceClass c m s == cls && firstReadsAgree u m n m' s.concerns && !readsAgreeB u m n m' s.concerns &&
    !repeatsB c u m m' n s)

/-- Whether the steps of `a` and `b` at `m` are independent by the first form
and not by `StepLabel.Independent`. -/
def mistaken (c : Script) (m : Machine Pt) (a b : StepSource) : Option Bool := do
  let u := Env.unordered {}
  let ma ← stepAt c u m a
  let mb ← stepAt c u m b
  let x := stepLabelOf m ma a
  let y := stepLabelOf m mb b
  pure (firstIndependent x y && !independentB x y)

/-! ## A guard read again, and a drop -/

/-- Context `[0]` claims a word and context `[1]` begins an atomic statement
whose guard reads it. -/
def claimedByAnother : Script := ⟨[
  [ fun a => .finish (.create .word Owned.handles (u8 0) (v a "w") (0, 1)),
    fun a => .finish (.create .shared Owned.handles (u8 0) (v a "s") (0, 2)),
    fun a => .read (v a "w") (handleOf fun o => .finish (.share o (v a "w1") (0, 3))),
    fun a => .read (v a "w") (handleOf fun o => .finish (.share o (v a "w2") (0, 4))),
    fun a => .read (v a "s") (handleOf fun o => .finish (.share o (v a "s2") (0, 5))),
    fun a => .consume (v a "w1") fun h => .finish (.start (1, 0) [("w", h)] none (0, 6)),
    fun a => .consume (v a "w2") fun h => .consume (v a "s2") fun k =>
      .finish (.start (2, 0) [("w", h), ("s", k)] none (0, 7)),
    fun _ => .finish (.join (0, 8)),
    fun a => .finish (.scopeExit [] [(v a "w", Owned.handles), (v a "s", Owned.handles)] (0, 9)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "w") (handleOf fun o =>
      .claim ⟨.word o, []⟩ (claimWith 1) fun _ => .finish (.goto (1, 1))),
    fun a => .finish (.scopeExit [] [(v a "w", Owned.handles)] (1, 2)),
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "s") (handleOf fun o => .read (v a "w") (handleOf fun wo =>
      .finish (.atomicBegin o
        { words := [⟨.word wo, []⟩],
          test := fun vs => .result (match vs with
            | [.owned (.int _ _ n)] => n == 1
            | _ => false) } (2, 1)))),
    fun _ => .finish (.atomicEnd (2, 2)),
    fun a => .finish (.scopeExit [] [(v a "w", Owned.handles), (v a "s", Owned.handles)] (2, 3)),
    fun _ => .finish (.ret []) ]
]⟩

def started : List StepSource := List.replicate 7 (.strand [])

-- A false guard reads its words' counts of claims [SHARE-3]. The step that
-- goes back to read a claimed word again makes no event, so its events name
-- nothing it read: before the claim the strand waits.
#guard leftOut .objects claimedByAnother
  (afterSources claimedByAnother (Env.unordered {}) (started ++ [.strand [1], .strand [1], .strand [0]]))
  (afterSources claimedByAnother (Env.unordered {}) (started ++ [.strand [1], .strand [1]]))
  (.strand [1]) == some true

/-- The root calls function 2, which binds `x`, reads the word through `r`,
ends the scope of `x` only where the word is 0, and makes a tail transfer,
which leaves the activation to drop. The claim of context `[0]` decides which,
as in `endedBeforeReturn`, so both ways come to the drop with one strand
record. -/
def endedBeforeDrop : Script := ⟨[
  [ fun a => .finish (.create .word Owned.handles (u8 0) (v a "w") (0, 1)),
    fun a => .read (v a "w") (handleOf fun o => .finish (.share o (v a "h") (0, 2))),
    fun a => .consume (v a "h") fun h => .finish (.start (1, 0) [("h", h)] none (0, 3)),
    fun a => .finish (.call (2, 0) [("r", .ref (v a "w"))] [] (0, 4)),
    fun _ => .finish (.join (0, 5)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "h") (handleOf fun o =>
      .claim ⟨.word o, []⟩ (claimWith 1) fun _ => .finish (.goto (1, 1))),
    fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (1, 2)),
    fun _ => .finish (.ret []) ],
  [ fun a => .write (v a "x") (.owned (u8 7)) (.finish (.goto (2, 1))),
    fun a => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .read p (handleOf fun o => .read ⟨.word o, []⟩ fun n =>
          match n with
          | .owned (.int _ _ 0) => .finish (.scopeExit ["x"] [] (2, 2))
          | _ => .finish (.goto (2, 2)))
      | _ => .outside "not a reference",
    fun _ => .finish (.tail (2, 3) [] []),
    fun _ => .finish (.ret []) ]
]⟩

/-- The machine before the drop, the word read before context `[0]` claims it
or after. -/
def beforeDrop (readFirst : Bool) : Option (Machine Pt) :=
  let root := StepSource.strand []
  let child := StepSource.strand [0]
  afterSources endedBeforeDrop (Env.unordered {}) (List.replicate 5 root ++
    (if readFirst then [root, child] else [child, root]) ++ List.replicate 3 child ++ [root])

#guard Probe.Determinism.safe endedBeforeDrop (Env.unordered {}) 20

-- The drop of a replaced activation records the scope end of the bindings
-- that have not left scope yet [REF-2], so it reads which have.
#guard leftOut .objects endedBeforeDrop (beforeDrop true) (beforeDrop false) (.strand []) == some true

/-- `claimedByAnother`, context `[0]` also making an atomic statement with no
guard on the same object after its claim. -/
def effectBesideReread : Script := ⟨[
  [ fun a => .finish (.create .word Owned.handles (u8 0) (v a "w") (0, 1)),
    fun a => .finish (.create .shared Owned.handles (u8 0) (v a "s") (0, 2)),
    fun a => .read (v a "w") (handleOf fun o => .finish (.share o (v a "w1") (0, 3))),
    fun a => .read (v a "s") (handleOf fun o => .finish (.share o (v a "s1") (0, 4))),
    fun a => .consume (v a "w1") fun h => .consume (v a "s1") fun k =>
      .finish (.start (1, 0) [("w", h), ("s", k)] none (0, 5)),
    fun a => .consume (v a "w") fun h => .consume (v a "s") fun k =>
      .finish (.start (2, 0) [("w", h), ("s", k)] none (0, 6)),
    fun _ => .finish (.join (0, 7)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "w") (handleOf fun o =>
      .claim ⟨.word o, []⟩ (claimWith 1) fun _ => .finish (.goto (1, 1))),
    fun a => .read (v a "s") (handleOf fun o => .finish (.atomicBegin o {} (1, 2))),
    fun _ => .finish (.atomicEnd (1, 3)),
    fun a => .finish (.scopeExit [] [(v a "w", Owned.handles), (v a "s", Owned.handles)] (1, 4)),
    fun _ => .finish (.ret []) ],
  (claimedByAnother.fns[2]?).getD []
]⟩

/-- The machine at which context `[1]` reads its claimed word again and
context `[0]`'s statement takes effect, both allowed. -/
def besideReread : Option (Machine Pt) :=
  afterSources effectBesideReread (Env.unordered {}) (List.replicate 6 (.strand []) ++
    [.strand [1], .strand [1], .strand [0], .strand [0]])

-- By the first form the two steps are independent, yet after the effect the
-- object is held and context `[1]` waits: neither exchange form holds with it,
-- the second at the statement's completion before the reread.
#guard (besideReread.bind fun m => mistaken effectBesideReread m (.strand [0]) (.strand [1])) == some true
#guard besideReread.map (diamondBy firstIndependent effectBesideReread (Env.unordered {})) == some false
#guard (besideReread.map (diamondAt effectBesideReread (Env.unordered {}))) == some true

/-- The machine after that effect. -/
def besideHeld : Option (Machine Pt) :=
  besideReread.bind fun m => stepAt effectBesideReread (Env.unordered {}) m (.strand [0])

#guard (besideHeld.map (sequenceBy firstIndependent effectBesideReread (Env.unordered {}))) == some false
#guard (besideHeld.map (sequenceAt effectBesideReread (Env.unordered {}))) == some true

/-! ## A place a false test reads

Context `[1]`'s test reads the root's `b` whatever the word is, and is true
only once context `[0]` has claimed the word twice. Between its claims `[0]`
writes `b`. In safe code such a write does not change whether the test is
true: the effect would read `b` too, and its read would race with the write.
So the step exchanges with the write, and `FrameRepeats` alone needs the
clause: its premise compares the places the test reads. -/

def writeBesideTest : Script := ⟨[
  [ fun a => .finish (.create .word Owned.handles (u8 0) (v a "w") (0, 1)),
    fun a => .finish (.create .shared Owned.handles (u8 0) (v a "s") (0, 2)),
    fun a => .write (v a "b") (.owned (u8 0)) (.finish (.goto (0, 3))),
    fun a => .read (v a "w") (handleOf fun o => .finish (.share o (v a "w1") (0, 4))),
    fun a => .consume (v a "w1") fun h => .finish (.start (1, 0) [("w", h)] none (0, 5)),
    fun a => .consume (v a "w") fun h => .consume (v a "s") fun k =>
      .finish (.start (2, 0) [("w", h), ("s", k)] none (0, 6)),
    fun _ => .finish (.join (0, 7)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "w") (handleOf fun o =>
      .claim ⟨.word o, []⟩ (claimWith 1) fun _ => .finish (.goto (1, 1))),
    fun _ => .write (Place.binding ([], 0) "b") (.owned (u8 1)) (.finish (.goto (1, 2))),
    fun a => .read (v a "w") (handleOf fun o =>
      .claim ⟨.word o, []⟩ (claimWith 1) fun _ => .finish (.goto (1, 3))),
    fun a => .finish (.scopeExit [] [(v a "w", Owned.handles)] (1, 4)),
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "s") (handleOf fun o => .read (v a "w") (handleOf fun wo =>
      .finish (.atomicBegin o
        { words := [⟨.word wo, []⟩],
          test := fun vs => .read (Place.binding ([], 0) "b") fun _ => .result (match vs with
            | [.owned (.int _ _ n)] => n == 2
            | _ => false) } (2, 1)))),
    fun _ => .finish (.atomicEnd (2, 2)),
    fun a => .finish (.scopeExit [] [(v a "w", Owned.handles), (v a "s", Owned.handles)] (2, 3)),
    fun _ => .finish (.ret []) ]
]⟩

/-- The machine at which context `[1]` reads its claimed word again and
context `[0]` writes `b`. -/
def besideTest : Option (Machine Pt) :=
  afterSources writeBesideTest (Env.unordered {}) (List.replicate 6 (.strand []) ++
    [.strand [1], .strand [1], .strand [0]])

#guard (besideTest.bind fun m => mistaken writeBesideTest m (.strand [0]) (.strand [1])) == some true
#guard (besideTest.map (diamondBy firstIndependent writeBesideTest (Env.unordered {}))) == some true
#guard (do
  let u := Env.unordered {}
  let m ← besideTest
  let ma ← stepAt writeBesideTest u m (.strand [1])
  let mb ← stepAt writeBesideTest u m (.strand [0])
  pure (firstReadsAgree u m mb ma [1] && !readsAgreeB u m mb ma [1] && repeatsB writeBesideTest u m ma mb (.strand [1])))
  == some true

/-! ## The end of an activation a false test reads

Context `[1]`'s test reads a binding of the activation that context `[0]`'s
call runs. The step that reads the claimed word again makes no event, and the
return names the binding only at its scope's end, which is no access: only the
guard of the one label and the activations of the other show that the return
takes away what the test read. After the return the test is not defined, so
the code is not safe. The exchange statements ask nothing of safety, and say
nothing of this pair because its labels are not independent. -/

def returnBesideTest : Script := ⟨[
  (claimedByAnother.fns[0]?).getD [],
  [ fun a => .read (v a "w") (handleOf fun o =>
      .claim ⟨.word o, []⟩ (claimWith 1) fun _ => .finish (.goto (1, 1))),
    fun _ => .finish (.call (3, 0) [("b", .owned (u8 0))] [] (1, 2)),
    fun a => .finish (.scopeExit [] [(v a "w", Owned.handles)] (1, 3)),
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "s") (handleOf fun o => .read (v a "w") (handleOf fun wo =>
      .finish (.atomicBegin o
        { words := [⟨.word wo, []⟩],
          test := fun vs => .read (Place.binding ([0], 1) "b") fun _ => .result (match vs with
            | [.owned (.int _ _ n)] => n == 1
            | _ => false) } (2, 1)))),
    fun _ => .finish (.atomicEnd (2, 2)),
    fun a => .finish (.scopeExit [] [(v a "w", Owned.handles), (v a "s", Owned.handles)] (2, 3)),
    fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.ret []) ]
]⟩

-- The labels are independent but for the places the test reads, and the
-- return changes what the test reads.
#guard (do
  let u := Env.unordered {}
  let m ← afterSources returnBesideTest u (started ++ [.strand [1], .strand [1], .strand [0], .strand [0]])
  let ma ← stepAt returnBesideTest u m (.strand [1])
  let mb ← stepAt returnBesideTest u m (.strand [0])
  let x := stepLabelOf m ma (.strand [1])
  let y := stepLabelOf m mb (.strand [0])
  let unread := { x with guard := x.guard.map fun g => { g with reads := [] } }
  pure (x.events.isEmpty && x.guard.isSome && independentB unread y && !independentB x y &&
    !independentB y x && !readsAgreeB u m mb ma [1])) == some true

/-! ## A scope end beside another strand's write

The root waits at its join while context `[0]` ends the scope of its `x` and
context `[1]` writes that `x` whole, which begins a new lifetime. The two
orders leave machines that differ only in which bindings have left scope. -/

def scopeEndBesideWrite : Script := ⟨[
  [ fun _ => .finish (.start (1, 0) [("x", .owned (u8 1))] none (0, 1)),
    fun _ => .finish (.start (2, 0) [] none (0, 2)),
    fun _ => .finish (.join (0, 3)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun _ => .finish (.scopeExit ["x"] [] (1, 1)),
    fun _ => .finish (.ret []) ],
  [ fun _ => .write (Place.binding ([0], 0) "x") (.owned (u8 2)) (.finish (.goto (2, 1))),
    fun _ => .finish (.ret []) ]
]⟩

/-- The machine at which both contexts take their first step. -/
def besideWrite : Option (Machine Pt) :=
  afterSources scopeEndBesideWrite (Env.unordered {}) (List.replicate 3 (.strand []))

#guard Probe.Determinism.safe scopeEndBesideWrite (Env.unordered {}) 20
#guard (besideWrite.bind fun m => mistaken scopeEndBesideWrite m (.strand [0]) (.strand [1])) == some true
#guard (besideWrite.map (diamondBy firstIndependent scopeEndBesideWrite (Env.unordered {}))) == some false
#guard (besideWrite.map (diamondAt scopeEndBesideWrite (Env.unordered {}))) == some true
#guard (do
  let u := Env.unordered {}
  let m ← besideWrite
  let ma ← stepAt scopeEndBesideWrite u m (.strand [0])
  let mb ← stepAt scopeEndBesideWrite u m (.strand [1])
  let x ← stepAt scopeEndBesideWrite u ma (.strand [1])
  let y ← stepAt scopeEndBesideWrite u mb (.strand [0])
  pure (!alikeB x y && alikeB { x with endedBindings := [] } { y with endedBindings := [] })) == some true

/-! ## A return -/

/-- A return reads which bindings of its activation have already left scope:
it records the end of the others' scope [REF-2]. Function 2 binds `x`, reads
the word through `r` and ends the scope of `x` only where the word is 0; the
claim of context `[0]` decides which, and both ways come to the return with
one strand record and the same values in the activation's bindings (#824). -/
def endedBeforeReturn : Script := ⟨[
  [ fun a => .finish (.create .word Owned.handles (u8 0) (v a "w") (0, 1)),
    fun a => .read (v a "w") (handleOf fun o => .finish (.share o (v a "h") (0, 2))),
    fun a => .consume (v a "h") fun h => .finish (.start (1, 0) [("h", h)] none (0, 3)),
    fun a => .finish (.call (2, 0) [("r", .ref (v a "w"))] [] (0, 4)),
    fun _ => .finish (.join (0, 5)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "h") (handleOf fun o =>
      .claim ⟨.word o, []⟩ (claimWith 1) fun _ => .finish (.goto (1, 1))),
    fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (1, 2)),
    fun _ => .finish (.ret []) ],
  [ fun a => .write (v a "x") (.owned (u8 7)) (.finish (.goto (2, 1))),
    fun a => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .read p (handleOf fun o => .read ⟨.word o, []⟩ fun n =>
          match n with
          | .owned (.int _ _ 0) => .finish (.scopeExit ["x"] [] (2, 2))
          | _ => .finish (.goto (2, 2)))
      | _ => .outside "not a reference",
    fun _ => .finish (.ret []) ]
]⟩

/-- The machine before function 2's return, the word read before context
`[0]` claims it or after. -/
def beforeReturn (readFirst : Bool) : Option (Machine Pt) :=
  let root := StepSource.strand []
  let child := StepSource.strand [0]
  afterSources endedBeforeReturn (Env.unordered {}) (List.replicate 5 root ++
    (if readFirst then [root, child] else [child, root]) ++ List.replicate 3 child)

#guard Probe.Determinism.safe endedBeforeReturn (Env.unordered {}) 20
-- A return lists the bindings that have not left scope yet.
#guard leftOut .rows endedBeforeReturn (beforeReturn true) (beforeReturn false) (.strand []) == some true

/-! ### Two machines on different paths

`ReadsAgree` relates any two machines executions reach, not only two one step
apart. In `endedApart` and `tailApart` context `[0]` stores 1 in a shared state
and context `[1]` branches on that state, so the two orders of their
statements bring the root to its join with the same records of both contexts
and the same values in their bindings. -/

/-- The root starts a context that stores 1 and one that executes `reader`,
and joins both. -/
def sharedBranch (reader : List (ActId → Row Pt)) : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 0) (v a "s") (0, 1)),
    fun a => .read (v a "s") (handleOf fun o => .finish (.share o (v a "s1") (0, 2))),
    fun a => .read (v a "s") (handleOf fun o => .finish (.share o (v a "s2") (0, 3))),
    fun a => .consume (v a "s1") fun h => .finish (.start (1, 0) [("h", h)] none (0, 4)),
    fun a => .consume (v a "s2") fun h => .finish (.start (2, 0) [("h", h)] none (0, 5)),
    fun _ => .finish (.join (0, 6)),
    fun a => .finish (.scopeExit [] [(v a "s", Owned.handles)] (0, 7)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "h") (handleOf fun o => .finish (.atomicBegin o {} (1, 1))),
    fun a => .read (v a "h") (handleOf fun o =>
      .write ⟨.state o, []⟩ (.owned (u8 1)) (.finish (.atomicEnd (1, 2)))),
    fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (1, 3)),
    fun _ => .finish (.ret []) ],
  [ fun a => .write (v a "y") (.owned (u8 7)) (.finish (.goto (2, 1))),
    fun a => .read (v a "h") (handleOf fun o => .finish (.atomicBegin o {} (2, 2))),
    fun a => .read (v a "h") (handleOf fun o => .read ⟨.state o, []⟩ fun x =>
      .write (v a "c") x (.finish (.atomicEnd (2, 3)))),
    fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (2, 4)) ] ++ reader,
  [ fun _ => .finish (.ret []) ]
]⟩

/-- Whether a value is the `u8` 1. -/
def isOne : Held → Bool
  | .owned (.int _ _ n) => n == 1
  | _ => false

/-- The reader ends the scope of `y` where it saw 1 and only goes on where it
saw 0. -/
def endedApart : Script := sharedBranch [
  fun a => .consume (v a "c") fun h =>
    if isOne h then .finish (.scopeExit ["y"] [] (2, 5)) else .finish (.goto (2, 5)),
  fun _ => .finish (.ret []) ]

/-- The reader makes a tail transfer, which ends its first activation, where
it saw 1, and takes as many steps in that activation where it saw 0. -/
def tailApart : Script := sharedBranch [
  fun a => .consume (v a "c") fun h =>
    if isOne h then .finish (.tail (3, 0) [] []) else .finish (.goto (2, 5)),
  fun _ => .finish (.goto (2, 6)),
  fun _ => .finish (.ret []) ]

/-- The root at its join, both contexts completed: context `x` runs alone,
then context `y`. -/
def atJoin (c : Script) (x y : Nat) : Option (Machine Pt) :=
  let u := Env.unordered {}
  let alone (m : Machine Pt) (s : StrandId) : Machine Pt :=
    (List.range 12).foldl (fun m _ => (stepAt c u m (.strand s)).getD m) m
  (afterSources c u (List.replicate 6 (.strand []))).map fun m => alone (alone m [x]) [y]

-- The join lists the bindings of the reader's first activation that have not
-- left scope yet, and that activation may have ended before.
#guard leftOut .sites endedApart (atJoin endedApart 0 1) (atJoin endedApart 1 0) (.strand []) == some true
#guard leftOut .sites endedApart (atJoin endedApart 1 0) (atJoin endedApart 0 1) (.strand []) == some true
#guard leftOut .sites tailApart (atJoin tailApart 0 1) (atJoin tailApart 1 0) (.strand []) == some true

/-- Whether no state of `c` within `fuel` steps has a stuck strand or a race,
tested on one execution to each state: `Probe.Determinism.safe` tests every
interleaving, which takes half a minute or more for each of these two. -/
def safeStates (c : Script) (fuel : Nat) : Bool :=
  (statesOf c (Env.unordered {}) fuel).all fun m =>
    !Probe.Determinism.anyStuck c (Env.unordered {}) m && !races m.trace

#guard safeStates endedApart 40
#guard safeStates tailApart 40

/-- The reader writes the root's `x`: an aggregate whose one part is a `None`
where it saw 1, and a map with no entry, whose every key reads as `None`,
where it saw 0. It then writes a `u8` at part 0. -/
def entryApart : Script := sharedBranch [
  fun a => .consume (v a "c") fun h => .write ⟨.binding ([], 0) "x", []⟩
    (.owned (if isOne h then .agg false 0 (.full (.agg false 0 .nil) .nil) else .keyed (.nil false)))
    (.finish (.goto (2, 5))),
  fun _ => .write ⟨.binding ([], 0) "x", [0]⟩ (.owned (u8 5)) (.finish (.goto (2, 6))),
  fun _ => .finish (.ret []) ]

/-- The reader about to write part 0: context `x` runs alone, then context
`y`, and the reader stops there. -/
def atEntry (x y : Nat) : Option (Machine Pt) :=
  let u := Env.unordered {}
  let there (m : Machine Pt) (s : StrandId) : Bool := match m.strand? s with
    | some st => st.frames.any (·.point == (2, 5))
    | none => false
  let alone (m : Machine Pt) (s : StrandId) : Machine Pt :=
    (List.range 12).foldl (fun m _ => if there m s then m else (stepAt entryApart u m (.strand s)).getD m) m
  (afterSources entryApart u (List.replicate 6 (.strand []))).map fun m => alone (alone m [x]) [y]

-- The part and the entry hold alike and both exist, but an entry of a map
-- takes an `Option` value alone, so the write is stuck at one of them.
#guard leftOut .rows entryApart (atEntry 0 1) (atEntry 1 0) (.strand [1]) == some true

/-! ## Every two states

`FrameRepeats` at the steps of each class, over every two states of each
script, with the number of pairs of different states that agree. -/

/-- Whether the steps of class `cls` repeat at every two states that agree,
of which there are some. -/
def repeatsWithin (cls : StepClass) (c : Script) (env : Env) (fuel : Nat) : Bool :=
  let ofClass (m : Machine Pt) (s : StepSource) : Option Unit := if sourceClass c m s == cls then some () else none
  match repeatsAcross ofClass c env.unordered fuel with
  | some pairs => !pairs.isEmpty
  | none => false

/-- The kinds of step of the class of sites: an overlap site with its
permission taken or its members executed in order, a start, a join of every
context, a join of one binding's, and the step of a strand that is joining. -/
inductive SiteStep where
  | taken
  | inOrder
  | start
  | join
  | joinOne
  | joining
  deriving DecidableEq

/-- The kind of a source's next step at `m`, where it is of the class of
sites. -/
def siteStep (c : Script) (u : Env) (m : Machine Pt) : StepSource → Option SiteStep
  | .strand s => do
    let st ← m.strand? s
    match st.pending, st.mode, st.frames with
    | [], .joining _ _ _, _ => some .joining
    | [], .run, f :: _ =>
      match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
      | .ok _ _ (.overlap _ _ _) =>
        some (if u.overlap f.origin (m.counts f.origin).sites then .taken else .inOrder)
      | .ok _ _ (.start _ _ _ _ _) => some .start
      | .ok _ _ (.join _) => some .join
      | .ok _ _ (.joinOne _ _) => some .joinOne
      | _ => none
    | _, _, _ => none
  | _ => none

/-- Whether the steps of the class of sites repeat at every two states that
agree, with a pair of different states for each of `kinds`. -/
def sitesRepeat (kinds : List SiteStep) (c : Script) (env : Env) (fuel : Nat) : Bool :=
  match repeatsAcross (siteStep c env.unordered) c env.unordered fuel with
  | some found => kinds.all found.contains
  | none => false

#guard repeatsWithin .rows localWrite takeAll 16
#guard repeatsWithin .rows endedBeforeReturn {} 20
#guard repeatsWithin .rows endedApart {} 26
#guard repeatsWithin .rows twoClaims {} 16
#guard repeatsWithin .objects closeDuringStatement {} 20
#guard repeatsWithin .objects (guardOnWord true) {} 20
#guard repeatsWithin .objects endedBeforeDrop {} 20
#guard repeatsWithin .objects frozenLastHandle {} 16
#guard repeatsWithin .objects claimedByAnother {} 24
-- The inner site of the first member, beside the second member.
#guard sitesRepeat [.taken, .joining] nestedAccumulation takeAll 20
#guard sitesRepeat [.inOrder] nestedAccumulation { overlap := fun o _ => o.isEmpty } 20
#guard sitesRepeat [.joinOne] bindingJoin {} 16
#guard sitesRepeat [.start, .join] endedApart {} 26
#guard sitesRepeat [.start, .join] tailApart {} 26

/-! ## Independent steps keep what each other reads

`exchangesHold` checks `readsKeptAt` at every state of its scripts. The
pairs the first form of `ReadsAgree` refused though they exchange are among
them. -/

#guard exchangesHold effectBesideReread {} 16
#guard exchangesHold endedBeforeDrop {} 20
#guard exchangesHold scopeEndBesideWrite {} 20

/-- The root and the context it started each add a handle to one word, which
the context then claims. -/
def shareBeside : Script := ⟨[
  [ fun a => .finish (.create .word Owned.handles (u8 0) (v a "w") (0, 1)),
    fun a => .read (v a "w") (handleOf fun o => .finish (.share o (v a "w1") (0, 2))),
    fun a => .consume (v a "w1") fun h => .finish (.start (1, 0) [("w", h)] none (0, 3)),
    fun a => .read (v a "w") (handleOf fun o => .finish (.share o (v a "w2") (0, 4))),
    fun _ => .finish (.join (0, 5)),
    fun a => .finish (.scopeExit [] [(v a "w", Owned.handles), (v a "w2", Owned.handles)] (0, 6)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "w") (handleOf fun o => .finish (.share o (v a "w3") (1, 1))),
    fun a => .read (v a "w") (handleOf fun o =>
      .claim ⟨.word o, []⟩ (claimWith 1) fun _ => .finish (.goto (1, 2))),
    fun a => .finish (.scopeExit [] [(v a "w", Owned.handles), (v a "w3", Owned.handles)] (1, 3)),
    fun _ => .finish (.ret []) ]
]⟩

#guard exchangesHold shareBeside {} 16
-- A step of the root beside one of the context it started.
#guard someIndependent (fun x y => x.source == .strand [] && y.source == .strand [0])
  shareBeside (Env.unordered {}) 8
-- Two steps that each add a handle to one object.
#guard someIndependent (fun x y => x.events.any fun e => y.events.any fun e' =>
    match e.kind.objectUse, e'.kind.objectUse with
    | some (o, true), some (o', true) => o == o'
    | _, _ => false)
  shareBeside (Env.unordered {}) 8
-- A claim of a word beside a step that adds a handle to it.
#guard someIndependent (fun x y => x.events.any fun e => y.events.any fun e' =>
    match e.kind, e'.kind with
    | .access a, .share o => a.claim && a.place.root == .word o
    | _, _ => false)
  shareBeside (Env.unordered {}) 8

end Probe.FrameReads
