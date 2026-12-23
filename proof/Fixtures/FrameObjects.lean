import Fixtures.ConcurrencyLemmas

/-!
# What a step of the class of objects reads (#825)

Machines two executions of one code reach that agree by `ReadsAgree` as #514
stated it and at which one strand's step on an object differs: the step
reads something the agreement leaves out. Each `#guard` checks the class of
the step, that `readsAgreeB` holds of the two machines and that the
conclusion of `FrameRepeats` (`repeatsB`) does not.
-/

namespace Probe.FrameObjects

open Kernel Probe Probe.Concurrency Probe.ConcurrencyLemmas

/-- Whether, under `env` with every order open, source `s`'s step from the
machine after `before` is of the class of objects, `readsAgreeB` holds of that
machine and the one after `other`, and the step is not taken alike there. -/
def leftOut (c : Script) (env : Env) (before other : List StepSource) (s : StepSource) : Option Bool := do
  let u := env.unordered
  let m ← afterSources c u before
  let n ← afterSources c u other
  let m' ← stepAt c u m s
  pure (sourceClass c m s == .objects && readsAgreeB u m n m' s.concerns && !repeatsB c u m m' n s)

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

#guard Probe.Determinism.safe claimedByAnother (Env.unordered {}) 40

-- A false guard reads its words' counts of claims [SHARE-3]. The step that
-- goes back to read a claimed word again makes no event, so the agreement
-- names nothing it read: before the claim the strand waits.
#guard leftOut claimedByAnother {}
  (started ++ [.strand [1], .strand [1], .strand [0]]) (started ++ [.strand [1], .strand [1]])
  (.strand [1]) == some true

-- Every step reads whether the execution has met exhaustion [STOR-8], which
-- another strand's count of steps decides.
#guard leftOut claimedByAnother { exhaust := fun s n => s == [0] && n == 1 }
  started (started ++ [.strand [0]]) (.strand [1]) == some true

/-- Context `[0]` makes a tail transfer, which leaves its first activation to
drop; context `[1]` ends the scope of that activation's binding. -/
def endedByAnother : Script := ⟨[
  [ fun _ => .finish (.start (1, 0) [("x", .owned (u8 0))] none (0, 1)),
    fun _ => .finish (.start (2, 0) [] none (0, 2)),
    fun _ => .finish (.join (0, 3)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun _ => .finish (.tail (1, 1) [] []),
    fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.scopeExit [.binding ([0], 0) "x"] [] (2, 1)),
    fun _ => .finish (.ret []) ]
]⟩

#guard Probe.Determinism.safe endedByAnother (Env.unordered {}) 30

-- The drop of a replaced activation records the scope end of the bindings
-- that have not left scope yet [REF-2], so it reads which have.
#guard leftOut endedByAnother {}
  [.strand [], .strand [], .strand [0]] [.strand [], .strand [], .strand [0], .strand [1]]
  (.strand [0]) == some true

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

-- The two steps are independent by their labels, yet after the effect the
-- object is held and context `[1]` waits: `StepsExchangeDiamond` fails here,
-- and `StepsExchange` at the statement's completion before the reread.
#guard (besideReread.map fun m => diamondAt effectBesideReread (Env.unordered {}) m) == some false
#guard ((besideReread.bind fun m => stepAt effectBesideReread (Env.unordered {}) m (.strand [0])).map fun m =>
  sequenceAt effectBesideReread (Env.unordered {}) m) == some false

end Probe.FrameObjects
