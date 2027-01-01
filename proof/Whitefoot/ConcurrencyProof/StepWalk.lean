module

public import Whitefoot.Determinism
public import Whitefoot.OwnProofs.Store

/-! # One walk over every kind of step

A relation `R a m` between the machine `a` a step of strand `s` is taken from
and a machine `m` the step has built so far holds of the machine the step
gives where it is closed under the operations the step function composes
(`StepWalk`), each named as the step function writes it: appending events,
setting the stepping strand's record, ending the execution, ending an
activation, a lifecycle write, setting the counts of the step's origin, the
beginning of a call, a start, the members of an overlap site under either
choice, the object steps, the reductions and results of a join, the step a
strand owes, and the commit of the ordered effects. The beginning of a call
and a start are each one operation, with the counts they set, since the
activation they begin is numbered by those counts.

The walk tells each operation that sets the stepping strand's record where the
frames of the new record run (`FramesFrom`): in an origin a frame of the
strand's record at `a` runs in, or in a member its running origin begins in
order in this step. It also tells it that the new record advances the record
at `a` (`Advances`): its count of steps is one more, since the step function
raises the count before it builds any record, and a record with no frame
gives one with none; and that each release the new record owes is admitted
under that record's own writes, the record not having completed
(`ReleasesAdmitted`). It tells the end of an activation which one the step
drops (`Drops`) and what a return checked of it (`DropChecked`), and events
that they change no object's record (`EvKind.touchesObject`), since an operation that changes one is whole. A step
the strand owes runs from a record that keeps the strand's reach, what it
holds and the release of its result (`PendingRecord`).

The walk also says whose authority the step uses: each write, creation, share
and close is under the write holdings of the stepping strand's record at `a`,
and a row and a join run at that record's reach. The events it appends apart
from those operations write no place (`EvKind.writes`). And each object the new record holds was
held by the record at `a`, or no other strand of `a` holds it (`Takes`).

`ControlWalk` is the walk without the step a strand owes and without the row,
for a proof that treats those by themselves (`CleanupOwned.lean`).

`StepWalk.step` proves that by cases on the step function, once. The host's
two steps, a production of a waiting call's outcome and a termination, compose
the same operations and three of their own (`HostWalk`), and
`StepWalk.source` proves the same of a step of any source.
`ConcurrencyProof/MemberRestrict.lean` instantiates it for the facts of
earlier accesses and the trace, `ConcurrencyProof/MemberBirths.lean` for the
member keys and the records of new taken members,
`ConcurrencyProof/FrameStep.lean` for the frame statements but that of
reads, `ConcurrencyProof/FrameReads.lean` for what a step's events decide,
`OwnProofs/ConstantsKept.lean` for the named constants no
step changes, `ConcurrencyProof/OwnStep.lean` for the stepping strand's
own record and the distinct identities of the strands,
`ConcurrencyProof/MemberOtherSteps.lean` for the object lifetimes and the
releases each strand owes, `ConcurrencyProof/HeldApart.lean` for the objects
strands hold, and `ConcurrencyProof/Holding.lean` for the places a step
writes. `Reachability.lean`
uses the walk for the remaining identity and lifetime invariants.
`MachineKeyProof.lean` uses the origins of guards and release walks to show
that normalization preserves every reachable machine. A new kind of step
adds its case here and an obligation each instance proves.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine, for parts L1, L4 and L12.
-/

@[expose] public section


namespace Kernel

variable {C P : Type}

/-- Whether an event ends an object's life. -/
def EvKind.endsLife : EvKind → Bool
  | .endOfLife _ _ => true
  | _ => false

/-- Whether an event is an access that writes, or frees what one consumed. -/
def EvKind.writes : EvKind → Bool
  | .access a => a.writes
  | .free _ => true
  | _ => false

/-- Whether an event changes the record of an object that exists: it adds or
ends a handle, ends an object's life or claims a word. -/
def EvKind.touchesObject : EvKind → Bool
  | .share _ => true
  | .atomicBegin _ => true
  | .handleEnd _ => true
  | .endOfLife _ _ => true
  | .access a => a.claim
  | _ => false

theorem EvKind.endsLife_of_touches {ks : List EvKind} (h : ∀ k ∈ ks, k.touchesObject = false) :
    ∀ k ∈ ks, k.endsLife = false := by
  intro k hk
  have := h k hk
  cases k <;> first | rfl | exact this

/-- The activation `act` is one the step of strand `s` at `a` drops: the one
it owes to drop, the first of a strand it joins, or the running one, which a
row leaves. -/
def Drops (a : Machine P) (s : StrandId) (act : ActId) : Prop :=
  ∃ x, a.strand? s = some x ∧
    ((∃ rest, x.pending = .drop act :: rest) ∨
     (x.pending = [] ∧ ∃ ids cells next, x.mode = .joining ids cells next ∧ ∃ t ∈ ids, act = (t, 0)) ∨
     (x.pending = [] ∧ x.mode = .run ∧ ∃ f rest, x.frames = f :: rest ∧ act = f.act))

/-- What a step of strand `s` at `a` that owes nothing checks of an activation
`act` it drops at a machine whose store is `t`. A return, which runs a row,
never drops the strand's first one as its last frame's, and none of the
activation's bindings but the copies the strand accumulates into holds a
value whose release does work. -/
def DropChecked (a : Machine P) (s : StrandId) (t : Store) (act : ActId) : Prop :=
  ∀ x, a.strand? s = some x → x.pending = [] ∧ (x.mode = .run →
    (∀ f, x.frames = [f] → act ≠ (s, 0)) ∧
      (t.held act (x.redirect.map (·.2))).any Held.releaseWork = false)

/-- Steps owed that hold no end of life. -/
def NoLifeOwed (ps : List Pending) : Prop := ∀ o r, Pending.endOfLife o r ∉ ps

/-- A record each of whose releases is of a place whose root admits its
consumption under the record's own writes, as a scope exit and a tail
transfer check of the releases they queue, and that has not completed while
it owes a release. -/
def ReleasesAdmitted (st : Strand P) : Prop :=
  ∀ p w, Pending.release p w ∈ st.pending →
    st.completed = false ∧ ({ kind := .consume, place := p } : Access).admitted st.writes = true

/-- What the record a step a strand owes runs from keeps of the strand's
record `x`: it has not completed, and it reaches, holds and owes a result's
release as `x` does. -/
structure PendingRecord (x st : Strand P) : Prop where
  completed : st.completed = false
  reach : st.reach = x.reach
  resultRelease : st.resultRelease = x.resultRelease
  holding : st.holding = x.holding
  attempt : st.attempt = x.attempt

/-- Each object the record `st` holds, which a step of strand `s` from `a`
sets, was held by the strand's record `x` at `a`, or no other strand of `a`
holds it. -/
def Takes (a : Machine P) (s : StrandId) (x st : Strand P) : Prop :=
  ∀ o ∈ st.holding, o ∈ x.holding ∨ ∀ y ∈ a.strands, y.id ≠ s → o ∉ y.holding

/-- Where the frames `fs` of a new record of a strand whose record was `x`
run: each in an origin one of `x`'s frames runs in, or in a member `o ++ [j]`
of the running origin `o` numbered below `k`. -/
def FramesFrom (x : Strand P) (o : StrandId) (k : Nat) (fs : List (Frame P)) : Prop :=
  ∀ g ∈ fs, (∃ g' ∈ x.frames, g'.origin = g.origin) ∨ ∃ j, j < k ∧ g.origin = o ++ [j]

/-- Starting an attempt saves the waiting caller before jumping to the guard.
Every other step with a live attempt carries the entire saved record forward. -/
def AttemptFrom (a : Machine P) (x st : Strand P) : Prop :=
  ∀ g, st.attempt = some g → x.attempt = some g ∨
    (x.frames = g.frames ∧ (∃ seen, x.mode = .atomic g.target g.header seen g.entry) ∧
      g.base = a.counts g.origin ∧ g.header.resultBinding = some g.name ∧
      ∃ f fs, g.frames = f :: fs ∧ g.receiver = f.act ∧ g.origin = f.origin)

theorem AttemptFrom.kept {a : Machine P} {x st : Strand P} (e : st.attempt = x.attempt) : AttemptFrom a x st :=
  fun _ eq => .inl (e.symm.trans eq)

theorem AttemptFrom.clear {a : Machine P} {x st : Strand P} (e : st.attempt = none) : AttemptFrom a x st := by
  intro g eq
  rw [e] at eq
  cases eq

/-- The strand advances one step, preserving an empty stack and accounting
for the source of any saved guard caller. -/
structure Advances (a : Machine P) (x st : Strand P) : Prop where
  steps : st.steps = x.steps + 1
  empty : x.frames = [] → st.frames = []
  attempt : AttemptFrom a x st

namespace Advances

variable {a : Machine P} {x st : Strand P}

theorem of_cons {f : Frame P} {callers : List (Frame P)} (hs : st.steps = x.steps + 1)
    (e : x.frames = f :: callers) (origin : AttemptFrom a x st) : Advances a x st :=
  ⟨hs, (fun h => by rw [e] at h; cases h), origin⟩

theorem of_frames (hs : st.steps = x.steps + 1) (hf : st.frames = x.frames)
    (origin : AttemptFrom a x st) : Advances a x st :=
  ⟨hs, (fun h => hf.trans h), origin⟩

theorem goto (h : Advances a x st) (p : P) : Advances a x (st.goto p) := by
  refine ⟨?_, (fun hx => ?_), ?_⟩
  · have e : (st.goto p).steps = st.steps := by
      unfold Strand.goto
      split <;> rfl
    rw [e]
    exact h.1
  · have hn := h.2 hx
    have e : st.goto p = st := by simp only [Strand.goto, hn]
    rw [e]
    exact hn
  · intro g eq
    apply h.attempt g
    unfold Strand.goto at eq
    split at eq <;> exact eq

end Advances

/-- The machine after the first member an overlap site runs in order
(`inOrderMembers`). -/
def inOrderNext (m : Machine P) (o : StrandId) (site i : Nat) (args : List (String × Held)) :
    Machine P :=
  ({ m with store := bindArgs m.store (o ++ [(m.counts o).started], 0) args,
            members := m.members ++
              [(o ++ [(m.counts o).started], { origin := o, site, index := i, taken := false })] } :
      Machine P).setCounts o { m.counts o with started := (m.counts o).started + 1 }

theorem inOrderMembers_cons (m : Machine P) (o : StrandId) (site i : Nat) (entry : P)
    (args : List (String × Held)) (rest : List (P × List (String × Held))) :
    inOrderMembers m o site i ((entry, args) :: rest) =
      ((inOrderMembers (inOrderNext m o site i args) o site (i + 1) rest).1,
        ({ point := entry, act := (o ++ [(m.counts o).started], 0),
           origin := o ++ [(m.counts o).started] } : Frame P) ::
          (inOrderMembers (inOrderNext m o site i args) o site (i + 1) rest).2) := rfl

/-- The machine after the first member of an overlap site whose permission is
taken is begun, before its events (`startMembers`). -/
def startBase (m : Machine P) (s o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach)
    (k : Nat) (entry : P) (args : List (String × Held)) : Machine P :=
  let c := m.counts o
  let child := o ++ [c.started]
  let act : ActId := (child, 0)
  let numbered := (List.range cells.length).zip cells
  let initial : List (String × Held) := numbered.filterMap fun (i, cl) =>
    cl.initialCopy.map fun h => (copyName i, h)
  let member : Strand P :=
    { id := child, frames := [{ point := entry, act, origin := child }], member := true,
      starter := s, redirect := (numbered.map fun (i, cl) => (cl.places, copyPlace act i)) ++ r.redirect,
      within := r.holding, withinReadOnly := r.readOnly }
  ({ m with store := bindArgs m.store act (args ++ initial), strands := m.strands ++ [member],
            members := m.members ++ [(child, { origin := o, site, index := k, taken := true })] } :
      Machine P).setCounts o { c with started := c.started + 1 }

/-- The machine after the first member of an overlap site whose permission is
taken starts (`startMembers`). -/
def startNext (m : Machine P) (s o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach)
    (k : Nat) (entry : P) (args : List (String × Held)) : Machine P :=
  (startBase m s o site cells r k entry args).emit s
    (.start (o ++ [(m.counts o).started]) :: bindEvents (o ++ [(m.counts o).started], 0) args)

theorem startMembers_cons (m : Machine P) (s o : StrandId) (site : Nat) (cells : List Cell)
    (r : StrandReach) (k : Nat) (entry : P) (args : List (String × Held))
    (rest : List (P × List (String × Held))) :
    (startMembers m s o site cells r k ((entry, args) :: rest)).1 =
      (startMembers (startNext m s o site cells r k entry args) s o site cells r (k + 1) rest).1 := rfl

/-- The control obtained at this exact frame by running its row. -/
def FromRow [Code C P] (c : C) (f : Frame P) (ctl : Control P) : Prop :=
  ∀ Q, RowFinishes Q (Code.rowAt c f.point f.act) → Q ctl

/-- The two controls that supply the walks of a list of releases. -/
inductive ReleasesFrom [Code C P] (c : C) (f : Frame P)
    (rel : List (Place × (Owned → List ObjId))) : Prop where
  | scope {ends next} : FromRow c f (.scopeExit ends rel next) → ReleasesFrom c f rel
  | tail {entry args} : FromRow c f (.tail entry args rel) → ReleasesFrom c f rel

/-- A guard comes from the row at the head, or is kept while its words
are read again. An exit or tail transfer redirects places but keeps their walks. -/
structure FunctionsFrom [Code C P] (c : C) (x st : Strand P) : Prop where
  header : ∀ o h seen next, st.mode = .atomic o h seen next →
    st.frames = x.frames ∧
      ((∃ old, x.mode = .atomic o h old next) ∨
       ∃ f rest, x.frames = f :: rest ∧ FromRow c f (.atomicBegin o h next))
  release : ∀ p w, Pending.release p w ∈ st.pending →
    (∃ f rest rel q, x.frames = f :: rest ∧ ReleasesFrom c f rel ∧ (q, w) ∈ rel) ∨
      x.resultRelease = some w
  resultRelease : ∀ w, st.resultRelease = some w → x.resultRelease = some w

namespace FunctionsFrom

variable [Code C P] {c : C} {x st : Strand P}

theorem empty (hp : st.pending = [])
    (hm : ∀ o h seen next, st.mode ≠ .atomic o h seen next)
    (hw : st.resultRelease = x.resultRelease) : FunctionsFrom c x st :=
  ⟨fun o h seen next e => (hm o h seen next e).elim, by simp [hp], fun _ h => hw.symm.trans h⟩

theorem run (hm : st.mode = .run) (hp : st.pending = [])
    (hw : st.resultRelease = x.resultRelease) : FunctionsFrom c x st :=
  empty hp (by simp [hm]) hw

theorem again {o : ObjId} {h : Atomic} {old seen : List (Held × Nat)} {next : P}
    (before : x.mode = .atomic o h old next) (after : st.mode = .atomic o h seen next)
    (hf : st.frames = x.frames) (hp : st.pending = [])
    (hw : st.resultRelease = x.resultRelease) : FunctionsFrom c x st := by
  refine ⟨?_, by simp [hp], fun _ h => hw.symm.trans h⟩
  intro _ _ _ _ eq
  rw [after] at eq
  cases eq
  exact ⟨hf, .inl ⟨_, before⟩⟩

end FunctionsFrom

/-- What a relation `R a m`, from the machine `a` a step of strand `s` is
taken from to a machine `m` the step has built so far, is closed under: each
operation the step function composes, as it writes it, but a step the strand
owes and a row (`StepWalk`). `a.originOf s` is the origin whose counts the
step sets and whose activations and strands it begins; `x` is the stepping
strand's record at `a`. A creation and the increment of its origin's creation
count are one operation, so the count bounds every object of each intermediate
machine too.

`Q a m` is what holds once the step has set the stepping strand's record, the
last operation but for the counts of the ordered effects. It is `R` where not
given: a relation that must not lose what the record owes takes another. -/
structure ControlWalk [Code C P] (c : C) (env : Env) (s : StrandId)
    (R : Machine P → Machine P → Prop) (Q : Machine P → Machine P → Prop := R) : Prop where
  /-- The stepping strand's new record, which owes no end of life and whose
  releases its own writes admit. -/
  set : ∀ {a m : Machine P} {x st : Strand P}, R a m → a.strand? s = some x → st.id = s →
    NoLifeOwed st.pending → FramesFrom x (a.originOf s) (m.counts (a.originOf s)).started st.frames →
    ReleasesAdmitted st → Advances a x st → FunctionsFrom c x st → Takes a s x st → Q a (m.setStrand st)
  /-- Events that change no object's record, write no place and free
  nothing. -/
  emit : ∀ {a m : Machine P} {y : StrandId} {ks : List EvKind}, R a m →
    (∀ k ∈ ks, k.touchesObject = false) → (∀ k ∈ ks, k.writes = false) → R a (m.emit y ks)
  /-- The end of the execution. -/
  ended : ∀ {a m : Machine P} {v : List Held}, R a m → R a { m with ended := some v }
  /-- The end of an activation the step drops. -/
  drop : ∀ {a m : Machine P} {act : ActId}, R a m → Drops a s act → DropChecked a s m.store act →
    R a (m.dropActivation act)
  /-- A lifecycle write under the strand's write holdings. -/
  write : ∀ {a m n : Machine P} {y : StrandId} {hs : List ObjId} {p : Place} {v : Held},
    R a m → lifecycleWrite m y hs p v = .ok n → (∃ x, a.strand? s = some x ∧ hs = x.writes) → R a n
  /-- New counts of the step's origin: as many activations and starts, and no
  fewer creations. -/
  counts : ∀ {a m : Machine P} {o : StrandId} {k : Counts}, R a m → a.originOf s = o →
    k.acts = (m.counts o).acts → k.started = (m.counts o).started →
    (m.counts o).creations ≤ k.creations → R a (m.setCounts o k)
  /-- A guard's final return, after dropping the callee and writing the
  answer. The attempt and the stack come from the stepping strand. -/
  guardReturn : ∀ {a m n : Machine P} {x st : Strand P} {g : GuardAttempt P}
    {f : Frame P} {eff es : List Effect},
    R a m → a.strand? s = some x → st.id = s → x.attempt = some g →
    st.attempt = x.attempt → x.frames = f :: st.frames → st.pending = [] →
    st.steps = x.steps + 1 → st.mode = .run → st.resultRelease = x.resultRelease →
    st.holding = x.holding → st.member = false →
    st.frames.map Frame.origin = g.frames.map Frame.origin →
    f.dests.any (fun d => d.root == g.result) = true →
    finishGuard env.inputs.sharedOrder eff m st g = .next n es → Q a n
  /-- The activation a call begins, its events and its counts. -/
  call : ∀ {a m : Machine P} {y o : StrandId} {args : List (String × Held)}, R a m → a.originOf s = o →
    (∃ x, a.strand? s = some x) → R a ((({ m with store := bindArgs m.store (o, (m.counts o).acts) args } : Machine P).emit y
      (bindEvents (o, (m.counts o).acts) args)).setCounts o { m.counts o with acts := (m.counts o).acts + 1 })
  /-- A start: the started strand, its activation, the counts and the events. -/
  start : ∀ {a m : Machine P} {y o : StrandId} {entry : P} {args : List (String × Held)}
    {dest : Option Place} {walk : Option (Owned → List ObjId)},
    R a m → a.originOf s = o → (∃ x, a.strand? s = some x) →
    (∃ f next, FromRow c f (.start entry args dest next walk)) →
    R a ((({ m with
              store := bindArgs m.store (o ++ [(m.counts o).started], 0) args,
              strands := m.strands ++
                [{ id := o ++ [(m.counts o).started],
                   frames := [{ point := entry, act := (o ++ [(m.counts o).started], 0),
                                origin := o ++ [(m.counts o).started] }],
                   resultTo := dest, resultRelease := walk }] } : Machine P).setCounts o
        { m.counts o with started := (m.counts o).started + 1 }).emit y
        (.start (o ++ [(m.counts o).started]) :: bindEvents (o ++ [(m.counts o).started], 0) args))
  /-- The members of a site whose permission is taken. -/
  launch : ∀ {a m : Machine P} {y o : StrandId} {site : Nat} {cells : List Cell} {r : StrandReach}
    {i : Nat} {entries : List (P × List (String × Held))}, R a m → a.originOf s = o →
    (∃ x, a.strand? s = some x) → R a (startMembers m y o site cells r i entries).1
  /-- The members of a site executed in order. -/
  inOrder : ∀ {a m : Machine P} {o : StrandId} {site i : Nat} {entries : List (P × List (String × Held))},
    R a m → a.originOf s = o → (∃ x, a.strand? s = some x) → R a (inOrderMembers m o site i entries).1
  /-- A creation at the next number of the running origin, which nothing the
  step did before has advanced. -/
  create : ∀ {a m n : Machine P} {y : StrandId} {hs : List ObjId} {o : StrandId} {k : ObjKind}
    {w : Owned → List ObjId} {v : Owned} {p : Place},
    R a m → a.originOf s = o → Kernel.create m y hs (o, (m.counts o).creations) k w v p = .ok n →
    (∃ old f rest dest next, a.strand? s = some old ∧ old.frames = f :: rest ∧
      FromRow c f (.create k w v dest next)) →
    (∃ x, a.strand? s = some x ∧ hs = x.writes) → m.counts o = a.counts o →
    R a (n.setCounts o { m.counts o with creations := (m.counts o).creations + 1 })
  /-- A share. -/
  share : ∀ {a m n : Machine P} {y : StrandId} {hs : List ObjId} {x : ObjId} {p : Place},
    R a m → Kernel.share m y hs x p = .ok n → (∃ x, a.strand? s = some x ∧ hs = x.writes) →
    (∃ old f rest dest next, a.strand? s = some old ∧ old.frames = f :: rest ∧
      FromRow c f (.share x dest next)) → R a n
  /-- A close, and the record that owes what it owes. -/
  close : ∀ {a m n : Machine P} {y : StrandId} {hs : List ObjId} {h d : Place} {pend : List Pending}
    {x st : Strand P}, R a m → Kernel.close m y hs h d = .ok (n, pend) → a.strand? s = some x →
    st.id = s → st.pending = pend → FramesFrom x (a.originOf s) (n.counts (a.originOf s)).started st.frames →
    Advances a x st → st.mode = .run → st.resultRelease = x.resultRelease → hs = x.writes →
    st.reach = x.reach → Takes a s x st → Q a (n.setStrand st)
  /-- The beginning of an atomic statement. -/
  begin : ∀ {a m n : Machine P} {y : StrandId} {x : ObjId}, R a m → beginStatement m y x = .ok n →
    (∃ old f rest target header next, a.strand? s = some old ∧ old.frames = f :: rest ∧
      FromRow c f (.atomicBegin target header next) ∧ x ∈ header.held target) → R a n
  /-- The completion of an atomic statement, and the record that owes what it
  owes. -/
  complete : ∀ {a m n : Machine P} {y : StrandId} {os : List ObjId} {pend : List Pending}
    {x st : Strand P}, R a m → completeStatement m y os = .ok (n, pend) → a.strand? s = some x →
    st.id = s → st.pending = pend → FramesFrom x (a.originOf s) (n.counts (a.originOf s)).started st.frames →
    Advances a x st → st.mode = .run → st.resultRelease = x.resultRelease → Takes a s x st →
    Q a (n.setStrand st)
  /-- The reductions of a join. -/
  reduce : ∀ {a m n : Machine P} {y : StrandId} {r : StrandReach} {acts : List ActId} {i : Nat}
    {cells : List Cell}, R a m → reduceCells m y r acts i cells = .ok n →
    (∃ x, a.strand? s = some x ∧ r = x.reach) → R a n
  /-- The results a join writes. -/
  results : ∀ {a m n : Machine P} {y : StrandId} {r : StrandReach} {ids : List StrandId},
    R a m → joinResults m y r ids = .ok n → (∃ x, a.strand? s = some x ∧ r = x.reach) → R a n
  /-- The counts of the ordered effects. -/
  commit : ∀ {a m : Machine P} {es : List Effect}, Q a m → Q a (commit m es)
  /-- The record of a site's launch. -/
  note : ∀ {a m : Machine P} {o : StrandId} {site : Nat} {pt : P}, R a m → R a (m.noteLaunch o site pt)
  /-- A step that sets no record: the end of the execution, and the host's. -/
  finish : ∀ {a m : Machine P}, R a m → Q a m := by exact fun h => h

/-- What a relation is closed under where it is closed under each operation
the step function composes: those of `ControlWalk`, a step the strand owes and
a row. A proof that treats a row by itself takes its control from the machine
the row leaves (`ControlWalk.controls`). -/
structure StepWalk [Code C P] (c : C) (env : Env) (s : StrandId)
    (R : Machine P → Machine P → Prop) (Q : Machine P → Machine P → Prop := R) : Prop
    extends ControlWalk c env s R Q where
  /-- A step the strand owes, from the machine it is taken at. -/
  pending : ∀ {a n : Machine P} {x st : Strand P} {p : Pending} {es : List Effect},
    R a a → a.strand? s = some x → pendingStep a st p = .next n es → st.id = s →
    x.pending = p :: st.pending → st.frames = x.frames → st.steps = x.steps + 1 → st.mode = x.mode →
    PendingRecord x st → Q a n
  /-- The accesses of a row at the strand's reach and the claims they count. -/
  row : ∀ {a : Machine P} {r : StrandReach} {code : Row P} {t : Store} {evs : List RowEvent}
    {ctl : Control P} {y : StrandId} {stamp : WindowStamp},
    R a a → execRow r code a.store [] = .ok t evs ctl →
    (∃ x, a.strand? s = some x ∧ r = x.reach) →
    R a ((({ a with store := t } : Machine P).emit y (stamp.kinds evs)).noteClaims
      (RowEvent.accesses evs))

/-- What a relation `R a m` is closed under besides the operations of a
strand's step, for the host's two steps that concern strand `s`
(`produceStep`, `terminateStep`), which also append events, write and commit
as a strand's step does: the events appended since `a` marked as the host's,
the record of `s` at `a` in another mode, and the end of the execution by the
host with its event. -/
structure HostWalk (s : StrandId) (R : Machine P → Machine P → Prop) : Prop where
  /-- The events appended since `a`, marked as made by a step of the host. -/
  mark : ∀ {a m : Machine P}, R a m → R a (m.markHost a.trace.size)
  /-- The record strand `s` has at `a`, with its host outcome. -/
  produced : ∀ {a m : Machine P} {x : Strand P} {md : Mode P}, R a a → R a m → a.strand? s = some x →
    m.strands = a.strands → (∃ k d writes next v, md = .host k d writes next (some v)) →
    R a (m.setStrand { x with mode := md })
  /-- The host's termination with the status `v` and its event. -/
  hostEnded : ∀ {a m : Machine P} {v : Held}, R a m →
    R a { m with ended := some [v], endedByHost := true,
                 trace := if m.record then m.trace.push
                   { strand := [], kind := .hostTermination v, origin := [], byHost := true } else m.trace }

namespace FramesFrom

variable {x : Strand P} {o : StrandId} {k : Nat} {f g : Frame P} {callers fs : List (Frame P)}

theorem nil : FramesFrom x o k [] := fun _ hg => by cases hg

theorem of_eq (h : fs = x.frames) : FramesFrom x o k fs := by
  subst h
  exact fun g hg => .inl ⟨g, hg, rfl⟩

theorem tail (e : x.frames = f :: callers) : FramesFrom x o k callers :=
  fun g hg => .inl ⟨g, by rw [e]; exact List.mem_cons_of_mem _ hg, rfl⟩

/-- A frame in place of the first, running in the same origin. -/
theorem head (h : FramesFrom x o k (g :: fs)) {g' : Frame P} (same : g'.origin = g.origin) :
    FramesFrom x o k (g' :: fs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hm
  · rcases h g List.mem_cons_self with ⟨g'', hm', he⟩ | ⟨j, hj, he⟩
    · exact .inl ⟨g'', hm', he.trans same.symm⟩
    · exact .inr ⟨j, hj, same.trans he⟩
  · exact h y (List.mem_cons_of_mem _ hm)

/-- A frame running in the running frame's origin, above frames from `x`. -/
theorem cons (e : x.frames = f :: callers) (same : g.origin = f.origin) (h : FramesFrom x o k fs) :
    FramesFrom x o k (g :: fs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hm
  · exact .inl ⟨f, by rw [e]; exact List.mem_cons_self, same.symm⟩
  · exact h y hm

/-- The running frame at another point, its children changed, above the
callers. -/
theorem here (e : x.frames = f :: callers) (same : g.origin = f.origin) :
    FramesFrom x o k (g :: callers) :=
  cons e same (FramesFrom.tail e)

theorem goto {st : Strand P} (h : FramesFrom x o k st.frames) (p : P) :
    FramesFrom x o k (st.goto p).frames := by
  cases hf : st.frames with
  | nil =>
    have e : st.goto p = st := by simp only [Strand.goto, hf]
    rw [e, hf]
    exact nil
  | cons g rest =>
    have e : (st.goto p).frames = { g with point := p } :: rest := by simp only [Strand.goto, hf]
    rw [e]
    rw [hf] at h
    exact h.head rfl

theorem more {k' : Nat} (h : k ≤ k') : FramesFrom x o k fs → FramesFrom x o k' fs := by
  intro hf g hg
  rcases hf g hg with old | ⟨j, hj, he⟩
  · exact .inl old
  · exact .inr ⟨j, Nat.lt_of_lt_of_le hj h, he⟩

end FramesFrom

/-- The claims a row makes are not among the counts of its origin. -/
theorem Strands.noteClaims_counts : ∀ (accs : List Access) (m : Machine P) (o : StrandId),
    (m.noteClaims accs).counts o = m.counts o
  | [], _, _ => rfl
  | a :: as, m, o => by
    have ih := Strands.noteClaims_counts as
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, ih]
    split <;> (try split) <;> rfl

namespace StepWalk

theorem noLife_of_nil {ps : List Pending} (h : ps = []) : NoLifeOwed ps := by
  subst h
  intro o r hr
  cases hr

theorem admitted_of_nil {st : Strand P} (h : st.pending = []) : ReleasesAdmitted st := by
  intro p w hr
  rw [h] at hr
  cases hr

theorem found_id {m : Machine P} {s : StrandId} {x : Strand P} (h : m.strand? s = some x) : x.id = s := by
  simpa using List.find?_some h

theorem goto_pending (st : Strand P) (pt : P) : (st.goto pt).pending = st.pending := by
  unfold Strand.goto
  split <;> rfl

theorem goto_id (st : Strand P) (pt : P) : (st.goto pt).id = st.id := by
  unfold Strand.goto
  split <;> rfl

theorem goto_resultRelease (st : Strand P) (pt : P) : (st.goto pt).resultRelease = st.resultRelease := by
  unfold Strand.goto
  split <;> rfl

theorem goto_holding (st : Strand P) (pt : P) : (st.goto pt).holding = st.holding := by
  unfold Strand.goto
  split <;> rfl

theorem counts_emit (m : Machine P) (y : StrandId) (ks : List EvKind) (o : StrandId) :
    (m.emit y ks).counts o = m.counts o := by
  unfold Machine.emit
  split <;> rfl

theorem counts_setCounts (m : Machine P) (o : StrandId) (k : Counts) :
    (m.setCounts o k).counts o = k := by
  show ((((o, k) :: m.origins.filter (·.1 != o)).find? (·.1 == o)).map (·.2)).getD {} = k
  simp [List.find?]

theorem counts_setCounts_other (m : Machine P) {o y : StrandId} (k : Counts) (ne : y ≠ o) :
    (m.setCounts o k).counts y = m.counts y := by
  have hk := own_find?_filter_of_keeps (fun x : StrandId × Counts => x.1 != o) (fun x => x.1 == y)
    (fun x hx => bne_iff_ne.mpr fun eq => ne ((beq_iff_eq.mp hx).symm.trans eq)) m.origins
  have hc : (o == y) = false := by
    cases hb : (o == y) with
    | false => rfl
    | true => exact absurd (beq_iff_eq.mp hb).symm ne
  show ((((o, k) :: m.origins.filter (·.1 != o)).find? (·.1 == y)).map (·.2)).getD {} =
    ((m.origins.find? (·.1 == y)).map (·.2)).getD {}
  simp only [List.find?, hc, hk]

/-- The first edge below the issuer determines membership of the
entire private subtree, including nested launches. -/
theorem child_iff (g : GuardAttempt P) (t : StrandId) :
    g.child t = true ↔ ∃ i, g.base.started ≤ i ∧ g.origin ++ [i] <+: t := by
  unfold GuardAttempt.child
  rw [Bool.and_eq_true, List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨⟨tail, rfl⟩, hit⟩
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hit
    cases tail with
    | nil => contradiction
    | cons i rest =>
      exact ⟨i, of_decide_eq_true hit, rest, by simp⟩
  · rintro ⟨i, bound, rest, rfl⟩
    rw [List.append_assoc]
    refine ⟨List.prefix_append _ _, ?_⟩
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    exact decide_eq_true bound

theorem child_below {g : GuardAttempt P} {u t : StrandId} (inside : g.child u = true)
    (below : u <+: t) : g.child t = true := by
  obtain ⟨i, bound, pre⟩ := (child_iff g u).mp inside
  exact (child_iff g t).mpr ⟨i, bound, pre.trans below⟩

private theorem find_survivor {α : Type} (g : GuardAttempt P) (id : α → StrandId)
    (xs : List α) (s : StrandId) :
    (xs.filter fun x => !g.child (id x)).find? (fun x => id x == s) =
      if g.child s then none else xs.find? (fun x => id x == s) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases same : id x = s
    · cases hx : g.child s <;> simp [List.find?, same, hx, ih]
    · have miss : (id x == s) = false := beq_eq_false_iff_ne.mpr same
      cases hx : g.child (id x) <;> simp [List.find?, miss, hx, ih]

/-- A retired member cannot be looked up, even if its number appears
more than once. Every other strand retains its previous record. -/
theorem strand_retire (g : GuardAttempt P) (m : Machine P) (s : StrandId) :
    (g.retire m).strand? s = if g.child s then none else m.strand? s :=
  find_survivor g Strand.id m.strands s

/-- On rollback the owner recovers its starting counters. Other origins
outside the attempt keep all their intervening advances. -/
theorem counts_retire (g : GuardAttempt P) (m : Machine P) (s : StrandId) :
    (g.retire m).counts s =
      if g.child s then {} else if s = g.origin then g.base else m.counts s := by
  let u := m.setCounts g.origin g.base
  change (((u.origins.filter fun x => !g.child x.1).find? (·.1 == s)).map (·.2)).getD {} = _
  rw [find_survivor g Prod.fst u.origins s]
  split
  · rfl
  · change u.counts s = _
    split
    · subst s
      exact counts_setCounts _ _ _
    · exact counts_setCounts_other _ _ (by assumption)

/-- Publication keeps the provisional counts, including advances by
other origins. A retry removes only the attempt's subtree and rewinds
the initiating origin. The decision itself consumes no host input. -/
theorem settle_counts {m n : Machine P} {order : List StrandId} {eff es : List Effect}
    {st : Strand P} {g : GuardAttempt P} {answer : Bool}
    (ok : settleGuard order eff m st g answer = .next n es) :
    n.hostDone = m.hostDone ∧ n.store = m.store ∧
      ((es = eff ++ [.shared] ∧ answer = true ∧ ∀ s, n.counts s = m.counts s) ∨
       (es = eff ∧ n.trace = m.trace ∧
        (∀ x, x ∈ n.members ↔ x ∈ m.members ∧ g.child x.1 = false) ∧
        ∀ s, n.counts s =
          if g.child s then {} else if s = g.origin then g.base else m.counts s)) := by
  simp only [settleGuard] at ok
  split at ok
  · rename_i turn
    cases ok
    refine ⟨?_, Machine.emit_store _ _ _, .inl ⟨rfl, (Bool.and_eq_true_iff.mp turn).1,
      fun s => counts_emit _ _ _ s⟩⟩
    change (m.emit st.id (g.header.effects g.target)).hostDone = m.hostDone
    unfold Machine.emit
    split <;> rfl
  · by_cases ready : g.canRetire m st.id = true
    · rw [ite_eq_left ready] at ok
      cases ok
      refine ⟨rfl, rfl, .inr ⟨rfl, rfl, ?_, counts_retire g m⟩⟩
      intro x
      change x ∈ m.members.filter (fun y => !g.child y.1) ↔ _
      simp only [List.mem_filter, Bool.not_eq_true']
    · rw [ite_eq_right ready] at ok
      cases ok

/-- Publishing a guard or retiring its private subtree preserves the
object table and the release walk paired with each object. -/
theorem finish_tables {m n : Machine P} {order : List StrandId} {eff es : List Effect}
    {st : Strand P} {g : GuardAttempt P}
    (ok : finishGuard order eff m st g = .next n es) :
    n.objects = m.objects ∧ n.walks = m.walks := by
  have tables (v : Machine P) (ks : List EvKind) :
      (v.emit st.id ks).objects = v.objects ∧ (v.emit st.id ks).walks = v.walks := by
    unfold Machine.emit
    split <;> exact ⟨rfl, rfl⟩
  unfold finishGuard at ok
  split at ok
  · cases ok
  · rename_i answer reads evaluated
    let cleared : Machine P := { m with store := m.store.setRoot g.result none }
    have cut := tables cleared (g.resultEvents reads)
    simp only [settleGuard] at ok
    split at ok
    · cases ok
      have published := tables (cleared.emit st.id (g.resultEvents reads)) (g.header.effects g.target)
      exact ⟨published.1.trans cut.1, published.2.trans cut.2⟩
    · split at ok
      · cases ok
        exact cut
      · cases ok

theorem resume_tables {m n : Machine P} {order : List StrandId} {eff es : List Effect}
    {st : Strand P} {dests : List Place}
    (ok : resumeCaller order eff m st dests = .next n es) :
    n.objects = m.objects ∧ n.walks = m.walks := by
  unfold resumeCaller at ok
  split at ok
  · split at ok
    · split at ok <;> try contradiction
      exact finish_tables ok
    · cases ok
      exact ⟨rfl, rfl⟩
  · cases ok
    exact ⟨rfl, rfl⟩

/-- The caller is the only record installed at the decision. The
remaining records form a subset with the same successful lookups, even
on a machine with duplicate ids. No release is added to the caller. -/
theorem finish_records {m n : Machine P} {order : List StrandId} {eff es : List Effect}
    {st : Strand P} {g : GuardAttempt P}
    (ok : finishGuard order eff m st g = .next n es) :
    ∃ (u : Machine P) (y : Strand P), n = u.setStrand y ∧
      y.id = st.id ∧ y.pending = st.pending ∧ (y.holding = st.holding ∨ y.holding = []) ∧
      (∀ z ∈ u.strands, z ∈ m.strands) ∧
      ∀ t z, u.strand? t = some z → m.strand? t = some z := by
  unfold finishGuard at ok
  split at ok
  · cases ok
  · rename_i answer reads test
    let v := ({ m with store := m.store.setRoot g.result none } : Machine P).emit st.id
      (g.resultEvents reads)
    have same : v.strands = m.strands := Machine.emit_strands _ _ _
    simp only [settleGuard] at ok
    split at ok
    · cases ok
      have keep : (v.emit st.id (g.header.effects g.target)).strands = m.strands :=
        (Machine.emit_strands v st.id (g.header.effects g.target)).trans same
      refine ⟨_, _, rfl, rfl, rfl, .inl rfl, ?_, ?_⟩
      · intro z hz
        rw [← keep]
        exact hz
      · intro t z hz
        unfold Machine.strand?
        rw [← keep]
        exact hz
    · by_cases ready : g.canRetire v st.id = true
      · rw [ite_eq_left ready] at ok
        cases ok
        refine ⟨g.retire v, _, rfl, rfl, rfl, .inr rfl, ?_, ?_⟩
        · intro z hz
          rw [← same]
          change z ∈ v.strands.filter (fun x => !g.child x.id) at hz
          exact (List.mem_filter.mp hz).1
        · intro t z hz
          rw [strand_retire] at hz
          split at hz
          · cases hz
          · unfold Machine.strand?
            rw [← same]
            exact hz
      · rw [ite_eq_right ready] at ok
        cases ok

/-- Pending work can only survive on a record left unchanged. -/
theorem finish_pending {m n : Machine P} {order : List StrandId} {eff es : List Effect}
    {st : Strand P} {g : GuardAttempt P} (empty : st.pending = [])
    (ok : finishGuard order eff m st g = .next n es) :
    ∀ z ∈ n.strands, z ∈ m.strands ∨ z.pending = [] := by
  obtain ⟨u, y, rfl, _, pending, _, kept, _⟩ := finish_records ok
  intro z hz
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
  split
  · exact .inr (pending.trans empty)
  · exact .inl (kept w hw)

theorem lifecycleWrite_counts {m n : Machine P} {y : StrandId} {hs : List ObjId} {p : Place} {v : Held}
    (ok : lifecycleWrite m y hs p v = .ok n) (o : StrandId) : n.counts o = m.counts o := by
  simp only [lifecycleWrite] at ok
  split at ok
  · cases ok
    exact counts_emit _ _ _ _
  · cases ok

theorem create_counts {m n : Machine P} {y : StrandId} {hs : List ObjId} {x : ObjId} {k : ObjKind}
    {w : Owned → List ObjId} {v : Owned} {p : Place}
    (ok : Kernel.create m y hs x k w v p = .ok n) (o : StrandId) : n.counts o = m.counts o := by
  simp only [Kernel.create] at ok
  exact (lifecycleWrite_counts ok o).trans (counts_emit _ _ _ _)

/-- The members an overlap site runs in order run in origins of the site's
origin, numbered below its count of starts after them; that count does not
fall. -/
theorem inOrder_origins (o : StrandId) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      (m.counts o).started ≤ ((inOrderMembers m o site i entries).1.counts o).started ∧
      ∀ g ∈ (inOrderMembers m o site i entries).2,
        ∃ j, j < ((inOrderMembers m o site i entries).1.counts o).started ∧ g.origin = o ++ [j]
  | [], m, i => ⟨Nat.le_refl _, by intro g hg; simp [inOrderMembers] at hg⟩
  | (entry, args) :: rest, m, i => by
    rw [inOrderMembers_cons]
    dsimp only
    obtain ⟨le, ih⟩ := inOrder_origins o site rest (inOrderNext m o site i args) (i + 1)
    have next : ((inOrderNext m o site i args).counts o).started = (m.counts o).started + 1 := by
      simp only [inOrderNext, counts_setCounts]
    refine ⟨by omega, ?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hm
    · exact ⟨(m.counts o).started, by omega, rfl⟩
    · exact ih g hm

theorem FramesFrom.inOrder {x : Strand P} {f : Frame P} {callers : List (Frame P)}
    (e : x.frames = f :: callers) (m : Machine P) (site : Nat) (entries : List (P × List (String × Held)))
    (y : StrandId) (ks : List EvKind) (next : P) :
    FramesFrom x f.origin (((inOrderMembers m f.origin site 0 entries).1.emit y ks).counts f.origin).started
      ((inOrderMembers m f.origin site 0 entries).2 ++ { f with point := next } :: callers) := by
  intro g hg
  rcases List.mem_append.mp hg with hin | hhere
  · obtain ⟨j, hj, he⟩ := (inOrder_origins f.origin site entries m 0).2 g hin
    exact .inr ⟨j, by rw [counts_emit]; exact hj, he⟩
  · exact FramesFrom.here (g := { f with point := next }) e rfl g hhere

theorem quietStamped (w : WindowStamp) (es : List RowEvent) :
    ∀ k ∈ w.kinds es, k.endsLife = false := by
  intro k hk
  rcases List.mem_append.mp hk with h | h
  · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h
    cases e <;> rfl
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    rfl

theorem quietRows (es : List RowEvent) : ∀ k ∈ es.map RowEvent.toEvKind, k.endsLife = false := by
  intro k hk
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hk
  cases e <;> rfl

theorem quietArgs (act : ActId) (args : List (String × Held)) :
    ∀ k ∈ bindEvents act args, k.endsLife = false := by
  intro k hk
  obtain ⟨⟨x, v⟩, _, he⟩ := List.mem_filterMap.mp hk
  cases v <;> simp [Held.targets] at he <;> subst k <;> rfl

theorem quietExit (m : Machine P) (act : ActId) : ∀ k ∈ activationEnd m act, k.endsLife = false := by
  intro k hk
  obtain ⟨_, rfl⟩ := activationEnd_scope hk
  rfl

theorem quietExits (m : Machine P) (acts : List ActId) :
    ∀ k ∈ acts.flatMap (activationEnd m), k.endsLife = false := by
  intro k hk
  obtain ⟨act, _, mem⟩ := List.mem_flatMap.mp hk
  exact quietExit m act k mem

theorem fixedArgs (act : ActId) (args : List (String × Held)) :
    ∀ k ∈ bindEvents act args, k.touchesObject = false := by
  intro k hk
  obtain ⟨⟨x, v⟩, _, he⟩ := List.mem_filterMap.mp hk
  cases v <;> simp [Held.targets] at he <;> subst k <;> rfl

theorem stillArgs (act : ActId) (args : List (String × Held)) :
    ∀ k ∈ bindEvents act args, k.writes = false := by
  intro k hk
  obtain ⟨⟨x, v⟩, _, he⟩ := List.mem_filterMap.mp hk
  cases v <;> simp [Held.targets] at he <;> subst k <;> rfl

theorem fixedExit (m : Machine P) (act : ActId) : ∀ k ∈ activationEnd m act, k.touchesObject = false := by
  intro k hk
  obtain ⟨_, rfl⟩ := activationEnd_scope hk
  rfl

theorem stillExit (m : Machine P) (act : ActId) : ∀ k ∈ activationEnd m act, k.writes = false := by
  intro k hk
  obtain ⟨_, rfl⟩ := activationEnd_scope hk
  rfl

theorem fixedExits (m : Machine P) (acts : List ActId) :
    ∀ k ∈ acts.flatMap (activationEnd m), k.touchesObject = false := by
  intro k hk
  obtain ⟨act, _, mem⟩ := List.mem_flatMap.mp hk
  exact fixedExit m act k mem

theorem stillExits (m : Machine P) (acts : List ActId) :
    ∀ k ∈ acts.flatMap (activationEnd m), k.writes = false := by
  intro k hk
  obtain ⟨act, _, mem⟩ := List.mem_flatMap.mp hk
  exact stillExit m act k mem

/-- What holds of a plain read of any place holds of each access of a guard's
test. -/
theorem evalTest_all {Q : Access → Prop} (plain : ∀ p, Q { kind := .read, place := p })
    {hs : List ObjId} {t : Test} {s : Store} {acc reads : List Access} {b : Bool}
    (ok : evalTest hs t s acc = .ok (b, reads)) (old : ∀ a ∈ acc, Q a) : ∀ a ∈ reads, Q a := by
  induction t generalizing acc with
  | read p k ih =>
    simp only [evalTest] at ok
    split at ok
    · cases ok
    · refine ih _ ok ?_
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact old a ha
      · obtain rfl := List.mem_singleton.mp ha
        exact plain p
    · cases ok
  | result b' =>
    simp only [evalTest] at ok
    cases ok
    exact old
  | outside why =>
    simp only [evalTest] at ok
    cases ok

/-- A guard's test only reads. -/
theorem evalTest_reads {hs : List ObjId} {t : Test} {s : Store} {acc reads : List Access} {b : Bool}
    (ok : evalTest hs t s acc = .ok (b, reads)) (old : ∀ a ∈ acc, a.kind = .read) :
    ∀ a ∈ reads, a.kind = .read :=
  evalTest_all (Q := fun a => a.kind = .read) (fun _ => rfl) ok old

/-- A guard's test claims nothing. -/
theorem testReads_claim {hs : List ObjId} {t : Test} {s : Store} {acc reads : List Access} {b : Bool}
    (ok : evalTest hs t s acc = .ok (b, reads)) (old : ∀ a ∈ acc, a.claim = false) :
    ∀ a ∈ reads, a.claim = false :=
  evalTest_all (Q := fun a => a.claim = false) (fun _ => rfl) ok old

end StepWalk

namespace ControlWalk

open StepWalk (noLife_of_nil admitted_of_nil found_id goto_pending goto_id goto_resultRelease
  goto_holding counts_emit lifecycleWrite_counts fixedArgs fixedExit fixedExits stillArgs stillExit
  stillExits testReads_claim evalTest_reads)

variable [Code C P] {c : C} {env : Env} {s : StrandId} {R Q : Machine P → Machine P → Prop}
  {a m n : Machine P} {st x : Strand P} {es : List Effect}

theorem dropAll (w : ControlWalk c env s R Q) (h : R a m) (acts : List ActId)
    (owed : ∀ act ∈ acts, Drops a s act) (left : ∀ t act, DropChecked a s t act) :
    R a (m.dropActivations acts) := by
  induction acts generalizing m with
  | nil => exact h
  | cons act rest ih =>
    exact ih (w.drop h (owed act List.mem_cons_self) (left _ _)) fun x hx => owed x (List.mem_cons_of_mem _ hx)

/-- A last return, which ends at most its replaced activation. -/
theorem lastReturn (w : ControlWalk c env s R Q) (h : R a m) (y : StrandId) (act : ActId)
    (owed : Drops a s act) (left : act ≠ (y, 0) → DropChecked a s m.store act) : R a (m.lastReturn y act) := by
  rcases Machine.lastReturn_cases m y act with ⟨_, eq⟩ | ⟨ne, eq⟩ <;> rw [eq]
  · exact h
  · exact w.drop (w.emit (y := y) (ks := activationEnd m act) h (fixedExit _ _) (stillExit _ _)) owed
      (by rw [Machine.emit_store]; exact left ne)

/-- The lifecycle writes of places in order (`writePairs`). -/
theorem writes (w : ControlWalk c env s R Q) (h : R a m) {y : StrandId} {hs : List ObjId}
    {ps : List (Place × Held)} (ok : writePairs m y hs ps = .ok n)
    (own : ∃ x, a.strand? s = some x ∧ hs = x.writes) : R a n := by
  induction ps generalizing m with
  | nil =>
    rw [writePairs] at ok
    cases ok
    exact h
  | cons pair ps ih =>
    obtain ⟨p, v⟩ := pair
    rw [writePairs] at ok
    split at ok
    · rename_i b hw
      exact ih (w.write h hw own) ok
    · cases ok

private theorem redirected_release {st : Strand P} {p : Place} {w : Owned → List ObjId}
    {rel : List (Place × (Owned → List ObjId))}
    (mem : Pending.release p w ∈ (rel.map fun (q, v) => (st.reached q, v)).map
      fun (q, v) => Pending.release q v) : ∃ q, (q, w) ∈ rel := by
  obtain ⟨⟨q, wq⟩, hq, he⟩ := List.mem_map.mp mem
  cases he
  obtain ⟨⟨place, walk⟩, h, eq⟩ := List.mem_map.mp hq
  cases eq
  exact ⟨_, h⟩

theorem resume (w : ControlWalk c env s R Q) (h : R a m)
    (hs : a.strand? s = some x) {f : Frame P} {eff : List Effect}
    {dests : List Place} (ok : resumeCaller env.inputs.sharedOrder eff m st dests = .next n es)
    (hid : st.id = s) (e : x.frames = f :: st.frames) (hp : st.pending = [])
    (steps : st.steps = x.steps + 1) (mode : st.mode = .run)
    (release : st.resultRelease = x.resultRelease) (held : st.holding = x.holding)
    (attempt : st.attempt = x.attempt) (result : dests = f.dests) : Q a n := by
  subst dests
  have ordinary : Q a (m.setStrand st) :=
    w.set h hs hid (noLife_of_nil hp) (.tail e) (admitted_of_nil hp)
      (.of_cons steps e (.kept attempt)) (.run mode hp release) (fun _ mem => .inl (held ▸ mem))
  unfold resumeCaller at ok
  rw [attempt] at ok
  split at ok
  · rename_i g current
    split at ok
    · rename_i deciding
      obtain ⟨both, dest⟩ := Bool.and_eq_true_iff.mp deciding
      obtain ⟨owner, pair⟩ := Bool.and_eq_true_iff.mp both
      have origins := beq_iff_eq.mp (Bool.and_eq_true_iff.mp pair).2
      split at ok <;> try contradiction
      exact w.guardReturn h hs hid current attempt e hp steps mode release held
        (by simpa using owner) origins dest ok
    · cases ok; exact ordinary
  · cases ok; exact ordinary

theorem controls (w : ControlWalk c env s R Q) (h : R a m) (hs : a.strand? s = some x)
    {f : Frame P} {callers : List (Frame P)} (e : x.frames = f :: callers)
    {ctl : Control P} {accs : List Access} {eff : List Effect}
    (ok : applyControl env m st f callers ctl accs eff = .next n es)
    (hid : st.id = s) (hp : st.pending = []) (hfr : st.frames = x.frames)
    (ho : a.originOf s = f.origin) (hsteps : st.steps = x.steps + 1)
    (running : st.mode = .run) (same : st.resultRelease = x.resultRelease) (source : FromRow c f ctl)
    (live : st.completed = false) (hr : st.reach = x.reach) (hh : st.holding = x.holding)
    (counted : ∀ y, m.counts y = a.counts y)
    (owed : x.pending = []) (before : x.mode = .run)
    (redirect : st.redirect = x.redirect) (attempt : st.attempt = x.attempt) : Q a n := by
  have leave : Drops a s f.act := ⟨x, hs, .inr (.inr ⟨owed, before, f, callers, e, rfl⟩)⟩
  have writes : st.writes = x.writes := by unfold Strand.writes; rw [hr]
  have own : ∃ x, a.strand? s = some x ∧ st.writes = x.writes := ⟨x, hs, writes⟩
  have take : ∀ {st' : Strand P}, st'.holding = st.holding → Takes a s x st' :=
    fun e' o ho => .inl (by rw [← hh, ← e']; exact ho)
  have checked (first : callers = [] → f.act ≠ (s, 0))
      (held : ¬ (m.store.held f.act (st.redirect.map (·.2))).any Held.releaseWork = true) :
      DropChecked a s m.store f.act := by
    intro x' hx
    obtain rfl : x = x' := Option.some.inj (hs.symm.trans hx)
    refine ⟨owed, fun _ => ⟨fun g hg => first ?_, ?_⟩⟩
    · rw [e] at hg
      exact (List.cons.inj hg).2
    · rw [← redirect]
      exact Bool.eq_false_iff.mpr held
  have owesNone : NoLifeOwed st.pending := noLife_of_nil hp
  have admitted : ∀ {st' : Strand P}, st'.pending = st.pending → ReleasesAdmitted st' :=
    fun e' => admitted_of_nil (e'.trans hp)
  have adv : ∀ {st' : Strand P}, st'.steps = st.steps → st'.attempt = st.attempt → Advances a x st' :=
    fun e' ha => Advances.of_cons (e'.trans hsteps) e (.kept (ha.trans attempt))
  cases ctl <;> simp only [applyControl] at ok
  case goto =>
    cases ok
    exact w.set h hs hid owesNone (.here e rfl) (admitted rfl) (adv rfl rfl) (.run running hp same) (take rfl)
  case call entry args dests resume =>
    cases ok
    exact w.set (w.call h ho ⟨x, hs⟩) hs hid owesNone
      (.cons e rfl (.here e rfl)) (admitted rfl) (adv rfl rfl) (.run running hp same) (take rfl)
  case ret results =>
    have exit := w.emit (y := st.id) (ks := activationEnd m f.act) h (fixedExit _ _) (stillExit _ _)
    repeat' split at ok
    all_goals first
      | (cases ok; done)
      | (cases ok; exact w.finish (w.emit (w.ended h) (by simp [EvKind.touchesObject]) (by simp [EvKind.writes])))
      | (rename_i hw; have out := w.write h hw own; cases ok
         refine w.set out hs hid (by simp [NoLifeOwed]) .nil ?_ (adv rfl rfl) ?_ (take rfl)
         · intro p walk mem
           simp only [List.mem_cons, List.mem_nil_iff, or_false, reduceCtorEq] at mem
           cases mem
           exact ⟨live, rfl⟩
         · refine ⟨by simp [running], ?_, by simp⟩
           intro p walk mem
           simp only [List.mem_cons, List.mem_nil_iff, or_false, reduceCtorEq] at mem
           cases mem
           exact .inr (same.symm.trans (by assumption)))
      | (cases ok; exact w.set (w.lastReturn h _ _ leave fun ne => checked (fun _ => hid ▸ ne) (by assumption))
          hs hid owesNone .nil (admitted rfl) (adv rfl rfl)
          (.run running hp same) (take rfl))
      | (cases ok; exact w.set h hs hid owesNone .nil
          (admitted rfl) (adv rfl rfl) (.run running hp same) (take rfl))
      | (rename_i _ hw; have out := w.writes (w.drop exit leave (by
           rw [Machine.emit_store]
           exact checked (fun none => by first | (cases none; done) | simp_all) (by assumption))) hw own
         exact w.resume out hs ok hid e hp hsteps running same hh attempt
           (by first | rfl | simp_all only [List.isEmpty_cons, Bool.false_eq_true]))
  case tail entry args rel =>
    split at ok
    · cases ok
    · split at ok
      · cases ok
      · rename_i allowed
        cases ok
        refine w.set (w.call h ho ⟨x, hs⟩) hs hid ?_ (.cons e rfl (.tail e)) ?_ (adv rfl rfl) ?_ (take rfl)
        · intro o r hr
          simp [hp] at hr
        · intro p wk hr
          simp only [hp, List.nil_append, List.mem_append, List.mem_singleton, reduceCtorEq,
            or_false] at hr
          obtain ⟨⟨q, wq⟩, hq, he⟩ := List.mem_map.mp hr
          cases he
          refine ⟨live, ?_⟩
          simp only [Bool.not_eq_true, Bool.not_eq_false'] at allowed
          exact List.all_eq_true.mp allowed _ hq
        · constructor
          · simp [running]
          · intro p wk hr
            simp only [hp, List.nil_append, List.mem_append, List.mem_singleton, reduceCtorEq,
              or_false] at hr
            obtain ⟨q, mem⟩ := redirected_release hr
            exact .inl ⟨f, callers, rel, q, e, .tail source, mem⟩
          · exact fun _ h => same.symm.trans h
  case start entry args dest next walk =>
    cases ok
    exact w.set (w.start h ho ⟨x, hs⟩ ⟨f, next, source⟩) hs hid owesNone
      (.here e rfl) (admitted rfl) (adv rfl rfl) (.run running hp same) (take rfl)
  case join =>
    cases ok
    exact w.set h hs hid owesNone (.here e rfl) (admitted rfl) (adv rfl rfl) (.empty hp (by simp) same) (take rfl)
  case joinOne =>
    split at ok
    · cases ok
      exact w.set h hs hid owesNone (.here e rfl) (admitted rfl) (adv rfl rfl) (.empty hp (by simp) same) (take rfl)
    · cases ok
  case overlap entries cells next =>
    have g := w.counts (k := { m.counts f.origin with sites := (m.counts f.origin).sites + 1 }) h ho
      rfl rfl (Nat.le_refl _)
    split at ok
    · cases ok
      exact w.set (w.note (w.launch g ho ⟨x, hs⟩)) hs hid owesNone
        (.of_eq hfr) (admitted rfl) (adv rfl rfl) (.empty hp (by simp) same) (take rfl)
    · cases ok
      refine w.set ?_ hs hid owesNone ?_ (admitted rfl) (adv rfl rfl) (.run running hp same) (take rfl)
      · refine w.note (w.emit (w.inOrder g ho ⟨x, hs⟩) ?_ ?_)
        · intro k hk
          obtain ⟨⟨frame, _, args⟩, _, hb⟩ := List.mem_flatMap.mp hk
          exact fixedArgs frame.act args _ hb
        · intro k hk
          obtain ⟨⟨frame, _, args⟩, _, hb⟩ := List.mem_flatMap.mp hk
          exact stillArgs frame.act args _ hb
      · rw [ho, Machine.noteLaunch_counts]
        exact StepWalk.FramesFrom.inOrder e _ _ _ _ _ _
  case create =>
    split at ok
    · rename_i _ hc
      cases ok
      exact w.set (w.create h ho hc ⟨x, f, callers, _, _, hs, e, source⟩ own (counted _))
        hs hid owesNone (.here e rfl) (admitted rfl) (adv rfl rfl) (.run running hp same) (take rfl)
    · cases ok
  case share =>
    split at ok
    · rename_i _ hsh
      cases ok
      exact w.set (w.share h hsh own ⟨x, f, callers, _, _, hs, e, source⟩)
        hs hid owesNone (.here e rfl) (admitted rfl) (adv rfl rfl) (.run running hp same) (take rfl)
    · cases ok
  case close =>
    split at ok
    · rename_i _ _ hc
      cases ok
      exact w.close h hc hs hid (by simp [hp]) (.here e rfl) (adv rfl rfl) running same writes hr (take rfl)
    · cases ok
  case scopeExit ends rel next =>
    split at ok
    · rename_i allowed
      have g : R a (if (ends.map (Root.binding f.act)).isEmpty then m
        else m.emit st.id [.scopeEnd (ends.map (Root.binding f.act))]) := by
        split
        · exact h
        · exact w.emit h (by simp [EvKind.touchesObject]) (by simp [EvKind.writes])
      cases ok
      refine w.set g hs hid ?_ (.here e rfl) ?_ (adv rfl rfl) ?_ (take rfl)
      · intro o r hr
        simp [hp] at hr
      · intro p wk hr
        simp only [hp, List.nil_append] at hr
        obtain ⟨⟨q, wq⟩, hq, he⟩ := List.mem_map.mp hr
        cases he
        exact ⟨live, List.all_eq_true.mp allowed _ hq⟩
      · constructor
        · simp [running]
        · intro p wk hr
          simp only [hp, List.nil_append] at hr
          obtain ⟨q, mem⟩ := redirected_release hr
          exact .inl ⟨f, callers, rel, q, e, .scope source, mem⟩
        · exact fun _ h => same.symm.trans h
    · cases ok
  case atomicBegin =>
    split at ok
    · cases ok
    · split at ok
      · rename_i _ hb
        cases ok
        refine w.set (beginStatements_keeps (R := fun n => R _ n)
            (fun mem held one => w.begin held one ⟨x, f, callers, _, _, _, hs, e, source, mem⟩) h hb) hs hid owesNone
          (.of_eq hfr) (admitted rfl) (adv rfl rfl) ⟨?_, ?_, ?_⟩ (take rfl)
        · intro _ _ _ _ eq
          cases eq
          exact ⟨hfr, .inr ⟨_, _, e, source⟩⟩
        · simp [hp]
        · exact fun _ h => same.symm.trans h
      · cases ok
  case atomicEnd =>
    split at ok
    · rename_i _ _ hc
      cases ok
      exact w.complete h hc hs hid (by simp [hp]) (.here e rfl) (adv rfl rfl) running same
        (fun o ho => by simp at ho)
    · cases ok
  case host fn args waits dest writes next =>
    have g := w.counts (k := { m.counts f.origin with hostCalls := (m.counts f.origin).hostCalls + 1 }) h ho
      rfl rfl (Nat.le_refl _)
    split at ok
    · split at ok
      · cases ok
      · cases ok
        exact w.set (w.emit g (by simp [EvKind.touchesObject]) (by simp [EvKind.writes])) hs hid owesNone
          (.here e rfl) (admitted rfl) (adv rfl rfl) (.empty hp (by simp) same) (take rfl)
    · split at ok
      · cases ok
      · rename_i _ hw
        split at ok
        · rename_i _ hd
          cases ok
          exact w.set (w.write (w.writes (w.emit g (by simp [EvKind.touchesObject]) (by simp [EvKind.writes]))
            hw own) hd own) hs hid owesNone (.here e rfl) (admitted rfl) (adv rfl rfl) (.run running hp same) (take rfl)
        · cases ok
  case input =>
    split at ok
    · rename_i _ hw
      cases ok
      exact w.set (w.counts (w.write h hw own) ho (by simp [lifecycleWrite_counts hw])
        (by simp [lifecycleWrite_counts hw]) (by simp [lifecycleWrite_counts hw]))
        hs hid owesNone (.here e rfl) (admitted rfl) (adv rfl rfl) (.run running hp same) (take rfl)
    · cases ok
  case endExecution fn args status dest =>
    split at ok
    · cases ok
    · cases ok
      exact w.finish (w.counts (w.emit (w.ended h) (by simp [EvKind.touchesObject]) (by simp [EvKind.writes])) ho
        (by rw [counts_emit] <;> rfl) (by rw [counts_emit] <;> rfl)
        (by rw [counts_emit]; exact Nat.le_refl _))

/-- A step of a strand waiting at an atomic statement reads a word of its
guard, tries the guard again, or takes effect: it then holds the statement's
object, which no other strand holds. -/
theorem atomicSteps (w : ControlWalk c env s R Q) (h : R a a) (hs : a.strand? s = some x) {o : ObjId}
    {header : Atomic} {seen : List (Held × Nat)} {pt : P}
    (ok : atomicStep a st o header seen pt = .next n es)
    (hid : st.id = s) (hp : st.pending = []) (hfr : st.frames = x.frames)
    (hsteps : st.steps = x.steps + 1) (old : x.mode = .atomic o header seen pt)
    (same : st.resultRelease = x.resultRelease) (hh : st.holding = x.holding)
    (attempt : st.attempt = x.attempt) : Q a n := by
  have owesNone : NoLifeOwed st.pending := noLife_of_nil hp
  have take : ∀ {st' : Strand P}, st'.holding = st.holding → Takes a s x st' :=
    fun e' q hq => .inl (by rw [← hh, ← e']; exact hq)
  simp only [atomicStep] at ok
  split at ok
  · split at ok
    · cases ok
      exact w.set (w.emit h (by simp [EvKind.touchesObject]) (by simp [EvKind.writes, Access.writes])) hs hid
        owesNone (.of_eq hfr) (admitted_of_nil (by exact hp))
        (.of_frames hsteps hfr (.kept attempt)) (.again old rfl hfr hp same) (take rfl)
    · cases ok
  · split at ok
    · cases ok
    · rename_i free
      split at ok
      · rename_i name binding
        split at ok
        · cases ok
        · split at ok
          · cases ok
          · rename_i f fs frames
            cases ok
            refine w.set h hs ?_ ?_ ?_ ?_ (by
              apply Advances.goto
              refine Advances.of_frames hsteps hfr ?_
              intro g eq
              obtain rfl := Option.some.inj eq
              exact .inr ⟨hfr.symm, ⟨seen, old⟩, rfl, binding, f, fs, frames, rfl, rfl⟩) ?_ ?_
            · rw [goto_id]; exact hid
            · rw [goto_pending]; exact owesNone
            · refine FramesFrom.goto ?_ _
              exact .of_eq hfr
            · exact admitted_of_nil (by rw [goto_pending]; exact hp)
            · apply FunctionsFrom.run
              · unfold Strand.goto; split <;> rfl
              · rw [goto_pending]; exact hp
              · rw [goto_resultRelease]; exact same
            · intro q hq
              rw [goto_holding] at hq
              exact .inr fun y hy ne held => free (List.any_eq_true.mpr
                ⟨q, hq, List.any_eq_true.mpr ⟨y, hy, by simp [hid, ne, held]⟩⟩)
      · split at ok
        · cases ok
        · rename_i reads test
          cases ok
          refine w.set ?_ hs ?_ ?_ ?_ ?_ (by apply Advances.goto; exact Advances.of_frames hsteps hfr (.kept attempt)) ?_ ?_
          · refine w.emit h ?_ ?_
            · intro k hk
              rcases List.mem_append.mp hk with hk | hm
              · obtain ⟨_, _, _, rfl⟩ := Atomic.effects_of hk
                rfl
              · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
                exact testReads_claim test (by simp) r hr
            · intro k hk
              rcases List.mem_append.mp hk with hk | hm
              · obtain ⟨_, _, _, rfl⟩ := Atomic.effects_of hk
                rfl
              · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
                have read : r.kind = .read := evalTest_reads test (by simp) r hr
                simp [EvKind.writes, Access.writes, read]
          · rw [goto_id]; exact hid
          · rw [goto_pending]; exact owesNone
          · refine FramesFrom.goto ?_ _
            exact .of_eq hfr
          · exact admitted_of_nil (by rw [goto_pending]; exact hp)
          · apply FunctionsFrom.run
            · unfold Strand.goto; split <;> rfl
            · rw [goto_pending]; exact hp
            · rw [goto_resultRelease]; exact same
          · intro q hq
            rw [goto_holding] at hq
            exact .inr fun y hy ne held => free (List.any_eq_true.mpr
              ⟨q, hq, List.any_eq_true.mpr ⟨y, hy, by simp [hid, ne, held]⟩⟩)
        · split at ok
          · cases ok
            exact w.set h hs hid owesNone (.of_eq hfr) (admitted_of_nil (by exact hp))
              (.of_frames hsteps hfr (.kept attempt))
              (.again old rfl hfr hp same) (take rfl)
          · cases ok

/-- The step of a strand that owes nothing and runs no row: a join, the
return of a host call or a step at an atomic statement. -/
theorem modes (w : ControlWalk c env s R Q) (h : R m m) (hs : m.strand? s = some x) (hp : x.pending = [])
    (other : x.mode ≠ .run) (ok : stepStrand c env m s = .next n es) : Q m n := by
  obtain ⟨live, ⟨x', hs', active⟩, room⟩ := stepStrand_next_shape ok
  cases hs.symm.trans hs'
  have hid : x.id = s := found_id hs
  simp only [stepStrand, live, hs, active, room, Bool.false_eq_true, ↓reduceIte] at ok
  cases mode : x.mode <;> simp only [hp, mode] at ok
  case run => exact absurd mode other
  case joining ids cells next =>
    split at ok
    · cases ok
    · split at ok
      · rename_i b hr
        have g := w.reduce (w.emit (y := s) (ks := ids.map EvKind.join) h (by
          intro k hk
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk
          rfl) (by
          intro k hk
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk
          rfl)) hr ⟨x, hs, rfl⟩
        split at ok
        · rename_i d hj
          cases ok
          refine w.set ?_ hs ?_ ?_ ?_ ?_ (by apply Advances.goto; exact Advances.of_frames rfl rfl (.kept rfl)) ?_
            (fun o ho => .inl (by rw [goto_holding] at ho; exact ho))
          · refine w.dropAll (w.emit (w.results g hj ⟨x, hs, rfl⟩) (fixedExits _ _) (stillExits _ _)) _ (fun act ha => ?_)
              fun _ _ x' hx => ?_
            · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
              exact ⟨x, hs, .inr (.inl ⟨hp, ids, cells, next, mode, t, ht, rfl⟩)⟩
            · obtain rfl : x = x' := Option.some.inj (hs.symm.trans hx)
              refine ⟨hp, fun run => ?_⟩
              rw [mode] at run
              cases run
          · rw [goto_id]; exact hid
          · rw [goto_pending]; exact noLife_of_nil (by simp)
          · exact FramesFrom.goto (.of_eq rfl) _
          · exact admitted_of_nil (by rw [goto_pending] <;> simp)
          · apply FunctionsFrom.run
            · unfold Strand.goto; split <;> rfl
            · rw [goto_pending]
            · rw [goto_resultRelease]
        · cases ok
      · cases ok
  case host k dest writes next produced =>
    split at ok
    · cases ok
    · split at ok
      · rename_i _ hw
        cases ok
        refine w.set (w.write (w.emit h (by simp [EvKind.touchesObject]) (by simp [EvKind.writes]))
          hw ⟨x, hs, rfl⟩) hs ?_ ?_ ?_ ?_
          (by apply Advances.goto; exact Advances.of_frames rfl rfl (.kept rfl)) ?_
          (fun o ho => .inl (by rw [goto_holding] at ho; exact ho))
        · rw [goto_id]; exact hid
        · rw [goto_pending]; exact noLife_of_nil (by simp)
        · exact FramesFrom.goto (.of_eq rfl) _
        · exact admitted_of_nil (by rw [goto_pending] <;> simp)
        · apply FunctionsFrom.run
          · unfold Strand.goto; split <;> rfl
          · rw [goto_pending]
          · rw [goto_resultRelease]
      · cases ok
  case atomic => exact w.atomicSteps h hs ok hid (by simp) rfl rfl mode rfl rfl rfl

end ControlWalk

namespace StepWalk

variable [Code C P] {c : C} {env : Env} {s : StrandId} {R Q : Machine P → Machine P → Prop}
  {a m n : Machine P} {st x : Strand P} {es : List Effect}

theorem rows (w : StepWalk c env s R Q) (h : R a a) (ok : rowStep c env a st = .next n es)
    (hid : st.id = s) (hp : st.pending = []) (hs : a.strand? s = some x)
    (hfr : st.frames = x.frames) (hsteps : st.steps = x.steps + 1) (running : st.mode = .run)
    (same : st.resultRelease = x.resultRelease) (live : st.completed = false)
    (hr : st.reach = x.reach) (hh : st.holding = x.holding)
    (owed : x.pending = []) (before : x.mode = .run) (redirect : st.redirect = x.redirect) (attempt : st.attempt = x.attempt) : Q a n := by
  unfold rowStep at ok
  split at ok
  · cases ok
  · rename_i f callers hf
    split at ok
    · cases ok
    · rename_i store evs ctl hrow
      have e : x.frames = f :: callers := hfr.symm.trans hf
      have ho : a.originOf s = f.origin := by
        simp only [Machine.originOf, hs, Strand.origin, e]
      let b := windowBoundary c a.store store st f callers ctl
      exact w.controls (st := windowStrand st callers ctl b)
        (w.row (stamp := rowStamp c a store st f callers ctl) h hrow ⟨x, hs, hr⟩) hs e ok hid hp hfr ho hsteps running same
        (fun _ hall => own_execRow_finishes _ hall hrow) live hr hh
        (fun y => by rw [Strands.noteClaims_counts, counts_emit] <;> rfl) owed before redirect attempt

theorem strandStep (w : StepWalk c env s R Q) (h : R m m) (ok : stepStrand c env m s = .next n es) : Q m n := by
  obtain ⟨live, ⟨x, hs, active⟩, room⟩ := stepStrand_next_shape ok
  have hid : x.id = s := found_id hs
  cases hp : x.pending with
  | cons p rest =>
    simp only [stepStrand, live, hs, active, room, Bool.false_eq_true, ↓reduceIte] at ok
    simp only [hp] at ok
    exact w.pending h hs ok hid hp rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩
  | nil =>
    by_cases mode : x.mode = .run
    · simp only [stepStrand, live, hs, active, room, Bool.false_eq_true, ↓reduceIte] at ok
      simp only [hp, mode] at ok
      exact w.rows h ok hid (by simp) hs rfl rfl rfl rfl rfl rfl rfl hp mode rfl rfl
    · exact w.modes h hs hp mode ok

/-- A step of `s` from `m` ends in a machine `Q m` relates to, where `R m m`
holds and `R` and `Q` are closed under what the step function composes. -/
theorem step (w : StepWalk c env s R Q) (h : R m m) (ok : stepBy c env m s = some n) : Q m n := by
  obtain ⟨b, eff, raw⟩ := stepBy_next ok
  simp only [stepBy, raw] at ok
  split at ok
  · cases ok
    exact w.commit (w.strandStep h raw)
  · cases ok

/-- The host's production of the outcome of strand `s`'s waiting call: its
event, the writes through the call's arguments, both marked as the host's, and
the record of `s` with the outcome. -/
theorem production (w : StepWalk c env s R Q) (hw : HostWalk s R) (h : R m m)
    (ok : produceStep env m s = some n) : Q m n := by
  unfold produceStep at ok
  split at ok <;> try contradiction
  rename_i t get
  split at ok <;> try contradiction
  rename_i k dest writes next mode
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i b made
  unfold produce at made
  generalize hpairs : writePairs _ _ _ _ = result at made
  cases result with
  | error => contradiction
  | ok u =>
    change (Except.ok (u.markHost m.trace.size) : Except String (Machine P)) = .ok b at made
    cases made
    cases ok
    have g := hw.mark (w.writes (w.emit h (by simp [EvKind.touchesObject]) (by simp [EvKind.writes]))
      hpairs ⟨t, get, rfl⟩)
    exact w.commit (w.finish <| hw.produced h g get (show u.strands = m.strands by
      rw [writePairs_strands hpairs, Machine.emit_strands]) ⟨_, _, _, _, _, rfl⟩)

/-- The host's termination of the execution. -/
theorem termination (w : StepWalk c env s R Q) (hw : HostWalk s R) (h : R m m)
    (ok : terminateStep env m = some n) : Q m n := by
  unfold terminateStep at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  exact w.commit (w.finish (hw.hostEnded h))

/-- A step of any source from `m`, a strand's or one of the host's, ends in a
machine `Q m` relates to, where `R m m` holds and `R` and `Q` are closed under what the
step function and the host's steps compose. -/
theorem source {src : StepSource} (w : StepWalk c env src.concerns R Q) (hw : HostWalk src.concerns R)
    (h : R m m) (ok : stepAt c env m src = some n) : Q m n := by
  cases src with
  | strand t =>
    simp only [stepAt] at ok
    exact w.step h ok
  | host t =>
    simp only [stepAt] at ok
    split at ok
    · exact w.production hw h ok
    · cases ok
  | terminate =>
    simp only [stepAt] at ok
    split at ok
    · exact w.termination hw h ok
    · cases ok

end StepWalk

end Kernel
