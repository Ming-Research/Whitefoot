module

public import Whitefoot.FactsStep
public import Whitefoot.ConcurrencyProof.OwnStep
public import Whitefoot.WalkClosure

/-!
# The facts closure (part L8)

`CoveredRuns` (`ReadyArrivals.lean`) says that at every machine of every
execution each strand that executes a row next is covered by the state of its
point. This file proves a sufficient condition for any source program
(`FactsClosureCovered`). It suffices to check each distinct key once.
A failed check or an incomplete search yields no conclusion about coverage.

A key (`FactsKey`) is what the check of one step (`FactsStep.lean`) reads
of an execution so far: the machine with its trace reduced to its external
history (`Machine.dropTrace`), the strands' counts of steps kept, since
`stepArrivals` tells a strand that stepped by its count; the records of the
arrivals so far; each activation's witness; and the setting's history of the
whole trace. The reduced trace no longer tells that history, so a key carries
it: `note` gives the history after one more event, and a step's key takes the
events the step added through it. Many interleavings reach one key, so the
keys are far fewer than the nodes of the tree of interleavings.

The comparison of keys and the machines the checks read are parameters:
`same` compares the machines of two keys and `fix` gives the machine the
checks read of a stored one. The proof reads three properties of them, as
premises: keys `same` finds alike have one `fix`; `fix` keeps a trace it is
given; and `fix` leaves each machine an execution reaches as it is. A
comparison that declines every field holding a function, with `fix` the
identity, has them; one that compares such fields as the code fixes them
needs a `fix` that puts the code's in place, and a proof that reachable
machines hold them. Of `note` the proof reads one property, that the history
of a trace with one more event is `note`'s of the history before
(`HistNotes`).

`closedFacts` checks a set of keys: the start's key is among them, and at
each, the machine the checks read passes `node`; each ready strand is
covered by `checkCovers` under the key's records and witness
(`readyCheck`); and each step of a strand under the environment that names
no termination ended the execution or visibly changed the strand's record
(`stepVisible`), arrived over one edge of the code each where it arrived, and
reaches a key of the set. `keyTree` searches from the start's key by those
steps, within its fuel, and `keysAlong` lists the keys of a tree; a check
split in parts (`closedFactsPart`) reads them from a literal tree. Only the
checks on the list bear on the proof; how its tree was found does not.

The proof follows an execution under every environment with every order
open (`closedFacts_members`): each machine that has not ended is the machine
of a key of the set, its trace reduced, with the records `arrivalRecords`
gives there. A step of the execution is a step under the checked
environment, where `node` says no strand reads the environment
(`stepBy_empty`). A step from the reduced machine gives the step's machine
up to its trace and counts and adds the same events (`stepBy_alike_events`),
so the key's history stays that of the whole trace; the counts agree too
(`dropTrace_step`), since a step leaves every other strand's record as it was,
begins each strand it starts with no step taken (`FreshSteps`), and, where
it changed the stepping strand's record visibly, advanced its count by one
(`OwnStep.Kept`). So the step's arrivals and records are the key's, and
cover follows from `readyCheck_covers`.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L8's state and part L1's machine, for part L14's first
case (`FirstCaseFacts.lean`) and its division variants.
-/

@[expose] public section


namespace Kernel

deriving instance DecidableEq for ArrivalRecord
deriving instance DecidableEq for Wit

/-! ## A machine with its trace reduced -/

section Machines

variable {C P : Type}

/-- A machine with its trace reduced to its external history: what the facts
closure keeps of a machine, the strands' counts of steps included. -/
def Machine.dropTrace (m : Machine P) : Machine P :=
  { m with trace := (history m.trace).toArray }

theorem history_toArray (t : Array Event) : history (history t).toArray = history t := by
  simp only [history, List.filter_filter, Bool.and_self]

theorem Machine.forget_dropTrace (m : Machine P) : m.dropTrace.forget = m.forget := by
  cases m
  simp only [Machine.forget, Machine.dropTrace, history_toArray]

/-- Two machines alike but for their traces and counts, with the same
strands, are alike but for their traces. -/
theorem Machine.dropTrace_eq_of_forget {x y : Machine P} (hf : x.forget = y.forget)
    (hs : x.strands = y.strands) : x.dropTrace = y.dropTrace := by
  have e : ∀ m : Machine P, m.dropTrace = { m.forget with strands := m.strands } := fun _ => rfl
  rw [e x, e y, hf, hs]

/-- A strand is its record with the count set aside and its count. -/
theorem Strand.eq_of_unstep {x y : Strand P} (h : x.unstep = y.unstep) (hs : x.steps = y.steps) :
    x = y := by
  have e : ({ x.unstep with steps := x.steps } : Strand P) = { y.unstep with steps := y.steps } := by
    rw [h, hs]
  exact e

theorem strands_eq_of_unstep : ∀ {l₁ l₂ : List (Strand P)}, l₁.map Strand.unstep = l₂.map Strand.unstep →
    (∀ y₁ ∈ l₁, ∀ y₂ ∈ l₂, y₁.id = y₂.id → y₁.steps = y₂.steps) → l₁ = l₂
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | y₁ :: l₁, y₂ :: l₂, h, hs => by
    simp only [List.map_cons, List.cons.injEq] at h
    have hid : y₁.id = y₂.id := (congrArg Strand.id h.1 : y₁.unstep.id = y₂.unstep.id)
    rw [Strand.eq_of_unstep h.1 (hs y₁ List.mem_cons_self y₂ List.mem_cons_self hid),
      strands_eq_of_unstep h.2 fun a ha b hb => hs a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)]

/-- Reading a step's arrivals reads the two machines' strands and whether the
later one has ended. -/
theorem stepArrivals_congr {a a' b b' : Machine P} (ha : a.strands = a'.strands)
    (hb : b.strands = b'.strands) (he : b.ended = b'.ended) : stepArrivals a b = stepArrivals a' b' := by
  unfold stepArrivals Machine.strand?
  rw [ha, hb, he]

/-- The records after arrivals read the machine's store only. -/
theorem arrivalsInto_store [BEq P] [PointReading P] {joinOf : JoinMap P} {preds : P → List P} {opens : P → List (String × String)}
    {w : ArrivalState P} {as : List (StepArrival P)} {m m' : Machine P} (h : m.store = m'.store) :
    arrivalsInto joinOf preds opens w as m = arrivalsInto joinOf preds opens w as m' := by
  unfold arrivalsInto arrivalStep
  rw [h]

/-! ## The strands a step begins -/

/-- Every strand that machine `m`, built by a step from `a`, has and `a` has
not has taken no step. -/
def FreshSteps (a m : Machine P) : Prop :=
  ∀ t y, a.strand? t = none → m.strand? t = some y → y.steps = 0

theorem strand?_of_strands {m n : Machine P} (e : n.strands = m.strands) (t : StrandId) :
    n.strand? t = m.strand? t := by
  unfold Machine.strand?
  rw [e]

theorem FreshSteps.refl (a : Machine P) : FreshSteps a a := fun _ _ ht hy => by
  rw [ht] at hy
  cases hy

theorem FreshSteps.keep {a m n : Machine P} (h : FreshSteps a m) (e : n.strands = m.strands) :
    FreshSteps a n := fun t y ht hy => h t y ht (by rw [← strand?_of_strands e t]; exact hy)

theorem FreshSteps.set {a m : Machine P} {s : StrandId} {x st : Strand P} (h : FreshSteps a m)
    (hx : a.strand? s = some x) (hid : st.id = s) : FreshSteps a (m.setStrand st) := by
  intro t y ht hy
  have ne : t ≠ st.id := by
    intro e
    rw [e, hid, hx] at ht
    cases ht
  rw [FrameStep.strand?_setStrand_other m ne] at hy
  exact h t y ht hy

theorem FreshSteps.append {a m n : Machine P} {z : Strand P} (h : FreshSteps a m)
    (e : n.strands = m.strands ++ [z]) (hz : z.steps = 0) : FreshSteps a n := by
  intro t y ht hy
  have hy' : (m.strands ++ [z]).find? (·.id == t) = some y := by
    rw [← e]
    exact hy
  rw [List.find?_append] at hy'
  cases hm : m.strands.find? (·.id == t) with
  | some y' =>
    rw [hm, Option.some_or] at hy'
    have hyy : y' = y := Option.some.inj hy'
    rw [← hyy]
    exact h t y' ht hm
  | none =>
    rw [hm, Option.none_or] at hy'
    have hmem := List.mem_of_find?_eq_some hy'
    rw [List.mem_singleton] at hmem
    rw [hmem]
    exact hz

theorem startNext_fresh (m : Machine P) (y o : StrandId) (site : Nat) (cells : List Cell)
    (r : StrandReach) (k : Nat) (entry : P) (args : List (String × Held)) :
    ∃ z : Strand P, (startNext m y o site cells r k entry args).strands = m.strands ++ [z] ∧ z.steps = 0 := by
  obtain ⟨z, e, _⟩ := OwnStep.startNext_strands m y o site cells r k entry args
  refine ⟨z, e, ?_⟩
  have h : ((startNext m y o site cells r k entry args).strands.getLast?).map Strand.steps = some 0 := by
    simp [startNext, startBase, OwnStep.setCounts_strands, Machine.emit_strands]
  rw [e] at h
  simpa using h

theorem FreshSteps.launch {a : Machine P} (y o : StrandId) (site : Nat) (cells : List Cell)
    (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (k : Nat), FreshSteps a m →
      FreshSteps a (startMembers m y o site cells r k entries).1
  | [], _, _, h => h
  | (entry, args) :: rest, m, k, h => by
    rw [startMembers_cons]
    refine FreshSteps.launch y o site cells r rest _ (k + 1) ?_
    obtain ⟨z, e, hz⟩ := startNext_fresh m y o site cells r k entry args
    exact h.append e hz

/-- A step begins each strand it starts with no step taken. -/
theorem freshWalk [Code C P] (c : C) (env : Env) (s : StrandId) :
    StepWalk c env s (FreshSteps (P := P)) where
  pending := by
    intro a n x st p es _ hs ok hid _ _ _ _ _
    cases p with
    | release q w =>
      cases hr : Kernel.release w a st.id q with
      | error _ => simp [pendingStep, hr] at ok
      | ok res =>
        obtain ⟨b, more⟩ := res
        simp only [pendingStep, hr] at ok
        cases ok
        exact ((FreshSteps.refl a).keep (release_strands hr)).set hs hid
    | endOfLife o rcv =>
      cases hr : endOfLife a st.id o rcv with
      | error _ => simp [pendingStep, hr] at ok
      | ok res =>
        obtain ⟨b, more⟩ := res
        simp only [pendingStep, hr] at ok
        cases ok
        exact ((FreshSteps.refl a).keep (endOfLife_strands hr)).set hs hid
    | drop act =>
      simp only [pendingStep] at ok
      split at ok
      · cases ok
      · cases ok
        exact ((FreshSteps.refl a).keep (Machine.emit_strands _ _ _)).set hs hid
  row := fun h _ _ => h.keep (by rw [Machine.noteClaims_strands, Machine.emit_strands])
  set := fun h hs hid _ _ _ _ _ _ => h.set hs hid
  emit := fun h _ _ => h.keep (Machine.emit_strands _ _ _)
  ended := fun h => h.keep rfl
  drop := fun h _ _ => h.keep rfl
  write := fun h ok _ => h.keep (lifecycleWrite_strands ok)
  guardReturn := by
    intro a m n x st g f eff es h hs hid _ _ _ _ _ _ _ _ _ _ _ ok
    obtain ⟨u, y, rfl, id, _, _, _, old⟩ := StepWalk.finish_records ok
    have kept : FreshSteps a u := fun t z missing found => h t z missing (old t z found)
    exact kept.set hs (id.trans hid)
  counts := fun h _ _ _ _ => h.keep rfl
  call := fun h _ _ => h.keep (by rw [OwnStep.setCounts_strands, Machine.emit_strands] <;> rfl)
  start := by
    intro a m y o entry args dest walk h _ _ _
    refine h.append
      (z := { id := o ++ [(m.counts o).started],
              frames := [{ point := entry, act := (o ++ [(m.counts o).started], 0),
                           origin := o ++ [(m.counts o).started] }],
              resultTo := dest, resultRelease := walk }) ?_ rfl
    rw [Machine.emit_strands, OwnStep.setCounts_strands] <;> rfl
  launch := fun h _ _ => FreshSteps.launch _ _ _ _ _ _ _ _ h
  inOrder := fun h _ _ => h.keep (OwnStep.inOrderMembers_strands _ _ _ _ _)
  create := fun h _ ok _ _ _ => h.keep (by rw [OwnStep.setCounts_strands, create_strands ok])
  share := fun h ok _ _ => h.keep (OwnStep.share_strands ok)
  close := fun h ok hs hid _ _ _ _ _ _ _ _ => (h.keep (OwnStep.close_strands ok)).set hs hid
  begin := fun h ok _ => h.keep (OwnStep.begin_strands ok)
  complete := fun h ok hs hid _ _ _ _ _ _ => (h.keep (OwnStep.complete_strands _ ok)).set hs hid
  reduce := fun h ok _ => h.keep (OwnStep.reduceCells_strands _ ok)
  results := fun h ok _ => h.keep (OwnStep.joinResults_strands _ ok)
  commit := fun h => h.keep rfl
  note := fun h => h.keep rfl

/-! ## A step from a machine with its trace reduced -/

/-- The kind of a mode, and the count of guard reads an atomic statement has
made. -/
def Mode.shape : Mode P → Nat × Nat
  | .run => (0, 0)
  | .joining .. => (1, 0)
  | .host .. => (2, 0)
  | .atomic _ _ seen _ => (3, seen.length)

/-- A pending step's kind with the place, object or activation it names. -/
def Pending.key : Pending → Nat × Option Place × Option ObjId × Option ActId
  | .release p _ => (0, some p, none, none)
  | .endOfLife o r => (1, r, some o, none)
  | .drop act => (2, none, none, some act)

/-- Whether a strand's record `y` differs from `x` beyond its count of steps,
as far as its frames, pending steps' keys, completion, held objects and
mode's shape show. -/
def Strand.movedFrom [DecidableEq P] (x y : Strand P) : Bool :=
  x.frames != y.frames || x.pending.map Pending.key != y.pending.map Pending.key ||
    x.completed != y.completed || x.holding != y.holding || x.mode.shape != y.mode.shape

theorem Strand.unstep_ne_of_movedFrom [DecidableEq P] {x y : Strand P} (h : x.movedFrom y = true) :
    x.unstep ≠ y.unstep := by
  intro e
  have hf : x.frames = y.frames := (congrArg Strand.frames e : x.unstep.frames = y.unstep.frames)
  have hp : x.pending = y.pending := (congrArg Strand.pending e : x.unstep.pending = y.unstep.pending)
  have hc : x.completed = y.completed := (congrArg Strand.completed e : x.unstep.completed = y.unstep.completed)
  have hh : x.holding = y.holding := (congrArg Strand.holding e : x.unstep.holding = y.unstep.holding)
  have hm : x.mode = y.mode := (congrArg Strand.mode e : x.unstep.mode = y.unstep.mode)
  simp [Strand.movedFrom, hf, hp, hc, hh, hm] at h

/-- Whether the step of strand `s` from `M` to `x` ended the execution, or
changed `s`'s record visibly (`Strand.movedFrom`). -/
def stepVisible [DecidableEq P] (M x : Machine P) (s : StrandId) : Bool :=
  x.ended.isSome ||
    match M.strand? s, x.strand? s with
    | some u, some v => u.movedFrom v
    | _, _ => false

/-- Where `stepBy` with no exhaustion takes a step from a machine, it takes
one from the machine with its trace reduced, alike up to traces and
counts, and both add the same events. -/
theorem stepBy_dropTrace_some [Code C P] {c : C} {env : Env} (hx : ∀ y k, env.exhaust y k = false)
    {m n : Machine P} {s : StrandId} (h : stepBy c env m s = some n) :
    ∃ x, stepBy c env m.dropTrace s = some x ∧ x.forget = n.forget ∧
      ∃ es : Array Event, x.trace = m.dropTrace.trace ++ es ∧ n.trace = m.trace ++ es :=
  stepBy_alike_events m.forget_dropTrace hx h

open FrameStep OwnStep in
/-- A step of strand `s` from a machine the invariant holds of, and the same
step from that machine with its trace reduced, give machines alike but for
their traces, where the step ended nothing and changed `s`'s record
visibly: every other strand keeps its record, each started strand has taken
no step, and `s`'s count advanced by one on both. -/
theorem dropTrace_step [Code C P] [DecidableEq P] {c : C} {env : Env} {m n x : Machine P}
    {s : StrandId} (inv : Inv m) (nd : (m.strands.map (·.id)).Nodup)
    (hn : stepBy c env m s = some n) (hx : stepBy c env m.dropTrace s = some x)
    (hf : x.forget = n.forget) (hend : x.ended = none) (vis : stepVisible m.dropTrace x s = true) :
    x.dropTrace = n.dropTrace := by
  have invK : Inv m.dropTrace := inv.congr rfl rfl rfl rfl
  have kn : OwnStep.Finished s m n := (keptWalk c env s).step ⟨Rel.refl inv, nd, fun y hy => ⟨y, hy, .inl rfl⟩⟩ hn
  have kx : OwnStep.Finished s m.dropTrace x :=
    (keptWalk c env s).step ⟨Rel.refl invK, nd, fun y hy => ⟨y, hy, .inl rfl⟩⟩ hx
  have fn : FreshSteps m n := (freshWalk c env s).step (FreshSteps.refl m) hn
  have fx : FreshSteps m.dropTrace x := (freshWalk c env s).step (FreshSteps.refl _) hx
  have hun : ∀ t, (x.strand? t).map Strand.unstep = (n.strand? t).map Strand.unstep := fun t => by
    simpa only [Machine.forget_strand?] using congrArg (fun z : Machine P => z.strand? t) hf
  refine Machine.dropTrace_eq_of_forget hf
    (strands_eq_of_unstep (congrArg Machine.strands hf : x.forget.strands = n.forget.strands) ?_)
  intro y₁ h₁ y₂ h₂ hid
  have hy₁ : x.strand? y₁.id = some y₁ := strand?_of_nodup kx.ids h₁
  have hy₂ : n.strand? y₁.id = some y₂ := by
    rw [hid]
    exact strand?_of_nodup kn.ids h₂
  cases hz : m.strand? y₁.id with
  | none =>
    have hzK : m.dropTrace.strand? y₁.id = none := hz
    rw [fx y₁.id y₁ hzK hy₁, fn y₁.id y₂ hz hy₂]
  | some z =>
    by_cases hs : y₁.id = s
    · rw [hs] at hy₁ hy₂ hz
      have hzK : m.dropTrace.strand? s = some z := hz
      obtain ⟨y, hy, hxy⟩ := kx.own z hzK
      obtain rfl : y = y₁ := Option.some.inj (hy.symm.trans hy₁)
      have hmv : z.movedFrom y = true := by
        unfold stepVisible at vis
        rw [hend, hzK, hy₁] at vis
        simpa using vis
      have hne := Strand.unstep_ne_of_movedFrom hmv
      have a1 : Advances z y := hxy.resolve_left fun e => hne (by rw [e])
      obtain ⟨y', hy', hxy'⟩ := kn.own z hz
      obtain rfl : y' = y₂ := Option.some.inj (hy'.symm.trans hy₂)
      have hu : y.unstep = y'.unstep := by
        have := hun s
        rw [hy₁, hy'] at this
        simpa using this
      have a2 : Advances z y' := hxy'.resolve_left fun e => hne (by rw [hu, e])
      rw [a1.1, a2.1]
    · have h1 : x.strand? y₁.id = m.strand? y₁.id := Classical.byContradiction fun hne => by
        have hnone : m.strand? y₁.id = none := (kx.rel.records.started hs hne hy₁).1
        rw [hnone] at hz
        cases hz
      have h2 : n.strand? y₁.id = m.strand? y₁.id := Classical.byContradiction fun hne => by
        have hnone : m.strand? y₁.id = none := (kn.rel.records.started hs hne hy₂).1
        rw [hnone] at hz
        cases hz
      rw [h1, hz] at hy₁
      rw [h2, hz] at hy₂
      rw [← Option.some.inj hy₁, ← Option.some.inj hy₂]

end Machines

/-! ## The closure -/

/-- A key of the facts closure: a machine with its trace reduced, the records
of its arrivals so far, its activations' witnesses and the setting's history
of its whole trace. -/
structure FactsKey (σ : StateSetting) where
  m : Machine SourcePt
  records : ArrivalState SourcePt
  wits : List (ActId × Wit)
  past : σ.History

/-- Whether the keys `S` hold one whose machine `same` finds alike with
`k`'s and whose records, witnesses and history are `k`'s. -/
def FactsKey.memIn {σ : StateSetting} [DecidableEq σ.History] (same : Machine SourcePt → Machine SourcePt → Bool)
    (S : List (FactsKey σ)) (k : FactsKey σ) : Bool :=
  S.any fun e => same e.m k.m && decide (e.records = k.records) && decide (e.wits = k.wits) &&
    decide (e.past = k.past)

section Closure

variable {σ : StateSetting} [DecidableEq σ.History] {C : Type} [Code C SourcePt]

/-- The key of an execution's start `m`. -/
def startKey (F : FactsSpec σ) (m : Machine SourcePt) : FactsKey σ :=
  { m := m.dropTrace,
    records := arrivalsInto F.sym.joinOf F.sym.preds F.sym.opens [] (startArrivals m) m,
    wits := (witsAfter F (arrivalsInto F.sym.joinOf F.sym.preds F.sym.opens [] (startArrivals m) m)
      (F.hist m.trace) m [] (startArrivals m)).1,
    past := F.hist m.trace }

/-- The history after the events a step from `M` to `x` added, where `past`
is the history before them. -/
def pastAfter (note : σ.History → Event → σ.History) (past : σ.History) (M x : Machine SourcePt) : σ.History :=
  (x.trace.toList.drop M.trace.size).foldl note past

/-- The key a step from `M`, the machine the checks read of key `e`, to `x`
reaches. -/
def edgeKey (F : FactsSpec σ) (note : σ.History → Event → σ.History) (e : FactsKey σ) (M x : Machine SourcePt) :
    FactsKey σ :=
  { m := x.dropTrace,
    records := arrivalsInto F.sym.joinOf F.sym.preds F.sym.opens (e.records.surviving M x) (stepArrivals M x) x,
    wits := (witsAfter F (arrivalsInto F.sym.joinOf F.sym.preds F.sym.opens (e.records.surviving M x) (stepArrivals M x) x)
      (pastAfter note e.past M x) x (survivingWits e.wits M x) (stepArrivals M x)).1,
    past := pastAfter note e.past M x }

/-- The checks at key `e` of the set `S`, on the machine `fix` gives of it:
it passes `node`; each ready strand is covered under the key's records and
witnesses; and each step of a strand ended the execution or changed the
strand's record visibly, arrived over one edge of the code each where it
arrived, and reaches a key of `S`. -/
def keyChecks (F : FactsSpec σ) (note : σ.History → Event → σ.History) (c : C) (env : Env)
    (node : Machine SourcePt → Bool)
    (fix : Machine SourcePt → Machine SourcePt) (same : Machine SourcePt → Machine SourcePt → Bool)
    (S : List (FactsKey σ)) (e : FactsKey σ) : Bool :=
  let M := fix e.m
  node M &&
    (readyOf M).all (fun sf => (readyCheck F e.records e.past e.wits M sf.1 sf.2).isEmpty) &&
    (strandSteps c env M).all fun sx =>
      stepVisible M sx.2 sx.1 &&
        (witsAfter F (edgeKey F note e M sx.2).records
            (edgeKey F note e M sx.2).past sx.2 (survivingWits e.wits M sx.2) (stepArrivals M sx.2)).2.isEmpty &&
        FactsKey.memIn same S (edgeKey F note e M sx.2)

/-- Whether the keys `S` pass the checks at each, the start's key among
them. -/
def closedFacts (F : FactsSpec σ) (note : σ.History → Event → σ.History) (c : C) (env : Env)
    (node : Machine SourcePt → Bool)
    (fix : Machine SourcePt → Machine SourcePt) (same : Machine SourcePt → Machine SourcePt → Bool)
    (S : List (FactsKey σ)) : Bool :=
  S.all (keyChecks F note c env node fix same S) && FactsKey.memIn same S (startKey F (Machine.start c))

/-! ## The keys listed as a tree

A check split in parts reads its keys from a tree, so that no part gathers
them: each entry names an earlier key and which of that key's steps reaches the
next one. `closedFacts` judges whatever list the tree gives, so how the tree
was found is not part of any proof. -/

/-- Append the key that step `p.2` of key `p.1` of `S` reaches, if there is
one. -/
def keyStep (F : FactsSpec σ) (note : σ.History → Event → σ.History) (c : C) (env : Env)
    (fix : Machine SourcePt → Machine SourcePt)
    (S : List (FactsKey σ)) (p : Nat × Nat) : List (FactsKey σ) :=
  match S[p.1]? with
  | none => S
  | some e =>
    match (strandSteps c env (fix e.m))[p.2]? with
    | none => S
    | some sx => S ++ [edgeKey F note e (fix e.m) sx.2]

/-- The keys of a tree: the start's key, then one for each entry. -/
def keysAlong (F : FactsSpec σ) (note : σ.History → Event → σ.History) (c : C) (env : Env)
    (fix : Machine SourcePt → Machine SourcePt)
    (tree : List (Nat × Nat)) : List (FactsKey σ) :=
  tree.foldl (keyStep F note c env fix) [startKey F (Machine.start c)]

/-- The tree of the keys met from the `i`-th of `S` on, stepping from at most
`fuel` of them. -/
def keyTreeFrom (F : FactsSpec σ) (note : σ.History → Event → σ.History) (c : C) (env : Env)
    (fix : Machine SourcePt → Machine SourcePt)
    (same : Machine SourcePt → Machine SourcePt → Bool) :
    Nat → Nat → List (FactsKey σ) → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, _, tree => tree
  | n + 1, i, S, tree =>
    match S[i]? with
    | none => tree
    | some e =>
      let next := (strandSteps c env (fix e.m)).zipIdx.foldl (fun st sx =>
        let k := edgeKey F note e (fix e.m) sx.1.2
        if FactsKey.memIn same st.1 k then st else (st.1 ++ [k], st.2 ++ [(i, sx.2)])) (S, tree)
      keyTreeFrom F note c env fix same n (i + 1) next.1 next.2

/-- The tree of the keys the strands' steps reach from the start of `c`, met
breadth first, stepping from at most `fuel` of them. -/
def keyTree (F : FactsSpec σ) (note : σ.History → Event → σ.History) (c : C) (env : Env)
    (fix : Machine SourcePt → Machine SourcePt)
    (same : Machine SourcePt → Machine SourcePt → Bool) (fuel : Nat) : List (Nat × Nat) :=
  keyTreeFrom F note c env fix same fuel 0 [startKey F (Machine.start c)] []

/-- The part `k` of the `n` that `closedFacts` splits into: the checks at the
keys of `S` whose place in the list leaves `k` when divided by `n`, and that
the start's key is among them. -/
def closedFactsPart (F : FactsSpec σ) (note : σ.History → Event → σ.History) (c : C) (env : Env)
    (node : Machine SourcePt → Bool)
    (fix : Machine SourcePt → Machine SourcePt) (same : Machine SourcePt → Machine SourcePt → Bool)
    (S : List (FactsKey σ)) (n k : Nat) : Bool :=
  (S.zipIdx.all fun e => if e.2 % n = k then keyChecks F note c env node fix same S e.1 else true) &&
    FactsKey.memIn same S (startKey F (Machine.start c))

/-- A node check that reads no environment and finds no strand with copies. -/
def envFreeNoCopies (c : C) (m : Machine SourcePt) : Bool :=
  envFree c m && m.strands.all (·.redirect.isEmpty)

/-- The history of a trace with one more event is `note`'s of the history
before it. -/
def HistNotes (F : FactsSpec σ) (note : σ.History → Event → σ.History) : Prop :=
  ∀ (t : Array Event) (e : Event), F.hist (t.push e) = note (F.hist t) e

end Closure

/-- A set of keys of a source program that passes `closedFacts` under the
environment that names no termination, whose `node` holds only where no
strand reads the environment, covers every ready strand of every machine of
every execution under every environment with every order open, where the
comparison and the machines the checks read have the three properties and
`note` gives the history event by event. -/
def FactsClosureCovered : Prop :=
  ∀ (σ : StateSetting) [DecidableEq σ.History] (C : Type) [Code C SourcePt] (F : FactsSpec σ)
    (note : σ.History → Event → σ.History) (c : C)
    (node : Machine SourcePt → Bool) (fix : Machine SourcePt → Machine SourcePt)
    (same : Machine SourcePt → Machine SourcePt → Bool) (S : List (FactsKey σ)),
    closedFacts F note c ({} : Env).unordered node fix same S = true →
    (∀ x, node x = true → envFree c x = true) → HistNotes F note →
    (∀ m n, same m n = true → fix m = fix n) →
    (∀ m t, fix { m with trace := t } = { fix m with trace := t }) →
    (∀ env m, Reaches c env (Machine.start c) m → fix m = m) →
    ∀ env : Env, CoveredRuns σ F.sym c env.unordered F.derives F.hist F.sym.joinOf F.sym.preds F.sym.opens F.referent SPt.of

/-! ## What a passing set proves -/

section Proofs

open ReadyArrivalsProof

variable {σ : StateSetting} [DecidableEq σ.History] {C : Type} [Code C SourcePt] {F : FactsSpec σ}
  {note : σ.History → Event → σ.History} {c : C} {env : Env}
  {node : Machine SourcePt → Bool} {fix : Machine SourcePt → Machine SourcePt}
  {same : Machine SourcePt → Machine SourcePt → Bool} {S : List (FactsKey σ)}

/-- A list of keys passes every check where each part does. -/
theorem closedFacts_of_parts {n : Nat} (pos : 0 < n)
    (h : ∀ k, k < n → closedFactsPart F note c env node fix same S n k = true) :
    closedFacts F note c env node fix same S = true := by
  unfold closedFactsPart at h
  simp only [Bool.and_eq_true] at h
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun e he => ?_, (h 0 pos).2⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have at_ := List.all_eq_true.mp (h (i % n) (Nat.mod_lt _ pos)).1 (e, i)
    (List.mk_mem_zipIdx_iff_getElem?.mpr hi)
  simpa using at_

theorem memIn_spec (h1 : ∀ m n, same m n = true → fix m = fix n) {k : FactsKey σ}
    (h : FactsKey.memIn same S k = true) :
    ∃ e ∈ S, fix e.m = fix k.m ∧ e.records = k.records ∧ e.wits = k.wits ∧ e.past = k.past := by
  obtain ⟨e, he, hk⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  exact ⟨e, he, h1 _ _ hk.1.1.1, hk.1.1.2, hk.1.2, hk.2⟩

theorem keyChecks_parts {e : FactsKey σ} (h : keyChecks F note c env node fix same S e = true) :
    node (fix e.m) = true ∧
      (∀ sf ∈ readyOf (fix e.m), readyCheck F e.records e.past e.wits (fix e.m) sf.1 sf.2 = []) ∧
      ∀ sx ∈ strandSteps c env (fix e.m), stepVisible (fix e.m) sx.2 sx.1 = true ∧
        FactsKey.memIn same S (edgeKey F note e (fix e.m) sx.2) = true := by
  simp only [keyChecks, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨hn, hr⟩, hs⟩ := h
  exact ⟨hn, hr, fun sx hsx => ⟨(hs sx hsx).1.1, (hs sx hsx).2⟩⟩

theorem keyChecks_of (hS : closedFacts F note c env node fix same S = true) {e : FactsKey σ} (he : e ∈ S) :
    keyChecks F note c env node fix same S e = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp hS).1 e he

/-- A machine an execution reaches, with its trace reduced, is its own
`fix`. -/
theorem fix_dropTrace (h2 : ∀ m t, fix { m with trace := t } = { fix m with trace := t })
    (h3 : ∀ env m, Reaches c env (Machine.start c) m → fix m = m) {env' : Env} {m : Machine SourcePt}
    (reach : Reaches c env' (Machine.start c) m) : fix m.dropTrace = m.dropTrace := by
  unfold Machine.dropTrace
  rw [h2, h3 _ _ reach]

omit [DecidableEq σ.History] in
/-- The history of a trace with more events after it is `note`'s, taken
through them. -/
theorem hist_append (hh : HistNotes F note) (t es : Array Event) :
    F.hist (t ++ es) = es.toList.foldl note (F.hist t) := by
  obtain ⟨l⟩ := es
  induction l generalizing t with
  | nil => simp
  | cons e l ih =>
    have split : t ++ (e :: l).toArray = t.push e ++ l.toArray := by
      apply Array.ext'
      simp
    rw [split, ih, hh]
    rfl

/-- Each machine of an execution under any environment with every order
open that has not ended is the machine `fix` gives of a key of a passing
set, its trace reduced, whose records are those `arrivalRecords` gives
there and whose history is that of the machine's whole trace. -/
theorem closedFacts_members (hS : closedFacts F note c ({} : Env).unordered node fix same S = true)
    (hnode : ∀ x, node x = true → envFree c x = true) (hh : HistNotes F note)
    (h1 : ∀ m n, same m n = true → fix m = fix n)
    (h2 : ∀ m t, fix { m with trace := t } = { fix m with trace := t })
    (h3 : ∀ env m, Reaches c env (Machine.start c) m → fix m = m) {ms : List (Machine SourcePt)}
    (ex : Execution c env.unordered ms) :
    ∀ (i : Nat) (m : Machine SourcePt), (fromStart ms)[i]? = some m → m.ended = none →
      ∃ e ∈ S, fix e.m = m.dropTrace ∧
        (arrivalRecords F.sym.joinOf F.sym.preds F.sym.opens (fromStart ms))[i]? = some e.records ∧
        e.past = F.hist m.trace
  | 0, m, hm, _ => by
    have h0 := (execution_steps ex).1
    rw [h0] at hm
    cases hm
    obtain ⟨e, he, hfe, hre, _, hpe⟩ := memIn_spec h1 (Bool.and_eq_true_iff.mp hS).2
    refine ⟨e, he, ?_, ?_, hpe⟩
    · rw [hfe]
      exact fix_dropTrace (env' := env.unordered) h2 h3 (Reaches.refl _)
    · rw [hre]
      exact arrivalRecords_zero h0
  | i + 1, m', hm', hend' => by
    obtain ⟨m, hm⟩ := prev_some hm'
    obtain ⟨src, hsrc⟩ := (execution_steps ex).2 i m m' hm hm'
    have hlive := running_of_stepAt hsrc
    obtain ⟨e, he, hfix, hr, hpast⟩ := closedFacts_members hS hnode hh h1 h2 h3 ex i m hm hlive
    have reach := execution_reaches ex i m hm
    have reach' := execution_reaches ex (i + 1) m' hm'
    have inv := FrameStep.inv_reaches reach (FrameStep.inv_start c)
    have nd := strandIds_nodup reach
    obtain ⟨hnode', -, hedges⟩ := keyChecks_parts (keyChecks_of hS he)
    rw [hfix] at hnode' hedges
    have free : envFree c m = true := (hnode m.dropTrace hnode' : envFree c m.dropTrace = true)
    obtain ⟨s, hs⟩ := stepAt_strand_of hsrc hend' fun t => produceStep_none (readsEnv_free free t) hlive
    have hread : readsEnv c m s = false := readsEnv_free free s
    have hs0 := stepBy_empty hread hs
    obtain ⟨x, hx, hf, es, hxe, hme⟩ := stepBy_dropTrace_some (fun _ _ => rfl) hs0
    obtain ⟨hvis, hmem⟩ := hedges (s, x) (mem_strandSteps hx)
    have hxend : x.ended = none := by
      rw [← hend']
      exact (congrArg Machine.ended hf : x.forget.ended = m'.forget.ended)
    have hdt := dropTrace_step inv nd hs0 hx hf hxend hvis
    obtain ⟨e', he', hfe', hre', _, hpe'⟩ := memIn_spec h1 hmem
    refine ⟨e', he', ?_, ?_, ?_⟩
    · rw [hfe']
      show fix x.dropTrace = m'.dropTrace
      rw [hdt]
      exact fix_dropTrace h2 h3 reach'
    · have sa : stepArrivals m m' = stepArrivals m.dropTrace x :=
        stepArrivals_congr rfl (congrArg Machine.strands hdt : x.dropTrace.strands = m'.dropTrace.strands).symm
          (by rw [hxend, hend'])
      have ai : arrivalsInto F.sym.joinOf F.sym.preds F.sym.opens (e.records.surviving m.dropTrace x) (stepArrivals m.dropTrace x) m' =
          arrivalsInto F.sym.joinOf F.sym.preds F.sym.opens (e.records.surviving m.dropTrace x) (stepArrivals m.dropTrace x) x :=
        arrivalsInto_store (congrArg Machine.store hdt : x.dropTrace.store = m'.dropTrace.store).symm
      rw [arrivalRecords_succ hm hm' hr, hre']
      show some (arrivalsInto F.sym.joinOf F.sym.preds F.sym.opens (e.records.surviving m m') (stepArrivals m m') m') =
        some (arrivalsInto F.sym.joinOf F.sym.preds F.sym.opens (e.records.surviving m.dropTrace x) (stepArrivals m.dropTrace x) x)
      have kept : e.records.surviving m m' = e.records.surviving m.dropTrace x := by
        have eq : m'.strands = x.strands := (congrArg Machine.strands hdt).symm
        unfold ArrivalState.surviving retiredAttempt? Machine.strand?
        rw [eq]
        rfl
      rw [sa, kept, ai]
    · rw [hpe']
      show (x.trace.toList.drop m.dropTrace.trace.size).foldl note e.past = F.hist m'.trace
      have added : x.trace.toList.drop m.dropTrace.trace.size = es.toList := by
        rw [hxe]
        simp
      rw [added, hpast, hme, hist_append hh]

/-- Each machine of an execution under any environment with every order
open that has not ended, its trace reduced, passes `node`. -/
theorem closedFacts_node (hS : closedFacts F note c ({} : Env).unordered node fix same S = true)
    (hnode : ∀ x, node x = true → envFree c x = true) (hh : HistNotes F note)
    (h1 : ∀ m n, same m n = true → fix m = fix n)
    (h2 : ∀ m t, fix { m with trace := t } = { fix m with trace := t })
    (h3 : ∀ env m, Reaches c env (Machine.start c) m → fix m = m) {ms : List (Machine SourcePt)}
    (ex : Execution c env.unordered ms) {m : Machine SourcePt} (hm : m ∈ ms) (hend : m.ended = none) :
    node m.dropTrace = true := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mpr hm)
  obtain ⟨e, he, hfix, -⟩ := closedFacts_members hS hnode hh h1 h2 h3 ex i m hi hend
  rw [← hfix]
  exact (keyChecks_parts (keyChecks_of hS he)).1

/-- Where the node check also finds no strand with copies, no strand of a
machine of an execution under any environment with every order open that
has not ended has copies. -/
theorem closedFacts_noCopies
    (hS : closedFacts F note c ({} : Env).unordered (envFreeNoCopies c) fix same S = true)
    (hh : HistNotes F note)
    (h1 : ∀ m n, same m n = true → fix m = fix n)
    (h2 : ∀ m t, fix { m with trace := t } = { fix m with trace := t })
    (h3 : ∀ env m, Reaches c env (Machine.start c) m → fix m = m) :
    ∀ (env : Env) ms, Execution c env.unordered ms → ∀ m ∈ ms, m.ended = none →
      ∀ x ∈ m.strands, x.redirect = [] := by
  intro env ms ex m hm hend x hx
  have h := closedFacts_node (env := env) hS (fun _ hx => (Bool.and_eq_true_iff.mp hx).1) hh h1 h2 h3 ex hm hend
  simp only [envFreeNoCopies, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at h
  exact h.2 x hx

/-- A passing set of keys covers every ready strand of every execution. -/
theorem closedFacts_covered (hS : closedFacts F note c ({} : Env).unordered node fix same S = true)
    (hnode : ∀ x, node x = true → envFree c x = true) (hh : HistNotes F note)
    (h1 : ∀ m n, same m n = true → fix m = fix n)
    (h2 : ∀ m t, fix { m with trace := t } = { fix m with trace := t })
    (h3 : ∀ env m, Reaches c env (Machine.start c) m → fix m = m) (env : Env) :
    CoveredRuns σ F.sym c env.unordered F.derives F.hist F.sym.joinOf F.sym.preds F.sym.opens F.referent SPt.of := by
  intro ms ex x hx _
  obtain ⟨i, m, s, f, hm, hr, rfl⟩ := mem_readyArrivals_of hx
  have hend : m.ended = none := by
    cases h : m.ended with
    | none => rfl
    | some v => simp [readyOf, h] at hr
  obtain ⟨e, he, hfix, hrec, hpast⟩ := closedFacts_members (env := env) hS hnode hh h1 h2 h3 ex i m hm hend
  obtain ⟨-, hready, -⟩ := keyChecks_parts (keyChecks_of hS he)
  rw [hfix, hpast] at hready
  obtain ⟨st, hst, hcov⟩ := readyCheck_covers (hready (s, f) hr)
  rw [hrec]
  exact ⟨st, hst, hcov⟩

theorem factsClosure_covers : FactsClosureCovered := by
  intro σ _ C _ F note c node fix same S hS hnode hh h1 h2 h3 env
  exact closedFacts_covered hS hnode hh h1 h2 h3 env

end Proofs

end Kernel
