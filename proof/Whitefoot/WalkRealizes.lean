import Whitefoot.WalkSafe
import Whitefoot.Realizes
import Whitefoot.OpenOrders
import Whitefoot.RaceByEvents
import Whitefoot.ConcurrencyProof.MemberRestrict

/-!
# A walk that shows a code realizes its program

`RealizesProgram` speaks of every step of every running frame of every
machine an execution reaches. For one code whose executions are finite, the
kernel can walk every interleaving (`walk`, `Walk.lean`) and test at each
machine that each running frame's step realizes its node (`realizedAt`). The
test reads the states on entry to the nodes from a list the caller gives
(`nodeAtIns`), which the kernel checks against the analysis once, so that it
does not analyze a body again at each machine. The decidable premises that judge the program alone are gathered in
`staticPremises`, and `noReboundHolders` is what a valuation that is the same
at every machine needs of the analysis to carry the captured symbols
(`CapturesKept`).

A walk of one code under the empty environment with every order open, whose
test at each machine includes `envFree`, the record of the trace and
`realizedAt`, together with the grounds of the oracle's positive
separation answers at those machines, gives the step clause of `RealizesProgram` under every
environment (`realizes_of_tested`): `reaches_unordered` opens the orders of an
execution, under which every machine it reaches is one the walk reaches or
the host's termination of one (`reaches_empty`); a frame runs only where the
execution has not ended, so at a machine the walk reaches (`walk_live_node`),
where `walk_reaches` gives the test. A walk whose test at each machine
includes `statementObjectsLiveB` gives `StatementObjectsLive`
(`statementObjectsLive_of_walk`), since the host's termination keeps the
strands and the objects (`terminate_shape`, `terminate_objects`). With
the program's decidable premises, the creations' walks, lawful cells and
`noReboundHolders` (`capturesKept_const`), it gives `RealizesProgram`
(`realizes_of_walk`). A program that calls the host or takes an input reads
its environment, so its walk is under one environment, takes the host's steps
too, and gives `RealizesProgram` under that one (`realizes_of_walk_under`).
A walk that also carries the creations of its path and
checks at each end that every begin on it was at the type its object was
created with there (`Created`, `begin_typed_of_walk`) gives `MachineFacts`
at every machine an execution reaches (`machineFacts_of_walk`); with a test
at each end that its trace has no race by `racesE`, a derivation that answers
nothing and the named constants held at the start, it gives `RunPremises`
there (`runPremises_of_walk`), the race freedom as `firstCaseSafe` has it: the
host's termination keeps the record (`terminate_record`) and adds to the
trace at most its own event, which is no access.
`nodeAtIns_eq` and `stepRealizes_eq_at` carry the test, which reads the
states from the caller's list, to `stepRealizes`.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L4's relation and part L1's machine.
-/

namespace Kernel

variable {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty]

/-- The decidable premises of `RealizesProgram` that judge the program
alone, with `entryReturnsOne`. -/
def staticPremises (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) : Bool :=
  accepted tc pr prog && programFormed tc pr prog && programArgsApart tc pr prog && callsTyped tc prog &&
    tailArgsFromParams tc pr prog && rowsCover tc pr prog && writesFromRows prog && refArgsApart tc pr prog &&
    namesFormed prog && entryReturnsOne prog

/-- `nodeAt?` with the states on entry to a function's nodes read from
`ins` in place of the analysis: where `ins` gives the analysis's states
(`nodeAtIns_eq`), it is `nodeAt?`, and a walk the kernel follows reads a
literal in place of analyzing a body at each step. -/
def nodeAtIns (tc : TypeCells Ty) (prog : OwnProgram Ty) (pr : Nat → Nat → Query Ty → Bool)
    (ins : Nat → Body Ty → List (Option (AState Ty))) (fn j : Nat) : Option (Ctx Ty × AState Ty × Node Ty) :=
  match prog[fn]? with
  | none => none
  | some b =>
    match ((ins fn b)[j]?).bind id, b.nodes[j]? with
    | some st0, some node => some ({ tc, pr := pr fn, body := b, node := j, counted := countedAt b j }, st0, node)
    | _, _ => none

/-- Whether each entry of a fresh activation a control names is a point read in
that activation. -/
def Control.entriesPlain : Control P → Bool
  | .call p .. | .tail p .. | .start p .. => PointReading.plain p
  | _ => true

/-- `PointsStay` as a walk tests it. -/
def pointsStayB (f : Frame P) : RowResult P → Bool
  | .ok _ _ ctl => ctl.entriesPlain && (f.readAct != f.act ||
      ctl.continuations.all fun p => ({ f with point := p } : Frame P).readAct == f.act)
  | .stuck _ => true

/-- Whether the step of the running frame `f` of strand `st` is what
`RowsRealize` asks: the points it goes on at read the activation it does, and
it realizes the node `nodeOf` gives its point (`frameRealizes`, with the states
on entry read from `ins`) and, where it joins every strand the frame started,
joins none a binding statement started (`joinsTakeUnboundStarts`), under the
valuation `v`, or it is a member's empty return. -/
def frameRealizedB (c : C) (tc : TypeCells Ty) (prog : OwnProgram Ty) (pr : Nat → Nat → Query Ty → Bool)
    (nodeOf : NodeMap P Ty) (v : Valuation) (ins : Nat → Body Ty → List (Option (AState Ty)))
    (m : Machine P) (st : Strand P) (f : Frame P) : Bool :=
  pointsStayB f (execRow st.reach (Code.rowAt c f.point f.act) m.store []) &&
  match nodeOf f.point with
  | some (fn, j) =>
    frameRealizesAt (nodeAtIns tc prog pr ins fn j) v prog nodeOf fn m.store
        (rowStoreBefore c m st f) f (st.frames.drop 1) (m.counts f.origin).started
        (execRow st.reach (Code.rowAt c f.point f.act) m.store []) &&
      joinsTakeUnboundStarts m f (execRow st.reach (Code.rowAt c f.point f.act) m.store [])
  | none =>
    match st.frames.drop 1 with
    | below :: _ => MemberControl.ends nodeOf f below (Code.rowAt c f.point f.act)
    | [] => false

/-- Whether the row of running frame `f` begins a statement only where no
frame of the strand names state (`rowOutsideState`), leaves the state its
statement has open whole (`rowStateFit`) and names each object at one type
(`rowNamesAlike`), with the states on entry read from `ins`: the facts of
`MachineFacts` a row shows. -/
def frameFactsB (c : C) (tc : TypeCells Ty) (prog : OwnProgram Ty) (pr : Nat → Nat → Query Ty → Bool)
    (nodeOf : NodeMap P Ty) (ins : Nat → Body Ty → List (Option (AState Ty)))
    (m : Machine P) (st : Strand P) (f : Frame P) : Bool :=
  match nodeOf f.point with
  | some (fn, j) =>
    rowOutsideState (nodeAtIns tc prog pr ins fn j) (nodeAtIns tc prog pr ins) nodeOf m.store f.readAct
        (readFrames nodeOf st.frames) (execRow st.reach (Code.rowAt c f.point f.act) m.store []) &&
      rowStateFit (nodeAtIns tc prog pr ins fn j) m.store f.readAct
        (execRow st.reach (Code.rowAt c f.point f.act) m.store []) &&
      rowNamesAlike (nodeAtIns tc prog pr ins fn j) m.store f.readAct
        (execRow st.reach (Code.rowAt c f.point f.act) m.store [])
  | none => true

/-- What a walk checks of the state at a strand: the contents when a guard
can be evaluated and when a close is about to receive them, and that each object
of a begin has a record. It needs no
contents to begin waiting. The types a begin names are judged against the
creations on the walked path (`beginsTyped`). -/
def strandStatesB (c : C) (tc : TypeCells Ty) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (m : Machine P) (st : Strand P) : Bool :=
  guardStateFit tc prog nodeOf m st && deliveredStateFit tc prog nodeOf.stateNode m st &&
    match beginCapture c m st with
    | none => true
    | some (_, _, os) => os.all fun o => m.walks.any (·.1 == o)

/-- Realization at running frames, and what a machine passed owes of the
shared states there and at all guard attempts (`MachineFacts`). -/
def strandRealizedB (c : C) (tc : TypeCells Ty) (prog : OwnProgram Ty) (pr : Nat → Nat → Query Ty → Bool)
    (nodeOf : NodeMap P Ty) (v : Valuation) (ins : Nat → Body Ty → List (Option (AState Ty)))
    (m : Machine P) (st : Strand P) : Bool :=
  strandStatesB c tc prog nodeOf m st &&
    match st.pending, st.mode, st.frames with
    | [], .run, f :: _ => frameRealizedB c tc prog pr nodeOf v ins m st f &&
        (frameFactsB c tc prog pr nodeOf ins m st f && rowHandlesHeld c m st f)
    | _, _, _ => true

/-- Whether no member of the machine's execution so far overlapped another
(`NoneTaken`), every frame of `m` that runs a row (`RunningFrame`) realizes its
node under the valuation `v`, with the states on entry read from `ins`, the
shared states are as `strandRealizedB` asks and the objects of the stored
handles live; a machine whose execution has
ended runs none. The entry's point is one read in the entry's own activation. -/
def realizedAt (c : C) (tc : TypeCells Ty) (prog : OwnProgram Ty) (pr : Nat → Nat → Query Ty → Bool)
    (nodeOf : NodeMap P Ty) (v : Valuation) (ins : Nat → Body Ty → List (Option (AState Ty)))
    (m : Machine P) : Bool :=
  (PointReading.plain (Code.entry (P := P) c) && m.members.all fun x => !x.2.taken) &&
    (m.ended.isSome || handlesLiveB m && m.strands.all fun st => strandRealizedB c tc prog pr nodeOf v ins m st)

/-! ## The creations on a walked path

The type an object was created with depends on the path: two branches may
create one object, by its origin and count, at two types. So a walk carries
the creations its path ran, and judges each begin against those alone. -/

/-- The node at a frame's point. -/
def nodeAtFrame (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty) (f : Frame P) : Option (Node Ty) :=
  match nodeOf f.point with
  | some (fn, j) => (prog[fn]?).bind fun b => b.nodes[j]?
  | none => none

/-- The object a strand's next step creates, with the type its node's sharing
names, if its running frame's row ends with a creation. -/
def strandCreation (c : C) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty) (m : Machine P)
    (st : Strand P) : Option (ObjId × Ty) :=
  match st.pending, st.mode, st.frames with
  | [], .run, f :: _ =>
    match execRow st.reach (Code.rowAt c f.point f.act) m.store [],
      (nodeAtFrame prog nodeOf f).bind (·.evs.getLast?) with
    | .ok _ _ (.create ..), some (.share _ _ t) => some ((f.origin, (m.counts f.origin).creations), t)
    | _, _ => none
  | _, _, _ => none

/-- What a walk carries of its path: the objects created on it, each with its
type, those the machine's next steps create among them, and whether every
begin met on it is at the types its object was created with. -/
structure Created (Ty : Type) where
  made : List (ObjId × Ty) := []
  ok : Bool := true

/-- Whether each begin a strand's next step makes is on objects `made` holds,
each at every type `made` gives it (`beginAtType`). -/
def beginsTyped (c : C) (tc : TypeCells Ty) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (made : List (ObjId × Ty)) (m : Machine P) : Bool :=
  m.strands.all fun st =>
    match beginCapture c m st with
    | none => true
    | some (f, after, os) => os.all fun o =>
      made.any (·.1 == o) && made.all fun x => x.1 != o || beginAtType tc prog nodeOf (readFrames nodeOf st.frames)
        { f with act := f.readAct } after o x.2

/-- The carried value at the next machine of a path. -/
def Created.next (c : C) (tc : TypeCells Ty) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (a : Created Ty) (m : Machine P) : Created Ty :=
  let made := (m.strands.filterMap (strandCreation c prog nodeOf m)).filter (!a.made.contains ·) ++ a.made
  { made, ok := a.ok && beginsTyped c tc prog nodeOf made m }

/-- The objects that exist before the entry starts, each with the type
`nodeOf` gives its state. -/
def startCreations (c : C) (nodeOf : NodeMap P Ty) : List (ObjId × Ty) :=
  (List.range (Code.entryStart (P := P) c).objects.length).filterMap fun i =>
    (nodeOf.object i).map fun t => (([], i), t)

/-- The carried value at the machine an execution starts with. It holds the
objects that exist there. -/
def Created.start (c : C) (tc : TypeCells Ty) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty) :
    Created Ty :=
  Created.next c tc prog nodeOf { made := startCreations c nodeOf } (Machine.start c : Machine P)

/-- Whether no reference variable the analysis holds valid on entry to a
node is one the loop whose head the node is may rebind (`reboundAt`): then a
valuation that is the same at every machine carries the captured symbols
(`CapturesCarried`). -/
def noReboundHolders (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) : Bool :=
  (List.range prog.length).all fun fn =>
    match prog[fn]? with
    | some b =>
      (List.range (analyzeBody tc (pr fn) b).pass.ins.length).all fun j =>
        match (analyzeBody tc (pr fn) b).pass.ins[j]? with
        | some (some a) => a.holders.all fun g => g.invalid.isSome || !(reboundAt b j).contains g.name
        | _ => true
    | none => true

/-! ## What a true walk proves -/

variable {α : Type}
variable {c : C} {tc : TypeCells Ty} {prog : OwnProgram Ty} {pr : Nat → Nat → Query Ty → Bool}
  {nodeOf : NodeMap P Ty} {v : Valuation}

/-- Where `ins` gives the analysis's states, `nodeAtIns` is `nodeAt?`. -/
theorem nodeAtIns_eq {ins : Nat → Body Ty → List (Option (AState Ty))}
    (hins : ∀ fn b, prog[fn]? = some b → ins fn b = (analyzeBody tc (pr fn) b).pass.ins) (fn j : Nat) :
    nodeAtIns tc prog pr ins fn j = nodeAt? tc prog pr fn j := by
  unfold nodeAtIns nodeAt?
  cases hb : prog[fn]? with
  | none => rfl
  | some b =>
    dsimp only
    rw [hins fn b hb]
    cases ((analyzeBody tc (pr fn) b).pass.ins[j]?).bind id <;> cases b.nodes[j]? <;> rfl

omit [PointReading P] in
/-- `stepRealizes` is `stepRealizesAt` of what `nodeAt?` gives. -/
theorem stepRealizes_eq_at (fn j : Nat) (st : Store) (act : ActId) (before : Nat → Option Store)
    (frames : List (Frame P)) (res : RowResult P) :
    stepRealizes tc v prog nodeOf pr fn j st act before frames res =
      stepRealizesAt (nodeAt? tc prog pr fn j) v prog nodeOf fn st act before frames res := by
  rfl

theorem entriesPlain_reads {ctl : Control P} (h : ctl.entriesPlain = true) : EntryReadsOwn ctl := by
  cases ctl <;> first | exact True.intro | exact fun a => PointReading.plain_act _ a h

theorem pointsStayB_spec {f : Frame P} {res : RowResult P} (h : pointsStayB f res = true) : PointsStay f res := by
  cases res with
  | stuck => exact True.intro
  | ok store evs ctl =>
    simp only [pointsStayB, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at h
    exact ⟨entriesPlain_reads h.1, fun own p mem =>
      eq_of_beq (List.all_eq_true.mp (h.2.resolve_left fun differ => differ own) p mem)⟩

/-- What the test of a running frame's step gives of the frames below it. -/
theorem frameRealizedB_spec {ins : Nat → Body Ty → List (Option (AState Ty))}
    (hins : ∀ fn b, prog[fn]? = some b → ins fn b = (analyzeBody tc (pr fn) b).pass.ins)
    {m : Machine P} {st : Strand P} {f : Frame P} {rest : List (Frame P)} (frames : st.frames = f :: rest)
    (h : frameRealizedB c tc prog pr nodeOf v ins m st f = true) :
    PointsStay f (execRow st.reach (Code.rowAt c f.point f.act) m.store []) ∧
    ((∃ fn j, nodeOf f.point = some (fn, j) ∧
      frameRealizes tc v prog nodeOf pr fn j m.store (rowStoreBefore c m st f) f rest
        (m.counts f.origin).started (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true ∧
      joinsTakeUnboundStarts m f (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true) ∨
    ∃ below tail, rest = below :: tail ∧
      MemberControl.ends nodeOf f below (Code.rowAt c f.point f.act) = true) := by
  unfold frameRealizedB at h
  rw [frames] at h
  obtain ⟨stay, h⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨pointsStayB_spec stay, ?_⟩
  split at h
  · rename_i fn j hn
    simp only [Bool.and_eq_true] at h
    refine .inl ⟨fn, j, hn, ?_, h.2⟩
    unfold frameRealizes
    rw [← nodeAtIns_eq hins]
    exact h.1
  · split at h
    · rename_i below tail eq
      exact .inr ⟨below, tail, eq, h⟩
    · cases h

/-- At a point read in its frame's own activation, a frame that realizes a row
of anything but a launch realizes the machine's own step. -/
theorem stepRealizes_of_frame {fn j : Nat} {st : Store} {before : Nat → Option Store} {f : Frame P}
    {rest : List (Frame P)} {started : Nat} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (h : frameRealizes tc v prog nodeOf pr fn j st before f rest started (.ok store evs ctl) = true)
    (own : f.readAct = f.act) (plain : ∀ ms cells next, ctl ≠ .overlap ms cells next) :
    stepRealizes tc v prog nodeOf pr fn j st f.act before (readFrames nodeOf (f :: rest)) (.ok store evs ctl) = true := by
  unfold frameRealizes frameRealizesAt at h
  obtain ⟨at_, found, h⟩ := (Option.any_eq_true _ _).mp h
  obtain ⟨seen, saw, acts⟩ := (Option.any_eq_true _ _).mp h
  have read : MemberControl.read at_.1.body fn nodeOf f rest started at_.2.2 ctl = some ctl := by
    cases ctl with
    | overlap ms cells next => exact absurd rfl (plain ms cells next)
    | _ => simp [MemberControl.read, own]
  simp only [seenResult, read, Option.map_some, Option.some.injEq] at saw
  subst saw
  rw [own] at acts
  unfold stepRealizes
  rw [found]
  exact acts

/-- A running frame whose row creates an object is no member: its step realizes
its node in its own activation. -/
theorem stepRealizes_of_creation {m : Machine P} {st : Strand P} {f : Frame P} {rest : List (Frame P)}
    {store : Store} {evs : List RowEvent} {k : ObjKind} {w : Owned → List ObjId} {value : Owned} {d : Place} {n : P}
    (ran : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs (.create k w value d n))
    (h :
    PointsStay f (execRow st.reach (Code.rowAt c f.point f.act) m.store []) ∧
    ((∃ fn j, nodeOf f.point = some (fn, j) ∧
      frameRealizes tc v prog nodeOf pr fn j m.store (rowStoreBefore c m st f) f rest
        (m.counts f.origin).started (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true ∧
      joinsTakeUnboundStarts m f (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true) ∨
    ∃ below tail, rest = below :: tail ∧
      MemberControl.ends nodeOf f below (Code.rowAt c f.point f.act) = true)) :
    ∃ fn j, nodeOf f.point = some (fn, j) ∧ stepRealizes tc v prog nodeOf pr fn j m.store f.act
      (rowStoreBefore c m st f) (readFrames nodeOf (f :: rest)) (.ok store evs (.create k w value d n)) = true := by
  rcases h.2 with ⟨fn, j, at_, ok, _⟩ | ⟨below, _, _, ends⟩
  · rw [ran] at ok
    refine ⟨fn, j, at_, stepRealizes_of_frame ok ?_ (fun _ _ _ no => by cases no)⟩
    unfold frameRealizes frameRealizesAt at ok
    obtain ⟨_, _, ok⟩ := (Option.any_eq_true _ _).mp ok
    obtain ⟨seen, saw, _⟩ := (Option.any_eq_true _ _).mp ok
    by_cases own : f.readAct = f.act
    · exact own
    · simp [seenResult, MemberControl.read, own] at saw
  · unfold MemberControl.ends at ends
    split at ends
    · rename_i row
      rw [row] at ran
      simp [execRow] at ran
    · cases ends

theorem frameFactsB_spec {ins : Nat → Body Ty → List (Option (AState Ty))}
    (hins : ∀ fn b, prog[fn]? = some b → ins fn b = (analyzeBody tc (pr fn) b).pass.ins)
    {m : Machine P} {st : Strand P} {f : Frame P} {fn j : Nat} (point : nodeOf f.point = some (fn, j))
    (h : frameFactsB c tc prog pr nodeOf ins m st f = true) :
    rowOutsideState (nodeAt? tc prog pr fn j) (nodeAt? tc prog pr) nodeOf m.store f.readAct
        (readFrames nodeOf st.frames) (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true ∧
      rowStateFit (nodeAt? tc prog pr fn j) m.store f.readAct
        (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true ∧
      rowNamesAlike (nodeAt? tc prog pr fn j) m.store f.readAct
        (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true := by
  have hnodes : nodeAtIns tc prog pr ins = nodeAt? tc prog pr :=
    funext fun fn => funext (nodeAtIns_eq hins fn)
  unfold frameFactsB at h
  rw [point, hnodes] at h
  simpa only [Bool.and_eq_true, and_assoc] using h

/-- What `realizedAt` checked of the strand of a running frame. -/
theorem realizedAt_strand {ins : Nat → Body Ty → List (Option (AState Ty))} {env : Env} {m : Machine P}
    {s : StrandId} {st : Strand P} {f : Frame P} (h : realizedAt c tc prog pr nodeOf v ins m = true)
    (hrun : RunningFrame c env m s st f) :
    frameRealizedB c tc prog pr nodeOf v ins m st f = true ∧ frameFactsB c tc prog pr nodeOf ins m st f = true ∧
      rowHandlesHeld c m st f = true := by
  obtain ⟨_, hend, hst, hpend, hmode, rest, hframes⟩ := hrun
  have hf : m.strands.find? (·.id == s) = some st := hst
  have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hf
  unfold realizedAt at h
  have h := (Bool.and_eq_true_iff.mp h).2
  rw [hend] at h
  have hall := (Bool.or_eq_true_iff.mp h).resolve_left (by decide)
  have hs := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hall).2 st hmem)).2
  rw [hpend, hmode, hframes] at hs
  exact ⟨(Bool.and_eq_true_iff.mp hs).1, Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hs).2⟩

/-- A machine that passes `realizedAt` meets `RowsRealize` at each of its
running frames. -/
theorem realizedAt_running {ins : Nat → Body Ty → List (Option (AState Ty))}
    (hins : ∀ fn b, prog[fn]? = some b → ins fn b = (analyzeBody tc (pr fn) b).pass.ins)
    {env : Env} {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {rest : List (Frame P)}
    (h : realizedAt c tc prog pr nodeOf v ins m = true) (hrun : RunningFrame c env m s st f)
    (frames : st.frames = f :: rest) :
    PointsStay f (execRow st.reach (Code.rowAt c f.point f.act) m.store []) ∧
    ((∃ fn j, nodeOf f.point = some (fn, j) ∧
      frameRealizes tc v prog nodeOf pr fn j m.store (rowStoreBefore c m st f) f rest
        (m.counts f.origin).started (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true ∧
      joinsTakeUnboundStarts m f (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true) ∨
    ∃ below tail, rest = below :: tail ∧
      MemberControl.ends nodeOf f below (Code.rowAt c f.point f.act) = true) :=
  frameRealizedB_spec hins frames (realizedAt_strand h hrun).1

theorem realizedAt_noneTaken {ins : Nat → Body Ty → List (Option (AState Ty))} {m : Machine P}
    (h : realizedAt c tc prog pr nodeOf v ins m = true) : NoneTaken m := by
  intro x mem
  have all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  simpa using List.all_eq_true.mp all x mem

omit [PointReading P] in
/-- The host's termination keeps the members the execution began. -/
theorem terminate_members {env : Env} {x m : Machine P} (h : stepAt c env x .terminate = some m) :
    m.members = x.members := by
  simp only [stepAt] at h
  split at h
  · unfold terminateStep at h
    split at h
    · split at h
      · cases h
        rfl
      · cases h
    · cases h
  · cases h

omit [PointReading P] in
/-- The host's termination keeps whether the machine records its trace. -/
theorem terminate_record {env : Env} {x m : Machine P} (h : stepAt c env x .terminate = some m) :
    m.record = x.record := by
  simp only [stepAt] at h
  split at h
  · unfold terminateStep at h
    split at h
    · split at h
      · cases h
        rfl
      · cases h
    · cases h
  · cases h

omit [PointReading P] in
/-- The host's termination keeps the machine's objects. -/
theorem terminate_objects {env : Env} {x m : Machine P} (h : stepAt c env x .terminate = some m) :
    m.objects = x.objects := by
  simp only [stepAt] at h
  split at h
  · unfold terminateStep at h
    split at h
    · split at h
      · cases h
        rfl
      · cases h
    · cases h
  · cases h

omit [PointReading P] in
/-- A true walk under the empty environment with every order open, whose
test at each machine includes `envFree` and `statementObjectsLiveB`, gives
`StatementObjectsLive` under every environment: every machine an execution
reaches is one the walk reaches or the host's termination of one
(`reaches_empty`), which keeps the strands and the objects. -/
theorem statementObjectsLive_of_walk {node : Machine P → Bool} {carry : α → Machine P → α}
    {leaf : α → Machine P → Bool} {n : Nat} {a : α}
    (hw : walk c ({} : Env).unordered node carry leaf n a (Machine.start c) = true)
    (hfree : ∀ x, node x = true → envFree c x = true)
    (hlive : ∀ x, node x = true → statementObjectsLiveB x = true) (env : Env) :
    StatementObjectsLive c env := by
  intro m hr
  rcases reaches_empty hw hfree (reaches_unordered hr) with hm | ⟨x, hx, ht⟩
  · exact (statementObjectsLiveB_iff m).mp (hlive m (walk_reaches hw hm))
  · have hxl := (statementObjectsLiveB_iff x).mp (hlive x (walk_reaches hw hx))
    have hobj : ∀ o, m.obj? o = x.obj? o := fun o => by
      unfold Machine.obj?
      rw [terminate_objects ht]
    intro st hst o ho
    rw [(terminate_shape ht).2.2.1] at hst
    rw [hobj o]
    exact hxl st hst o ho

omit [PointReading P] in
/-- Under every environment with every order open, a machine an execution
reaches whose execution has not ended is one a true walk under the empty
environment reaches, where its test at each machine includes `envFree`
(`reaches_empty`): the host's termination of a machine ends the execution. -/
theorem walk_live_node {node : Machine P → Bool} {carry : α → Machine P → α}
    {leaf : α → Machine P → Bool} {n : Nat} {a : α}
    (hw : walk c ({} : Env).unordered node carry leaf n a (Machine.start c) = true)
    (hfree : ∀ x, node x = true → envFree c x = true) {env : Env} {m : Machine P}
    (hr : Reaches c env.unordered (Machine.start c) m) (hend : m.ended = none) : node m = true := by
  rcases reaches_empty hw hfree hr with hm | ⟨_, _, ht⟩
  · exact walk_reaches hw hm
  · have he := (terminate_shape ht).1
    rw [hend] at he
    cases he

omit [DecidableEq Ty] in
/-- A walk whose test at each machine includes `envFree` meets no step the
environment gives a value, so `HostValuesFit` holds under every
environment. -/
theorem hostValuesFit_of_walk {node : Machine P → Bool} {carry : α → Machine P → α}
    {leaf : α → Machine P → Bool} {n : Nat} {a : α}
    (hw : walk c ({} : Env).unordered node carry leaf n a (Machine.start c) = true)
    (hfree : ∀ x, node x = true → envFree c x = true) (env : Env) (val : Machine P → Frame P → Valuation) :
    HostValuesFit c env tc pr prog nodeOf val := by
  intro m s st f store evs ctl fn j b node' ⟨run, _⟩ live res _ _ _
  have quiet := readsEnv_free (hfree m (walk_live_node hw hfree (reaches_unordered run.1) run.2.1)) s
  obtain ⟨_, hend, hst, hpend, hmode, rest, hframes⟩ := run
  have no : ctl.readsEnv = false := by
    simpa [readsEnv, hend, hst, live, hmode, hpend, rowReadsEnv, hframes, res] using quiet
  cases ctl <;> first | rfl | simp [Control.readsEnv] at no

/-- A general oracle need not enumerate its answers. For each machine
passing the walk's test, supply the covering comparisons of the positive
answers at its running frames. An empty oracle has none to supply. -/
def answersGroundedAt (c : C) (tc : TypeCells Ty) (prog : OwnProgram Ty) (pr : Nat → Nat → Query Ty → Bool)
    (nodeOf : NodeMap P Ty) (v : Valuation) (m : Machine P) : Prop :=
  ∀ env s st f, RunningFrame c env m s st f → ∀ fn j, nodeOf f.point = some (fn, j) →
    ∀ p q, pr fn j (.apart p q) = true → ∃ b, prog[fn]? = some b ∧
      apartGround tc (pr fn j) b v m.store f.readAct p q = true

/-- What `noReboundHolders` gives at one node: a reference variable the
analysis holds valid on entry to it is not one its loop may rebind. -/
theorem not_rebound_of_noReboundHolders (h : noReboundHolders tc pr prog = true) {fn j : Nat}
    {b : Body Ty} {a : AState Ty} (hb : prog[fn]? = some b)
    (ha : (analyzeBody tc (pr fn) b).pass.ins[j]? = some (some a)) {g : Holder Ty}
    (hg : g ∈ a.holders) (hinv : g.invalid = none) : g.name ∉ reboundAt b j := by
  have hfn : fn < prog.length := (List.getElem?_eq_some_iff.mp hb).1
  have hj : j < (analyzeBody tc (pr fn) b).pass.ins.length := (List.getElem?_eq_some_iff.mp ha).1
  unfold noReboundHolders at h
  have h1 := List.all_eq_true.mp h fn (List.mem_range.mpr hfn)
  simp only [hb] at h1
  have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
  simp only [ha] at h2
  have h3 : (g.invalid.isSome || !(reboundAt b j).contains g.name) = true := List.all_eq_true.mp h2 g hg
  intro hmem
  simp [hinv] at h3
  exact h3 hmem

/-- A valuation that is the same at every machine carries the captured
symbols wherever no valid reference variable is one a loop may rebind. -/
theorem capturesKept_const {env : Env} (h : noReboundHolders tc pr prog = true) :
    CapturesKept c env tc pr prog nodeOf (fun _ _ => v) := by
  have key : ∀ fn j b a, prog[fn]? = some b → (analyzeBody tc (pr fn) b).pass.ins[j]? = some (some a) →
      ∀ store act rt, CapturesCarried tc (reboundAt b j) a v v store act ∧
        HeaderLayouts tc b (reboundAt b j) a v store rt act := by
    intro fn j b a hb ha store act rt
    constructor
    · intro g hg hinv
      exact ⟨fun hr _ => absurd hr (not_rebound_of_noReboundHolders h hb ha hg hinv),
        fun _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩⟩
    · intro g hg hinv hr
      exact absurd hr (not_rebound_of_noReboundHolders h hb ha hg hinv)
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact ⟨fun _ _ fn j b a _ hb ha => key fn j b a hb ha _ _ _,
    fun _ _ _ _ _ _ fn j b a _ hb ha => key fn j b a hb ha _ _ _,
    fun _ _ _ _ _ _ _ _ => rfl⟩

/-! ### The creations a path ran -/

theorem Created.next_ok {a : Created Ty} {m : Machine P} (h : (Created.next c tc prog nodeOf a m).ok = true) :
    a.ok = true ∧ beginsTyped c tc prog nodeOf (Created.next c tc prog nodeOf a m).made m = true := by
  simpa only [Created.next, Bool.and_eq_true] using h

theorem Created.next_made {a : Created Ty} {m : Machine P} {x : ObjId × Ty} (h : x ∈ a.made) :
    x ∈ (Created.next c tc prog nodeOf a m).made :=
  List.mem_append_right _ h

theorem Created.next_creation {a : Created Ty} {m : Machine P} {st : Strand P} {x : ObjId × Ty}
    (mem : st ∈ m.strands) (h : strandCreation c prog nodeOf m st = some x) :
    x ∈ (Created.next c tc prog nodeOf a m).made := by
  by_cases old : x ∈ a.made
  · exact Created.next_made old
  · refine List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨st, mem, h⟩, ?_⟩)
    simpa using old

omit [DecidableEq Ty] [PointReading P] in
theorem startCreations_mem {i : Nat} {x : StartObject} {t : Ty}
    (found : (Code.entryStart (P := P) c).objects[i]? = some x) (typed : nodeOf.object i = some t) :
    ((([], i) : ObjId), t) ∈ startCreations c nodeOf := by
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp found
  exact List.mem_filterMap.mpr ⟨i, List.mem_range.mpr lt, by simp [typed]⟩

/-- What the value carried to a machine satisfies there: it holds the
creations the machine's next steps run, and where it is still true, each
begin the machine's next steps make is at the types it holds. -/
def Created.At (c : C) (tc : TypeCells Ty) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (a : Created Ty) (m : Machine P) : Prop :=
  (∀ st ∈ m.strands, ∀ x, strandCreation c prog nodeOf m st = some x → x ∈ a.made) ∧
    (a.ok = true → beginsTyped c tc prog nodeOf a.made m = true)

theorem Created.at_next (a : Created Ty) (m : Machine P) :
    (Created.next c tc prog nodeOf a m).At c tc prog nodeOf m :=
  ⟨fun _ mem _ h => Created.next_creation mem h, fun h => (Created.next_ok h).2⟩

/-- Along a path the carried value keeps the creations it holds, is true only
where it was, and satisfies `Created.At` at each machine. -/
theorem Created.along {env : Env} {m m' : Machine P} {w : List StepSource}
    (hp : Confluence.Path (stepAt c env) m w m') :
    ∀ a : Created Ty,
      (∀ x ∈ a.made, x ∈ (carryAlong c env (Created.next c tc prog nodeOf) a m w).made) ∧
      ((carryAlong c env (Created.next c tc prog nodeOf) a m w).ok = true → a.ok = true) ∧
      (a.At c tc prog nodeOf m → (carryAlong c env (Created.next c tc prog nodeOf) a m w).At c tc prog nodeOf m') := by
  induction hp with
  | nil m => exact fun a => ⟨fun _ h => h, fun h => h, fun h => h⟩
  | cons m m₁ m' s w hs _ ih =>
    intro a
    obtain ⟨keeps, was, here⟩ := ih (Created.next c tc prog nodeOf a m₁)
    rw [carryAlong_cons hs]
    exact ⟨fun x h => keeps x (Created.next_made h), fun h => (Created.next_ok (was h)).1,
      fun _ => here (Created.at_next a m₁)⟩

omit [DecidableEq Ty] [PointReading P] in
/-- A creation that ran is one the strand's next step made at the machine
before it. -/
theorem strandCreation_of_row {m : Machine P} {st : Strand P} {f : Frame P} {rest : List (Frame P)}
    {store : Store} {es : List RowEvent} {k : ObjKind} {w : Owned → List ObjId} {d : Place} {n : P} {value : Owned}
    {fn j : Nat} {b : Body Ty} {node : Node Ty} {x : String} {src : Src Ty} {t : Ty}
    (pending : st.pending = []) (mode : st.mode = .run) (frames : st.frames = f :: rest)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store es (.create k w value d n))
    (point : nodeOf f.point = some (fn, j)) (body : prog[fn]? = some b) (atNode : b.nodes[j]? = some node)
    (share : node.evs.getLast? = some (.share x src t)) :
    strandCreation c prog nodeOf m st = some ((f.origin, (m.counts f.origin).creations), t) := by
  simp [strandCreation, nodeAtFrame, pending, mode, frames, row, point, body, atNode, share]

/-- A walk that carries the creations of its path and checks at each end that
its begins were typed gives, under every environment, that a begin is at each
type its object was created with on some path to it, or that the object had
before the entry started. The path the creation ran on is one the walk took,
so the value carried along it holds the creation; it holds the objects of the
start from the first machine on. -/
theorem begin_typed_of_walk {node : Machine P → Bool} {leaf : Created Ty → Machine P → Bool} {n : Nat}
    (hw : walk c ({} : Env).unordered node (Created.next c tc prog nodeOf) leaf n
      (Created.start c tc prog nodeOf) (Machine.start c) = true)
    (hfree : ∀ x, node x = true → envFree c x = true)
    (hok : ∀ a x, leaf a x = true → a.ok = true) {env : Env} {m : Machine P}
    (reached : Reaches c env (Machine.start c) m) (live : m.ended = none)
    {o : ObjId} {t : Ty} (created : CreatedAs c env prog nodeOf m o t) {st : Strand P} (mem : st ∈ m.strands)
    {f : Frame P} {after : Store} {os : List ObjId} (beginAt : beginCapture c m st = some (f, after, os)) (ho : o ∈ os) :
    beginAtType tc prog nodeOf (readFrames nodeOf st.frames) { f with act := f.readAct } after o t = true := by
  have start : (Created.start c tc prog nodeOf).At c tc prog nodeOf (Machine.start c : Machine P) :=
    Created.at_next _ _
  -- The value the walk carries to `m` holds the object at its type.
  obtain ⟨along, p₃, kept⟩ : ∃ w, Confluence.Path (stepAt c ({} : Env).unordered) (Machine.start c) w m ∧
      (o, t) ∈ (carryAlong c ({} : Env).unordered (Created.next c tc prog nodeOf) (Created.start c tc prog nodeOf)
        (Machine.start c) w).made := by
    rcases created with ⟨i, x, rfl, found, typed⟩ | ⟨before, next, s, z, g, store, es, k, w, value, d, p, fn, j,
      b, nd, x, src, run, row, point, body, atNode, share, rfl, stepped, onward⟩
    · have walked : Reaches c ({} : Env).unordered (Machine.start c) m := by
        rcases reaches_empty hw hfree (reaches_unordered reached) with here | ⟨_, _, ended⟩
        · exact here
        · have := (terminate_shape ended).1
          rw [live] at this
          cases this
      obtain ⟨w, path⟩ := reaches_iff_path.mp walked
      exact ⟨w, path, (Created.along (tc := tc) (nodeOf := nodeOf) (prog := prog) path _).1 _
        (Created.next_made (startCreations_mem found typed))⟩
    · obtain ⟨reach, beforeLive, found, pending, mode, rest, frames⟩ := run
      -- The path to the creation, its step and the path on are the walk's.
      have walked : Reaches c ({} : Env).unordered (Machine.start c) before := by
        rcases reaches_empty hw hfree (reaches_unordered reach) with here | ⟨_, _, ended⟩
        · exact here
        · have := (terminate_shape ended).1
          rw [beforeLive] at this
          cases this
      obtain ⟨w₁, p₁⟩ := reaches_iff_path.mp walked
      have free := hfree before (walk_reaches hw walked)
      have step : stepAt c ({} : Env).unordered before (.strand s) = some next :=
        stepBy_empty (readsEnv_free free s) (openOrdersAllowEveryStep _ _ c env before next (.strand s) stepped)
      have p₂ := Confluence.Path.append p₁ (Confluence.Path.cons _ _ _ _ _ step (Confluence.Path.nil _))
      obtain ⟨w₂, on⟩ := reaches_iff_path.mp (reaches_unordered onward)
      have p₃ : Confluence.Path (stepAt c ({} : Env).unordered) (Machine.start c)
          ((w₁ ++ [.strand s]) ++ w₂) m := by
        rcases path_empty hw hfree p₂ on with here | ⟨_, _, _, _, ended⟩
        · exact here
        · have := (terminate_shape ended).1
          rw [live] at this
          cases this
      have p₄ : Confluence.Path (stepAt c ({} : Env).unordered) before ([.strand s] ++ w₂) m := by
        rw [List.append_assoc] at p₃
        obtain ⟨y, left, right⟩ := Confluence.Path.split _ _ _ _ p₃
        rwa [path_unique p₁ left]
      rw [List.append_assoc] at p₃
      -- The value at `before` holds the creation, and the one at `m` keeps it.
      have made := ((Created.along (tc := tc) (nodeOf := nodeOf) (prog := prog) p₁ _).2.2 start).1 z
        (List.mem_of_find?_eq_some found) _
        (strandCreation_of_row pending mode frames row point body atNode share)
      have kept := (Created.along (tc := tc) (nodeOf := nodeOf) (prog := prog) p₄ _).1 _ made
      rw [← carryAlong_append p₁] at kept
      exact ⟨_, p₃, kept⟩
  -- An end the walk reaches from `m` says every begin on the way was typed.
  obtain ⟨last, further, final⟩ := walk_ends hw (reaches_iff_path.mpr ⟨_, p₃⟩)
  obtain ⟨w₃, p₅⟩ := reaches_iff_path.mp further
  have ok := hok _ _ (walk_final hw (Confluence.Path.append p₃ p₅) final)
  rw [carryAlong_append p₃] at ok
  have typed := ((Created.along (tc := tc) (nodeOf := nodeOf) (prog := prog) p₃ _).2.2 start).2
    ((Created.along (tc := tc) (nodeOf := nodeOf) (prog := prog) p₅ _).2.1 ok)
  have here := List.all_eq_true.mp typed st mem
  rw [beginAt] at here
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp here _ ho)).2 _ kept
  simpa using one

/-- Whether the values environment `env` gives the row of `st`'s running frame
are of their declared types' shapes (`controlValuesFit`). -/
def strandValuesFit (c : C) (env : Env) (tc : TypeCells Ty) (prog : OwnProgram Ty)
    (pr : Nat → Nat → Query Ty → Bool) (nodeOf : NodeMap P Ty) (v : Valuation) (m : Machine P)
    (st : Strand P) : Bool :=
  match st.pending, st.mode, st.frames with
  | [], .run, f :: _ =>
    match nodeOf f.point, execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
    | some (fn, j), .ok store _ ctl =>
      match prog[fn]? with
      | some b =>
        match b.nodes[j]? with
        | some node =>
          controlValuesFit env { tc, pr := pr fn, body := b, node := j, counted := countedAt b j } v prog node store
            m { f with act := f.readAct } ctl
        | none => true
      | none => true
    | _, _ => true
  | _, _, _ => true

omit [DecidableEq Ty] in
/-- `strandValuesFit` at every strand of each machine an execution reaches
before its end gives `HostValuesFit` under that environment. -/
theorem hostValuesFit_of_tested {env : Env}
    (tested : ∀ m : Machine P, Reaches c env (Machine.start c) m → m.ended = none → NoneTaken m →
      (m.strands.all (strandValuesFit c env tc prog pr nodeOf v m)) = true) :
    HostValuesFit c env tc pr prog nodeOf (fun _ _ => v) := by
  intro m s st f store evs ctl fn j b node ⟨run, none_⟩ _ res hp hb hn
  obtain ⟨reach, hend, hst, hpend, hmode, rest, hframes⟩ := run
  have found : m.strands.find? (·.id == s) = some st := hst
  have fits := List.all_eq_true.mp (tested m reach hend none_) st (List.mem_of_find?_eq_some found)
  unfold strandValuesFit at fits
  rw [hpend, hmode, hframes] at fits
  dsimp only at fits
  rw [hp, res] at fits
  dsimp only at fits
  rw [hb] at fits
  dsimp only at fits
  rw [hn] at fits
  exact fits

/-- A code realizes its program under an environment where its program
meets the decidable premises, its entry is node 0 of function 0 and receives
what a caller establishes, its creations carry their types' walks, its cells are lawful, no valid reference
variable is one a loop may rebind, every machine an execution reaches before
its end, up to the launch that takes its first permission, passes `realizedAt` with grounded separation answers, and the values
the environment gives fit. -/
theorem realizes_of_tested {env : Env}
    (hstatic : staticPremises tc pr prog = true) (hentry : nodeOf (Code.entry c) = some (0, 0))
    (hreceived : EntryRealized c tc prog nodeOf)
    (hcreate : CreationsWalkTheirType c env tc prog nodeOf) (hcells : LawfulCells tc)
    (hcap : noReboundHolders tc pr prog = true) {ins : Nat → Body Ty → List (Option (AState Ty))}
    (hins : ∀ fn b, prog[fn]? = some b → ins fn b = (analyzeBody tc (pr fn) b).pass.ins)
    (tested : ∀ m : Machine P, Reaches c env (Machine.start c) m → m.ended = none → NoneTaken m →
      realizedAt c tc prog pr nodeOf v ins m = true)
    (hground : ∀ m : Machine P, Reaches c env (Machine.start c) m → m.ended = none → NoneTaken m →
      answersGroundedAt c tc prog pr nodeOf v m)
    (hvalues : HostValuesFit c env tc pr prog nodeOf (fun _ _ => v)) :
    RealizesProgram c env tc pr prog nodeOf (fun _ _ => v) := by
  unfold staticPremises at hstatic
  simp only [Bool.and_eq_true] at hstatic
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := hstatic
  have plain := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (tested (Machine.start c) (.refl _) rfl (fun _ mem => nomatch mem))).1).1
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨hentry, fun a => PointReading.plain_act _ a plain⟩, ⟨hreceived, h10⟩,
    fun m _ => ⟨fun none_ s st f rest hrun frames =>
      realizedAt_running hins (tested m hrun.1 hrun.2.1 none_) hrun frames,
      fun s st f fn j hrun hp => hground m hrun.1.1 hrun.1.2.1 hrun.2 env s st f hrun.1 fn j hp⟩,
    ⟨fun m _ => hcreate m, fun m _ => hvalues m⟩, fun m m' src _ => capturesKept_const hcap m m' src, hcells⟩

/-- A code realizes its program under every environment where a walk of every
interleaving, none of whose steps reads the environment, tests what
`realizes_of_tested` asks of each machine. -/
theorem realizes_of_walk {node : Machine P → Bool} {carry : α → Machine P → α}
    {leaf : α → Machine P → Bool} {n : Nat} {a : α}
    (hstatic : staticPremises tc pr prog = true) (hentry : nodeOf (Code.entry c) = some (0, 0))
    (hreceived : EntryRealized c tc prog nodeOf)
    (hcreate : ∀ env, CreationsWalkTheirType c env tc prog nodeOf) (hcells : LawfulCells tc)
    (hcap : noReboundHolders tc pr prog = true) {ins : Nat → Body Ty → List (Option (AState Ty))}
    (hins : ∀ fn b, prog[fn]? = some b → ins fn b = (analyzeBody tc (pr fn) b).pass.ins)
    (hw : walk c ({} : Env).unordered node carry leaf n a (Machine.start c) = true)
    (hnode : ∀ x, node x = true →
      envFree c x = true ∧ x.record = true ∧ realizedAt c tc prog pr nodeOf v ins x = true)
    (hground : ∀ x, node x = true → answersGroundedAt c tc prog pr nodeOf v x)
    (env : Env) : RealizesProgram c env tc pr prog nodeOf (fun _ _ => v) :=
  have at_ : ∀ m : Machine P, Reaches c env (Machine.start c) m → m.ended = none → node m = true :=
    fun _ reach live => walk_live_node hw (fun x h => (hnode x h).1) (reaches_unordered reach) live
  realizes_of_tested hstatic hentry hreceived (hcreate env) hcells hcap hins
    (fun m reach live _ => (hnode m (at_ m reach live)).2.2) (fun m reach live _ => hground m (at_ m reach live))
    (hostValuesFit_of_walk hw (fun x h => (hnode x h).1) env _)

/-- The same of one environment, whose steps the walk takes itself, the
host's production of an outcome among them: the steps may read the
environment, and the walk tests that what they read fits
(`strandValuesFit`). -/
theorem realizes_of_walk_under {env : Env} {node : Machine P → Bool} {carry : α → Machine P → α}
    {leaf : α → Machine P → Bool} {n : Nat} {a : α}
    (hstatic : staticPremises tc pr prog = true) (hentry : nodeOf (Code.entry c) = some (0, 0))
    (hreceived : EntryRealized c tc prog nodeOf)
    (hcreate : CreationsWalkTheirType c env tc prog nodeOf) (hcells : LawfulCells tc)
    (hcap : noReboundHolders tc pr prog = true) {ins : Nat → Body Ty → List (Option (AState Ty))}
    (hins : ∀ fn b, prog[fn]? = some b → ins fn b = (analyzeBody tc (pr fn) b).pass.ins)
    (hw : walk c env node carry leaf n a (Machine.start c) = true)
    (hnode : ∀ x, node x = true → realizedAt c tc prog pr nodeOf v ins x = true ∧
      (x.strands.all (strandValuesFit c env tc prog pr nodeOf v x)) = true)
    (hground : ∀ x, node x = true → answersGroundedAt c tc prog pr nodeOf v x) :
    RealizesProgram c env tc pr prog nodeOf (fun _ _ => v) :=
  realizes_of_tested hstatic hentry hreceived hcreate hcells hcap hins
    (fun m reach _ _ => (hnode m (walk_reaches hw reach)).1) (fun m reach _ _ => hground m (walk_reaches hw reach))
    (hostValuesFit_of_tested fun m reach _ _ => (hnode m (walk_reaches hw reach)).2)

omit [PointReading P] [DecidableEq Ty] in
/-- A table without frozen handle types cannot give a frozen root a type,
even at a store between two accesses. -/
theorem FrozenContentsFit.of_no_handles {env : Env} {m : Machine P}
    (none_ : ∀ t, tc.frozenType t = none) : FrozenContentsFit c env tc prog nodeOf m := by
  have fit : ∀ (rt : Root → Option Ty) (s : Store), FrozenFits tc rt s := by
    intro rt s hs o T found
    exfalso
    refine RowEdit.reachTy_induction (fun _ _ => False) ?_ (fun _ _ h => h.elim) found
    intro _ _ _ t _ _ _ object
    rw [none_ t] at object
    cases object
  exact ⟨fun _ _ _ => fit _ _, fun _ _ _ _ _ _ _ => fit _ _⟩

omit [PointReading P] [DecidableEq Ty] in
/-- A host termination leaves each strand and its store unchanged. No frame
can run after it, so only the types of the stored frozen values are needed. -/
theorem frozen_of_walk {node : Machine P → Bool} {carry : α → Machine P → α}
    {leaf : α → Machine P → Bool} {n : Nat} {a : α} {env : Env} {m : Machine P}
    (hw : walk c ({} : Env).unordered node carry leaf n a (Machine.start c) = true)
    (hfree : ∀ x, node x = true → envFree c x = true)
    (fit : ∀ x, node x = true → FrozenContentsFit c env tc prog nodeOf x)
    (reach : Reaches c env (Machine.start c) m) : FrozenContentsFit c env tc prog nodeOf m := by
  rcases reaches_empty hw hfree (reaches_unordered reach) with here | ⟨x, before, stop⟩
  · exact fit m (walk_reaches hw here)
  obtain ⟨ended, _, strands, store, _⟩ := terminate_shape stop
  constructor
  · intro s st h
    unfold Machine.strand? at h
    rw [strands] at h
    rw [store]
    exact (fit x (walk_reaches hw before)).1 s st h
  · intro _ _ _ run
    rw [run.2.1] at ended
    cases ended

omit [DecidableEq Ty] in
/-- Where no type is a one-word cell's handle type, no handle names a cell. -/
theorem wordsThere_of_wordless (wordless : ∀ t, tc.namesWord t = false) (m : Machine P) :
    WordsThere tc prog nodeOf m := by
  intro _ _ _ _ _ t _ _ names
  rw [wordless t] at names
  cases names

/-- A walk of every interleaving that carries the creations of its path gives
the facts of `MachineFacts` at every machine an execution reaches, where it
checks at each machine the frozen contents, the running frames and that the objects atomic
statements hold or have begun on live, and at each end that every begin on
the path was at its object's creation type, where the test at each machine
gives too that the word of each cell a stored handle names is there
(`WordsThere`). -/
theorem machineFacts_of_walk {node : Machine P → Bool} {leaf : Created Ty → Machine P → Bool} {n : Nat}
    {ins : Nat → Body Ty → List (Option (AState Ty))}
    (hins : ∀ fn b, prog[fn]? = some b → ins fn b = (analyzeBody tc (pr fn) b).pass.ins)
    (hw : walk c ({} : Env).unordered node (Created.next c tc prog nodeOf) leaf n
      (Created.start c tc prog nodeOf) (Machine.start c) = true)
    (hnode : ∀ x, node x = true →
      envFree c x = true ∧ x.record = true ∧ realizedAt c tc prog pr nodeOf v ins x = true)
    (hlive : ∀ x, node x = true → statementObjectsLiveB x = true)
    (hok : ∀ a x, leaf a x = true → a.ok = true)
    (words : ∀ (env : Env) (x : Machine P), node x = true → Reaches c env (Machine.start c) x →
      WordsThere tc prog nodeOf x) {env : Env} {m : Machine P}
    (fit : ∀ x, node x = true → FrozenContentsFit c env tc prog nodeOf x)
    (reach : Reaches c env (Machine.start c) m) : MachineFacts c env tc pr prog nodeOf m := by
  have hfree : ∀ x, node x = true → envFree c x = true := fun x h => (hnode x h).1
  have hnode' : m.ended = none → node m = true := walk_live_node hw hfree (reaches_unordered reach)
  have rows : ∀ (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat), RunningFrame c env m s st f →
      nodeOf f.point = some (fn, j) →
      rowOutsideState (nodeAt? tc prog pr fn j) (nodeAt? tc prog pr) nodeOf m.store f.readAct
          (readFrames nodeOf st.frames) (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true ∧
        rowStateFit (nodeAt? tc prog pr fn j) m.store f.readAct
          (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true ∧
        rowNamesAlike (nodeAt? tc prog pr fn j) m.store f.readAct
          (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true := by
    intro s st f fn j run point
    have here := walk_live_node hw hfree (reaches_unordered reach) run.2.1
    exact frameFactsB_spec hins point (realizedAt_strand (hnode m here).2.2 run).2.1
  have states : m.ended = none → ∀ st ∈ m.strands, strandStatesB c tc prog nodeOf m st = true := by
    intro live st mem
    have checked := (hnode m (walk_live_node hw hfree (reaches_unordered reach) live)).2.2
    unfold realizedAt at checked
    have checked := (Bool.and_eq_true_iff.mp checked).2
    rw [live] at checked
    have hall := (Bool.or_eq_true_iff.mp checked).resolve_left (by decide)
    exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hall).2 st mem)).1
  refine ⟨statementObjectsLive_of_walk hw hfree hlive env m reach,
    fun s st f fn j run point => (rows s st f fn j run point).1,
    ⟨⟨fun live st mem => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (states live st mem)).1).1,
      fun s st f fn j run point => (rows s st f fn j run point).2.1,
      fun live st mem => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (states live st mem)).1).2⟩,
      fun live st mem f after os beginAt o ho =>
        ⟨?_, fun t ht => begin_typed_of_walk hw hfree hok reach live ht mem beginAt ho⟩⟩,
    frozen_of_walk hw hfree fit reach, fun live => ?_, fun s st f run =>
      (realizedAt_strand (hnode m (walk_live_node hw hfree (reaches_unordered reach) run.2.1)).2.2 run).2.2,
    fun live => words env m (hnode' live) reach live,
    fun s st f fn j run point => (rows s st f fn j run point).2.2⟩
  rotate_left
  · have checked := (hnode m (walk_live_node hw hfree (reaches_unordered reach) live)).2.2
    unfold realizedAt at checked
    rw [live] at checked
    exact handlesLiveB_iff.mp
      (Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).2).resolve_left (by decide))).1
  have capture := (Bool.and_eq_true_iff.mp (states live st mem)).2
  rw [beginAt] at capture
  exact List.all_eq_true.mp capture o ho

/-- With a test at each end of the walk that the trace has no race by
`racesE`, one at each machine that the objects atomic statements hold or have
begun on live, one at each end that every begin on the path was at its
object's creation type, a derivation that answers nothing and the named constants held
at the start and one at each machine that the word of each cell a stored handle
names is there, every machine an execution reaches meets `RunPremises`. -/
theorem runPremises_of_walk {node : Machine P → Bool} {leaf : Created Ty → Machine P → Bool} {n : Nat}
    (hreal : ∀ env, RealizesProgram c env tc pr prog nodeOf (fun _ _ => v))
    {ins : Nat → Body Ty → List (Option (AState Ty))}
    (hins : ∀ fn b, prog[fn]? = some b → ins fn b = (analyzeBody tc (pr fn) b).pass.ins)
    (hw : walk c ({} : Env).unordered node (Created.next c tc prog nodeOf) leaf n
      (Created.start c tc prog nodeOf) (Machine.start c) = true)
    (hnode : ∀ x, node x = true →
      envFree c x = true ∧ x.record = true ∧ realizedAt c tc prog pr nodeOf v ins x = true)
    (hlive : ∀ x, node x = true → statementObjectsLiveB x = true)
    (hok : ∀ a x, leaf a x = true → a.ok = true)
    (hleaf : ∀ b x, leaf b x = true → racesE x.trace.toList = false)
    (hpr : ∀ fn j q, pr fn j q = false)
    (hconst : constantsHeld tc prog (Machine.start c).store = true)
    (fit : ∀ env x, node x = true → FrozenContentsFit c env tc prog nodeOf x)
    (words : ∀ (env : Env) (x : Machine P), node x = true → Reaches c env (Machine.start c) x →
      WordsThere tc prog nodeOf x)
    (env : Env) (m : Machine P) (hr : Reaches c env (Machine.start c) m) :
    RunPremises c env tc pr prog nodeOf (fun _ _ => v) m := by
  have hfree : ∀ x, node x = true → envFree c x = true := fun x h => (hnode x h).1
  -- A machine the walk reaches has no race: an end the walk reaches from it
  -- has none, and its trace extends the machine's.
  have walked : ∀ x, Reaches c ({} : Env).unordered (Machine.start c) x → ¬ Race x.trace := by
    intro x hx hrace
    obtain ⟨n', hxn, hfn⟩ := walk_ends hw hx
    obtain ⟨u, hu⟩ := reaches_iff_path.mp hx
    obtain ⟨w, hv⟩ := reaches_iff_path.mp hxn
    have hl := walk_final hw (Confluence.Path.append hu hv) hfn
    have hclean := hleaf _ _ hl
    have hn : Race n'.trace := race_of_prefix hrace (prefix_of_reaches hx hxn)
    have := racesE_of_races hn
    rw [hclean] at this
    cases this
  have none_ : NoneTaken m := by
    rcases reaches_empty hw hfree (reaches_unordered hr) with hm | ⟨x, hx, ht⟩
    · exact realizedAt_noneTaken (hnode m (walk_reaches hw hm)).2.2
    · have before := realizedAt_noneTaken (hnode x (walk_reaches hw hx)).2.2
      intro y mem
      rw [terminate_members ht] at mem
      exact before y mem
  refine ⟨(hreal env).mono (fun _ _ => trivial) (fun _ _ _ _ => trivial), ?_, ⟨hr, none_⟩, ?_, ?_, hconst,
    fun _ start _ => machineFacts_of_walk hins hw hnode hlive hok words (fit env) start⟩
  · intro _ _ _ _ _ _ fn j _ _ _ _ q hq
    rw [hpr fn j q] at hq
    cases hq
  · rcases reaches_empty hw hfree (reaches_unordered hr) with hm | ⟨x, hx, ht⟩
    · exact (hnode m (walk_reaches hw hm)).2.1
    · rw [terminate_record ht]
      exact (hnode x (walk_reaches hw hx)).2.1
  · intro hrace
    rcases reaches_empty hw hfree (reaches_unordered hr) with hm | ⟨x, hx, ht⟩
    · exact walked m hm hrace
    · obtain ⟨_, _, _, _, _, hv⟩ := terminate_shape ht
      rcases hv with hv | hv
      · rw [hv] at hrace
        exact walked x hx (race_of_push hrace fun _ h => by cases h)
      · rw [hv] at hrace
        exact walked x hx hrace

end Kernel
