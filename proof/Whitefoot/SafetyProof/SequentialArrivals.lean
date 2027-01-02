module

public import Whitefoot.OwnProofs.Arrivals
public import Whitefoot.SafetyProof.PrefixInduction

/-!
# Arrivals after a launch that runs in order

The machine's own run has no node for a member's frame, which refers to the
bindings of the activation that launched it, so the arrival of
`OwnProofs/Arrivals.lean` speaks of that run only up to a launch. Chapter 7
reads the members of a launch that runs in order [PAR-1] as statements of the
activation that launched them. In that reading one step of the machine can be
several steps, some of them shifts of the launcher's frame at which no row runs.

`Reading` is the shape of such a reading, `Reading.Lawful` what is owed of it
for one execution, and `Reading.Known` what is owed of one of its steps. The
proofs here compose them. The frames agree in the launcher's activation and the
handles are counted at every machine of the reading (`segment`), and the count
goes back to the machine the execution reaches (`Stands.step`). `counts` then
gives the counts at a machine and at its strict predecessors, which the proof
that no step races reads.

A `Reading` exists only of an execution that took no permission
(`Lawful.inOrder`): the machine a taken launch leads to has none. The machines
inside a segment are none of the execution's, so a shift is never read as a
step of the machine.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L4's relation and part L1's machine.
-/

@[expose] public section


namespace Kernel.SequentialArrivals

open CountSteps

/-- Machines joined by steps `goes`. -/
inductive Chain {P : Type} (goes : Machine P → StepSource → Machine P → Prop) :
    Machine P → Machine P → Prop where
  | refl (a : Machine P) : Chain goes a a
  | step (a b d : Machine P) (src : StepSource) : goes a src b → Chain goes b d → Chain goes a d

namespace Chain

variable {P : Type} {goes : Machine P → StepSource → Machine P → Prop} {a b d : Machine P}

theorem trans (first : Chain goes a b) (then_ : Chain goes b d) : Chain goes a d := by
  induction first with
  | refl => exact then_
  | step a b e src one _ ih => exact .step a b d src one (ih then_)

theorem tail {src : StepSource} (path : Chain goes a b) (last : goes b src d) : Chain goes a d :=
  path.trans (.step b d d src last (.refl d))

end Chain

/-- What the count of handles reads of a machine is the same in `a` as in `m`,
whose strands `strand` maps to those of `a`. -/
structure Reads {P Q : Type} (strand : Strand P → Strand Q) (m : Machine P) (a : Machine Q) : Prop where
  handles : ∀ o, (storeHandles a.store).count o = (storeHandles m.store).count o
  objects : a.objects = m.objects
  ended : a.ended = m.ended
  byHost : a.endedByHost = m.endedByHost
  strands : a.strands = m.strands.map strand
  id : ∀ st, (strand st).id = st.id
  result : ∀ st, (strand st).result = st.result
  holding : ∀ st, (strand st).holding = st.holding
  begun : ∀ st o, (strand st).mode.begun o = st.mode.begun o
  joins : ∀ i, a.joinsLater i = m.joinsLater i

theorem Reads.counted {P Q : Type} {strand : Strand P → Strand Q} {m : Machine P} {a : Machine Q}
    (same : Reads strand m a) (h : HandlesCountedIn a) : HandlesCountedIn m := by
  intro o ob found live
  have there : a.obj? o = some ob := by
    unfold Machine.obj? at found ⊢
    rw [same.objects]
    exact found
  have results : ((a.strands.filter fun st => a.joinsLater st.id).flatMap fun st =>
        st.result.toList.flatMap Held.handleList) =
      (m.strands.filter fun st => m.joinsLater st.id).flatMap fun st =>
        st.result.toList.flatMap Held.handleList := by
    have joined : ((fun st : Strand Q => a.joinsLater st.id) ∘ strand) = fun st => m.joinsLater st.id := by
      funext st
      rw [Function.comp_apply, same.id, same.joins]
    rw [same.strands, List.filter_map, List.flatMap_map, joined]
    simp only [same.result]
  have holds : (a.strands.filter fun st => st.holding.contains o || st.mode.begun o).length =
      (m.strands.filter fun st => st.holding.contains o || st.mode.begun o).length := by
    have held : ((fun st : Strand Q => st.holding.contains o || st.mode.begun o) ∘ strand) =
        fun st => st.holding.contains o || st.mode.begun o := by
      funext st
      rw [Function.comp_apply, same.holding, same.begun]
    rw [same.strands, List.filter_map, List.length_map, held]
  have whole : handlesHeld a o = handlesHeld m o := by
    unfold handlesHeld
    have counts := same.handles o
    unfold storeHandles at counts
    rw [results, holds, counts, same.ended, same.byHost]
  exact (h o ob there live).trans whole

variable {C P D Q Ty : Type} [Code C P] [Code D Q] [DecidableEq Ty] {R : Realized C P Ty} {S : SeqRun D Q Ty}

/-- What holds at each machine of the reading: its frames agree with the
analysis and share their targets, the objects its statements hold live, and
its handles are counted. -/
structure Facts (S : SeqRun D Q Ty) (a : Machine Q) : Prop where
  agree : S.AllAgree a
  share : S.AllShare a
  live : a.statementsLive
  balance : Balance S a none

/-- The checks of the entry give it at the start. -/
theorem Facts.initial (checks : S.EntryChecks) (cells : LawfulCells S.tc) (root : S.order.home [] = []) :
    Facts S (Machine.start S.code) :=
  ⟨checks.agrees, checks.shares, HeldLive.All.initial S.code,
    .inl (CountSteps.initial checks cells root fun _ eq => nomatch eq)⟩

/-- A reading of the runs of `R` as runs of `S`: the machine it has for each of
the execution, what it makes of a strand, its steps, and which steps of the
machine the execution takes. -/
structure Reading (R : Realized C P Ty) (S : SeqRun D Q Ty) where
  view : Machine P → Machine Q
  strand : Strand P → Strand Q
  Taken : Machine P → StepSource → Machine P → Prop
  Goes : Machine Q → StepSource → Machine Q → Prop
  /-- A step at which no row runs: the frame goes on in the node it is at. -/
  Shift : Machine Q → StrandId → Machine Q → Prop
  /-- The evidence of the rows that run at a machine. -/
  Row : Machine Q → Prop
  /-- What a step carries to where it leads: the captured values, and a node at
  each entry. -/
  Carried : Machine Q → StepSource → Machine Q → Prop

namespace Reading

/-- What is owed of one step of the reading. Only a step of the machine reads
a row. -/
def Known (V : Reading R S) (a : Machine Q) (src : StepSource) (b : Machine Q) : Prop :=
  (stepAt S.code S.env a src = some b → V.Row a) ∧ V.Carried a src b

/-- What holds at a machine of the reading and held at every one before it, as
`SeqRun.AgreedRun` says of the machine's own steps. -/
inductive Kept (V : Reading R S) : Machine Q → Prop
  | start : Facts S (Machine.start S.code) → Kept V (Machine.start S.code)
  | step {a b : Machine Q} (src : StepSource) : Kept V a → V.Goes a src b → V.Known a src b → Facts S b →
      S.OpenFit b ∧ S.CallerFit b → Kept V b

omit [Code C P] in
theorem Kept.facts {V : Reading R S} {a : Machine Q} (h : V.Kept a) : Facts S a := by
  cases h <;> assumption

/-- Only the step laws remain when projection, entry, and the chain
are fixed by the original prefix. -/
structure StepLaws (V : Reading R S) (last : Machine P) : Prop where
  real : ∀ {m src m'}, V.Taken m src m' → stepAt R.code R.env m src = some m'
  kinds : ∀ {a src b}, V.Goes a src b →
    stepAt S.code S.env a src = some b ∨ ∃ s, src = .strand s ∧ V.Shift a s b
  /-- A step of the machine is a segment of the reading. -/
  simulate : ∀ {m src m'}, Chain V.Taken (Machine.start R.code) m → V.Taken m src m' → Chain V.Taken m' last →
    Chain V.Goes (V.view m) (V.view m')
  ran : ∀ {a src b}, V.Kept a → V.Goes a src b → V.Known a src b → stepAt S.code S.env a src = some b →
    Facts S b ∧ S.OpenFit b ∧ S.CallerFit b
  shifted : ∀ {a s b}, V.Kept a → V.Goes a (.strand s) b → V.Known a (.strand s) b → V.Shift a s b →
    Facts S b ∧ S.OpenFit b ∧ S.CallerFit b

/-- What a reading of an execution that ends at `last` owes. The two laws of
one step are given what holds before it and conclude what holds after. -/
structure Lawful (V : Reading R S) (last : Machine P) : Prop extends StepLaws V last where
  inOrder : NoneTaken last
  /-- The root strand runs its own activations in the reading too. -/
  root : S.order.home [] = []
  history : Chain V.Taken (Machine.start R.code) last
  start : V.view (Machine.start R.code) = Machine.start S.code
  reads : ∀ m, Reads V.strand m (V.view m)

variable {V : Reading R S} {last m m' : Machine P}

/-- A segment keeps what holds, through its shifts too. -/
theorem Lawful.segment (law : V.Lawful last) {a b : Machine Q} (path : Chain V.Goes a b) (here : V.Kept a)
    (known : ∀ {u src v}, Chain V.Goes a u → V.Goes u src v → Chain V.Goes v b → V.Known u src v) :
    V.Kept b := by
  induction path with
  | refl => exact here
  | step a b d src first rest ih =>
    have now := known (.refl a) first rest
    have next : Facts S b ∧ S.OpenFit b ∧ S.CallerFit b := by
      rcases law.kinds first with ran | ⟨s, eq, moved⟩
      · exact law.ran here first now ran
      · subst eq
        exact law.shifted here first now moved
    exact ih (.step src here first now next.1 next.2) fun before goes after =>
      known (.step a b _ src first before) goes after

/-- The rest of the execution is a chain of segments. -/
theorem Lawful.segments (law : V.Lawful last) (path : Chain V.Taken m m')
    (before : Chain V.Taken (Machine.start R.code) m) (after : Chain V.Taken m' last) :
    Chain V.Goes (V.view m) (V.view m') := by
  induction path with
  | refl => exact .refl _
  | step a b d src first rest ih =>
    exact (law.simulate before first (rest.trans after)).trans (ih (before.tail first) after)

/-- What is owed of each step of the reading on the way to `last`. -/
def KnownTo (V : Reading R S) (last : Machine P) : Prop :=
  ∀ {a src b}, Chain V.Goes (V.view (Machine.start R.code)) a → V.Goes a src b → Chain V.Goes b (V.view last) →
    V.Known a src b

/-- What is known on reaching machine `m` of the execution: the reading keeps
its frames and its count there, and the machine itself what is said of its
objects. -/
structure Stands (V : Reading R S) (m : Machine P) : Prop where
  path : Chain V.Taken (Machine.start R.code) m
  read : Chain V.Goes (V.view (Machine.start R.code)) (V.view m)
  kept : V.Kept (V.view m)
  inv : OtherStep.Inv m
  live : m.statementsLive

/-- The count of the reading is the machine's. -/
theorem Stands.counted (h : V.Stands m) (law : V.Lawful last) : HandlesCountedIn m :=
  (law.reads m).counted (h.kept.facts.balance.elim StrandCount.Count.counted fun done => done.2.1)

theorem Stands.initial (law : V.Lawful last) (checks : S.EntryChecks) (cells : LawfulCells S.tc) :
    V.Stands (Machine.start R.code) :=
  ⟨.refl _, .refl _, by rw [law.start]; exact .start (.initial checks cells law.root), OtherStep.Inv.start R.code,
    HeldLive.All.initial R.code⟩

/-- One step of the execution, a launch that runs in order included. The count
where it starts keeps alive the objects where it leads. -/
theorem Stands.step (h : V.Stands m) (law : V.Lawful last) (known : V.KnownTo last) {src : StepSource}
    (taken : V.Taken m src m') (after : Chain V.Taken m' last) : V.Stands m' :=
  have path := h.path.tail taken
  have segment := law.simulate h.path taken after
  have rest := law.segments after path (.refl last)
  ⟨path, h.read.trans segment,
    law.segment segment h.kept fun before goes then_ => known (h.read.trans before) goes (then_.trans rest),
    (OtherStep.Inv.step h.inv (law.real taken)).next, HeldLive.All.step h.live h.inv (h.counted law) (law.real taken)⟩

theorem Stands.along (law : V.Lawful last) (known : V.KnownTo last) (path : Chain V.Taken m m') :
    V.Stands m → Chain V.Taken m' last → V.Stands m' := by
  induction path with
  | refl => exact fun h _ => h
  | step a b d src first rest ih => exact fun h after => ih (h.step law known first (rest.trans after)) after

end Reading

/-- The execution that ends at `m` has a reading in the code `D`, with what is
owed of it. -/
def Supplied (D Q : Type) [Code D Q] (R : Realized C P Ty) (m : Machine P) : Prop :=
  ∃ (S : SeqRun D Q Ty) (V : Reading R S), V.Lawful m ∧ S.EntryChecks ∧ LawfulCells S.tc ∧ V.KnownTo m

theorem Supplied.counted {m : Machine P} (h : Supplied D Q R m) : HandlesCountedIn m := by
  obtain ⟨_, _, law, checks, cells, known⟩ := h
  exact (Reading.Stands.along law known law.history (.initial law checks cells) (.refl m)).counted law

/-- The handles are counted at a machine and at each of its strict
predecessors, on every path to it, from the readings of the executions that end
there. Each has a reading of its own, since the steps of a reading are numbered
for the execution it reads. No machine after `m` and no row that runs at `m`
next is asked for. -/
theorem counts {m : Machine P} (past : PrefixInduction.Before R.code R.env (Supplied D Q R) m) (here : Supplied D Q R m) :
    PrefixInduction.Before R.code R.env HandlesCountedIn m ∧ HandlesCountedIn m :=
  ⟨fun u v src start step rest => (past u v src start step rest).counted, here.counted⟩

end Kernel.SequentialArrivals
