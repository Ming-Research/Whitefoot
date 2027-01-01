import Fixtures.KernelRfl
import Whitefoot.FrozenField
import Whitefoot.ReadProgram.RowInputs
import Fixtures.RowPlaces
import Whitefoot.OwnProofs.RowPart
import Whitefoot.FrozenBorrow
import Whitefoot.PremiseFormsProof

/-! # Frozen operand and retention contrasts (#2287) -/

namespace RowPlaces.Frozen

open Kernel Kernel.FrozenBorrow OwnFixture.EntryStartTesting
open Kernel.RowPlaces (Uses)

def zero : ObjId := ([], 0)
def callerLink (name : String) : Link := ⟨.binding ([], 0) name, zero⟩
def lent : Loan := ⟨[callerLink "k"], frozenValue, .ref frozenValue, initial.store, 0, none, 0, []⟩

theorem entryLoan : Entry body loan "r" lent zero := by
  refine ⟨⟨"u64", List.mem_cons_self⟩, List.mem_cons_self, by decide +kernel, rfl, rfl, rfl,
    .caller (v := .handle zero) List.mem_cons_self rfl ?_, ?_, .inl List.mem_cons_self, rfl,
      ⟨rfl, rfl⟩, by intro d hd; cases hd⟩
  · intro w hw
    cases hw
  · intro l hl
    obtain rfl := List.mem_singleton.mp hl
    rfl

def context : Context SourcePt :=
  ⟨initial, strand, frame, Code.rowAt program frame.point frame.act⟩

def reference : Read := ⟨[], initial.store, param.place, param, lent.value⟩
def useValue : Read := ⟨[.access param none], initial.store, frozenValue, value, .owned (OwnFixture.u 5)⟩

theorem entryChecked : Checked context ⟨useValue, .borrowed reference lent 1⟩ zero := by
  have first : Occurs context reference := ⟨⟨_, .entry⟩, rfl, by decide +kernel, rfl⟩
  refine ⟨⟨⟨_, .step .entry (.read (a := param) (v := lent.value) rfl first.defined first.returns)⟩,
    rfl, by decide +kernel, rfl⟩,
    .borrowed first ⟨[], rfl⟩ entryLoan.formation ?_ entryLoan.lookup ?_ ?_
      (Protected.single ⟨rfl, rfl⟩ rfl rfl) rfl⟩
  · exact ⟨⟨"r", rfl⟩, rfl, ⟨[frozenValue], rfl, by decide +kernel⟩, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  · refine ⟨Nat.zero_le _, ?_, entryLoan.lookup⟩
    intro l hl e he
    obtain rfl := List.mem_singleton.mp hl
    change e ∈ [⟨[], .create zero, [], false⟩, ⟨[], .refBind param.place.root [frozenValue] lent.value.support, [], false⟩,
      ⟨[], .refBind (.binding loan.act (entryName "r")) [frozenValue] lent.value.support, [], false⟩,
      ⟨[], .access param, [], false⟩] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> rfl
  · intro l hl ob get
    obtain rfl := List.mem_singleton.mp hl
    change some ({ kind := .frozen, handles := 1 } : Obj) = some ob at get
    cases get
    rfl

theorem entryLive : Kernel.RowPlaces.Live initial [param] frozenValue :=
  entryChecked.live ⟨storedHandlesLive_of_storedHandlesLiveB (by decide +kernel),
    handlesCounted_of_handlesCountedAt (by decide +kernel)⟩

/-! ## Two possible formations from one entry store -/

def two : EntryStart :=
  { loan with caller := [("f", .handle zero), ("g", .handle zero)]
              objects := [⟨.frozen, 2, OwnFixture.u 5, fun _ => []⟩] }

def viaCaller (x : String) : Loan :=
  { lent with links := [callerLink x], formed := { roots := two.roots, acts := two.acts } }

theorem twoEntries : Entry body two "r" (viaCaller "f") zero ∧
    Entry body two "r" (viaCaller "g") zero := by
  constructor
  all_goals
    refine ⟨⟨"u64", List.mem_cons_self⟩, List.mem_cons_self, by decide +kernel, rfl, rfl, rfl,
      .caller (v := .handle zero) (by decide +kernel) rfl ?_, ?_, .inl List.mem_cons_self, rfl,
      ⟨rfl, rfl⟩, by intro d hd; cases hd⟩
    · intro w hw
      cases hw
    · intro l hl
      obtain rfl := List.mem_singleton.mp hl
      rfl

def event (a : Access) : Event := ⟨[], .access a, [], false⟩
def take (x : String) : Event := event ⟨.consume, (callerLink x).place, false, false, []⟩
def replace (x : String) : Event := event ⟨.write, (callerLink x).place, false, false, []⟩

theorem intactOne (l : Link) (e : Event) : Intact [l] [e] ↔ l.survives e = true := by
  simp [Intact]

theorem distinctHolders :
    ¬ Intact (viaCaller "f").links [take "f"] ∧ Intact (viaCaller "g").links [take "f"] ∧
    Intact (viaCaller "f").links [take "g"] ∧ ¬ Intact (viaCaller "g").links [take "g"] ∧
    HandleKept two [(callerLink "f").place] zero := by
  refine ⟨fun h => Bool.false_ne_true ((intactOne _ _).mp h), (intactOne _ _).mpr rfl,
    (intactOne _ _).mpr rfl, fun h => Bool.false_ne_true ((intactOne _ _).mp h),
    .caller (x := "g") (path := []) (v := .handle zero) (by decide +kernel) rfl ?_⟩
  intro w hw
  obtain rfl := List.mem_singleton.mp hw
  rfl

/-- Release either occurrence from the same entry store. In both
machines the object still has one counted handle. -/
def pairStart : Machine Nat := Machine.startAt 0 [] two

def removes (x : String) := Kernel.release Owned.handles pairStart [] (callerLink x).place

def afterF := ((removes "f").toOption.get (by decide +kernel)).1
def afterG := ((removes "g").toOption.get (by decide +kernel)).1

theorem eitherRelease :
    removes "f" = .ok (afterF, []) ∧ removes "g" = .ok (afterG, []) ∧
    Resources afterF ∧ Resources afterG ∧
    ¬ Retained (viaCaller "f") afterF.store afterF.trace ∧
    Retained (viaCaller "g") afterF.store afterF.trace ∧
    Retained (viaCaller "f") afterG.store afterG.trace ∧
    ¬ Retained (viaCaller "g") afterG.store afterG.trace := by
  refine ⟨rfl, rfl, ⟨storedHandlesLive_of_storedHandlesLiveB (by decide +kernel),
    handlesCounted_of_handlesCountedAt (by decide +kernel)⟩,
    ⟨storedHandlesLive_of_storedHandlesLiveB (by decide +kernel),
    handlesCounted_of_handlesCountedAt (by decide +kernel)⟩,
    fun h => ?_, ⟨Nat.zero_le _, ?_, ?_⟩, ⟨Nat.zero_le _, ?_, ?_⟩, fun h => ?_⟩
  · have bad : (none : Option Held) = some (.owned (.handle zero)) :=
      h.lookup (callerLink "f") List.mem_cons_self
    cases bad
  · intro l hl
    obtain rfl := List.mem_singleton.mp hl
    exact List.all_eq_true.mp (by decide +kernel)
  · intro l hl
    obtain rfl := List.mem_singleton.mp hl
    rfl
  · intro l hl
    obtain rfl := List.mem_singleton.mp hl
    exact List.all_eq_true.mp (by decide +kernel)
  · intro l hl
    obtain rfl := List.mem_singleton.mp hl
    rfl
  · have bad : (none : Option Held) = some (.owned (.handle zero)) :=
      h.lookup (callerLink "g") List.mem_cons_self
    cases bad

theorem noRestoration :
    ¬ Intact (viaCaller "f").links [replace "f"] ∧
    ¬ Retained (viaCaller "f") (viaCaller "f").formed #[take "f", replace "f"] := by
  exact ⟨fun h => Bool.false_ne_true ((intactOne _ _).mp h),
    fun h => Bool.false_ne_true (h.continuous (callerLink "f") List.mem_cons_self
      (take "f") List.mem_cons_self)⟩

/- A local machine contrast. Both operands have the same read instructions
after resolution. The first result supplies only the direct operand. -/
def probeFrame : Frame Nat := { point := 0, act := loan.act, origin := [] }
def g : Access := { kind := .read, place := .binding loan.act "g" }
def probeStore : Store :=
  { acts := loan.acts, roots := [(g.place.root, .owned (.handle zero)),
      (param.place.root, lent.value), (frozenValue.root, .owned (OwnFixture.u 5))] }

inductive Operand where
  | byHandle
  | byRef

def resolved (op : Operand) (handle ref : Held) : Row Nat :=
  match op, handle, ref with
  | .byHandle, .owned (.handle i), _ => .read ⟨.frozen i, []⟩ fun _ => .finish (.goto 1)
  | .byRef, _, .ref p _ => .read p fun _ => .finish (.goto 1)
  | _, _, _ => .outside "wrong operand"

def probeFor (op : Operand) : Context Nat :=
  ⟨{ store := probeStore, objects := [(zero, {kind := .frozen, handles := 1})],
     trace := #[⟨[], .refBind param.place.root [frozenValue] lent.value.support, [], false⟩, take "f"] },
   { id := [], frames := [probeFrame] }, probeFrame,
   .read g.place fun h => .read param.place (resolved op h)⟩

def probe := probeFor .byHandle

def gr : Read := ⟨[], probeStore, g.place, g, .owned (.handle zero)⟩
def rr : Read := ⟨[.access g none], probeStore, param.place, param, lent.value⟩
def vr : Read := { useValue with prior := [.access g none, .access param none], store := probeStore }
def oldLoan := viaCaller "f"

def evaluated (op : Operand) : Evaluation :=
  ⟨vr, match op with
       | .byHandle => .direct gr
       | .byRef => .borrowed rr oldLoan 0⟩

theorem probeUse : Occurs probe vr := by
  refine ⟨⟨_, .step (.step .entry (.read (a := g) (v := gr.result) rfl ?_ ?_))
    (.read (a := param) (v := rr.result) rfl ?_ ?_)⟩, rfl, ?_, rfl⟩ <;> rfl

theorem readG : Crossing probe vr.prior gr zero :=
  ⟨⟨⟨_, .entry⟩, rfl, rfl, rfl⟩, ⟨[.access param none], rfl⟩, rfl, rfl⟩

theorem oldAccepts :
    SelectsHandle (fun _ => False) probe.machine.store probe.strand probe.frame
      (ReadIn (RowEvent.accesses vr.prior)) zero ∧
    probe.machine.liveRoot zero frozenValue.root = true := by
  exact ⟨.selected (readG.occurs.earlier readG.earlier) (localTo_of_localB (by decide +kernel))
    readG.lookup List.mem_cons_self (.inl ⟨loan.act, "g", rfl⟩), rfl⟩

theorem directG : Checked probe (evaluated .byHandle) zero := by
  refine ⟨probeUse, .direct readG (localTo_of_localB (by decide +kernel))
    (.inl ⟨loan.act, "g", rfl⟩) rfl ?_ rfl ?_⟩
  · intro l hl e he
    obtain rfl := List.mem_singleton.mp hl
    change e ∈ [event g, event param] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl
  · intro ob get
    change some ({kind := .frozen, handles := 1} : Obj) = some ob at get
    cases get
    rfl

theorem refUse : Occurs (probeFor .byRef) vr := by
  refine ⟨⟨_, .step (.step .entry (.read (a := g) (v := gr.result) rfl ?_ ?_))
    (.read (a := param) (v := rr.result) rfl ?_ ?_)⟩, rfl, ?_, rfl⟩ <;> rfl

theorem stale : ¬ Checked (probeFor .byRef) (evaluated .byRef) zero := by
  intro h
  cases h.source with
  | borrowed _ _ _ _ base _ _ _ _ =>
    have missing : (none : Option Held) = some (.owned (.handle zero)) :=
      base (callerLink "f") List.mem_cons_self
    cases missing

/-- Forgetting which operand supplied the final access loses the refusal. -/
theorem unrestricted : ∃ route, Checked (probeFor .byRef) ⟨vr, route⟩ zero := by
  have first : Crossing (probeFor .byRef) vr.prior gr zero :=
    ⟨⟨⟨_, .entry⟩, rfl, rfl, rfl⟩, readG.earlier, rfl, rfl⟩
  cases directG.source with
  | direct _ local_ root kept intact target kind =>
    exact ⟨.direct gr, refUse, .direct first local_ root kept intact target kind⟩

/-! ## A pre-read and the first row of the member it supplies -/

def preRead : Held := lent.value

def preRow : Row SourcePt :=
  .read param.place fun v => .finish (.overlap [(frame.point, [("r", v)])] [] frame.point)

theorem starterRead :
    execRow strand.reach preRow initial.store [] =
      .ok initial.store [.access param none] (.overlap [(frame.point, [("r", preRead)])] [] frame.point) := by
  have step : RowAdvance strand.reach preRow initial.store param [.access param none]
      (.finish (.overlap [(frame.point, [("r", preRead)])] [] frame.point)) initial.store :=
    .read (v := preRead) rfl rfl rfl
  rw [step.runs, execRow]
  rfl

def afterRead := initial.afterRow [] initial.store [.access param none]

def born : Machine SourcePt :=
  (startMembers afterRead [] [] 0 [] strand.reach 0 [(frame.point, [("r", preRead)])]).1
def childFrame : Frame SourcePt := { frame with act := ([0], 0), origin := [0] }
def child : Strand SourcePt := { id := [0], frames := [childFrame], member := true }
def incoming : Access := { kind := .read, place := .binding childFrame.act "r" }
def childContext : Context SourcePt :=
  ⟨born, child, childFrame, .read incoming.place fun v =>
    match v with
    | .ref p _ => .read p fun _ => .finish (.goto frame.point)
    | _ => .outside "expected a reference"⟩
def incomingRead : Read := ⟨[], born.store, incoming.place, incoming, preRead⟩
def childUse : Read := { useValue with prior := [.access incoming none], store := born.store }
def childEval : Evaluation := ⟨childUse, .borrowed incomingRead lent 5⟩
def childOps : Operands := ⟨fun n => if n == 1 then some childEval else none, [], 0⟩
def childEvents : List RowEvent := [.access incoming none, .access value none]

theorem childChecked : Checked childContext childEval zero := by
  have first : Occurs childContext incomingRead := ⟨⟨_, .entry⟩, rfl, rfl, rfl⟩
  refine ⟨⟨⟨_, .step .entry (.read (a := incoming) (v := preRead) rfl first.defined first.returns)⟩,
    rfl, rfl, rfl⟩, .borrowed first ⟨[], rfl⟩ entryLoan.formation ?_ ?_ ?_ ?_
      (Protected.single ⟨rfl, rfl⟩ rfl rfl) rfl⟩
  · exact ⟨⟨"r", rfl⟩, rfl, ⟨[frozenValue], rfl, by decide +kernel⟩, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  · intro l hl
    obtain rfl := List.mem_singleton.mp hl
    rfl
  · refine ⟨Nat.zero_le _, ?_, ?_⟩
    · intro l hl
      obtain rfl := List.mem_singleton.mp hl
      exact List.all_eq_true.mp (by decide +kernel)
    · intro l hl
      obtain rfl := List.mem_singleton.mp hl
      rfl
  · intro l hl ob get
    obtain rfl := List.mem_singleton.mp hl
    change some ({ kind := .frozen, handles := 1 } : Obj) = some ob at get
    cases get
    rfl

private theorem pair {a b : Access} {test : List Access → Place → Prop}
    (one : test [] a.place) (two : test [a] b.place) : Uses [a,b] [] test := by
  refine ⟨?_, by simp⟩
  intro pre x rest eq
  cases pre with
  | nil =>
    have e : a = x := (List.cons.inj eq).1
    subst x
    exact one
  | cons y ys =>
    obtain ⟨rfl, h⟩ := List.cons.inj eq
    cases ys with
    | nil =>
      have e : b = x := (List.cons.inj h).1
      subst x
      exact two
    | cons => simp at h

theorem childRow (env : Env) :
    born.strand? [0] = some child ∧
    execRow child.reach childContext.row born.store [] =
      .ok born.store childEvents (.goto frame.point) ∧
    LocalRow childContext env childEvents (.goto frame.point) childOps := by
  refine ⟨rfl, ?_, compose ⟨storedHandlesLive_of_storedHandlesLiveB (by decide +kernel),
    handlesCounted_of_handlesCountedAt (by decide +kernel)⟩ ?_ ?_⟩
  · have first : RowAdvance child.reach childContext.row born.store incoming [.access incoming none]
        (.read frozenValue fun _ => .finish (.goto frame.point)) born.store :=
      .read (v := preRead) rfl rfl rfl
    have second : RowAdvance child.reach (.read frozenValue fun _ => .finish (.goto frame.point))
        born.store value [.access value none] (.finish (.goto frame.point)) born.store :=
      .read (v := useValue.result) rfl rfl rfl
    rw [first.runs, second.runs, execRow]
    rfl
  · refine ⟨rfl, ?_, pair (a := incoming) (b := value) ?_ ?_,
      pair (a := incoming) (b := value) ?_ ?_,
      ⟨rfl, (by intro x hx; cases hx), .nil, trivial⟩, ?_, ?_, ?_⟩
    · simp [childEvents, RowEvent.validOrigin, incoming, value]
    · intros _ h; cases h
    · intros _ h; cases h
    · intros _ h; cases h
    · intros _ h; cases h
    · intro p hp
      change p ∈ [incoming.place, value.place] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact localTo_of_localB (by decide +kernel)
    · simp [Control.places]
    · simp [Control.passes]
  · refine pair (a := incoming) (b := value) ?_ ?_
    · intros _ h; cases h
    · intro o root
      have eq : zero = o := Root.frozen.inj root
      subst o
      exact ⟨childEval, rfl, ⟨[], rfl⟩, rfl, rfl, childChecked⟩

theorem bothOrders (env : Env) :
    LocalRow childContext env childEvents (.goto frame.point) childOps ∧
    LocalRow childContext env.unordered childEvents (.goto frame.point) childOps :=
  ⟨(childRow env).2.2, (childRow env.unordered).2.2⟩

def directOps : Operands := ⟨fun _ => none, [(zero, ⟨gr, none⟩)], 0⟩

theorem requireRead :
    Kernel.RowPlaces.WordRead probe.machine probe.strand probe.frame [g] ⟨.word zero, []⟩ ∧
    Controls probe [.access g none] directOps zero ∧
    ¬ Kernel.RowPlaces.WordRead probe.machine probe.strand probe.frame [] ⟨.word zero, []⟩ ∧
    ¬ Control.handleSelected probe.machine (Controls probe [] directOps) (.share zero g.place 1) ∧
    ¬ Control.handleSelected probe.machine (Controls probe [] directOps) (.atomicBegin zero {} 1) := by
  have first : Crossing probe [.access g none] gr zero :=
    { readG with earlier := ⟨[], rfl⟩ }
  have loc : LocalTo [probe.machine.store] probe.frame.act probe.strand.reach.redirect gr.access.place :=
    localTo_of_localB (by decide +kernel)
  have absent : ¬ Controls probe [] directOps zero := by
    rintro ⟨v, _, sel⟩
    obtain ⟨_, _, mem, _⟩ := sel.read
    cases mem
  refine ⟨?_, ⟨⟨gr, none⟩, List.mem_cons_self, first, loc, .inl ⟨loan.act, "g", rfl⟩⟩,
    fun h => ?_, absent, fun h => absent (h zero List.mem_cons_self).1⟩
  · intro o eq
    cases eq
    exact first.selects loc (.inl ⟨loan.act, "g", rfl⟩)
  · cases h zero rfl with
    | selected mem | frozen _ mem | field _ mem => cases mem

/- The entry may receive either a reference through both handles or
a reference to the inner handle, which it then reads itself. -/
def innerId : ObjId := ([], 1)
def inside : Place := ⟨.frozen innerId, []⟩
def innerLink : Link := ⟨frozenValue, innerId⟩
def nestedStart (p : Place) : EntryStart :=
  { loan with args := OwnFixture.EntryArguments.passes "r" p
              objects := [⟨.frozen, 1, .handle innerId, Owned.handles⟩,
                ⟨.frozen, 1, OwnFixture.u 5, Owned.handles⟩] }

def nested (p : Place) : Context Nat :=
  ⟨Machine.startAt 0 [] (nestedStart p), { id := [], frames := [probeFrame] }, probeFrame,
    .read param.place fun h => match h with
    | .ref q _ => .read q fun v => match v with
      | .owned (.handle i) => .read ⟨.frozen i, []⟩ fun _ => .finish (.goto 1)
      | _ => .finish (.goto 1)
    | _ => .outside "expected a reference"⟩

def arg (p : Place) : Read :=
  ⟨[], (nested p).machine.store, param.place, param, .ref p⟩
def fromArg (p : Place) (v : Owned) : Read :=
  ⟨[.access param none], (nested p).machine.store, p, {kind := .read, place := p}, .owned v⟩
def passedLoan (p : Place) (ls : List Link) : Loan :=
  ⟨ls, p, .ref p, (nested p).machine.store, 0, none, 0, []⟩
def bothLinks := [innerLink, callerLink "k"]

/-- Reconstruct the links from retention alone, before choosing the
concrete evaluation below. The caller holds object zero, not innerId. -/
theorem nestedEntryLinks :
    ∃ ls, EntryChain (nestedStart inside) [] ls innerId ∧
      ∀ l ∈ ls, l.atStore (nested inside).machine.store := by
  have outer : HandleKept (nestedStart inside) [] zero :=
    .caller (x := "k") (v := .handle zero) (path := []) List.mem_cons_self rfl
      (by intro w hw; cases hw)
  have kept : HandleKept (nestedStart inside) [] innerId :=
    .frozen (i := 0) (z := ⟨.frozen, 1, .handle innerId, Owned.handles⟩)
      outer rfl rfl List.mem_cons_self
  refine EntryChain.of_kept ?_ kept
  intro r h held
  exact Store.root?_of_mem (s := (nested inside).machine.store) (by decide +kernel)
    (List.mem_append_left [] (EntryStart.mem_of_holds held))

def inherited : Evaluation :=
  ⟨fromArg inside (OwnFixture.u 5), .borrowed (arg inside) (passedLoan inside bothLinks) 2⟩

private theorem nestedKind (p : Place) (l : Link) (hl : l ∈ bothLinks) :
    Kind (nested p).machine l.obj .frozen := by
  simp only [bothLinks, List.mem_cons, List.not_mem_nil, or_false] at hl
  intro ob get
  rcases hl with rfl | rfl <;>
    change some ({kind := .frozen, handles := 1} : Obj) = some ob at get <;> cases get <;> rfl

theorem inheritedBoth : Checked (nested inside) inherited innerId := by
  have first : Occurs (nested inside) (arg inside) := ⟨⟨_, .entry⟩, rfl, rfl, rfl⟩
  have lookup : ∀ l ∈ bothLinks, l.atStore (nested inside).machine.store := by
    intro l hl
    simp only [bothLinks, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> rfl
  refine ⟨⟨⟨_, .step .entry (.read (a := param) (v := .ref inside) rfl rfl rfl)⟩, rfl, rfl, rfl⟩,
    .borrowed first ⟨[], rfl⟩ ⟨.inner innerLink entryLoan.formation.1 rfl, lookup,
      .inl List.mem_cons_self, rfl⟩ ?_ lookup ⟨Nat.zero_le _, ?_, lookup⟩ (nestedKind inside)
      (Protected.single ⟨rfl, rfl⟩ rfl rfl) rfl⟩
  · exact ⟨⟨"r", rfl⟩, rfl, ⟨[inside], rfl, by decide +kernel⟩, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  · intro l hl
    change l ∈ bothLinks at hl
    simp only [bothLinks, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> exact List.all_eq_true.mp (by decide +kernel)

def container := nested frozenValue
def middle := fromArg frozenValue (.handle innerId)
def outer := Route.borrowed (arg frozenValue) (passedLoan frozenValue [callerLink "k"]) 2
def lastRead : Read :=
  ⟨[.access param none, .access value none], container.machine.store, inside,
    {kind := .read, place := inside}, .owned (OwnFixture.u 5)⟩

theorem readInner : Checked container ⟨middle, outer⟩ zero := by
  have first : Occurs container (arg frozenValue) := ⟨⟨_, .entry⟩, rfl, rfl, rfl⟩
  have lookup : ∀ l ∈ [callerLink "k"], l.atStore container.machine.store := by
    intro l hl
    obtain rfl := List.mem_singleton.mp hl
    rfl
  refine ⟨⟨⟨_, .step .entry (.read (a := param) (v := .ref frozenValue) rfl rfl rfl)⟩, rfl, rfl, rfl⟩,
    .borrowed first ⟨[], rfl⟩ ⟨entryLoan.formation.1, lookup, .inl List.mem_cons_self, rfl⟩
    ?_ lookup ⟨Nat.zero_le _, ?_, lookup⟩ ?_
      (Protected.single ⟨rfl, rfl⟩ rfl rfl) rfl⟩
  · exact ⟨⟨"r", rfl⟩, rfl, ⟨[frozenValue], rfl, by decide +kernel⟩, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  · intro l hl
    obtain rfl := List.mem_singleton.mp hl
    exact List.all_eq_true.mp (by decide +kernel)
  · exact fun l hl => nestedKind frozenValue l (List.mem_cons_of_mem _ hl)

theorem newCrossing : Checked container ⟨lastRead, .nested outer zero middle⟩ innerId := by
  refine ⟨⟨⟨_, .step (.step .entry (.read (a := param) (v := .ref frozenValue) rfl rfl rfl))
    (.read (a := value) (v := .owned (.handle innerId)) rfl rfl rfl)⟩, rfl, rfl, rfl⟩,
    .nested ⟨readInner.use, ⟨[], rfl⟩, rfl, rfl⟩ readInner.source
      (show Protected container.machine lastRead.store (history container lastRead.prior)
        (passedLoan frozenValue [callerLink "k"]) from Protected.single ⟨rfl, rfl⟩ rfl rfl) ?_ ?_ rfl
      (nestedKind frozenValue innerLink List.mem_cons_self)⟩
  · intro l hl
    change l ∈ bothLinks at hl
    simp only [bothLinks, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> rfl
  · intro l hl
    change l ∈ bothLinks at hl
    simp only [bothLinks, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> exact List.all_eq_true.mp (by decide +kernel)

theorem shareThroughBorrow :
    Selected container lastRead.prior ⟨middle, some (outer, zero)⟩ innerId ∧
    ¬ Selected container middle.prior ⟨middle, some (outer, zero)⟩ innerId := by
  refine ⟨⟨⟨readInner.use, ⟨[], rfl⟩, rfl, rfl⟩, readInner.source⟩, fun h => ?_⟩
  obtain ⟨rest, eq⟩ := h.1.earlier
  have := congrArg List.length eq
  simp at this

theorem layeredLive :
    ∀ l ∈ bothLinks, container.machine.liveRoot l.obj (.frozen l.obj) = true :=
  newCrossing.source.allLive ⟨storedHandlesLive_of_storedHandlesLiveB (by decide +kernel),
    handlesCounted_of_handlesCountedAt (by decide +kernel)⟩

/-- The old handle has gone but its deferred cleanup has not run. -/
def loss := Kernel.release Owned.handles initial [] (callerLink "k").place

def released : Machine SourcePt := loss.toOption.get (by decide +kernel) |>.1

theorem premature :
    loss = .ok (released, [.endOfLife zero none]) ∧
    released.store.get? frozenValue = initial.store.get? frozenValue ∧
    released.liveRoot zero frozenValue.root = false ∧
    ¬ Retained lent released.store released.trace := by
  refine ⟨rfl, by decide +kernel, by decide +kernel, fun h => ?_⟩
  have bad : (none : Option Held) = some (.owned (.handle zero)) :=
    h.lookup (callerLink "k") List.mem_cons_self
  cases bad

end RowPlaces.Frozen

namespace RowPlaces.Frozen
open Kernel Kernel.FrozenBorrow OwnFixture.EntryStartTesting
open Kernel.RowPlaces (Uses)

/-- An intervening write to the other holder has no effect on this
formation. Both the concrete edit and its event belong to the premise. -/
theorem independent :
    ∃ t, (viaCaller "f").formed.put (callerLink "g").place (some (.owned (OwnFixture.u 5))) = some t ∧
      Retained (viaCaller "f") t #[replace "g"] := by
  have old : Retained (viaCaller "f") (viaCaller "f").formed #[] :=
    ⟨Nat.zero_le _, (by intro _ _ e he; cases he), twoEntries.1.lookup⟩
  let edit := (viaCaller "f").formed.put (callerLink "g").place (some (.owned (OwnFixture.u 5)))
  have someEdit : edit.isSome = true := by decide +kernel
  have eq : edit = some (edit.get someEdit) := (Option.some_get someEdit).symm
  refine ⟨_, eq, old.put (events := [replace "g"]) eq ?_ ((intactOne _ _).mpr rfl)⟩
  intro l hl
  obtain rfl := List.mem_singleton.mp hl
  rfl

/-- The two objects have equal contents. Neither a matching payload
nor its kind can substitute for the selected identity. -/
def twins : Context Nat :=
  { probe with machine := { probe.machine with
      store := { probeStore with roots := (inside.root, .owned (OwnFixture.u 5)) ::
        (.binding loan.act "other", .owned (.handle innerId)) :: probeStore.roots }
      objects := (innerId, {kind := .frozen, handles := 1}) :: probe.machine.objects } }

def twinG : Read := { gr with store := twins.machine.store }
def twinUse : Read := { vr with store := twins.machine.store }

theorem wrongObject :
    twins.machine.store.get? inside = twins.machine.store.get? frozenValue ∧
    Resources twins.machine ∧ Occurs twins twinUse ∧
    ¬ Crossing twins twinUse.prior twinG innerId ∧
    ¬ Checked twins ⟨twinUse, .direct twinG⟩ innerId := by
  refine ⟨rfl, ⟨storedHandlesLive_of_storedHandlesLiveB (by decide +kernel),
    handlesCounted_of_handlesCountedAt (by decide +kernel)⟩, ?_, fun h => ?_, fun h => ?_⟩
  · exact ⟨⟨_, .step (.step .entry (.read (a := g) (v := gr.result) rfl rfl rfl))
      (.read (a := param) (v := rr.result) rfl rfl rfl)⟩, rfl, rfl, rfl⟩
  · have bad : Held.owned (.handle zero) = .owned (.handle innerId) := h.handle
    cases bad
  · have bad : Root.frozen zero = Root.frozen innerId := h.source.root
    cases bad

/-- Ending the reference binding invalidates it while the retained
handle remains in place. -/
def expired : Context SourcePt :=
  { context with machine := initial.emit [] [.scopeEnd [param.place.root]] }

theorem expiredRef :
    expired.machine.liveRoot zero frozenValue.root = true ∧
    ¬ Checked expired ⟨useValue, .borrowed reference lent 1⟩ zero := by
  refine ⟨rfl, fun h => ?_⟩
  cases h.source with
  | borrowed _ _ _ binding _ _ _ _ _ =>
    have no : refValid (history expired useValue.prior) param.place.root = false := by decide +kernel
    exact Bool.false_ne_true (no.symm.trans binding.2.2.2.2.2)

/-- The support of an empty range includes its base and its captured
selector. Each can carry a different retaining chain. -/
theorem rangeSupport :
    ({ lent with value := .range frozenValue.run [] [inside] } : Loan).formedAt zero ∧
    ({ passedLoan inside bothLinks with value := .range frozenValue.run [] [inside] } : Loan).formedAt innerId := by
  refine ⟨⟨entryLoan.formation.1, entryLoan.lookup, .inr (by decide +kernel), rfl⟩,
    ⟨.inner innerLink entryLoan.formation.1 rfl, ?_, .inr (by decide +kernel), rfl⟩⟩
  intro l hl
  change l ∈ bothLinks at hl
  simp only [bothLinks, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> rfl

end RowPlaces.Frozen

namespace RowPlaces.Frozen.Review
open Kernel Kernel.FrozenBorrow OwnFixture.EntryStartTesting

def statePlace : Place := ⟨.state innerId, []⟩
def keyLink : Link := ⟨.binding ([], 0) "keys", innerId⟩
def stateLink : Link := ⟨statePlace, zero⟩
def begin : Event := ⟨[], .atomicBegin innerId, [], false⟩
def finish (s : StrandId) : Event := ⟨s, .atomicEnd innerId, [], false⟩
def eraseKey : Event := event {kind := .consume, place := keyLink.place}
def keyed : Held := .ref frozenValue [inside]

def sample (holder : Link) (v : Held) (e : Event) (keep : Bool := false) : Context Nat :=
  ⟨{ store := { acts := loan.acts, roots := [(holder.place.root, .owned (.handle zero)),
        (param.place.root, v), (frozenValue.root, .owned (OwnFixture.u 5)),
        (inside.root, .owned (OwnFixture.u 7))] ++
          (if keep then [(keyLink.place.root, .owned (.handle innerId))] else []) }
     objects := [(zero, {kind := .frozen, handles := 1}),
       (innerId, {kind := if v == keyed then .frozen else .shared, handles := 1})]
     trace := #[if v == keyed then event param else begin,
       ⟨[], .refBind param.place.root [frozenValue] v.support, [], false⟩, e] },
    {id := [], frames := [probeFrame]}, probeFrame,
    .read param.place fun h => match h with
    | .ref p _ => .read p fun _ => .finish (.goto 1)
    | _ => .outside "expected a reference"⟩

def keyDep : Dependency :=
  ⟨inside, [keyLink], {roots := [(keyLink.place.root, .owned (.handle innerId))]}, 1, none⟩

def sampleLoan (l : Link) (v : Held) : Loan :=
  ⟨[l], frozenValue, v, { roots := [(l.place.root, .owned (.handle zero)),
    (keyLink.place.root, .owned (.handle innerId))] }, 1,
    if l.place.root == .state innerId then some ⟨[], 0⟩ else none, 0,
    if v == keyed then [keyDep] else []⟩

def trial (c : Context Nat) (b : Loan) : Evaluation :=
  ⟨{ useValue with store := c.machine.store },
    .borrowed { reference with store := c.machine.store, result := b.value } b 1⟩

def keys := sample (callerLink "k") keyed eraseKey
def ended (s : StrandId) := sample stateLink lent.value (finish s)

theorem lostSupport : ¬ Checked keys (trial keys (sampleLoan (callerLink "k") keyed)) zero := by
  intro h
  cases h.source with
  | borrowed _ _ _ _ _ _ _ safe _ =>
    have intact := (safe.dependencies keyDep List.mem_cons_self).2.2.2.1
    exact Bool.false_ne_true (intact keyLink List.mem_cons_self eraseKey (by decide +kernel))

def keptKeys := sample (callerLink "k") keyed (event param) true

theorem omittedSupport :
    ¬ Checked keptKeys (trial keptKeys { sampleLoan (callerLink "k") keyed with others := [] }) zero := by
  intro h
  cases h.source with
  | borrowed _ _ _ _ _ _ _ safe _ =>
    have missing : ([] : List Place) = [inside] := safe.complete.2
    cases missing

theorem keptSupport : Checked keptKeys (trial keptKeys (sampleLoan (callerLink "k") keyed)) zero := by
  refine ⟨⟨⟨_, .step .entry (.read (a := param) (v := keyed) rfl rfl rfl)⟩, rfl, rfl, rfl⟩,
    .borrowed ⟨⟨_, .entry⟩, rfl, rfl, rfl⟩ ⟨[], rfl⟩
      ⟨.first _ (.inl ⟨_, _, rfl⟩), ?_, .inl List.mem_cons_self, rfl⟩ ?_ ?_
      ⟨by decide +kernel, ?_, ?_⟩ ?_ ?_ rfl⟩
  · intro l hl; obtain rfl := List.mem_singleton.mp hl; rfl
  · exact ⟨⟨"r", rfl⟩, rfl, ⟨[frozenValue], rfl, by decide +kernel⟩, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  · intro l hl; obtain rfl := List.mem_singleton.mp hl; rfl
  · intro l hl; obtain rfl := List.mem_singleton.mp hl; exact List.all_eq_true.mp (by decide +kernel)
  · intro l hl; obtain rfl := List.mem_singleton.mp hl; rfl
  · intro l hl ob get
    obtain rfl := List.mem_singleton.mp hl
    change some ({kind := .frozen, handles := 1} : Obj) = some ob at get
    cases get
    rfl

  · refine ⟨⟨rfl, rfl⟩, rfl, ?_⟩
    intro d hd
    change d ∈ [keyDep] at hd
    obtain rfl := List.mem_singleton.mp hd
    refine ⟨⟨innerId, rfl, .first keyLink (.inl ⟨_, _, rfl⟩)⟩, Nat.le_refl _, rfl, ?_, ?_⟩
    · intro l hl; obtain rfl := List.mem_singleton.mp hl; exact List.all_eq_true.mp (by decide +kernel)
    · intro l hl
      obtain rfl := List.mem_singleton.mp hl
      refine ⟨rfl, rfl, rfl, ?_⟩
      intro ob get
      change some ({kind := .frozen, handles := 1} : Obj) = some ob at get
      cases get
      rfl

theorem lostState : ¬ Checked (ended []) (trial (ended []) (sampleLoan stateLink lent.value)) zero := by
  intro h
  cases h.source with
  | borrowed _ _ _ _ _ _ _ safe _ => exact Bool.false_ne_true safe.scope

theorem otherStrand : Checked (ended [1]) (trial (ended [1]) (sampleLoan stateLink lent.value)) zero := by
  refine ⟨⟨⟨_, .step .entry (.read (a := param) (v := lent.value) rfl rfl rfl)⟩, rfl, rfl, rfl⟩,
    .borrowed ⟨⟨_, .entry⟩, rfl, rfl, rfl⟩ ⟨[], rfl⟩
      ⟨.first _ (.inr ⟨_, rfl⟩), ?_, .inl List.mem_cons_self, rfl⟩ ?_ ?_
      ⟨by decide +kernel, ?_, ?_⟩ ?_ (Protected.single ⟨rfl, rfl⟩ rfl rfl) rfl⟩
  · intro l hl; obtain rfl := List.mem_singleton.mp hl; rfl
  · exact ⟨⟨"r", rfl⟩, rfl, ⟨[frozenValue], rfl, by decide +kernel⟩, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  · intro l hl; obtain rfl := List.mem_singleton.mp hl; rfl
  · intro l hl; obtain rfl := List.mem_singleton.mp hl; exact List.all_eq_true.mp (by decide +kernel)
  · intro l hl; obtain rfl := List.mem_singleton.mp hl; rfl
  · intro l hl ob get
    obtain rfl := List.mem_singleton.mp hl
    change some ({kind := .frozen, handles := 1} : Obj) = some ob at get
    cases get
    rfl

def repeated : Control Nat := .atomicBegin zero { beside := [zero] } 1

def sharedContext : Context Nat :=
  { probe with machine := { probe.machine with objects := [(zero, {kind := .shared, handles := 1})] }
               row := .read g.place fun _ => .read g.place fun _ => .finish repeated }

theorem reusedRead : repeated.handleSelected sharedContext.machine
    (Controls sharedContext [.access g none] directOps) := by
  intro i hi
  change i ∈ [zero] at hi
  obtain rfl := List.mem_singleton.mp hi
  exact ⟨⟨⟨gr, none⟩, List.mem_cons_self, ⟨⟨⟨_, .entry⟩, rfl, rfl, rfl⟩, ⟨[], rfl⟩, rfl, rfl⟩,
    localTo_of_localB (by decide +kernel), .inl ⟨loan.act, "g", rfl⟩⟩, rfl⟩

theorem missingSecond : ¬ Ordered sharedContext [.access g none] repeated directOps := by
  intro h
  obtain ⟨left, right, _, ids, beside⟩ := h.matchesControl
  change [zero] = left ++ zero :: right at ids
  change [zero] = left ++ right at beside
  have n := congrArg List.length ids
  have m := congrArg List.length beside
  simp only [List.length_append, List.length_cons, List.length_nil] at n m
  omega

def twice (r : Read) : Operands :=
  ⟨fun _ => none, [(zero, ⟨gr, none⟩), (zero, ⟨r, none⟩)], 0⟩

def nextRead := { gr with prior := [.access g none] }
def bothReads : List RowEvent := [.access g none, .access g none]

theorem cannotReuse : ¬ Ordered sharedContext bothReads repeated (twice gr) := by
  intro h
  exact Nat.lt_irrefl _ ((List.pairwise_cons.mp h.order).1 _ List.mem_cons_self)

theorem orderedReads : Ordered sharedContext bothReads repeated (twice nextRead) := by
  refine ⟨⟨[], [zero], rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro x hx
    simp only [twice, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨⟨⟨⟨_, .entry⟩, rfl, rfl, rfl⟩, ⟨[.access g none], rfl⟩, rfl, rfl⟩,
        localTo_of_localB (by decide +kernel), .inl ⟨loan.act, "g", rfl⟩⟩
    · exact ⟨⟨⟨⟨_, .step .entry (.read (a := g) (v := gr.result) rfl rfl rfl)⟩, rfl, rfl, rfl⟩,
        ⟨[], rfl⟩, rfl, rfl⟩, localTo_of_localB (by decide +kernel), .inl ⟨loan.act, "g", rfl⟩⟩
  · simp [twice, nextRead, gr, RowEvent.accesses]
  · intro i hi
    change i ∈ [zero] at hi
    obtain rfl := List.mem_singleton.mp hi
    exact ⟨trivial, rfl⟩

end RowPlaces.Frozen.Review

namespace RowPlaces.Frozen.Field

open Kernel Kernel.ReadProgram OwnFixture.EntryStartTesting

def handlePlace : KeyedPlace := ⟨Place.binding ([], 0) "h", []⟩
def store : Store :=
  { roots := [(handlePlace.place.root, .owned (.handle ([], 1))),
              (.frozen ([], 1), .owned (.int 64 false 7))]
    acts := [([], 0)] }

def inner : Tree := .node "psuffix" [.leaf ⟨.oper, ".", 1, 2⟩, .leaf ⟨.lower, "inner", 2, 7⟩]

def fetch (t : Ty) : Row Nat :=
  let prm := { code.base.params with
    step := fun _ _ => some 3
    measure := fun _ _ => none
    frozenInner := fun _ _ => frozenProjection actual t "inner" }
  withSteps prm code.base.source ([], 0) [] 2 handlePlace [inner] fun q =>
    .read q.place fun _ => .finish (.ret [])

theorem frozen :
    execRow {} (fetch (.prelude "Frozen" [.u64])) store [] =
      .ok store [.access { kind := .read, place := handlePlace.place } none,
                 .access { kind := .read, place := ⟨.frozen ([], 1), []⟩ } none] (.ret []) := by
  kernel_rfl

theorem ordinary :
    fetch (.prelude "Box" [.u64]) =
      .read (handlePlace.below [3]).place (fun _ => .finish (.ret [])) := by
  kernel_rfl

/-- The two occurrences in h.inner.inner have different base types. -/
def second : Tree := .node "psuffix" [.leaf ⟨.oper, ".", 7, 8⟩, .leaf ⟨.lower, "inner", 8, 13⟩]

def box : Ty := .prelude "Box" [.u64]

def nestedParams : RowParams :=
  { code.base.params with
    step := fun _ s => if startOf s == some 7 then some 0 else none
    measure := fun _ _ => none
    frozenInner := fun _ s =>
      frozenProjection actual (if startOf s == some 1 then .prelude "Frozen" [box] else box) "inner" }

def finishValue (q : KeyedPlace) : Row Nat :=
  .read q.place fun
    | .owned v => .finish (.ret [v])
    | _ => .finish (.ret [])

def actorFrame : Frame Nat := { point := 0, act := ([], 0), origin := [] }
def actor : Strand Nat := { id := [], frames := [actorFrame] }

def nested := withSteps nestedParams code.base.source actorFrame.act [] 3 handlePlace [inner, second] finishValue
def payload : Place := ⟨.frozen ([], 1), [0]⟩
def first : Access := FrozenField.access actor.reach handlePlace

def boxed := store.setRoot (.frozen ([], 1))
  (some (.owned (.agg false 0 (Parts.ofList [some (.int 64 false 7)]))))

theorem nestedResult :
    execRow actor.reach nested boxed [] = .ok boxed
      [.access first none, .access { kind := .read, place := payload } none] (.ret [.int 64 false 7]) := by
  kernel_rfl

/-- A malformed payload has no field zero. Its failed access must not
erase the earlier read of h or supply evidence for that read. -/
theorem stoppedSuffix :
    RowPrefix actor.reach nested store (finishValue ⟨payload, []⟩) store [.access first none] ∧
    SelectsHandle (fun _ => False) store actor actorFrame (ReadIn [first]) ([], 1) ∧
    execRow actor.reach nested store [] =
      .stuck "a read of a place that does not exist, holds no value or does not admit it" := by
  have cut := FrozenField.afterRead (kept := fun _ => False) (st := actor) (f := actorFrame)
    (prm := nestedParams) (src := code.base.source) (a := actorFrame.act) (scope := [])
    (step := inner) (rest := [second]) (fuel := 2) (p := handlePlace) (k := finishValue)
    (dot := ⟨.oper, ".", 1, 2⟩) (name := ⟨.lower, "inner", 2, 7⟩)
    (initial := store) (o := ([], 1)) (prior := []) (start := nested) (s := store)
    rfl (by kernel_rfl) .entry (by simp [RowEvent.accesses])
    (.inl ⟨localTo_of_localB (by decide +kernel), .inl ⟨actorFrame.act, "h", rfl⟩⟩)
    (by kernel_rfl) (by kernel_rfl)
  exact ⟨cut.1, cut.2 [], by kernel_rfl⟩

open Kernel.FrozenBorrow

def nestedContext : Kernel.FrozenBorrow.Context Nat :=
  ⟨{ store := boxed, objects := [(([], 1), { kind := .frozen, handles := 1 })] },
    actor, actorFrame, nested⟩

def payloadRead : Read :=
  ⟨[.access first none], boxed, payload, { kind := .read, place := payload }, .owned (.int 64 false 7)⟩

theorem nestedChecked : Checked nestedContext
    ⟨payloadRead, .direct (FrozenField.handleRead actor.reach handlePlace boxed [] ([], 1))⟩ ([], 1) := by
  have cut : FrozenField.Cut nestedContext nestedParams code.base.source actorFrame.act [] 2
      handlePlace inner [second] finishValue boxed [] ([], 1) :=
    ⟨⟨⟨.oper, ".", 1, 2⟩, ⟨.lower, "inner", 2, 7⟩, rfl⟩, by kernel_rfl, .entry,
      by simp [RowEvent.accesses], by kernel_rfl, by kernel_rfl⟩
  refine cut.direct (localTo_of_localB (by decide +kernel)) (.inl ⟨actorFrame.act, "h", rfl⟩) ?_
    (q := payload) (v := .owned (.int 64 false 7))
    (next := fun h => match h with
      | .owned v => .finish (.ret [v])
      | _ => .finish (.ret [])) (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)
  intro ob get
  change some ({kind := .frozen, handles := 1} : Obj) = some ob at get
  cases get
  rfl

theorem nestedLive : Kernel.RowPlaces.Live nestedContext.machine [first] payload :=
  nestedChecked.live ⟨storedHandlesLive_of_storedHandlesLiveB (by decide +kernel),
    handlesCounted_of_handlesCountedAt (by decide +kernel)⟩

/-- Both fields in this occurrence of h.inner.inner cross a handle. -/
def twiceParams : RowParams :=
  { nestedParams with
    step := fun _ _ => none
    frozenInner := fun _ s =>
      let t := Ty.prelude "Frozen" [.u64]
      frozenProjection actual (if startOf s == some 1 then .prelude "Frozen" [t] else t) "inner" }

def outerPlace : KeyedPlace := ⟨⟨.frozen ([], 1), []⟩, []⟩
def lastPlace : Place := ⟨.frozen ([], 2), []⟩
def twiceStore : Store :=
  { roots := [(handlePlace.place.root, .owned (.handle ([], 1))),
              (outerPlace.place.root, .owned (.handle ([], 2))),
              (lastPlace.root, .owned (.int 64 false 8))]
    acts := [([], 0)] }

def twiceContext : Kernel.FrozenBorrow.Context Nat :=
  ⟨{ store := twiceStore, objects := [(([], 1), { kind := .frozen, handles := 1 }),
                                      (([], 2), { kind := .frozen, handles := 1 })] },
    actor, actorFrame, withSteps twiceParams code.base.source actorFrame.act [] 3 handlePlace
      [inner, second] finishValue⟩

def middle := FrozenField.access actor.reach outerPlace
def lastRead : Read :=
  ⟨[.access first none, .access middle none], twiceStore, lastPlace,
    { kind := .read, place := lastPlace }, .owned (.int 64 false 8)⟩

theorem twiceResult :
    execRow actor.reach twiceContext.row twiceStore [] =
      .ok twiceStore [.access first none, .access middle none, .access lastRead.access none]
        (.ret [.int 64 false 8]) := by
  kernel_rfl

theorem twiceChecked : Checked twiceContext
    ⟨lastRead, .nested (.direct (FrozenField.handleRead actor.reach handlePlace twiceStore [] ([], 1)))
      ([], 1) (FrozenField.handleRead actor.reach outerPlace twiceStore [.access first none] ([], 2))⟩
    ([], 2) := by
  have outer : FrozenField.Cut twiceContext twiceParams code.base.source actorFrame.act [] 2
      handlePlace inner [second] finishValue twiceStore [] ([], 1) :=
    ⟨⟨⟨.oper, ".", 1, 2⟩, ⟨.lower, "inner", 2, 7⟩, rfl⟩, by kernel_rfl, .entry,
      by simp [RowEvent.accesses], by kernel_rfl, by kernel_rfl⟩
  have child : FrozenField.Cut twiceContext twiceParams code.base.source actorFrame.act [] 1
      outerPlace second [] finishValue twiceStore [.access first none] ([], 2) :=
    ⟨⟨⟨.oper, ".", 7, 8⟩, ⟨.lower, "inner", 8, 13⟩, rfl⟩, by kernel_rfl, outer.advance,
      by simp [RowEvent.accesses, first, FrozenField.access, Access.writes], by kernel_rfl, by kernel_rfl⟩
  have parent := outer.direct (localTo_of_localB (by decide +kernel))
    (.inl ⟨actorFrame.act, "h", rfl⟩)
    (by intro ob get; change some ({kind := .frozen, handles := 1} : Obj) = some ob at get; cases get; rfl)
    (q := outerPlace.place) (v := .owned (.handle ([], 2)))
    (next := fun h => match h with
      | .owned (.handle o) => finishValue ⟨⟨.frozen o, []⟩, []⟩
      | _ => .outside "a frozen projection requires a handle")
    (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)
  refine child.nested parent.source trivial ?_ (q := lastPlace) (v := .owned (.int 64 false 8))
    (next := fun h => match h with
      | .owned v => .finish (.ret [v])
      | _ => .finish (.ret [])) (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)
  intro ob get
  change some ({kind := .frozen, handles := 1} : Obj) = some ob at get
  cases get
  rfl

theorem twiceLive : Kernel.RowPlaces.Live twiceContext.machine [first, middle] lastPlace :=
  twiceChecked.live ⟨storedHandlesLive_of_storedHandlesLiveB (by decide +kernel),
    handlesCounted_of_handlesCountedAt (by decide +kernel)⟩

/-- The first handle points to the container. It cannot justify a
direct jump to the payload even when the payload read itself exists. -/
theorem skippedContainer :
    ¬ Crossing twiceContext lastRead.prior
      (FrozenField.handleRead actor.reach handlePlace twiceStore [] ([], 2)) ([], 2) := by
  intro crossed
  have wrong := crossed.lookup
  change some (Held.owned (.handle ([], 1))) = some (.owned (.handle ([], 2))) at wrong
  cases wrong

/-- The inner handle is present, but its read must precede the use. -/
theorem omittedMiddle :
    ¬ Crossing twiceContext [.access first none]
      (FrozenField.handleRead actor.reach outerPlace twiceStore [.access first none] ([], 2))
      ([], 2) := by
  intro crossed
  obtain ⟨tail, eq⟩ := crossed.earlier
  change [RowEvent.access first none] = [RowEvent.access first none] ++ [RowEvent.access middle none] ++ tail at eq
  cases eq

/-- The ownership comparison sees the handle read at h. No ordinary
field number at h describes the next read, even for the same spelling. -/
theorem handleMatches (v : Valuation) :
    accessMatches actual v twiceStore twiceStore actorFrame.act [] first
      ⟨.read, [bindingLoc "h"], false, none, none⟩ = true := by
  kernel_rfl

theorem fieldMissesContainer (v : Valuation) (i : Nat) :
    accessMatches actual v twiceStore twiceStore actorFrame.act [] middle
      ⟨.read, [.path ⟨.binding "h", [.field i]⟩], false, none, none⟩ = false := by
  kernel_rfl

#print axioms handleMatches
#print axioms fieldMissesContainer
#print axioms skippedContainer
#print axioms omittedMiddle
#print axioms twiceResult
#print axioms twiceChecked
#print axioms twiceLive
#print axioms nestedChecked
#print axioms nestedLive
#print axioms nestedResult
#print axioms stoppedSuffix
#print axioms frozen
#print axioms ordinary

end RowPlaces.Frozen.Field
