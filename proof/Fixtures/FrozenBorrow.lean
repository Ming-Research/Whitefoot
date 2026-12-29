import Fixtures.RowPlaces
import Whitefoot.FrozenBorrow
import Whitefoot.PremiseFormsProof

/-! # Frozen operand and retention contrasts (#2287) -/

namespace RowPlaces.Frozen

open Kernel Kernel.FrozenBorrow OwnFixture.EntryStartTesting

def zero : ObjId := ([], 0)
def callerLink (name : String) : Link := ⟨.binding ([], 0) name, zero⟩
def lent : Loan := ⟨[callerLink "k"], frozenValue, .ref frozenValue, initial.store, 0⟩

theorem entryLoan : Entry body loan "r" lent zero := by
  refine ⟨⟨"u64", List.mem_cons_self⟩, List.mem_cons_self, by decide +kernel, rfl, rfl, rfl,
    .caller (v := .handle zero) List.mem_cons_self rfl ?_, ?_, .inl List.mem_cons_self, rfl⟩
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
    .borrowed first ⟨[], rfl⟩ entryLoan.formation ?_ entryLoan.lookup ?_ ?_ rfl⟩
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

end RowPlaces.Frozen

namespace RowPlaces.Frozen

open Kernel Kernel.FrozenBorrow OwnFixture.EntryStartTesting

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
      .caller (v := .handle zero) (by decide +kernel) rfl ?_, ?_, .inl List.mem_cons_self, rfl⟩
    · intro w hw
      cases hw
    · intro l hl
      obtain rfl := List.mem_singleton.mp hl
      rfl

def event (a : Access) : Event := ⟨[], .access a, [], false⟩
def take (x : String) : Event := event ⟨.consume, (callerLink x).place, false, false⟩
def replace (x : String) : Event := event ⟨.write, (callerLink x).place, false, false⟩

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

def probe : Context Nat :=
  ⟨{ store := probeStore, objects := [(zero, {kind := .frozen, handles := 1})],
     trace := #[⟨[], .refBind param.place.root [frozenValue] lent.value.support, [], false⟩, take "f"] },
   { id := [], frames := [probeFrame] }, probeFrame,
   .read g.place fun _ => .read param.place fun _ => .read frozenValue fun _ => .finish (.goto 1)⟩

def gr : Read := ⟨[], probeStore, g.place, g, .owned (.handle zero)⟩
def rr : Read := ⟨[.access g none], probeStore, param.place, param, lent.value⟩
def vr : Read := { useValue with prior := [.access g none, .access param none], store := probeStore }
def oldLoan : Loan := { lent with links := [callerLink "f"], formed := (viaCaller "f").formed }

theorem probeUse : Occurs probe vr := by
  refine ⟨⟨_, .step (.step .entry (.read (a := g) (v := gr.result) rfl ?_ ?_))
    (.read (a := param) (v := rr.result) rfl ?_ ?_)⟩, rfl, ?_, rfl⟩ <;> rfl

theorem readG : Crossing probe vr.prior gr zero :=
  ⟨⟨⟨_, .entry⟩, rfl, rfl, rfl⟩, ⟨[.access param none], rfl⟩, rfl, rfl⟩

theorem oldAccepts :
    SelectsHandle probe.machine.store probe.strand probe.frame (ReadIn (RowEvent.accesses vr.prior)) zero ∧
    probe.machine.liveRoot zero frozenValue.root = true := by
  exact ⟨.selected (readG.occurs.earlier readG.earlier) (localTo_of_localB (by decide +kernel))
    readG.lookup List.mem_cons_self (.inl ⟨loan.act, "g", rfl⟩), rfl⟩

theorem directG : Checked probe ⟨vr, .direct gr⟩ zero := by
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

theorem stale : ¬ Checked probe ⟨vr, .borrowed rr oldLoan 0⟩ zero := by
  intro h
  cases h.source with
  | borrowed _ _ _ _ base _ _ _ =>
    have missing : (none : Option Held) = some (.owned (.handle zero)) :=
      base (callerLink "f") List.mem_cons_self
    cases missing

/-- Forgetting which operand supplied the final access loses the refusal. -/
theorem unrestricted : ∃ route, Checked probe ⟨vr, route⟩ zero := ⟨_, directG⟩

end RowPlaces.Frozen

namespace RowPlaces.Frozen

open Kernel Kernel.FrozenBorrow OwnFixture.EntryStartTesting
open Kernel.RowPlaces (Uses)

def preRead : Held := (initial.store.get? param.place).getD (.owned (OwnFixture.u 0))
def born : Machine SourcePt :=
  (startMembers initial [] [] 0 [] strand.reach 0 [(frame.point, [("r", preRead)])]).1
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
def childEval : Evaluation := ⟨childUse, .borrowed incomingRead lent 4⟩
def childOps : Operands := ⟨fun n => if n == 1 then some childEval else none, fun _ => none⟩
def childEvents : List RowEvent := [.access incoming none, .access value none]

theorem childChecked : Checked childContext childEval zero := by
  have first : Occurs childContext incomingRead := ⟨⟨_, .entry⟩, rfl, rfl, rfl⟩
  refine ⟨⟨⟨_, .step .entry (.read (a := incoming) (v := preRead) rfl first.defined first.returns)⟩,
    rfl, rfl, rfl⟩, .borrowed first ⟨[], rfl⟩ entryLoan.formation ?_ ?_ ?_ ?_ rfl⟩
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
  refine ⟨rfl, rfl, compose ⟨storedHandlesLive_of_storedHandlesLiveB (by decide +kernel),
    handlesCounted_of_handlesCountedAt (by decide +kernel)⟩ ?_ ?_⟩
  · refine ⟨rfl, ?_, pair (a := incoming) (b := value) ?_ ?_,
      pair (a := incoming) (b := value) ?_ ?_, trivial, ?_, ?_, ?_⟩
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

theorem noHandle :
    ¬ Kernel.RowPlaces.WordRead probe.machine probe.strand probe.frame [] ⟨.word zero, []⟩ ∧
    ¬ Control.handleSelected probe.machine (Controls probe [] childOps) (.share zero g.place 1) ∧
    ¬ Control.handleSelected probe.machine (Controls probe [] childOps) (.atomicBegin zero {} 1) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · cases h zero rfl with
    | selected mem | frozen _ mem => cases mem
  · obtain ⟨v, eq, _⟩ := h
    cases eq
  · obtain ⟨v, eq, _⟩ := (h zero List.mem_cons_self).1
    cases eq

end RowPlaces.Frozen
