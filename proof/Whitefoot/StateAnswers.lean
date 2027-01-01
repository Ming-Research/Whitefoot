module

public import Whitefoot.ReadyArrivals
public import Whitefoot.Realizes
public import Whitefoot.HeaderIdentities
public import Whitefoot.ObligationProblem.Translate
public import Whitefoot.StateProof.Basics

/-!
# Chapter 7's questions answered by the state (OWN-7, OP-4, part L8)

Chapter 7's judgments ask, at a node of a function, the questions of OWN-7
(`Query`): that two captured values are distinct, that one is below or at
most another, and that a captured value is below or at most a base's `len`.
Part L4 takes the answers as a parameter, `pr`. This file gives them from
part L8's states: a question at a node becomes an obligation over the names
the node's state reads (`Query.toObligation`), and the one derivation
answers it in that state (`prOfStates`), as it answers every other
obligation at the point [OWN-7, OP-4, DER-1].

`ProvesHoldsOfCover` says that these answers are true where part L4 needs
them (`FrameAnswersThroughout`): where the derivation is sound, and each running frame
is an arrival the state at its node covers, in whose frame each question's
obligation holds only where the question does (`QueryAgrees`). A state that
covers an arrival describes the arrival's frame (`ArrivalAt.models_of_covers`),
so a sound derivation's yes holds there. The premise is met of an execution that
overlaps no members; the states need not cover an overlapped member's arrival
[SAFE-2].

The translation reads a captured symbol through its binding only at
the occurrence forming it in the node's first event. Earlier captures
need their formation values, which `Body.syms` alone cannot recover.
Later events need the intervening acts. These cases, symbols without a
binding, variants and field steps have no translation. Part L6 answers
`apart` through `rowApart`.

A loop head's identity has no source name. A question that names one becomes
a clause over the state's own values instead (`Query.toValues`): the identity
is the value the head's summary holds for it (`identityIn`), and the length
of a range the head describes is the extent of what the summary holds
(`rangeLength`). The one derivation answers it in the same state
(`ObligationProblem.derivesValues`). `HeadersAgree` asks that the answer
means the question at each arrival, which `HeadAnswersAgree` gives from the
integers of the identities and the length of the range. An identity
inside a key set has no translation.
-/

@[expose] public section


namespace Kernel

namespace State

variable {σ : StateSetting}

/-- The source name a state binds to a root: a name `names` gives that root
which no later name of the same spelling rebinds. -/
def sourceNameOf (st : State σ) (r : String) : Option String :=
  (st.names.find? fun e => e.2 == r && st.names.lookup e.1 == some r).map (·.1)

/-- The type of a root at a state: its current version's. -/
def rootTyOf (st : State σ) (r : String) : Option σ.Ty :=
  (st.rootVer r).bind st.tyOf

end State

namespace ArrivalAt

variable {σ : StateSetting}

/-- What a source name reads at an arrival, as a relation's root: the place
the arrival gives the name's root, what the arrival's store holds there, and
the type of the root's version in the state. -/
def rootEntry (a : ArrivalAt σ) (st : State σ) (n : String) : Option (RootEntry σ.toRelSetting) :=
  match st.names.lookup n with
  | none => none
  | some r =>
    match st.rootVer r, a.place r with
    | some ver, some p =>
      match a.store.get? p, st.tyOf ver with
      | some h, some ty => some { name := n, root := p.root, held := h, ty }
      | _, _ => none
    | _, _ => none

/-- The frame an obligation at an arrival is read in, over the state's
source names [REL-3]: the arrival's stores and history, and each name the
state binds with what its root holds at the arrival. -/
def frameOf (a : ArrivalAt σ) (st : State σ) : RelFrame σ.toRelSetting :=
  { entry := a.entry, now := a.store, history := a.history,
    roots := st.names.filterMap fun x => a.rootEntry st x.1 }

/-- For every source name, the actual store agrees with the corresponding
point-frame entry. STATE-6's private roots are never source names. -/
theorem rootEntry_eq_pointEntry {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    (h : CoversUnder σ st a v) (x : String) :
    a.rootEntry st x = pointEntry σ st v x := by
  cases hn : st.names.lookup x with
  | none => simp [rootEntry, pointEntry, hn]
  | some r =>
    cases hr : st.roots.lookup r with
    | none => simp [rootEntry, pointEntry, State.rootVer, hn, hr]
    | some ver =>
      obtain ⟨p, hp, ha⟩ := h.2.2.2.1 (r, ver) (StateProof.mem_of_lookup _ hr)
      change a.place r = some p at hp
      change RootAgreement st (evalAll σ v st) a.entry a.store r ver p at ha
      simp only [RootAgreement, StateProof.formal?_of_name hn] at ha
      simp [rootEntry, pointEntry, State.rootVer, hn, hr, h.2.1, hp, ha.1]
      cases contentIn (evalAll σ v st) ver <;> cases st.tyOf ver <;> rfl

/-- The named frame uses the very valuation covering this arrival. -/
theorem modelsUnder_of_coversUnder {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    (hv : CoversUnder σ st a v) : ModelsUnder σ st (a.frameOf st) v := by
  have eq : a.frameOf st = pointFrame σ st v a := by
    simp only [frameOf, pointFrame, rootEntry_eq_pointEntry hv]
  rw [eq]
  exact StateProof.coversUnder_models hv

/-- A state that covers an arrival describes its actual named frame by
L8's point-frame theorem [STATE-1]. -/
theorem models_of_covers {st : State σ} {a : ArrivalAt σ} (h : Covers σ st a) :
    Models σ st (a.frameOf st) := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v, modelsUnder_of_coversUnder hv⟩

end ArrivalAt

variable {σ : StateSetting} {T : Type}

/-- The offsets and endpoints evaluated by the written operands [REF-1].
The substituted writes of a call are effects, so only its arguments and
an update's target can form fresh captures. A range formation carries
its two endpoints separately from its base. -/
def Ev.capturesSymbol (e : Ev T) (b : Body T) (i : Sym) : Bool :=
  let written := e.writtenEvent
  ((written.places ++ written.operandPlaces b).any fun p => p.steps.any fun s => s.syms.contains i) ||
    e.endsOfRange.contains i

/-- A node's entering state can name the binding read by a formation at
its first event. A retained reference keeps its old symbol even after
that binding is written [REF-1, OWN-7]. -/
def symTerm (b : Body T) (j : Nat) (st : State σ) (i : Sym) : Option Term := do
  let .at _ := i | none
  let node ← b.nodes[j]?
  let e ← node.evs.head?
  guard (e.capturesSymbol b i)
  let x ← b.syms.lookup i
  return .name (← st.sourceNameOf x)

/-- The term of a resolved place's root at a state, with its type: a
binding's source name, and a reference parameter's referent, read through
the parameter while the parameter's root is at its entry version, so that
it holds the reference it was passed [OWN-7, REF-1]. -/
def rootTerm (st : State σ) : SRoot → Option (Term × σ.Ty)
  | .binding x =>
    match st.sourceNameOf x, st.rootTyOf x with
    | some n, some ty => some (Term.name n, ty)
    | _, _ => none
  | .refParam x =>
    match st.sourceNameOf x, st.rootTyOf x with
    | some n, some ty =>
      if st.rootVer x == some (entryVerName x) then (σ.referent ty).map fun rty => (Term.deref (Term.name n), rty)
      else none
    | _, _ => none
  | _ => none

/-- Recover a field's spelling from its physical ordinal. The part list
also contains payloads, so use the field cell to check the ordinal and
to supply the selected type. -/
def fieldAtOrdinal (σ : StateSetting) (ty : σ.Ty) (i : Nat) : Option (String × σ.Ty) :=
  (σ.partSteps ty).findSome? fun
    | (.field f, _) => do
      let (k, child) ← σ.field ty f
      guard (k == i)
      return (f, child)
    | _ => none

/-- Each subscript below a base selects its element at the captured offset
[OP-4]. A descriptor step names the type's measure [WIN-1, TYPE-12]. -/
def stepsTerm (σ : StateSetting) (offset : Sym → Option Term) : Term × σ.Ty → List (StepR T) → Option (Term × σ.Ty)
  | acc, [] => some acc
  | (t, ty), .field i :: rest =>
    match fieldAtOrdinal σ ty i with
    | some (f, child) => stepsTerm σ offset (.field t f, child) rest
    | none => none
  | (t, ty), .index _ i :: rest =>
    match offset i, σ.element ty with
    | some it, some ety => stepsTerm σ offset (Term.index t it, ety) rest
    | _, _ => none
  | (t, ty), .measure k :: rest =>
    let m := if k == Layout.len then "len" else if k == Layout.cap then "cap" else "head"
    if k ≤ Layout.head && σ.hasMeasure ty m then stepsTerm σ offset (.measure t m, σ.int 64 false) rest
    else none
  | _, _ :: _ => none

/-- The term of a place at a state, with its type. In addition to resolved
paths, `boundedIn` asks about the written place including its initial
referent step [REF-1, OP-4]. -/
def placeTerm (b : Body T) (j : Nat) (st : State σ) (p : RPlace T)
    (offset : Sym → Option Term := symTerm b j st) : Option (Term × σ.Ty) :=
  (rootTerm st p.root).bind fun (t, ty) =>
    match p.root, p.steps with
    | .binding x, .deref :: rest =>
      if b.isRef x then (σ.referent ty).bind fun rt => stepsTerm σ offset (.deref t, rt) rest
      else none
    | _, _ => stepsTerm σ offset (t, ty) p.steps

/-- The obligation that two terms compare. -/
def cmpObligation (op : Cmp) : Option Term → Option Term → Option Obligation
  | some a, some c => some (.entails [] (.rel (.cmp op a c)))
  | _, _ => none

/-- The obligation that a term compares with a base's `len`. -/
def lenObligation (σ : StateSetting) (op : Cmp) : Option Term → Option (Term × σ.Ty) → Option Obligation
  | some a, some (t, ty) => some (.entails [] (.rel (.cmp op a (lenTerm σ ty t))))
  | _, _ => none

/-- The obligation that a page index is below a window's initialized page
count: the measure of the type's Measures cell that `Kernel.pageCount` gives
[OP-4, TYPE-12]. A type without that measure owes nothing here. -/
def pageCountObligation (σ : StateSetting) : Option Term → Option (Term × σ.Ty) → Option Obligation
  | some a, some (t, ty) =>
    if σ.hasMeasure ty MeasureCell.pageCount.name then
      some (.entails [] (.rel (.cmp .lt a (.measure t MeasureCell.pageCount.name))))
    else none
  | _, _ => none

/-- The obligation a question is at a node, with `term` giving the term of a
captured symbol. The base of a bound is read in the node's own state. -/
def Query.translate (term : Sym → Option Term) (b : Body T) (j : Nat) (st : State σ) : Query T → Option Obligation
  | .ne x y => cmpObligation .ne (term x) (term y)
  | .lt x y => cmpObligation .lt (term x) (term y)
  | .le x y => cmpObligation .le (term x) (term y)
  | .ltLen i p => lenObligation σ .lt (term i) (placeTerm b j st p term)
  | .leLen i p => lenObligation σ .le (term i) (placeTerm b j st p term)
  | .ltPageCount _ i p => pageCountObligation σ (term i) (placeTerm b j st p term)
  | .pageFilled .. => none
  | .variant .. => none
  | .apart .. => none

-- spec OWN-7 18ea38e63dd9d22d
-- spec OP-4 1c0cac0e07344a56
/-- The obligation a question of chapter 7's judgments is at a node, over
the names its state reads: two captured values distinct [OWN-7], one below
or at most another, and a subscript's offset below its base's `len`, or a
range's end at most it, or a page's index below the base's initialized page
count [OP-4, REF-4]. Only a value-independent equality in
the type's Measures cell makes `len` a literal. `fixedLen` passes a fresh term
for the result, with no sample `Owned` value. Otherwise the comparison reads
the measure of the actual base. That a part of a page is filled has no
obligation yet and is answered no, so a page reference ends at a call that may
remove elements: the state has no term for a symbol or an extent captured
before the node (`symTerm`), and #762 supplies them. A variant question and
`apart` have no obligation here. Part L6's `rowApart` answers the latter. -/
def Query.toObligation (b : Body T) (j : Nat) (st : State σ) (q : Query T) : Option Obligation :=
  q.translate (symTerm b j st) b j st

/-- The value of a state a captured symbol is: a loop head's identity as its
summary holds it, and a symbol formed at the node as the value its binding
holds. -/
def symValue (heads : Nat → Option String) (b : Body T) (j : Nat) (st : State σ) (i : Sym) : Option String :=
  match i with
  | .at _ =>
    match symTerm b j st i with
    | some (.name n) =>
      match ((st.names.lookup n).bind st.rootVer).bind st.node? with
      | some ⟨_, .ver (.value x), _⟩ => if st.isVal x then some x else none
      | _ => none
    | _ => none
  | .header .. => identityIn heads st i

/-- The clause that two values of a state compare. -/
def cmpValues (op : Cmp) : Option String → Option String → Option Stated
  | some x, some y => some (.rel (.cmp op (.name x) (.name y)))
  | _, _ => none

-- spec OWN-7 18ea38e63dd9d22d
-- spec OP-4 1c0cac0e07344a56
/-- The clause over a state's values a question is, where it names identities
a loop head gives: a comparison of two captured offsets, or of one with the
length of a range the head describes. `heads` names the function's loop heads
in the state by their nodes. -/
def Query.toValues (heads : Nat → Option String) (b : Body T) (j : Nat) (st : State σ) :
    Query T → Option Stated
  | .ne x y => cmpValues .ne (symValue heads b j st x) (symValue heads b j st y)
  | .lt x y => cmpValues .lt (symValue heads b j st x) (symValue heads b j st y)
  | .le x y => cmpValues .le (symValue heads b j st x) (symValue heads b j st y)
  | .ltLen i p => cmpValues .lt (symValue heads b j st i) (rangeLength heads st p)
  | .leLen i p => cmpValues .le (symValue heads b j st i) (rangeLength heads st p)
  | _ => none

/-- The symbols and the base whose values `Query.toValues` compares. -/
def Query.compared : Query T → List Sym × Option (RPlace T)
  | .ne x y | .lt x y | .le x y => ([x, y], none)
  | .ltLen i p | .leLen i p => ([i], some p)
  | _ => ([], none)

/-- No loop head has a name in the states: for a program without loops, or
whose reference variables no loop may rebind. -/
def noHeads : Nat → Nat → Option String := fun _ _ => none

-- spec OWN-7 18ea38e63dd9d22d
-- spec OP-4 072ad8df9353bf66
/-- The answers part L8 gives chapter 7's questions: at node `j` of function
`fn`, whose state `stAt` gives, a question is answered yes exactly where its
obligation is derived there by the one derivation [DER-1], or, where it has
none, its clause over the state's values. A question with neither, at a node
with no state or of no function, is answered no. `heads` names each
function's loop heads in its states by their nodes. -/
def prOfStates (derives : State σ → Obligation → Bool) (heads : Nat → Nat → Option String)
    (prog : OwnProgram T) (stAt : Nat → Nat → Option (State σ)) (fn j : Nat) (q : Query T) : Bool :=
  match stAt fn j, prog[fn]? with
  | some st, some b =>
    match q.toObligation b j st with
    | some o => derives st o
    | none =>
      match q.toValues (heads fn) b j st with
      | some s => ObligationProblem.derivesValues st [] [] s
      | none => false
  | _, _ => false

/-- An available obligation decides the answer even if the question
also has a translation over values. -/
theorem prOfStates_yes {derives : State σ → Obligation → Bool} {heads : Nat → Nat → Option String}
    {prog : OwnProgram T} {stAt : Nat → Nat → Option (State σ)} {fn j : Nat} {st : State σ} {q : Query T}
    (state : stAt fn j = some st) (yes : prOfStates derives heads prog stAt fn j q = true) :
    ∃ b, prog[fn]? = some b ∧
      ((∃ o, q.toObligation b j st = some o ∧ derives st o = true) ∨
       (q.toObligation b j st = none ∧ ∃ clause, q.toValues (heads fn) b j st = some clause ∧
         ObligationProblem.derivesValues st [] [] clause = true)) := by
  unfold prOfStates at yes
  rw [state] at yes
  cases hb : prog[fn]? with
  | none => simp [hb] at yes
  | some b =>
    refine ⟨b, rfl, ?_⟩
    cases ho : q.toObligation b j st with
    | some o => exact .inl ⟨o, rfl, by simpa only [hb, ho] using yes⟩
    | none =>
      cases hq : q.toValues (heads fn) b j st with
      | none => simp [hb, ho, hq] at yes
      | some clause => exact .inr ⟨rfl, clause, rfl, by simpa only [hb, ho, hq] using yes⟩

/-- How to read STATE-1 arrivals for a code. Hidden source bindings can
have different machine names. The history and join inputs belong to the
execution, and a referent root is where its reference pointed at the entry
of the activation or of the atomic statement (`placesAt`). -/
structure ArrivalReading (σ : StateSetting) (P : Type) where
  history : Array Event → σ.History
  joinOf : JoinMap P
  preds : P → List P
  opens : P → List (String × String)
  referent : String → Option String

/-- Read the current activation from the records made on reaching this
machine [STATE-1]. Require the record before using `arrivalRead`, whose
default for an absent activation would otherwise use the current store. -/
def ArrivalReading.readAt {P : Type} [BEq P] [PointReading P] (r : ArrivalReading σ P)
    (w : ArrivalState P) (s : StrandId) (f : Frame P) (m : Machine P) : Option (ArrivalAt σ) := do
  let record ← w.get (recordKey s f)
  guard (record.last == f.point)
  return arrivalRead σ r.history r.referent (some w) s f m

/-- The state and arrival at the end of this particular execution prefix
[STATE-1]. Its last index in start order equals the number of preceding
machines. -/
def ArrivalReading.aligned {P : Type} [BEq P] [PointReading P] (r : ArrivalReading σ P)
    (nodeOf : P → Option (Nat × Nat)) (stAt : Nat → Nat → Option (State σ))
    (m : Machine P) (s : StrandId) (f : Frame P) (prior : List (Machine P)) :
    Option (Nat × Nat × State σ × ArrivalAt σ) := do
  let (fn, j) ← nodeOf f.point
  let st ← stAt fn j
  let records := arrivalRecords r.joinOf r.preds r.opens (fromStart (m :: prior))
  let w ← records[prior.length]?
  let a ← r.readAt w s f m
  return (fn, j, st, a)

/-- Every running frame at a node of a body must have a recorded prefix. A
definition the build supplies stands at none and has no state. This connects
`RunningFrame` (whose `Reaches` takes every source's steps) to `Execution`
(the same steps, listed), which `execution_of_reaches` gives. Every such
prefix must have a state and a record for the current activation, covered
even at nodes with no questions [STATE-1]. -/
def RunningCovered {C P : Type} [Code C P] [BEq P] [PointReading P] (r : ArrivalReading σ P)
    (c : C) (env : Env) (nodeOf : P → Option (Nat × Nat)) (stAt : Nat → Nat → Option (State σ)) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (strand : Strand P) (f : Frame P),
    RunningFrame c env m s strand f → (nodeOf f.point).isSome = true →
    (∃ prior, Execution c env (m :: prior)) ∧
    ∀ prior, Execution c env (m :: prior) →
      match r.aligned nodeOf stAt m s f prior with
      | some (_, _, st, a) => Covers σ st a
      | none => False

/-- Check the claim on each aligned occurrence. `RunningCovered` supplies
the prefix and successful lookup required to apply it [STATE-1]. -/
def AtRunningArrivals {C P : Type} [Code C P] [BEq P] [PointReading P] (r : ArrivalReading σ P)
    (c : C) (env : Env) (nodeOf : P → Option (Nat × Nat)) (stAt : Nat → Nat → Option (State σ))
    (claim : Machine P → Frame P → Nat → Nat → State σ → ArrivalAt σ → Prop) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (strand : Strand P) (f : Frame P),
    RunningFrame c env m s strand f →
    ∀ prior, Execution c env (m :: prior) →
    ∀ fn j st a, r.aligned nodeOf stAt m s f prior = some (fn, j, st, a) → claim m f fn j st a

/-- Soundness for the obligations supporting affirmative answers in the
named frames of the run [DER-1]. Specializing
`DerivationSound σ.toRelSetting (stateDerivation σ derives)` to each such
state, obligation and frame implies this premise. A particular walk can
instead establish the obligation there directly. `DerivesSound` implies it
where the obligation's reads hold values and point where the state records,
which the arrivals of a walk give. -/
def LocalDerivationSound {C P : Type} [Code C P] [BEq P] [PointReading P] (r : ArrivalReading σ P)
    (c : C) (env : Env) (nodeOf : P → Option (Nat × Nat)) (stAt : Nat → Nat → Option (State σ))
    (prog : OwnProgram T) (pr : Nat → Nat → Query T → Bool) (derives : State σ → Obligation → Bool) : Prop :=
  AtRunningArrivals r c env nodeOf stAt fun _ _ fn j st a =>
    ∀ (b : Body T) (q : Query T) (o : Obligation),
      prog[fn]? = some b → pr fn j q = true → q.toObligation b j st = some o →
      derives st o = true → Models σ st (a.frameOf st) →
        ObligationHolds σ.toRelSetting (a.frameOf st) o

/-- Translation preserves truth from this very arrival's named frame to
the ownership question in its machine store [OWN-7, OP-4], whatever values
the identities of a loop head's key sets take (`KeyVals`): the frame names
none. The question is chapter 7's, of the activation the running frame's statement
is read in: a parallel member's is the one that launched its group. -/
def QueryAgrees {C P : Type} [Code C P] [BEq P] [PointReading P] [DecidableEq T] (r : ArrivalReading σ P)
    (c : C) (env : Env) (nodeOf : P → Option (Nat × Nat)) (stAt : Nat → Nat → Option (State σ))
    (prog : OwnProgram T) (pr : Nat → Nat → Query T → Bool) (tc : TypeCells T)
    (val : Machine P → Frame P → Valuation) : Prop :=
  AtRunningArrivals r c env nodeOf stAt fun m f fn j st a =>
    ∀ (b : Body T) (q : Query T) (o : Obligation),
      prog[fn]? = some b → pr fn j q = true → q.toObligation b j st = some o →
      ObligationHolds σ.toRelSetting (a.frameOf st) o →
        ∀ v, KeyVals (val m f) v → q.holds tc v m.store f.readAct = true

/-- Soundness for the clauses over a state's values that support an
affirmative answer: a clause derived there holds of the values under each
valuation by which the state covers the arrival. `ValueDerivationSound` gives
it (`localValuesSound`). -/
def LocalValuesSound {C P : Type} [Code C P] [BEq P] [PointReading P] (r : ArrivalReading σ P)
    (c : C) (env : Env) (nodeOf : P → Option (Nat × Nat)) (stAt : Nat → Nat → Option (State σ))
    (heads : Nat → Nat → Option String) (prog : OwnProgram T) (pr : Nat → Nat → Query T → Bool) : Prop :=
  AtRunningArrivals r c env nodeOf stAt fun _ _ fn j st a =>
    ∀ (b : Body T) (q : Query T) (s : Stated),
      prog[fn]? = some b → pr fn j q = true → q.toObligation b j st = none →
      q.toValues (heads fn) b j st = some s → ObligationProblem.derivesValues st [] [] s = true →
      ∀ v, CoversUnder σ st a v →
        Holds σ.toRelSetting (Kernel.frameOf σ st (evalAll σ v st) a.entry a.store a.history) s

/-- The run's valuation reads a loop head's identities in the state: under
some valuation by which the state covers the arrival, a clause over the
state's values that holds makes its question hold in the machine's store.
`HeadAnswersAgree` gives it where the run's valuation gives each symbol the
integer of its value (`identityVal`) and the range has its extent's length. -/
def HeadersAgree {C P : Type} [Code C P] [BEq P] [PointReading P] [DecidableEq T] (r : ArrivalReading σ P)
    (c : C) (env : Env) (nodeOf : P → Option (Nat × Nat)) (stAt : Nat → Nat → Option (State σ))
    (heads : Nat → Nat → Option String) (prog : OwnProgram T) (pr : Nat → Nat → Query T → Bool)
    (tc : TypeCells T) (val : Machine P → Frame P → Valuation) : Prop :=
  AtRunningArrivals r c env nodeOf stAt fun m f fn j st a =>
    ∀ (b : Body T) (q : Query T) (s : Stated),
      prog[fn]? = some b → pr fn j q = true → q.toObligation b j st = none →
      q.toValues (heads fn) b j st = some s →
      ∃ u, CoversUnder σ st a u ∧
        (Holds σ.toRelSetting (Kernel.frameOf σ st (evalAll σ u st) a.entry a.store a.history) s →
          ∀ v, KeyVals (val m f) v → q.holds tc v m.store f.readAct = true)

/-- A clause over a state's values that holds makes the question it stands
for hold in a store, where the question's symbols have the integers of their
values there and its base the length its extent is. -/
def HeadAnswersAgree : Prop :=
  ∀ (σ : StateSetting) (T : Type) [DecidableEq T] (tc : TypeCells T) (heads : Nat → Option String) (b : Body T)
    (j : Nat) (st : State σ) (v : SValuation) (entry now : Store) (hist : σ.History) (val : Valuation)
    (act : ActId) (q : Query T) (s : Stated),
    st.WellFormed = true → q.toValues heads b j st = some s →
    (∀ i ∈ q.compared.1, ∀ x, symValue heads b j st i = some x →
      ∃ z, contentIndex (evalAll σ v st) x = some z ∧ 0 ≤ z ∧ val i = z.toNat) →
    (∀ p, q.compared.2 = some p → ∀ x, rangeLength heads st p = some x →
      ∃ z, contentIndex (evalAll σ v st) x = some z ∧ 0 ≤ z ∧ lenOf tc val now act p = some z.toNat) →
    Holds σ.toRelSetting (Kernel.frameOf σ st (evalAll σ v st) entry now hist) s →
      q.holds tc val now act = true

/-- Every affirmative answer of `pr` must come from the translated state
derivation. Coverage gives the named model by `ArrivalAt.models_of_covers`,
local soundness gives the obligation and agreement gives the machine
answer [STATE-1, OWN-7]; an answer about a loop head's identities comes from
the clause over the state's values (`LocalValuesSound`, `HeadersAgree`). This also applies to `prOfStates` itself. -/
def ProvesHoldsOfCover : Prop :=
  ∀ (C P T : Type) [Code C P] [BEq P] [PointReading P] [DecidableEq T] (σ : StateSetting) (r : ArrivalReading σ P)
    (c : C) (env : Env) (tc : TypeCells T) (prog : OwnProgram T) (derives : State σ → Obligation → Bool)
    (heads : Nat → Nat → Option String) (stAt : Nat → Nat → Option (State σ)) (nodeOf : P → Option (Nat × Nat))
    (val : Machine P → Frame P → Valuation) (pr : Nat → Nat → Query T → Bool),
    (∀ fn j q, pr fn j q = true → prOfStates derives heads prog stAt fn j q = true) →
    RunningCovered r c env nodeOf stAt →
    LocalDerivationSound r c env nodeOf stAt prog pr derives →
    QueryAgrees r c env nodeOf stAt prog pr tc val →
    LocalValuesSound r c env nodeOf stAt heads prog pr →
    HeadersAgree r c env nodeOf stAt heads prog pr tc val →
    FrameAnswersThroughout c env tc pr nodeOf val

/-! ## No loop heads -/

theorem symValue_noHeads {b : Body T} {j : Nat} {st : State σ} {i : Sym} (h : symTerm b j st i = none) :
    symValue (fun _ => none) b j st i = none := by
  cases i with
  | «at» n => simp only [symValue, h]
  | header l g root path e => simp [symValue, identityIn]

theorem rangeLength_noHeads {st : State σ} (p : RPlace T) : rangeLength (fun _ => none) st p = none := by
  unfold rangeLength
  split
  · split <;> rfl
  · rfl

/-- Where no loop head has a name, a question without an obligation has no
clause over the state's values either. -/
theorem toValues_noHeads {b : Body T} {j : Nat} {st : State σ} {q : Query T}
    (h : q.toObligation b j st = none) : q.toValues (fun _ => none) b j st = none := by
  have two : ∀ (op : Cmp) (x y : Sym), cmpObligation op (symTerm b j st x) (symTerm b j st y) = none →
      cmpValues op (symValue (fun _ => none) b j st x) (symValue (fun _ => none) b j st y) = none := by
    intro op x y h
    cases hx : symTerm b j st x with
    | none => rw [symValue_noHeads hx]; rfl
    | some _ =>
      cases hy : symTerm b j st y with
      | none =>
        rw [symValue_noHeads hy]
        cases symValue (fun _ => none) b j st x <;> rfl
      | some _ =>
        rw [hx, hy] at h
        cases h
  have one : ∀ (op : Cmp) (x : Option String) (p : RPlace T),
      cmpValues op x (rangeLength (fun _ => none) st p) = none := by
    intro op x p
    rw [rangeLength_noHeads]
    cases x <;> rfl
  cases q with
  | ne x y => exact two _ x y h
  | lt x y => exact two _ x y h
  | le x y => exact two _ x y h
  | ltLen i p => exact one _ _ p
  | leLen i p => exact one _ _ p
  | _ => rfl

theorem localValuesSound_noHeads {C P : Type} [Code C P] [BEq P] [PointReading P] (r : ArrivalReading σ P) (c : C) (env : Env)
    (nodeOf : P → Option (Nat × Nat)) (stAt : Nat → Nat → Option (State σ)) (prog : OwnProgram T)
    (pr : Nat → Nat → Query T → Bool) : LocalValuesSound r c env nodeOf stAt noHeads prog pr := by
  intro m s strand f _ prior _ fn j st a _ b q s' _ _ ho hv
  rw [show noHeads fn = fun _ => none from rfl, toValues_noHeads ho] at hv
  cases hv

theorem headersAgree_noHeads {C P : Type} [Code C P] [BEq P] [PointReading P] [DecidableEq T] (r : ArrivalReading σ P) (c : C)
    (env : Env) (nodeOf : P → Option (Nat × Nat)) (stAt : Nat → Nat → Option (State σ)) (prog : OwnProgram T)
    (pr : Nat → Nat → Query T → Bool) (tc : TypeCells T) (val : Machine P → Frame P → Valuation) :
    HeadersAgree r c env nodeOf stAt noHeads prog pr tc val := by
  intro m s strand f _ prior _ fn j st a _ b q s' _ _ ho hv
  rw [show noHeads fn = fun _ => none from rfl, toValues_noHeads ho] at hv
  cases hv

/-- Whether an obligation holds in a frame, decided as `decideStated` decides
what it states. -/
def Obligation.decideIn (σ : RelSetting) (f : RelFrame σ) : Obligation → Bool
  | .defined _ _ t => t.definedIn σ f
  | .scopedDefined _ _ bs t => decideDefinedFrom σ t f bs
  | .holds _ _ s _ => decideStated σ f s
  | .routed _ _ s => decideStated σ f s
  | .entails ps g => !(ps.all (decideStated σ f)) || decideStated σ f g

/-- Whether, at an arrival with a machine's store, the obligation of each
listed question exists and holds in the arrival's frame exactly where the
question holds in the store: both directions of `QueryAgrees`'s
implication, for one frame, decided. -/
def queryAgreesAt [DecidableEq T] (tc : TypeCells T) (b : Body T) (j : Nat) (st : State σ) (a : ArrivalAt σ)
    (val : Valuation) (store : Store) (act : ActId) (qs : List (Query T)) : Bool :=
  qs.all fun q =>
    match q.toObligation b j st with
    | some o => o.decideIn σ.toRelSetting (a.frameOf st) == q.holds tc val store act
    | none => false

end Kernel
