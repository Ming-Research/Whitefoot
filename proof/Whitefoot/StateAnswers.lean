import Whitefoot.ReadyArrivals
import Whitefoot.Realizes
import Whitefoot.RelSubstitution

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
them (`ProvesHolds`): where the derivation is sound, and each running frame
is an arrival the state at its node covers, in whose frame each question's
obligation holds only where the question does (`QueryAgrees`). A state that
covers an arrival describes the arrival's frame (`ArrivalAt.models_of_covers`),
so a sound derivation's yes holds there.

The translation reads only what a body records: the binding a captured
value is read from (`Body.syms`), a place's root and its subscript steps,
and the state's names, roots and types. A captured value is the binding's
value where the node forms the place; a question about a place formed
earlier, whose binding has been written since, gets the binding's current
value, which `QueryAgrees` then does not admit. A loop header's identity, a
captured value no binding gives, a variant and a field step have no
obligation, so the derivation answers no; `apart` is part L6's `rowApart`.
-/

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
    match st.roots.lookup r with
    | none => none
    | some ver =>
      match a.place r with
      | none => none
      | some p =>
        match a.store.get? p with
        | none => none
        | some h =>
          match st.tyOf ver with
          | none => none
          | some ty => some { name := n, root := p.root, held := h, ty }

/-- The frame an obligation at an arrival is read in, over the state's
source names [REL-3]: the arrival's stores and history, and each name the
state binds with what its root holds at the arrival. -/
def frameOf (a : ArrivalAt σ) (st : State σ) : RelFrame σ.toRelSetting :=
  { entry := a.entry, now := a.store, history := a.history,
    roots := st.names.filterMap fun x => a.rootEntry st x.1 }

theorem rootEntry_some {a : ArrivalAt σ} {st : State σ} {n : String} {e : RootEntry σ.toRelSetting}
    (h : a.rootEntry st n = some e) :
    e.name = n ∧ ∃ r ver p, st.names.lookup n = some r ∧ st.roots.lookup r = some ver ∧
      a.place r = some p ∧ a.store.get? p = some e.held := by
  unfold rootEntry at h
  split at h
  next => cases h
  next r hr =>
    split at h
    next => cases h
    next ver hv =>
      split at h
      next => cases h
      next p hp =>
        split at h
        next => cases h
        next held hg =>
          split at h
          next => cases h
          next ty _ =>
            cases h
            exact ⟨rfl, r, ver, p, hr, hv, hp, hg⟩

/-- A state that covers an arrival describes the arrival's frame: the
valuation that covers it gives each name's root the content the arrival's
store holds [STATE-1]. -/
theorem models_of_covers {st : State σ} {a : ArrivalAt σ} (h : Covers σ st a) :
    Models σ st (a.frameOf st) := by
  unfold Covers CoversUnder at h
  obtain ⟨v, _, _, hch, hroots, hfacts⟩ := h
  unfold Models ModelsUnder
  refine ⟨v, hch, ?_, hfacts⟩
  intro e he
  have he' : e ∈ st.names.filterMap (fun x => a.rootEntry st x.1) := he
  obtain ⟨x, _, hn⟩ := List.mem_filterMap.mp he'
  obtain ⟨hname, r, ver, p, hr, hv, hp, hg⟩ := rootEntry_some hn
  obtain ⟨p', hp', hg'⟩ := hroots (r, ver) (RelSubst.mem_of_lookup hv)
  have hpp : some p = some p' := hp.symm.trans hp'
  have hgp : a.store.get? p' = some e.held := by
    rw [← Option.some.inj hpp]
    exact hg
  have hg'' : a.store.get? p' = contentIn (evalAll σ v st) ver := hg'
  refine ⟨r, ver, ?_, hv, ?_⟩
  · rw [hname]
    exact hr
  · rw [← hg'']
    exact hgp

end ArrivalAt

variable {σ : StateSetting} {T : Type}

/-- The term of a captured value at a node: the source name the state binds
to the binding the body reads the value from (`Body.syms`). A captured value
no binding gives, a literal's or a loop header's identity, has none. -/
def symTerm (b : Body T) (st : State σ) (i : Sym) : Option Term :=
  match i with
  | .at _ => (b.syms.find? (·.1 == i)).bind fun (_, x) => (st.sourceNameOf x).map Term.name
  | .header .. => none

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

/-- Each subscript below a base selects its element at the captured offset
[OP-4]. A descriptor step names the type's measure [WIN-1, TYPE-12]. -/
def stepsTerm (b : Body T) (st : State σ) : Term × σ.Ty → List (StepR T) → Option (Term × σ.Ty)
  | acc, [] => some acc
  | (t, ty), .index _ i :: rest =>
    match symTerm b st i, σ.element ty with
    | some it, some ety => stepsTerm b st (Term.index t it, ety) rest
    | _, _ => none
  | (t, ty), .measure k :: rest =>
    let m := if k == Layout.len then "len" else if k == Layout.cap then "cap" else "head"
    if k ≤ Layout.head && σ.hasMeasure ty m then stepsTerm b st (.measure t m, σ.int 64 false) rest
    else none
  | _, _ :: _ => none

/-- The term of a place at a state, with its type. In addition to resolved
paths, `boundedIn` asks about the written place including its initial
referent step [REF-1, OP-4]. -/
def placeTerm (b : Body T) (st : State σ) (p : RPlace T) : Option (Term × σ.Ty) :=
  (rootTerm st p.root).bind fun (t, ty) =>
    match p.root, p.steps with
    | .binding x, .deref :: rest =>
      if b.isRef x then (σ.referent ty).bind fun rt => stepsTerm b st (.deref t, rt) rest
      else none
    | _, _ => stepsTerm b st (t, ty) p.steps

/-- The name `fixedLen` reads a type's `len` under, which no source name
spells. -/
def lenProbe : String := "%len"

/-- The `len` every value of a type has, where the type's Measures cell
states that `len` equals one literal [TYPE-12]. The cell's facts hold of
every value of the type (`StateLaws.measures`), and this one names no value,
so the length it fixes does not depend on the value; no value is passed to
read it. -/
def fixedLen (σ : StateSetting) (ty : σ.Ty) (base : Term) : Option Term :=
  (σ.measureFacts ty "len" base (.name lenProbe)).findSome? fun
    | .cmp .eq (.name y) (.lit bits signed z) => if y == lenProbe then some (.lit bits signed z) else none
    | _ => none

/-- The `len` of a base of a type [WIN-1]: the literal its type fixes
(`fixedLen`), and otherwise the base's measure. -/
def lenTerm (σ : StateSetting) (ty : σ.Ty) (base : Term) : Term :=
  (fixedLen σ ty base).getD (.measure base "len")

/-- The obligation that two terms compare. -/
def cmpObligation (op : Cmp) : Option Term → Option Term → Option Obligation
  | some a, some c => some (.entails [] (.rel (.cmp op a c)))
  | _, _ => none

/-- The obligation that a term compares with a base's `len`. -/
def lenObligation (σ : StateSetting) (op : Cmp) : Option Term → Option (Term × σ.Ty) → Option Obligation
  | some a, some (t, ty) => some (.entails [] (.rel (.cmp op a (lenTerm σ ty t))))
  | _, _ => none

-- spec OWN-7 18ea38e63dd9d22d
-- spec OP-4 1c0cac0e07344a56
/-- The obligation a question of chapter 7's judgments is at a node, over
the names its state reads: two captured values distinct [OWN-7], one below
or at most another, and a subscript's offset below its base's `len`, or a
range's end at most it [OP-4, REF-4]. Only a value-independent equality in
the type's Measures cell makes `len` a literal. `fixedLen` passes a fresh term
for the result, with no sample `Owned` value. Otherwise the comparison reads
the measure of the actual base. A variant question and `apart` have no
obligation here. Part L6's `rowApart` answers the latter. -/
def Query.toObligation (b : Body T) (st : State σ) : Query T → Option Obligation
  | .ne x y => cmpObligation .ne (symTerm b st x) (symTerm b st y)
  | .lt x y => cmpObligation .lt (symTerm b st x) (symTerm b st y)
  | .le x y => cmpObligation .le (symTerm b st x) (symTerm b st y)
  | .ltLen i p => lenObligation σ .lt (symTerm b st i) (placeTerm b st p)
  | .leLen i p => lenObligation σ .le (symTerm b st i) (placeTerm b st p)
  | .variant .. => none
  | .apart .. => none

-- spec OWN-7 18ea38e63dd9d22d
-- spec OP-4 072ad8df9353bf66
/-- The answers part L8 gives chapter 7's questions: at node `j` of function
`fn`, whose state `stAt` gives, a question is answered yes exactly where its
obligation is derived there by the one derivation [DER-1]; a question with
no obligation, at a node with no state or of no function, is answered no. -/
def prOfStates (derives : State σ → Obligation → Bool) (prog : Program T)
    (stAt : Nat → Nat → Option (State σ)) (fn j : Nat) (q : Query T) : Bool :=
  match stAt fn j, prog[fn]? with
  | some st, some b =>
    match q.toObligation b st with
    | some o => derives st o
    | none => false
  | _, _ => false

/-- How to read STATE-1 arrivals for a code. Hidden source bindings can
have different machine names. The history and join inputs belong to the
execution, and a referent root is at the place its reference names. -/
structure ArrivalReading (σ : StateSetting) (P : Type) where
  history : Array Event → σ.History
  joinOf : P → Option String
  preds : P → List P
  referent : String → Option String
  binding : String → String

/-- Read the current activation from the records made on reaching this
machine [STATE-1]. Require the record before using `arrivalRead`, whose
default for an absent activation would otherwise use the current store. -/
def ArrivalReading.readAt {P : Type} [BEq P] (r : ArrivalReading σ P)
    (w : ArrivalState P) (s : StrandId) (f : Frame P) (m : Machine P) : Option (ArrivalAt σ) := do
  let record ← w s f.act
  guard (record.last == f.point)
  let a := arrivalRead σ r.history r.referent (some w) s f m
  return { a with place := fun x => a.place (r.binding x) }

/-- The state and arrival at the end of this particular execution prefix
[STATE-1]. Its last index in start order equals the number of preceding
machines. -/
def ArrivalReading.aligned {P : Type} [BEq P] (r : ArrivalReading σ P)
    (nodeOf : P → Option (Nat × Nat)) (stAt : Nat → Nat → Option (State σ))
    (m : Machine P) (s : StrandId) (f : Frame P) (prior : List (Machine P)) :
    Option (Nat × Nat × State σ × ArrivalAt σ) := do
  let (fn, j) ← nodeOf f.point
  let st ← stAt fn j
  let records := arrivalRecords r.joinOf r.preds (fromStart (m :: prior))
  let w ← records[prior.length]?
  let a ← r.readAt w s f m
  return (fn, j, st, a)

/-- Every running frame must have a recorded prefix. This connects
`RunningFrame` (whose `Reaches` allows host steps) to `Execution` (strand
steps). Every such prefix must have a state and a record for the current
activation, covered even at nodes with no questions [STATE-1]. -/
def RunningCovered {C P : Type} [Code C P] [BEq P] (r : ArrivalReading σ P)
    (c : C) (env : Env) (nodeOf : P → Option (Nat × Nat)) (stAt : Nat → Nat → Option (State σ)) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (strand : Strand P) (f : Frame P),
    RunningFrame c env m s strand f →
    (∃ prior, Execution c env (m :: prior)) ∧
    ∀ prior, Execution c env (m :: prior) →
      match r.aligned nodeOf stAt m s f prior with
      | some (_, _, st, a) => Covers σ st a
      | none => False

/-- Check the claim on each aligned occurrence. `RunningCovered` supplies
the prefix and successful lookup required to apply it [STATE-1]. -/
def AtRunningArrivals {C P : Type} [Code C P] [BEq P] (r : ArrivalReading σ P)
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
instead establish the obligation there directly. -/
def LocalDerivationSound {C P : Type} [Code C P] [BEq P] (r : ArrivalReading σ P)
    (c : C) (env : Env) (nodeOf : P → Option (Nat × Nat)) (stAt : Nat → Nat → Option (State σ))
    (prog : Program T) (pr : Nat → Nat → Query T → Bool) (derives : State σ → Obligation → Bool) : Prop :=
  AtRunningArrivals r c env nodeOf stAt fun _ _ fn j st a =>
    ∀ (b : Body T) (q : Query T) (o : Obligation),
      prog[fn]? = some b → pr fn j q = true → q.toObligation b st = some o →
      derives st o = true → Models σ st (a.frameOf st) →
        ObligationHolds σ.toRelSetting (a.frameOf st) o

/-- Translation preserves truth from this very arrival's named frame to
the ownership question in its machine store [OWN-7, OP-4]. -/
def QueryAgrees {C P : Type} [Code C P] [BEq P] [DecidableEq T] (r : ArrivalReading σ P)
    (c : C) (env : Env) (nodeOf : P → Option (Nat × Nat)) (stAt : Nat → Nat → Option (State σ))
    (prog : Program T) (pr : Nat → Nat → Query T → Bool) (tc : TypeCells T)
    (val : Machine P → Frame P → Valuation) : Prop :=
  AtRunningArrivals r c env nodeOf stAt fun m f fn j st a =>
    ∀ (b : Body T) (q : Query T) (o : Obligation),
      prog[fn]? = some b → pr fn j q = true → q.toObligation b st = some o →
      ObligationHolds σ.toRelSetting (a.frameOf st) o → q.holds tc (val m f) m.store f.act = true

/-- Every affirmative answer of `pr` must come from the translated state
derivation. Coverage gives the named model by `ArrivalAt.models_of_covers`,
local soundness gives the obligation and agreement gives the machine
answer [STATE-1, OWN-7]. This also applies to `prOfStates` itself. -/
def ProvesHoldsOfCover : Prop :=
  ∀ (C P T : Type) [Code C P] [BEq P] [DecidableEq T] (σ : StateSetting) (r : ArrivalReading σ P)
    (c : C) (env : Env) (tc : TypeCells T) (prog : Program T) (derives : State σ → Obligation → Bool)
    (stAt : Nat → Nat → Option (State σ)) (nodeOf : P → Option (Nat × Nat))
    (val : Machine P → Frame P → Valuation) (pr : Nat → Nat → Query T → Bool),
    (∀ fn j q, pr fn j q = true → prOfStates derives prog stAt fn j q = true) →
    RunningCovered r c env nodeOf stAt →
    LocalDerivationSound r c env nodeOf stAt prog pr derives →
    QueryAgrees r c env nodeOf stAt prog pr tc val →
    ProvesHolds c env tc pr nodeOf val

/-- Whether an obligation holds in a frame, decided as `decideStated` decides
what it states. -/
def Obligation.decideIn (σ : RelSetting) (f : RelFrame σ) : Obligation → Bool
  | .defined _ _ t => t.definedIn σ f
  | .holds _ _ s _ => decideStated σ f s
  | .routed _ _ s => decideStated σ f s
  | .entails ps g => !(ps.all (decideStated σ f)) || decideStated σ f g

/-- Whether, at an arrival with a machine's store, the obligation of each
listed question exists and holds in the arrival's frame exactly where the
question holds in the store: both directions of `QueryAgrees`'s
implication, for one frame, decided. -/
def queryAgreesAt [DecidableEq T] (tc : TypeCells T) (b : Body T) (st : State σ) (a : ArrivalAt σ)
    (val : Valuation) (store : Store) (act : ActId) (qs : List (Query T)) : Bool :=
  qs.all fun q =>
    match q.toObligation b st with
    | some o => o.decideIn σ.toRelSetting (a.frameOf st) == q.holds tc val store act
    | none => false

end Kernel
