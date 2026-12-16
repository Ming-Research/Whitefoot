import Whitefoot.StateCall
import Whitefoot.Interpreter

/-!
# A program's symbolic code and the states its points hold (part L8)

Part L1's machine runs rows, programs that go on from the values they read,
which cannot be read symbolically. `SymCode` gives, beside a program's code,
how each point's state arises from the states before it: a function's
entry, a step of one point with its acts, a join of several edges, a loop's
header, a call's continuation, or a local invariant. `statesOf` computes
every point's state by those rules, in an order the code gives, each state
from states already computed. Which symbolic code a program's code has is
the construct table's (parts L2 and L5); `Describes` states that a symbolic
code is faithful to the machine, which SAFE-2's assembly concludes, and
`StateLaws` what part L8 takes from the parts that define the setting.
-/

namespace Kernel

/-- How the state at a point arises. -/
inductive Into (σ : StateSetting) (P : Type) where
  /-- A function's entry [STATE-6]. -/
  | entry (sig : EntrySig σ)
  /-- One point's step, with the acts of its edge to this point. -/
  | step (pred : P) (acts : List (Act σ))
  /-- A join of edges, each from a point with its acts, the inputs forking at
  `fork` [STATE-4]. -/
  | join (j : String) (fork : P) (inputs : List (P × List (Act σ)))
  /-- A loop's header, entered from a point with the edge's acts [STATE-5]. -/
  | header (entering : P) (acts : List (Act σ)) (h : HeaderInfo)
  /-- A call's normal continuation, the call made at a point after the acts
  that evaluate its arguments, with the acts that take its result [CALL-6]. -/
  | continuation (call : P) (before : List (Act σ)) (info : CallInfo σ) (after : List (Act σ))
  /-- A local invariant's point [REL-6]. -/
  | invariant (pred : P) (acts : List (Act σ)) (inv : LocalInvariant) (site : String)

/-- A program's symbolic code: how each point's state arises, the points in
an order in which each comes after the points its state is computed from,
each loop header's next-header inputs, and the formation of each header's
invariants [REL-5]. -/
class SymCode (C : Type) (P : outParam Type) (σ : outParam StateSetting) where
  into : C → P → Into σ P
  order : C → List P
  nextInputs : C → P → List (P × List (Act σ))
  formed : C → P → Option Failure

/-- The state at a point from the states before it. -/
def transfer {P : Type} (σ : StateSetting) (derives : State σ → Obligation → Bool)
    (lookup : P → Option (State σ)) : Into σ P → Option (State σ)
  | .entry sig => some (stateAtEntry σ sig)
  | .step p acts => (lookup p).map (·.applyAll acts)
  | .join j f ins =>
    match lookup f, ins.mapM (fun (p, acts) => (lookup p).map (·.applyAll acts)) with
    | some fs, some sts => some (join σ j fs sts)
    | _, _ => none
  | .header p acts h => (lookup p).map fun st => header σ derives (st.applyAll acts) h
  | .continuation p before info after =>
    (lookup p).map fun st => (callContinuation σ (st.applyAll before) info).applyAll after
  | .invariant p acts inv site => (lookup p).map fun st => (st.applyAll acts).localInvariant derives inv site

/-- Every point's state, computed in the code's order by the rules of
chapter 11, part L9 deciding what is derived. -/
def statesOf {C P : Type} {σ : StateSetting} [BEq P] [SymCode C P σ] (c : C)
    (derives : State σ → Obligation → Bool) : List (P × State σ) :=
  (SymCode.order c).foldl (fun acc p =>
    match transfer σ derives (fun q => acc.lookup q) (SymCode.into c p) with
    | some st => (p, st) :: acc
    | none => acc) []

/-- The state at a point. -/
def stateAt {C P : Type} {σ : StateSetting} [BEq P] [SymCode C P σ] (c : C)
    (derives : State σ → Obligation → Bool) (p : P) : Option (State σ) :=
  (statesOf c derives).lookup p

/-- The integer a value holds, in a state's contents. -/
def intIn (memo : List (String × Option Held)) (x : String) : Option Int :=
  match contentIn memo x with
  | some (.owned (.int _ _ z)) => some z
  | _ => none

/-- The place in the store a path of a root names under a valuation: the
root's place, followed by the machine path the symbolic path takes in the
content of the root's version. -/
def placeUnder (σ : StateSetting) (st : State σ) (v : SValuation) (root : String) (path : SPath) :
    Option Place :=
  match v.place root, st.rootVer root with
  | some p, some ver =>
    if path.isEmpty then some p
    else
      let memo := evalAll σ v st
      match contentIn memo ver, st.tyOf ver with
      | some (.owned w), some ty =>
        (walkPath σ (intIn memo) w ty (st.canonPath path)).map fun (q, _) => ⟨p.root, p.path ++ q⟩
      | _, _ => none
  | _, _ => none

/-- What a write leaves at its place under a valuation: the written value,
any value for an effect write, or no value for a consumption. -/
def WriteGives (memo : List (String × Option Held)) (h : Option Held) : WriteKind → Prop
  | .value x => h = contentIn memo x
  | .effect => True
  | .consumed => h = none

/-- An arrival with nothing changed but the store. -/
def ArrivalAt.sameBut {σ : StateSetting} (a a' : ArrivalAt σ) : Prop :=
  a'.entry = a.entry ∧ a'.place = a.place ∧ a'.took = a.took

/-- The concrete effect of one act on an arrival, under the valuation of the
state before it: a write puts what it leaves at the place it names, or, for a
write through a reference, at the place of the path whose condition holds; a
binding's coming to exist puts its value at its root's new place; a branch
edge is taken where the condition's value is that truth; a selection's arm
where its facts hold, and a counted binder's edge likewise; the entry of an
atomic statement's block places the state's root where the object's state is
and gives its new version what the store holds there, the store agreeing
with the arrival before it outside that root, since other strands' statements
may have written the state since then, and the invariants it adds hold there,
which every edge that leaves a block on that object owes [REL-3]; every
other act, a root's leaving scope among them, changes nothing, and each value
it makes has a content, the step's row being defined there. -/
def ActTaken (σ : StateSetting) (st : State σ) (v : SValuation) (a a' : ArrivalAt σ) : Act σ → Prop
  | .write root place w _ =>
    ∃ p h, placeUnder σ st v root place = some p ∧ WriteGives (evalAll σ v st) h (st.canonWrite w) ∧
      a.store.put p h = some a'.store ∧ a.sameBut a'
  | .through ref place w _ =>
    ∃ t p h, t ∈ st.targetsOf st.nodes.length ref ∧ v.holds t.cond = true ∧
      placeUnder σ st v t.root (t.path ++ place) = some p ∧ WriteGives (evalAll σ v st) h (st.canonWrite w) ∧
      a.store.put p h = some a'.store ∧ a.sameBut a'
  | .declare _ root x _ =>
    ∃ p, a'.place root = some p ∧ a.store.put p (contentIn (evalAll σ v st) (st.canon x)) = some a'.store ∧
      a'.entry = a.entry ∧ a'.took = a.took ∧ ∀ r, r ≠ root → a'.place r = a.place r
  | .branch c truth _ =>
    contentIn (evalAll σ v st) (st.canon c) = some (.owned (Owned.bool truth)) ∧ a' = a
  | .arm s arms k site =>
    a' = a ∧ ∀ fact ∈ (st.perform (.arm s arms k site)).facts, st.facts.all (·.id != fact.id) →
      Holds σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history) fact.stated
  | .binder x upper inside site =>
    a' = a ∧ ∀ fact ∈ (st.perform (.binder x upper inside site)).facts, st.facts.all (·.id != fact.id) →
      Holds σ.toRelSetting
        (frameOf σ (st.perform (.binder x upper inside site))
          (evalAll σ v (st.perform (.binder x upper inside site))) a.entry a.store a.history) fact.stated
  | .atomic root ver ty site =>
    ∃ p, a'.place root = some p ∧
      a'.store.get? p = contentIn (evalAll σ v (st.perform (.atomic root ver ty site))) ver ∧
      a'.entry = a.entry ∧ a'.took = a.took ∧ (∀ r, r ≠ root → a'.place r = a.place r) ∧
      (∀ q : Place, q.root ≠ p.root → a'.store.get? q = a.store.get? q) ∧
      ∀ fact ∈ (st.perform (.atomic root ver ty site)).facts, st.facts.all (·.id != fact.id) →
        Holds σ.toRelSetting
          (frameOf σ (st.perform (.atomic root ver ty site))
            (evalAll σ v (st.perform (.atomic root ver ty site))) a'.entry a'.store a'.history) fact.stated
  | act =>
    a' = a ∧ ∀ n ∈ (st.perform act).nodes, st.has n.name = false →
      (contentIn (evalAll σ v (st.perform act)) n.name).isSome = true

/-- The concrete effect of a list of acts: each in turn, from the state the
acts before it leave, under a valuation that covers the arrival before it. -/
inductive ActsTaken (σ : StateSetting) : State σ → List (Act σ) → ArrivalAt σ → ArrivalAt σ → Prop
  | nil (st : State σ) (a : ArrivalAt σ) : ActsTaken σ st [] a a
  | cons (st : State σ) (act : Act σ) (acts : List (Act σ)) (a a' a'' : ArrivalAt σ) (v : SValuation) :
      CoversUnder σ st a v → ActTaken σ st v a a' act → ActsTaken σ (st.perform act) acts a' a'' →
      ActsTaken σ st (act :: acts) a a''

/-- The frame of a function's entry arrival: each parameter by its name,
holding what the arrival's store holds at its place. -/
def entryFrame (σ : StateSetting) (sig : EntrySig σ) (a : ArrivalAt σ) : RelFrame σ.toRelSetting :=
  { entry := a.entry, now := a.store, history := a.history,
    roots := sig.params.filterMap fun (x, ty, _) =>
      match a.place x with
      | some p => (a.store.get? p).map fun h => { name := x, root := p.root, held := h, ty }
      | none => none }

/-- An arrival at a function's entry: each parameter's place holds a value of
its type, each reference parameter's referent root is placed where the
reference's path names, and the requirements hold in the entry frame, as a
caller whose call's obligations were derived gives them [REL-6]. -/
def EntryArrival (σ : StateSetting) (sig : EntrySig σ) (a : ArrivalAt σ) : Prop :=
  a.entry = a.store ∧
  (∀ x ty isRef, (x, ty, isRef) ∈ sig.params → ∃ p h, a.place x = some p ∧ a.store.get? p = some h ∧
    (isRef = false → ∃ w, h = .owned w ∧ σ.typed w ty = true) ∧
    (isRef = true → ∃ q, h = .ref q ∧ a.place (referentName x) = some q)) ∧
  ∀ s ∈ sig.contract.requires, Holds σ.toRelSetting (entryFrame σ sig a) s

/-- What a call's return gives the caller's arrival: only the places the
call's writes name under the valuation change, and the result is the value
a valuation may give the call's result; the callee's postconditions hold in
the frame of the return (`PostconditionsAtReturn`). -/
def CallReturned (σ : StateSetting) (st : State σ) (info : CallInfo σ) (v : SValuation) (a a' : ArrivalAt σ) : Prop :=
  a.sameBut a' ∧
  ∀ p, (∀ w ∈ callWrites σ info, ∀ t ∈ st.targetsOf st.nodes.length w.1, v.holds t.cond = true →
      ∀ q, placeUnder σ st v t.root (t.path ++ w.2) = some q → ¬ q.overlaps p) →
    a'.store.get? p = a.store.get? p

-- spec STATE-5 76fa11ce9f035fe6
/-- An arrival at a loop's header in a later iteration agrees with an earlier
one at every place of a root of the entering state but those the header
lists as written: its content is the earlier content with the written
places, each subscript standing for any value, taken from the later. -/
def UnwrittenKept (σ : StateSetting) (entering : State σ) (h : HeaderInfo) (a a' : ArrivalAt σ) : Prop :=
  a'.place = a.place ∧ a'.entry = a.entry ∧
  ∀ r ∈ entering.roots, ∀ p, a.place r.1 = some p →
    match a.store.get? p, a'.store.get? p, entering.tyOf r.2 with
    | some (.owned o), some (.owned o'), some ty =>
      ((h.writes.filter (·.1 == r.1)).map (·.2)).foldl (fun acc pat => overlay σ acc o' ty pat) o = o'
    | x, y, _ => x = y ∨ h.writes.any (·.1 == r.1)

-- spec STATE-5 7249828fa74b2fcc
/-- A counted loop's binder at its header holds the lower endpoint's value on
entering the loop, and `b + 1`, the next root's value, on a next-header
input. -/
def BinderHolds (σ : StateSetting) (h : HeaderInfo) (entering : State σ) (a : ArrivalAt σ) (next : Bool) : Prop :=
  ∀ b ∈ h.counted, ∃ p q, a.place b.root = some p ∧
    (if next then a.place b.next else (entering.names.lookup b.lower).bind a.place) = some q ∧
    a.store.get? p = a.store.get? q

/-- The arrivals of a symbolic code's points, as its edges and the acts on
them carry an arrival from one point to the next: the entry of a function;
a step's edge; a join's input `i`, which records that the join took it; the
header's entering edge and each next-header input; a call's return; and a
local invariant's point, which makes no step. -/
inductive SymRun {C P : Type} (σ : StateSetting) [BEq P] [SymCode C P σ] (c : C)
    (derives : State σ → Obligation → Bool) : P → ArrivalAt σ → Prop
  | entry (p : P) (sig : EntrySig σ) (a : ArrivalAt σ) :
      SymCode.into c p = .entry sig → EntryArrival σ sig a → SymRun σ c derives p a
  | step (p q : P) (acts : List (Act σ)) (st : State σ) (a a' : ArrivalAt σ) :
      SymCode.into c q = .step p acts → stateAt c derives p = some st → SymRun σ c derives p a →
      ActsTaken σ st acts a a' → SymRun σ c derives q a'
  | join (q : P) (j : String) (fork : P) (inputs : List (P × List (Act σ))) (i : Nat) (p : P)
      (acts : List (Act σ)) (st : State σ) (a a' : ArrivalAt σ) :
      SymCode.into c q = .join j fork inputs → inputs[i]? = some (p, acts) → stateAt c derives p = some st →
      SymRun σ c derives p a → ActsTaken σ st acts a a' →
      SymRun σ c derives q { a' with took := fun x => if x == j then some i else a'.took x }
  | headerEnter (q p : P) (acts : List (Act σ)) (h : HeaderInfo) (st : State σ) (a a' : ArrivalAt σ) :
      SymCode.into c q = .header p acts h → stateAt c derives p = some st → SymRun σ c derives p a →
      ActsTaken σ st acts a a' → BinderHolds σ h (st.applyAll acts) a' false → SymRun σ c derives q a'
  | headerNext (q p e : P) (acts eacts : List (Act σ)) (h : HeaderInfo) (st est : State σ)
      (prev a a' : ArrivalAt σ) :
      SymCode.into c q = .header e eacts h → (p, acts) ∈ SymCode.nextInputs c q →
      stateAt c derives e = some est → stateAt c derives p = some st → SymRun σ c derives q prev →
      SymRun σ c derives p a → ActsTaken σ st acts a a' → UnwrittenKept σ (est.applyAll eacts) h prev a' →
      BinderHolds σ h (est.applyAll eacts) a' true → SymRun σ c derives q a'
  | continuation (q p : P) (before after : List (Act σ)) (info : CallInfo σ) (st : State σ)
      (a a1 a2 a' : ArrivalAt σ) (v : SValuation) (params : List (RootEntry σ.toRelSetting))
      (result : RootEntry σ.toRelSetting) :
      SymCode.into c q = .continuation p before info after → stateAt c derives p = some st →
      SymRun σ c derives p a → ActsTaken σ st before a a1 →
      CoversUnder σ (st.applyAll before) a1 v → CallReturned σ (st.applyAll before) info v a1 a2 →
      PostconditionsAtReturn σ info (returnFrame σ params result a1.store a2.store a2.history) →
      ActsTaken σ (callContinuation σ (st.applyAll before) info) after a2 a' → SymRun σ c derives q a'
  | invariant (q p : P) (acts : List (Act σ)) (inv : LocalInvariant) (site : String) (st : State σ)
      (a a' : ArrivalAt σ) :
      SymCode.into c q = .invariant p acts inv site → stateAt c derives p = some st →
      SymRun σ c derives p a → ActsTaken σ st acts a a' → SymRun σ c derives q a'

/-- The machines of an execution from the start, newest first, each a step
of some strand the inputs allow from the one after it. -/
def Execution {C P : Type} [Code C P] (c : C) (env : Env) : List (Machine P) → Prop
  | [] => False
  | [m] => m = Machine.start c
  | m' :: m :: rest => (∃ s, stepBy c env m s = some m') ∧ Execution c env (m :: rest)

-- spec STATE-1 6b86ef172e8ca499
/-- A symbolic code describes a program's code when every execution, read at
each arrival of each of its activations at a symbolic point (`arrivals`),
is a symbolic run there: each arrival's activation, its store, the
iteration of each enclosing loop and the edges it took are what the run
gives. A run's entry takes its requirements as holding and a run's
continuation its callee's postconditions, so this is SAFE-2's assembly's
conclusion, by induction on the execution: the construct table's parts
(L2, L5) prove that each machine row taken from an arrival is its symbolic
step's acts, `StepStaysCovered` covers the earlier arrivals, part L7's
`OwedInstancesHold` gives the requirements at each call, and
`ExitDerivedGivesReturn` the postconditions at each return from a function
whose body the program gives, from the callee's exit arrival that
`StepStaysCovered` covers, carried from the callee's entry and exit stores
to the caller's. `arrivals` receives the execution's machines as `Execution`
lists them, newest first, and reads them from its start through `fromStart`
(`Arrivals.lean`). -/
def Describes {C P C' P' : Type} (σ : StateSetting) [BEq P] [SymCode C P σ] [Code C' P'] (sym : C)
    (code : C') (env : Env) (derives : State σ → Obligation → Bool)
    (arrivals : List (Machine P') → List (P × ArrivalAt σ)) : Prop :=
  ∀ ms, Execution code env ms → ∀ x ∈ arrivals ms, SymRun σ sym derives x.1 x.2

/-- What part L8 takes from the parts that define its setting: the theory
step is sound and `theorySup` its least bound (L9); a row's result facts
hold of its Result value where its Domain admits the operands (L5); a value
of a type lies in its range and holds one of its variants, and a measure's
facts hold of the value it measures (L3); and a carried invariant holds of
every value of its type (L11). -/
structure StateLaws (σ : StateSetting) : Prop where
  theory_sound : ∀ (fs : List Rel) (f : RelFrame σ.toRelSetting),
    σ.theoryContra fs = true → ¬ ∀ r ∈ fs, evalRel σ.toRelSetting f r = some true
  theory_sup : TheorySup σ
  row_facts : ∀ (r : String) (args : List Term) (res : Term) (ws : List Owned) (z : Owned)
      (f : RelFrame σ.toRelSetting),
    σ.apply r ws = some z → args.mapM (fun t => evalVal σ.toRelSetting f t) = some (ws.map Val.ofOwned) →
    evalVal σ.toRelSetting f res = some (Val.ofOwned z) →
    ∀ rel ∈ σ.rowFacts r args res, evalRel σ.toRelSetting f rel = some true
  ranges : ∀ (w : Owned) (ty : σ.Ty) (lo hi : Int), σ.typed w ty = true → σ.range ty = some (lo, hi) →
    ∃ b s z, w = .int b s z ∧ lo ≤ z ∧ z ≤ hi
  variants : ∀ (w : Owned) (ty : σ.Ty) (vs : List String), σ.typed w ty = true → σ.variants ty = some vs →
    ∃ hp t ps, w = .agg hp t ps ∧ t < vs.length
  measures : ∀ (ty : σ.Ty) (m : String) (x y : Term) (f : RelFrame σ.toRelSetting) (w : Owned) (z : Int),
    evalVal σ.toRelSetting f x = some (Val.ofOwned w) → σ.measure ty m w = some z →
    evalVal σ.toRelSetting f y = some (.int z) →
    ∀ rel ∈ σ.measureFacts ty m x y, evalRel σ.toRelSetting f rel = some true
  carried : ∀ (c : σ.Carried) (f : RelFrame σ.toRelSetting) (e : RootEntry σ.toRelSetting) (w : Owned),
    (σ.carriedClause c).1 = e.name → e.held = .owned w → σ.typed w e.ty = true →
    Holds σ.toRelSetting { f with roots := e :: f.roots } (σ.carriedClause c).2

end Kernel
