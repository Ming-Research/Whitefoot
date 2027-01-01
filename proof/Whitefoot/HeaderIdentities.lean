module

public import Whitefoot.Realizes
public import Whitefoot.StateCode

/-!
# What a state says of the identities a loop head names (REF-1, parts L4, L8 and L9)

At a loop head chapter 7 describes a reference variable the body may rebind
by its static path shape, with an opaque identity in place of each captured
offset (`Sym.header`). Chapter 8 describes the same variable there by the
summary of its root (`HeaderInfo.summaryName`), whose targets name a value of
the state for each subscript of a known path. This file reads an identity as that value
(`identityIn`), and so gives each identity an integer from the valuation
under which the state covers an arrival (`identityVal`).

The statements below say what chapter 7 asks of that valuation where the two
views describe the same targets (`DescribesTarget`): on each arrival at the
head it makes the description of a valid variable select what the variable
holds (`HeadDescriptionSelects`), and until the next arrival at that head no
step changes an identity's value (`HeadIdentitiesKept`). A question that
names an identity is then true where the clause over the state's values is
(`HeadAnswersAgree`). `StateProof/Identities.lean` proves them.

An identity inside a key set (`Sym.keyed`) is read as no value: a head
describes every key set of one variable by one identity per position. Nor is
an endpoint of a run, or an offset below a known prefix: a summary holds the
variable's run, or its place below that prefix, as one saved reference. The
length of a run is a value all the same, the element count of that reference
(`rangeLength`).
-/

@[expose] public section


namespace Kernel

variable {σ : StateSetting} {T : Type}

/-! ## The value an identity is -/

/-- An opened state and a formal referent both have a synthetic name.
Only the latter has the parameter's record. Ordinary source names contain
neither the referent suffix nor the constant prefix. -/
def SRoot.isRootOf (st : State σ) (x : String) : SRoot → Bool
  | .binding y => x == y && (st.formal? x).isNone && !x.endsWith "^" && !x.startsWith "const "
  | .refParam y => (st.formal? x).any fun d => d.parameter == y
  | .constant c => x == State.constRootName c
  | .state y => x == referentName y && (st.formal? x).isNone

/-- Whether a step of a state's path is of the kind a tag names. The number
of a field is its layout's and is not compared. -/
def SStep.hasTag : SStep → StepTag → Bool
  | .field _, .field _ | .payload .., .payload .. | .index _, .index => true
  | _, _ => false

/-- The value a target names at the end of a sequence of step kinds: the
subscript of an index step. A summary holds a run as the one reference its
variable has, so an endpoint of a run has none. -/
def RefTarget.identity (t : RefTarget) (path : List StepTag) (e : Nat) : Option String :=
  if ((t.path.zip path).all fun p => p.1.hasTag p.2) && decide (path.length ≤ t.path.length) then
    match e, (t.path.take path.length).getLast? with
    | 0, some (.index k) => some k
    | _, _ => none
  else none

/-- The targets of a summary. -/
def State.summaryOf (st : State σ) (name : String) : List RefTarget :=
  match st.node? name with
  | some ⟨_, .val (.summary ts), _⟩ => ts
  | _ => []

/-- The name of the summary a head gives a root, by the head's name. -/
def headSummary (head root : String) : String := head ++ " " ++ root ++ " summary"

/-- The value of a state an identity is, `heads` naming the loop heads of
the state by their nodes: what each target of the holder's summary with the
identity's root and step kinds names there, where they name one value. -/
def identityIn (heads : Nat → Option String) (st : State σ) : Sym → Option String
  | .at _ => none
  | .header l g root path e =>
    if (Sym.header l g root path e).keyed then none
    else
      match heads l with
      | none => none
      | some h =>
        match ((st.summaryOf (headSummary h g)).filterMap fun t =>
          if root.isRootOf st t.root then t.identity path e else none).eraseDups with
        | [x] => if st.isVal x then some x else none
        | _ => none

/-- The integers the identities have under a valuation of a state's values;
any other symbol, and an identity with no integer there, has the number
`rest` gives it. -/
def identityVal (heads : Nat → Option String) (st : State σ) (v : SValuation) (rest : Valuation) : Valuation :=
  fun i =>
    match (identityIn heads st i).bind (contentIndex (evalAll σ v st)) with
    | some z => z.toNat
    | none => rest i

/-- The value of a state that is the element count of the range a value holds.
Where the range is read through a head's choice, the relations of the state
read the count under that choice, so that value comes first. -/
def State.extentOf (st : State σ) (x : String) : Option String :=
  let counts : SNode σ → Bool := fun n => match n.kind with
    | .val (.extent y) => y == x
    | _ => false
  let read : SNode σ → Bool := fun n => match n.kind with
    | .val (.guarded _ (some y)) => (st.node? y).any counts
    | _ => false
  match st.nodes.find? read with
  | some n => some n.name
  | none => (st.nodes.find? counts).map (·.name)

/-- Whether the first steps of a path are of the kinds a storage path has, and
one step, the selector, follows them. -/
def SPath.beforeSelector (storage : SPath) (path : List StepTag) : Bool :=
  storage.length + 1 == path.length && (storage.zip path).all fun p => p.1.hasTag p.2

/-- The value of a state that is the length of a range a head describes: the
element count of the run the holder's summary holds. The path ends in the two
identities of its last step, and the summary has one target, a run selected
in the storage the steps before the last name, so the path describes all the
holder may hold. -/
def rangeLength (heads : Nat → Option String) (st : State σ) (p : RPlace T) : Option String :=
  match p.steps.getLast? with
  | some (.range _ (.header l g root path 0) (.header l' g' root' path' 1)) =>
    if l == l' && g == g' && root == root' && path == path' && root == p.root && path == p.steps.map StepR.tag &&
        !(Sym.header l g root path 0).keyed then
      match heads l with
      | none => none
      | some h =>
        match st.summaryOf (headSummary h g) with
        | [t] =>
          if root.isRootOf st t.root && t.capture.isRun && t.path.beforeSelector path then
            st.extentOf (headSummary h g)
          else none
        | _ => none
    else none
  | _ => none

/-! ## The two views' targets -/

/-- Whether a valuation gives each symbol the integer of the value paired
with it, where that value holds one. -/
def Follows (memo : List (String × Option Held)) (val : Valuation) (names : List (Sym × String)) : Prop :=
  ∀ e ∈ names, ∀ z, contentIndex memo e.2 = some z → val e.1 = z.toNat

/-- What a target's one path names in a store, before its selector: the place
of its root, or the place its path selects from there. -/
def RefTarget.StoredAt (t : RefTarget) (st : State σ) (v : SValuation) (s : Store) (q : Place) : Prop :=
  ∃ p ver ty parent, v.place t.root = some p ∧ st.rootVer t.root = some ver ∧ st.tyOf ver = some ty ∧
    (match st.projectionOf t.root with
      | none => some (.ref p)
      | some c => contentIn (evalAll σ v st) c) = some parent ∧
    (t.path = [] ∧ q = p ∨
      selectedPlace σ s (contentIndex (evalAll σ v st)) ty parent t.path = some q)

/-- Whether a location of chapter 7's view describes a target of a state's
summary: a target its path gives whole, and a path whose steps name the same
storage, their offsets the identities of the target's subscripts. A target
the summary saved, a run or a place below a known one, has no path of its own
to compare. That steps with equal offsets name one place in both views is part
L3's: the two views read one layout. -/
def DescribesTarget (tc : TypeCells T) (heads : Nat → Option String) (st : State σ) (v : SValuation) (s : Store)
    (act : ActId) (t : RefTarget) (l : Loc T) : Prop :=
  ∃ p : RPlace T, l = .path p ∧ t.capture = .plain ∧
    (∀ e ∈ (p.steps.flatMap StepR.syms).zip t.path.subscripts, identityIn heads st e.1 = some e.2) ∧
    ∀ val, Follows (evalAll σ v st) val ((p.steps.flatMap StepR.syms).zip t.path.subscripts) →
      ∀ q, t.StoredAt st v s q →
        concretize tc val s act p = some (.one q) ∧ (Loc.path p : Loc T).boundedAt tc val s act = true

/-! ## The statements -/

/-- On each arrival at a loop head, the integers the state gives the head's
identities make the description of a valid variable the loop may rebind
select what the variable holds (`holderSelected`), as the first clause of
`CapturesCarried` asks, and through storage of the right types
(`holderLocated`) where the description is typed, as `HeaderLayouts` asks.
The two views describe the same targets: each target of the summary of the
variable's root has a location of the variable that describes it. A variable
that holds a run is not spoken of: the state has no value for the ends of the
run (`DescribesTarget`). -/
def HeadDescriptionSelects : Prop :=
  ∀ (σ : StateSetting) (T : Type) [DecidableEq T] (tc : TypeCells T)
    (heads : Nat → Option String) (entering input : State σ) (h : HeaderInfo) (a : ArrivalAt σ)
    (prior : SValuation → Prop) (w : SValuation) (rest : Valuation) (act : ActId) (ls : List HeaderLoc)
    (g : Holder T),
    FromHeader entering input h a prior w → (g.name, ls) ∈ h.summaries →
    a.place g.name = some (Place.binding act g.name) →
    σ.refValid a.history (Place.binding act g.name).root = true →
    (∀ t ∈ (headerSummaries entering h).targetsOf (headerSummaries entering h).nodes.length (h.summaryName g.name),
      ∃ l ∈ g.targets, DescribesTarget tc heads (headerSummaries entering h) w a.store act t l) →
    holderSelected tc (identityVal heads (headerSummaries entering h) w rest) a.store act g = true ∧
      ∀ rt : Root → Option T,
        (∀ l ∈ g.targets,
          l.knownTyped tc (identityVal heads (headerSummaries entering h) w rest) a.store rt act = true) →
        holderLocated tc (identityVal heads (headerSummaries entering h) w rest) a.store rt act g = true

/-- What a run's arrivals take of the code's states: each point a run reaches
has a state, which is well formed, and the acts, joins and calls of each edge are formed in the
states they are applied to. `CodeFormed`, which `acceptedCodeFormed` proves of
an accepted program, checks these at each point of the code's order, and
`accepted_states` gives those points well-formed states. `DescribeProof.acceptedTransfersFormed`
combines them for the source reading. -/
structure TransfersFormed {C P : Type} (σ : StateSetting) [BEq P] [SymCode C P σ] (c : C)
    (derives : State σ → Obligation → Bool) : Prop where
  state : ∀ {good : P → ArrivalAt σ → (SValuation → Prop) → Prop} p a ins,
    SymRun σ c derives good p a ins → ∃ st, stateAt c derives p = some st ∧ st.WellFormed = true
  step : ∀ q p acts st, SymCode.into c q = .step p acts → stateAt c derives p = some st → st.actsFormed acts = true
  join : ∀ q j f ins p acts st, SymCode.into c q = .join j f ins → (p, acts) ∈ ins →
    stateAt c derives p = some st → st.actsFormed acts = true ∧ (st.applyAll acts).namesJoin j = false
  header : ∀ q p acts h st, SymCode.into c q = .header p acts h → stateAt c derives p = some st →
    st.actsFormed acts = true
  call : ∀ q p before after (info : CallInfo σ) st, SymCode.into c q = .continuation p before info after →
    stateAt c derives p = some st → st.actsFormed before = true ∧ info.formedIn (st.applyAll before) = true ∧
      (callContinuation σ (st.applyAll before) info).actsFormed after = true
  invariant : ∀ q p acts inv site st, SymCode.into c q = .invariant p acts inv site →
    stateAt c derives p = some st → st.actsFormed acts = true

/-- The arrival an arrival of a run at `q` comes from, with the state whose
values both read: the arrival at a point before `q` on an edge into it, the
arrival at `q` that another source's step left there, and, at a loop head on
a back edge, the head's previous arrival, with the state on entering the
loop. The last holds the values of every loop around the head and none the
head gives anew on each arrival. -/
inductive ComesFrom {C P : Type} (σ : StateSetting) [BEq P] [SymCode C P σ] (c : C)
    (derives : State σ → Obligation → Bool) (q : P) : P → State σ → Prop
  | edge (p : P) (st : State σ) : p ∈ (SymCode.into c q).incoming → stateAt c derives p = some st →
      ComesFrom σ c derives q p st
  | other (st : State σ) : stateAt c derives q = some st → ComesFrom σ c derives q q st
  | again (e : P) (eacts : List (Act σ)) (h : HeaderInfo) (est : State σ) :
      SymCode.into c q = .header e eacts h → stateAt c derives e = some est →
      ComesFrom σ c derives q q (est.applyAll eacts)

/-- Along a run no step changes an identity's value: an arrival that is not
at a function's entry comes from an earlier one of the run, whose valuation
gives every value of the state they share, and so every identity named
there, the content it has now. Only the head an identity belongs to gives it
a value again, on the next arrival there, whose shared state is the one on
entering that loop. This is the second clause of `CapturesCarried` for the
identities of loop heads. -/
def HeadIdentitiesKept : Prop :=
  ∀ {C P : Type} (σ : StateSetting) [BEq P] [SymCode C P σ] (c : C) (derives : State σ → Obligation → Bool)
    (good : P → ArrivalAt σ → (SValuation → Prop) → Prop) (q : P) (a : ArrivalAt σ) (inputs : SValuation → Prop),
    StateLaws σ → TransfersFormed σ c derives →
    SymRun σ c derives good q a inputs →
    (∃ sig, SymCode.into c q = .entry sig) ∨
      ∀ w, inputs w → ∃ p b prior s v, SymRun σ c derives good p b prior ∧ prior v ∧ ComesFrom σ c derives q p s ∧
        KeepsInputs s v w ∧
        ∀ heads rest, identityVal heads s w rest = identityVal heads s v rest

/-- A larger state with the same formal roots reads the identities a smaller
one names as the same values, so the state at a head, and at each point after it, gives them the
integers the head's summaries have. -/
def HeadIdentitiesReadAlike : Prop :=
  ∀ (σ : StateSetting) (st st' : State σ) (v : SValuation) (heads : Nat → Option String) (rest : Valuation)
    (i : Sym), st.WellFormed = true → st'.WellFormed = true → (∀ n ∈ st.nodes, n ∈ st'.nodes) →
    (∀ r, st'.formal? r = st.formal? r) → (identityIn heads st i).isSome = true →
    identityIn heads st' i = identityIn heads st i ∧
      identityVal heads st' v rest i = identityVal heads st v rest i

end Kernel
