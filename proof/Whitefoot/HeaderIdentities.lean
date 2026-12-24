import Whitefoot.Realizes
import Whitefoot.StateCode

/-!
# What a state says of the identities a loop head names (REF-1, parts L4, L8 and L9)

At a loop head chapter 7 describes a reference variable the body may rebind
by its static path shape, with an opaque identity in place of each captured
offset (`Sym.header`). Chapter 8 describes the same variable there by the
summary of its root (`HeaderInfo.summaryName`), whose targets name a value of
the state for each captured offset. This file reads an identity as that value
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
an identity of a path below a range the variable was formed from, or of a
cover's anchor: a summary holds such a range as one captured value, not as
two offsets.
-/

namespace Kernel

variable {σ : StateSetting} {T : Type}

/-! ## The value an identity is -/

/-- Whether a resolved place's root is a root of the state: a binding's own,
the referent root of a reference parameter, or a named constant's. -/
def SRoot.isRootOf (st : State σ) (x : String) : SRoot → Bool
  | .binding y => x == y && (st.formal? x).isNone
  | .refParam y => (st.formal? x).any fun d => d.parameter == y
  | .constant c => x == State.constRootName c
  | .state _ => false

/-- Whether a step of a state's path is of the kind a tag names. The number
of a field is its layout's and is not compared. -/
def SStep.hasTag : SStep → StepTag → Bool
  | .field _, .field _ | .payload .., .payload .. | .index _, .index => true
  | _, _ => false

/-- The value a selector captured at an endpoint, where its operands are
offsets into the storage itself. -/
def Capture.endpoint : Capture → StepTag → Nat → Option String
  | .interval _ lo _ none, .range, 0 => some lo
  | .interval _ _ hi none, .range, 1 => some hi
  | .page k, .page, 0 => some k
  | .segment k, .segment, 0 => some k
  | _, _, _ => none

/-- The value a target names at the end of a sequence of step kinds: the
subscript of an index step, or an endpoint of its last selector. -/
def RefTarget.identity (t : RefTarget) (path : List StepTag) (e : Nat) : Option String :=
  if (t.path.zip path).all fun p => p.1.hasTag p.2 then
    if path.length ≤ t.path.length then
      match e, (t.path.take path.length).getLast? with
      | 0, some (.index k) => some k
      | _, _ => none
    else if path.length == t.path.length + 1 && (t.parentSteps.getD []).isEmpty then
      path.getLast?.bind fun tag => t.capture.endpoint tag e
    else none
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

/-- The value of a state that is the length of a range a head describes: the
element count of what the holder's summary holds. The path ends in the two
identities of its last step and the summary has one target, so the path
describes all the holder may hold. -/
def rangeLength (heads : Nat → Option String) (st : State σ) (p : RPlace T) : Option String :=
  match p.steps.getLast? with
  | some (.range _ (.header l g root path 0) (.header l' g' root' path' 1)) =>
    if l == l' && g == g' && root == root' && path == path' && root == p.root && path == p.steps.map StepR.tag &&
        (identityIn heads st (.header l g root path 0)).isSome &&
        (identityIn heads st (.header l g root path 1)).isSome then
      match heads l with
      | none => none
      | some h =>
        if (st.summaryOf (headSummary h g)).length == 1 then
          st.extentOf (headSummary h g)
        else none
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

/-- Whether the steps after a target's storage are its selector: one step of
its kind whose symbols are identities of the values the selector names, over
a base type whose cells select the same slots in both views, and whose
descriptor at the storage's place has the shape its type gives it (part L3).
A selector over a captured range or a whole parameter is described by no
step. -/
def SelectorDescribed (tc' : TypeCells σ.Ty) (tc : TypeCells T) (heads : Nat → Option String) (st : State σ)
    (v : SValuation) (s : Store) (ty : σ.Ty) (q : Place) : Capture → List (StepR T) → Prop
  | .plain, last => last = []
  | .interval _ lo hi none, last => ∃ b i j, last = [.range b i j] ∧ identityIn heads st i = some lo ∧
      identityIn heads st j = some hi ∧ tc.subscript b = tc'.subscript ty ∧ (Sel.one q).lenShaped tc s b = true
  | .page k, last => ∃ b i, last = [.page b i] ∧ identityIn heads st i = some k ∧
      tc.subscript b = tc'.subscript ty ∧ tc.pageSize b = tc'.pageSize ty ∧ (Sel.one q).lenShaped tc s b = true
  | .segment k, last => ∃ b i, last = [.segment b i] ∧ identityIn heads st i = some k ∧
      tc.subscript b = tc'.subscript ty ∧ tc.segmentExtent b = tc'.segmentExtent ty ∧
      ∀ val : Valuation, Follows (evalAll σ v st) val [(i, k)] →
        (Sel.one q).stepBound tc val s (.segment b i) = true ∧
          (Sel.one q).stepShaped tc val s (.segment b i) = true
  | .all, last => ∃ b, last = [.segAll b] ∧ tc.subscript b = tc'.subscript ty ∧ tc.segmented b = true
  | _, _ => False

/-- Whether a location of chapter 7's view describes a target of a state's
summary: a path whose first steps name the target's storage, their offsets
the identities of the target's subscripts, and whose rest is the target's
selector, which is no whole parameter's range and no place below an element of a
captured run. That steps with equal offsets name one place in both views is part
L3's: the two views read one layout. -/
def DescribesTarget (tc' : TypeCells σ.Ty) (tc : TypeCells T) (heads : Nat → Option String) (st : State σ)
    (v : SValuation) (s : Store) (act : ActId) (t : RefTarget) (l : Loc T) : Prop :=
  ∃ root pre last, l = .path ⟨root, pre ++ last⟩ ∧ (∀ m, t.capture ≠ .formal m) ∧
    (∀ parent below, t.capture ≠ .element parent below) ∧
    (∀ e ∈ (pre.flatMap StepR.syms).zip t.path.subscripts, identityIn heads st e.1 = some e.2) ∧
    (∀ val, Follows (evalAll σ v st) val ((pre.flatMap StepR.syms).zip t.path.subscripts) →
      ∀ q, t.StoredAt st v s q →
        concretize tc val s act ⟨root, pre⟩ = some (.one q) ∧
          (Loc.path ⟨root, pre⟩ : Loc T).boundedAt tc val s act = true) ∧
    ∀ q ty, t.StoredAt st v s q → st.versionType t.root t.path = some ty →
      SelectorDescribed tc' tc heads st v s ty q t.capture last

/-! ## The statements -/

/-- On each arrival at a loop head, the integers the state gives the head's
identities make the description of a valid variable the loop may rebind
select what the variable holds (`holderSelected`), as the first clause of
`CapturesCarried` asks, and through storage of the right types
(`holderLocated`) where the description is typed, as `HeaderLayouts` asks.
The two views describe the same targets: each target of the summary of the
variable's root has a location of the variable that describes it. -/
def HeadDescriptionSelects : Prop :=
  ∀ (σ : StateSetting) (T : Type) [DecidableEq T] (tc' : TypeCells σ.Ty) (tc : TypeCells T)
    (heads : Nat → Option String) (entering input : State σ) (h : HeaderInfo) (a : ArrivalAt σ)
    (prior : SValuation → Prop) (w : SValuation) (rest : Valuation) (act : ActId) (ts : List RefTarget)
    (g : Holder T),
    σ.rangeCells = some tc' → FromHeader entering input h a prior w → (g.name, ts) ∈ h.summaries →
    a.place g.name = some (Place.binding act g.name) →
    σ.refValid a.history (Place.binding act g.name).root = true →
    (∀ t ∈ (headerSummaries entering h).targetsOf (headerSummaries entering h).nodes.length (h.summaryName g.name),
      ∃ l ∈ g.targets, DescribesTarget tc' tc heads (headerSummaries entering h) w a.store act t l) →
    holderSelected tc (identityVal heads (headerSummaries entering h) w rest) a.store act g = true ∧
      ∀ rt : Root → Option T,
        (∀ l ∈ g.targets,
          l.knownTyped tc (identityVal heads (headerSummaries entering h) w rest) a.store rt act = true) →
        holderLocated tc (identityVal heads (headerSummaries entering h) w rest) a.store rt act g = true

/-- What a run's arrivals take of the code's states: each point a run reaches
has a state, which is well formed, and the acts, joins and calls of each edge are formed in the
states they are applied to. `CodeFormed` checks these at the points a run
passes; the induction along a run (#1881) gives them. -/
structure TransfersFormed {C P : Type} (σ : StateSetting) [BEq P] [SymCode C P σ] (c : C)
    (derives : State σ → Obligation → Bool) : Prop where
  state : ∀ p a ins, SymRun σ c derives p a ins → ∃ st, stateAt c derives p = some st ∧ st.WellFormed = true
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
identities of loop heads. `covered` is what `StepStaysCovered` concludes at a
head. -/
def HeadIdentitiesKept : Prop :=
  ∀ {C P : Type} (σ : StateSetting) [BEq P] [SymCode C P σ] (c : C) (derives : State σ → Obligation → Bool)
    (q : P) (a : ArrivalAt σ) (inputs : SValuation → Prop),
    StateLaws σ → TransfersFormed σ c derives →
    (∀ q e eacts h est b ins, SymCode.into c q = .header e eacts h → stateAt c derives e = some est →
      SymRun σ c derives q b ins → ∃ u, ins u ∧ CoversUnder σ (header σ derives (est.applyAll eacts) h) b u) →
    SymRun σ c derives q a inputs →
    (∃ sig, SymCode.into c q = .entry sig) ∨
      ∀ w, inputs w → ∃ p b prior s v, SymRun σ c derives p b prior ∧ prior v ∧ ComesFrom σ c derives q p s ∧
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
