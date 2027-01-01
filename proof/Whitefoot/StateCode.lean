module

public import Whitefoot.StateListed
public import Whitefoot.TypeSteps
public import Whitefoot.Interpreter
public import Whitefoot.Interface.Relations

/-!
# A program's symbolic code and the states its points hold (part L8)

Part L1's machine runs rows, programs that go on from the values they read,
which cannot be read symbolically. `SymCode` gives, beside a program's code,
how each point's state arises from the states before it: a function's
entry, a step of one point with its acts, a join of several edges, a loop's
header, a call's continuation, or a local invariant. `statesOf` computes
every point's state by those rules, in an order the code gives, each state
from states already computed. Which symbolic code a program's code has is
the construct table's (parts L2 and L5). `SymRun` is a run of one
activation over the symbolic code, and `Execution` lists the machines an
execution passes through. `ArrivalsDescribedIn` (`ReadyArrivals.lean`) states
that a symbolic code is faithful to the machine in one execution, which
SAFE-2's assembly concludes of those that overlap no members. `StateLaws` is what part L8 takes from the parts that define the
setting.
-/

@[expose] public section


namespace Kernel

/-- Use the same trace and last binding as REF-2. Only L8 needs the
actual capture in addition to the relation language's validity test. -/
def StateSetting.withOwnership (σ : StateSetting)
    (opInv : Event → Option (Place → Bool) := fun _ => none) : StateSetting :=
  { σ with
    toRelSetting := σ.toRelSetting.withOwnership opInv
    rangeBinding := fun h r => do
      let (_, es, ⟨some b, ks⟩) ← lastBind h r | none
      return (b, es, ks) }

/-- The setting's history `hist` reads of a trace counts a reference as valid
exactly where chapter 7 does [REF-2], and gives a range the capture its last
binding recorded, as `withOwnership` reads both. Where part L4 gives the
window-selection invalidations of [OP-10], this and `StaticValidityIsRefValid`
are to name the same ones. -/
def ReadsTrace (σ : StateSetting) (hist : Array Event → σ.History) : Prop :=
  ∀ (t : Array Event) (r : Root),
    σ.refValid (hist t) r = Kernel.refValid t r ∧
      σ.rangeBinding (hist t) r = σ.withOwnership.rangeBinding t r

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
  /-- Delivery [CALL-6]. An ordinary call evaluates arguments in `before`.
  A bound start's predecessor is its join point, with empty `before` and
  `info` naming the values captured by the starting edge. -/
  | continuation (call : P) (before : List (Act σ)) (info : CallInfo σ) (after : List (Act σ))
  /-- A local invariant's point [REL-6]. -/
  | invariant (pred : P) (acts : List (Act σ)) (inv : LocalInvariant) (site : String)

/-- A program's symbolic code: how each point's state arises, the points in
an order in which each comes after the points its state is computed from,
and each loop header's next-header inputs. Whether its invariants are formed
[REL-5] is `formationRejections`' to judge. -/
class SymCode (C : Type) (P : outParam Type) (σ : outParam StateSetting) where
  into : C → P → Into σ P
  order : C → List P
  nextInputs : C → P → List (P × List (Act σ))

/-- The points the state at a point is computed from. -/
def Into.deps {σ : StateSetting} {P : Type} : Into σ P → List P
  | .entry _ => []
  | .step p _ => [p]
  | .join _ f ins => f :: ins.map (·.1)
  | .header e _ _ => [e]
  | .continuation p _ _ _ => [p]
  | .invariant p _ _ _ => [p]

/-- A run may arrive from any single arm. The fork supplies the state
common to the arms, but is a predecessor only if it is itself an input. -/
def Into.incoming {σ : StateSetting} {P : Type} : Into σ P → List P
  | .join _ _ ins => ins.map (·.1)
  | i => i.deps

/-- The state the rule of a point's form gives it from the states before it. -/
def transferRule {P : Type} (σ : StateSetting) (derives : State σ → Obligation → Bool)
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

/-- The state at a point from the states before it: what the point's rule
gives, with the measures its relations read (`State.readMeasures`). -/
def transfer {P : Type} (σ : StateSetting) (derives : State σ → Obligation → Bool)
    (lookup : P → Option (State σ)) (i : Into σ P) : Option (State σ) :=
  (transferRule σ derives lookup i).map State.readMeasures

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

/-- Match a range offset with the path in the version used by
the transfer. For a formal the backing path starts with a logical
slot. For an ordinary root it starts with the machine layout. The path
ends at a part of an aggregate, never at a map's entry (`Owned.partAt`). -/
def rangeAddress (σ : StateSetting) (st : State σ) (v : SValuation)
    (src : RangeSource) (path : SPath) : Option (Place × Path) :=
  let memo := evalAll σ v st
  let ver := (st.rootVer src.root).bind (contentValue memo)
  (src.address σ (contentIndex memo) (v.place src.root) (src.projection.bind (contentIn memo))
    (contentIn memo src.ref) (st.tyOf src.ref) ver path).bind fun r =>
      if ver.any (·.partAt r.2) then some r else none

/-- The place in the store a path of a root names under a valuation: the
root's place, followed by the machine path the symbolic path takes in the
content of the root's version. The path ends at a part of an aggregate, never
at a map's entry (`Owned.partAt`). -/
def placeAtPath (σ : StateSetting) (st : State σ) (v : SValuation) (root : String) (path : SPath) :
    Option Place :=
  match v.place root, st.rootVer root with
  | some p, some ver =>
    if let some ref := st.projectionOf root then
      (rangeAddress σ st v (st.rangeSource root ref) path).map Prod.fst
    else if path.isEmpty then some p
    else
      let memo := evalAll σ v st
      match contentIn memo ver, st.tyOf ver with
      | some (.owned w), some ty =>
        (walkPath σ (intIn memo) w ty path).bind fun (q, _) =>
          if w.partAt q then some ⟨p.root, p.path ++ q⟩ else none
      | _, _ => none
  | _, _ => none

/-- Resolve the step's subscript operands before looking up its place. -/
def placeUnder (σ : StateSetting) (st : State σ) (v : SValuation) (root : String) (path : SPath) :
    Option Place :=
  placeAtPath σ st v root (path.canonical st.canon)

/-- Resolve an observation in the actual store, even if another argument
has changed an unprotected part since this version was created. The
logical index of a range is relative to the capture. -/
def selectedPlace (σ : StateSetting) (s : Store) (idx : String → Option Int)
    (ty : σ.Ty) (h : Held) (path : SPath) : Option Place :=
  let under := fun (p : Place) (el : σ.Ty) (tail : SPath) =>
    if tail.isEmpty then some p
    else do
      let w ← ownedAt s p
      let (q, _) ← walkPath σ idx w el tail
      return (⟨p.root, p.path ++ q⟩ : Place)
  match h, path with
  | .ref p _, _ => under p ty path
  | .range .., .index i :: rest => do
    let z ← idx i
    guard (0 ≤ z)
    let el ← σ.element ty
    let some (.inl q) := derefStep h (.index z.toNat) | none
    under q el rest
  | _, _ => none

/-- The readonly projection of a selection. Ordinary paths retain their
usual resolution. The number table never supplies an update path. -/
def selectedReadPlace (σ : StateSetting) (s : Store) (idx : String → Option Int)
    (ty : σ.Ty) (h : Held) (path : SPath) : Option Place := do
  match EntriesWord.ofView σ ty h path with
  | none => selectedPlace σ s idx ty h path
  | some w =>
    let map ← ownedAt s w.map
    guard (w.inMap map)
    return w.place

/-- Whether the locations of a reference name the places it holds in the
current content of the root (`RangeSource.within`). A valid reference is
within them: a write that would lead it elsewhere ends it. -/
def heldWithin (σ : StateSetting) (st : State σ) (v : SValuation) (t : RefTarget) (ref : String) : Bool :=
  let root := t.root
  let memo := evalAll σ v st
  let src := st.writeSource (st.locationsOf t) root ref
  !t.entriesLength && (st.rootVer root).any fun ver =>
    src.within σ (v.place root) (src.projection.bind (contentIn memo)) (contentIn memo src.ref) (st.tyOf src.ref)
      (st.tyOf ver) (contentValue memo ver)

theorem heldWithin_ordinary {σ : StateSetting} {st : State σ} {v : SValuation}
    {t : RefTarget} {ref : String} (h : heldWithin σ st v t ref = true) : t.entriesLength = false :=
  by simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.1 h).1

/-- Resolve both the symbolic path and the actual capture. A difference
in the offset, the layout or the suffix cannot justify a write, and neither
can a captured place that no location of the reference names (`heldWithin`). -/
def throughPlace (σ : StateSetting) (st : State σ) (v : SValuation) (s : Store)
    (ref : String) (t : RefTarget) (path : SPath) : Option Place := do
  let memo := evalAll σ v st
  guard (t.selected v memo)
  let r := st.canon ref
  let h ← contentIn memo r
  let ty ← (st.tyOf r).bind σ.referent
  let path := path.canonical st.canon
  let p ← selectedPlace σ s (contentIndex memo) ty h path
  let q ← if t.capture == .plain then placeAtPath σ st v t.root (t.path ++ path)
    else (rangeAddress σ st v (st.rangeSource t.root (t.capture.source r)) (t.capture.below ++ path)).map Prod.fst
  guard (p = q)
  guard (t.capture == .plain || heldWithin σ st v t (t.capture.source r))
  return p

/-- Read and formation also admit the immutable number of an existing
selection, taken of its run or by a target that may name one. Check the symbolic source and the physical capture separately. -/
def throughReadPlace (σ : StateSetting) (st : State σ) (v : SValuation) (s : Store)
    (ref : String) (t : RefTarget) (path : SPath) : Option Place :=
  throughPlace σ st v s ref t path <|> do
    let memo := evalAll σ v st
    guard (t.capture.isRun || !t.writable)
    guard (t.selected v memo)
    let r := st.canon ref
    let h ← contentIn memo r
    let ty ← (st.tyOf r).bind σ.referent
    let path := path.canonical st.canon
    let p ← selectedReadPlace σ s (contentIndex memo) ty h path
    let src := st.rangeSource t.root (t.capture.source r)
    let ver ← st.rootVer t.root
    let word ← src.number σ (v.place t.root) (src.projection.bind (contentIn memo))
      (contentIn memo src.ref) (st.tyOf src.ref) (st.tyOf ver) (contentValue memo ver) (t.capture.below ++ path) t.path
    guard (word.place == p && word.keys == h.selectors && (ownedAt s word.map).any word.inMap)
    return p

theorem throughReadPlace_of {σ : StateSetting} {st : State σ} {v : SValuation} {s : Store}
    {ref : String} {t : RefTarget} {path : SPath} {p : Place}
    (h : throughPlace σ st v s ref t path = some p) :
    throughReadPlace σ st v s ref t path = some p := by
  unfold throughReadPlace
  rw [h]
  rfl

/-- What the store holds of a root in the coordinates of its versions: the
elements of a range formal's capture in order, or the content of the root's
place. -/
def RangeSource.stored (src : RangeSource) (base : Option Place) (parent : Option Held) (s : Store) :
    Option Owned :=
  match src.projection with
  | some _ => parent.bind (captureContents s)
  | none => base.bind (ownedAt s)

/-- Resolve a substituted EFF-1 entry at the call. A selector must give the
same places in the physical capture and in the version the effect overlays,
and the version must have the parts there as the store does
(`writesAlike`). An entry whose path selects nothing has no place, and neither
has one through a reference to a place none of its locations names
(`heldWithin`). -/
def rowPlaces (σ : StateSetting) (st : State σ) (v : SValuation) (s : Store)
    (ref : String) (t : RefTarget) (row : RowRegion) : Option (List Place) := do
  let memo := evalAll σ v st
  guard (t.selected v memo)
  let src := st.rangeSource t.root ref
  let h ← contentIn memo src.ref
  let ty ← (st.tyOf src.ref).bind σ.referent
  let w ← (st.rootVer t.root).bind (contentValue memo)
  let base := v.place src.root
  let parent := src.projection.bind (contentIn memo)
  let stored ← src.stored base parent s
  let target ← src.selected base parent h w
  let args := row.positions.map fun x => (x, contentIndex memo x)
  let resolve := row.places σ (fun x => (args.lookup x).join) ty h
  let ps ← resolve (captureContents s h)
  guard (resolve (some target) = some ps)
  guard (ps.all fun p => (src.versionPath base parent p).any (writesAlike w stored))
  guard (heldWithin σ st v t ref)
  return ps

/-- What a write leaves at its place under a valuation: the written value,
which is the value the name stands for in the state and exists there, any
value for an effect write, or no value for a consumption. -/
def WriteGives {σ : StateSetting} (st : State σ) (memo : List (String × Option Held)) (h : Option Held) :
    WriteKind → Prop
  | .value x => h = contentIn memo (st.canon x) ∧ h.isSome = true
  | .effect => True
  | .consumed => h = none

/-- What a write leaves at a place of the type `ty` is a value of that type, where it
leaves one [TYPE-12]. The name of a value written says what the state gives it, and
nothing carries the value's type from where the value was made. -/
def LeavesTyped (σ : StateSetting) (ty : Option σ.Ty) (h : Option Held) : Prop :=
  ∀ g, h = some g → ∃ t, ty = some t ∧ typedHeld σ g t = true

/-- The actual arguments at this activation's entry. Used before any
symbolic valuation is constructed, including at a loop header. -/
def ArrivalAt.inputs {σ : StateSetting} (a : ArrivalAt σ) (d : FormalReads) :
    List (String × Option Held) :=
  d.params.map fun x => (entryVerName x, (a.place x).bind a.entry.get?)

def ArrivalAt.capture {σ : StateSetting} (a : ArrivalAt σ) (d : FormalReads) : Option Held :=
  (a.place d.parameter).bind a.entry.get?

/-- A write can replace neither an observed value nor the prefix
supporting it. A sibling field can still be written. At a call the length an
element or a segment is looked up by is passed over, since it overlaps neither [WIN-2]:
`lookupsKept` says that the lookup finds what it found. A write of the
function's own is compared with it, since no such write reaches a measure
[TYPE-2]. -/
def protectedApart {σ : StateSetting} (st : State σ) (a : ArrivalAt σ)
    (d : FormalReads) (ver : String) (p : Place) (includeEntry : Bool := false) (atCall : Bool := false) : Bool :=
  match a.capture d, st.tyOf ver with
  | some h, some ty =>
    let parts := observed st d (a.inputs d) a.entry ty (captureContents a.store h) includeEntry
    parts.all fun part => part.typed && ((atCall && part.lookup.isSome) || (physicalObservation h part).all fun q =>
      if part.prefixOnly then !p.covers q else !q.overlaps p)
  | _, _ => false

/-- The write's actual place must be apart from every other ordinary
root and each protected observation of every other formal. `atCall` says that
a call makes the write (`protectedApart`). -/
def placeApart {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (root : String) (p : Place)
    (atCall : Bool := false) : Bool :=
  st.roots.all fun (r, ver) =>
    r == root || match st.formal? r with
    | none => (a.place r).all fun q => !q.overlaps p
    | some d => protectedApart st a d ver p (atCall := atCall)

def PlaceApart {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (root : String) (p : Place)
    (atCall : Bool := false) : Prop :=
  placeApart st a root p atCall = true

/-- L6 attributes an actual write under a declared write, including
a write made by a nested call. Contract reads grant no such authority.
L4 resolves the address and supplies containment under the substituted
row. Each frozen position uses the arguments of this activation. A step of
the function's own writes no measure, which no place it writes names, so a
declared write of one is no authority for it (`step`). A call's row can
write one. A window part the function declares covers, of its own writes, the
slot the part is there, and of a call's the slots the part's successive removals
or appends reach (`RowRegion.reached`), as the call's own row is read. -/
def attributedWrite {σ : StateSetting} (st : State σ) (a : ArrivalAt σ)
    (root : String) (p : Place) (step : Bool := false) : Bool :=
  match st.formal? root with
  | none => true
  | some d =>
    match a.capture d, (st.rootVer root).bind st.tyOf with
    | some h, some ty =>
      let eval := frozenIndex st a.entry (a.inputs d) d
      d.writes.any fun row => !(step && row.measured) &&
        ((if step then row else row.reached).places σ (fun x => eval (.name x)) ty h (captureContents a.store h)).any
          fun ps => ps.any fun q => q.covers p
    | _, _ => false

/-- A new binding occupies its own storage even when an old formal is
unused. This is stronger than the condition on writing an existing root. -/
def FreshPlacement {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (p : Place) : Prop :=
  ∀ r ∈ st.roots, ∀ q, a.place r.1 = some q → q.overlaps p = false

/-- No root of a state reads under a store root: none is placed there, and
no formal's capture selects a place there. An atomic statement's object
state is such a store root at each arrival, since other strands may have
written anything under it since the arrival before [STATE-3, SHARE-3]. -/
def storeRootApart {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (r : Root) : Bool :=
  st.roots.all fun (x, _) =>
    (a.place x).all (·.root != r) &&
      (st.formal? x).all fun d => (a.capture d).all fun h =>
        (h.targets.getD [] ++ (h.base.map RunBase.toPlace).toList).all (·.root != r)

abbrev StoreRootApart {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (r : Root) : Prop :=
  storeRootApart st a r = true

/-- No reference parameter's referent is placed under a store root. What a caller
passes by reference lies in no object a statement of the function opens. -/
def referentsApart {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (r : Root) : Bool :=
  st.roots.all fun (x, _) => (st.formal? x).isNone || (a.place x).all (·.root != r)

abbrev ReferentsApart {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (r : Root) : Prop :=
  referentsApart st a r = true

/-- An ordinary root already at the opened place names the same state type. -/
def SameStateType {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (p : Place) (ty : σ.Ty) : Prop :=
  ∀ rv ∈ st.roots, st.formal? rv.1 = none → a.place rv.1 = some p → st.tyOf rv.2 = some ty

/-- The placement premise of an atomic entry, decidable for a given place. Two
names of one statement can be handles of the same settled object [SHARE-2]: then
the first name's root stands there already, and the store holds what it held. The
referent of a parameter stands there in neither case. -/
abbrev AtomicPlacement {σ : StateSetting} (st : State σ) (a a' : ArrivalAt σ)
    (root : String) (p : Place) : Prop :=
  a'.place root = some p ∧ ReferentsApart st a p.root ∧
    (StoreRootApart st a p.root ∨ a'.store.root? p.root = a.store.root? p.root)

/-- L3 types the contents actually observed in the new store. No
version equality is assumed. -/
def storeTyped (σ : StateSetting) (st : State σ) (a : ArrivalAt σ) : Bool :=
  st.roots.all fun (r, ver) =>
    st.isVer ver && match st.formal? r with
    | none => ((a.place r).bind a.store.get?).all fun h =>
      (st.tyOf ver).any fun ty => typedHeld σ h ty
    | some d =>
      match a.capture d, st.tyOf ver with
      | some h, some ty =>
        (observed st d (a.inputs d) a.entry ty (captureContents a.store h)).all (·.typed)
      | _, _ => false

def StoreTyped (σ : StateSetting) (st : State σ) (a : ArrivalAt σ) : Prop :=
  storeTyped σ st a = true

/-- Each node an act makes has a content under a valuation, a value of the
node's type (`typedHeld`). -/
def NewNodesTaken (σ : StateSetting) (st : State σ) (v : SValuation) (act : Act σ) : Prop :=
  ∀ n ∈ (st.perform act).nodes, st.has n.name = false →
    (contentIn (evalAll σ v (st.perform act)) n.name).isSome = true ∧
    ∀ h, contentIn (evalAll σ v (st.perform act)) n.name = some h → typedHeld σ h n.ty = true

/-- What the name `x` stands for has a content of its node's type, where it has
one. -/
def ValueTyped {σ : StateSetting} (st : State σ) (v : SValuation) (x : String) : Prop :=
  ∀ h t, contentIn (evalAll σ v st) (st.canon x) = some h → st.tyOf (st.canon x) = some t → typedHeld σ h t = true

/-- The canonical base selected by a measure read can be an old node.
Its type comes from this read even when no new value node is allocated. -/
def MeasuredSourceTyped {σ : StateSetting} (s : State σ) (v : SValuation) (x : String) : Prop :=
  s.isVal x = true ∧ ∀ n ∈ s.nodes, n.name = x → ∀ c,
    contentIn (evalAll σ v s) n.name = some (.owned c) → σ.typed c n.ty = true

/-- The erased expressions retained by STATE-1 can still read constants
in the store. This includes absence for a folded integer with no place. -/
def ConstantsKept (τ : RelSetting) (s t : Store) : Prop :=
  ∀ x ty k, τ.constant x = some (ty, k) → s.root? (.constant x) = t.root? (.constant x)

/-- A finite check includes newly present and newly absent constant roots. -/
def constantsKept (τ : RelSetting) (s t : Store) : Bool :=
  (s.roots ++ t.roots).all fun (r, _) => match r with
    | .constant x => (τ.constant x).isNone || sameHeld (s.root? r) (t.root? r)
    | _ => true

/-- An arrival with unchanged placements, choices, entry store and constants. -/
def ArrivalAt.sameBut {σ : StateSetting} (a a' : ArrivalAt σ) : Prop :=
  a'.entry = a.entry ∧ a'.place = a.place ∧ a'.took = a.took ∧
    ConstantsKept σ.toRelSetting a.store a'.store

/-- Resolve a formal observation against the capture and the current
store. The formal's version can lack the selected content. -/
def formalPlace (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ)
    (root : String) (path : SPath) : Option Place := do
  let d ← st.formal? root
  let ty ← (st.rootVer root).bind st.tyOf
  let h ← a.capture d
  selectedPlace σ a.store (contentIndex (evalAll σ v st)) ty h (path.canonical st.canon)

/-- A path of a root names one place in the root's version and in the store.
Where they differ in a part the state observes nothing of, as after a write
through another parameter, a subscript can lead to another slot, or to none. -/
def leadsAlike (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ)
    (root : String) (path : SPath) : Bool :=
  (st.formal? root).isNone || placeUnder σ st v root path == formalPlace σ st v a root path

/-- Formation names the place the store has at the path, whether or not the
reference has an extent, and there is such a place. It reads the selected object once. The supplied extent
must denote its measured length before the history or the storage can change. -/
def extentAt (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ)
    (root : String) (path : SPath) (ty : σ.Ty) (extent : Option Term) : Bool :=
  match extent with
  | none => leadsAlike σ st v a root path && ((st.formal? root).isNone || (placeUnder σ st v root path).isSome)
  | some e =>
    let f := frameOf σ st (evalAll σ v st) a.entry a.store a.history
    let p := placeUnder σ st v root path
    let actual := if (st.formal? root).isSome then formalPlace σ st v a root path else p
    p == actual && match σ.referent ty, actual.bind a.store.get? with
    | some target, some (.owned w) =>
      match σ.measure target "len" w with
      | some k => σ.typed w target && evalInt σ.toRelSetting f e == some k
      | none => false
    | _, _ => false

/-- The offset a name's value gives, where it is an integer that is not
negative. -/
def offsetIn (get : String → Option Held) (x : String) : Option Nat :=
  match get x with
  | some (.owned (.int _ _ z)) => if 0 ≤ z then some z.toNat else none
  | _ => none

/-- What an interval selects from, with the number of its elements: the storage
at the place, or the run another reference holds there. -/
def intervalSource {Ty : Type} (tc : TypeCells Ty) (s : Store) (base : Place) (ty : Ty)
    (get : String → Option Held) (mode : RangeMode) : Option String → Option (Sel × Nat)
  | none => do
    guard (tc.rangeKind ty == some mode)
    let (n, _, _) ← descriptor s base
    pure (Sel.one base, n)
  | some x =>
    match get x with
    | some (.range b es _) => if b.toPlace = base then some (Sel.elems b es, es.length) else none
    | _ => none

/-- What a selector selects at a place, by the slot map and the stored
descriptors L4 reads. -/
def selectorPlaces {Ty : Type} (tc : TypeCells Ty) (s : Store) (base : Place) (ty : Ty)
    (get : String → Option Held) : Capture → Option Sel
  | .interval mode lo hi parent => do
    let l ← offsetIn get lo
    let h ← offsetIn get hi
    let src ← intervalSource tc s base ty get mode parent
    guard (l ≤ h ∧ h ≤ src.2)
    selStep tc (fun i => if i == 0 then l else h) s src.1 (.range ty 0 1)
  | .page i => do
    let k ← offsetIn get i
    let d ← descriptor s base
    guard (0 < tc.pageSize ty ∧ k * tc.pageSize ty < d.1)
    selStep tc (fun _ => k) s (.one base) (.page ty 0)
  | .segment i => do
    guard (tc.segmented ty)
    let k ← offsetIn get i
    selStep tc (fun _ => k) s (.one base) (.segment ty 0)
  | .all => do
    guard (tc.segmented ty)
    selStep tc (fun _ => 0) s (.one base) (.segAll ty)
  | _ => none

/-- The run a single selector captures. Its indices are local to that
formation. It depends on the key sets of the run it is a part of, and
otherwise on `keys`, those the place itself is reached with. -/
def selectionAt {Ty : Type} (tc : TypeCells Ty) (s : Store) (base : Place)
    (ty : Ty) (get : String → Option Held) (selector : Capture) (keys : List Place := []) : Option Held :=
  match selectorPlaces tc s base ty get selector with
  | some (.elems b es) =>
    some (.range b es (match selector with
      | .interval _ _ _ (some parent) => ((get parent).map Held.selectors).getD []
      | _ => keys))
  | _ => none

/-- The run of the elements from the offset `lo` up to `hi` of what the
reference value `parent` refers to [REF-4]: of a run, among its elements; of
one place, of the type `ty`, among those the store `s` holds there. -/
def runPartOf {Ty : Type} (tc : TypeCells Ty) (s : Store) (ty : Option Ty) (mode : RangeMode)
    (get : String → Option Held) (parent lo hi : String) : Option Held := do
  match ← get parent with
  | .range b es ks =>
    let some (.owned (.int _ _ l)) := get lo | none
    let some (.owned (.int _ _ h)) := get hi | none
    guard (0 ≤ l ∧ l ≤ h ∧ h ≤ Int.ofNat es.length)
    return .range (b.advance l.toNat) ((es.drop l.toNat).take (h.toNat - l.toNat)) ks
  | .ref p ks =>
    let some (.range b es _) := selectionAt tc s p (← ty) get (.interval mode lo hi none) | none
    return .range b es ks
  | .owned _ => none

/-- The roots whose version holds the reference value `ref`, each with that
version: the value is the read of the whole version, or the version was given
it. -/
def State.holdersOf {σ : StateSetting} (st : State σ) (ref : String) : List (String × String) :=
  let x := st.canon ref
  st.roots.filter fun (_, ver) =>
    (match st.node? x with
     | some ⟨_, .val (.read u []), _⟩ => u == ver
     | _ => false) ||
    (match st.node? ver with
     | some ⟨_, .ver (.value y), _⟩ | some ⟨_, .ver (.write _ [] (.value y)), _⟩ => x == y
     | _ => false)

/-- The value an act puts in a binding or another place, which may be a reference. -/
def Act.binds? {σ : StateSetting} : Act σ → Option String
  | .declare _ _ x _ | .write _ _ (.value x) _ | .through _ _ (.value x) _ => some x
  | _ => none

/-- The reference values an act takes a part or a run of, or selects entries by. -/
def Act.divides {σ : StateSetting} : Act σ → List String
  | .refPart _ ref .. | .slice _ _ ref .. => [ref]
  | .entries _ _ map set .. => [map, set]
  | .formRange _ _ _ _ _ (.interval _ _ _ parent) _ => parent.toList
  | _ => []

/-- The name an act gives a reference value it makes or reads. -/
def Act.makesReference? {σ : StateSetting} : Act σ → Option String
  | .form name .. | .formRange name .. | .refPart name .. | .slice name .. | .entries name ..
  | .read name .. => some name
  | _ => none

/-- Whether an act can end a reference, or change what no root of the state reads. -/
def Act.mayEnd {σ : StateSetting} : Act σ → Bool
  | .write .. | .through .. | .leave .. | .atomic .. => true
  | _ => false

/-- Whether a write puts no reference anywhere but in a binding, whole: no field, element
or referent of a parameter holds one [REF-1], nor does a shared object's state. Nor does the
reference refer into the binding it is put in, whose type is a reference type and so no
referent [REF-1]. -/
def State.bindsWhole {σ : StateSetting} (st : State σ) : Act σ → Bool
  | .write root place (.value x) _ =>
    ((st.tyOf (st.canon x)).bind σ.referent).isNone ||
      place.isEmpty && ((st.formal? root).isNone && (referentBinding root).isNone) &&
        (st.targetsOf st.nodes.length x).all (·.root != root)
  | .through _ _ (.value x) _ => ((st.tyOf (st.canon x)).bind σ.referent).isNone
  | _ => true

/-- Whether an act is one that an edge of a function has. An effect stands for what a
call leaves and is the call's own [EFF-1]. A constant's name gives its value, and no root
of the state comes to be with it. No scope ends a parameter's referent, which is there
from the function's entry [STATE-6] to its end [STATE-3], and no binding that comes to
exist has the name of a referent's root (`referentName`). A consumption takes a binding of
the function's own whole: a part is moved by a write of what is left, and nothing is moved
out through a reference but in an update in place [OWN-1]. -/
def State.edgeAct {σ : StateSetting} (st : State σ) : Act σ → Bool
  | .write _ _ .effect _ | .through _ _ .effect _ | .through _ _ .consumed _ | .constant .. => false
  | .write root path .consumed _ => path.isEmpty && (st.formal? root).isNone
  | .leave root => (st.formal? root).isNone
  | .declare _ root .. => (referentBinding root).isNone
  | _ => true

/-- The binding an act consumes whole. -/
def Act.consumes? {σ : StateSetting} : Act σ → Option String
  | .write root [] .consumed _ => some root
  | _ => none

theorem Act.consumes_write {σ : StateSetting} {act : Act σ} {root : String} (h : act.consumes? = some root) :
    ∃ ver, act = .write root [] .consumed ver := by
  unfold Act.consumes? at h
  split at h
  · cases h
    exact ⟨_, rfl⟩
  · cases h

/-- Whether the reference value `x` refers to known places, none of them in the binding
`root`. A consumption of `root` whole leaves such a value its target. A binding and a
parameter's referent lie in different roots of the store (`Separate`), so a reference
into a referent passes as one into another binding does. The key sets that selected the
value are not compared here. A consumption that ends one of them ends the reference
[REF-2], and then what is passed and was taken of it too, which the call's check refuses
[EFF-5]. -/
def State.beside {σ : StateSetting} (st : State σ) (root x : String) : Bool :=
  ((st.tyOf x).bind σ.referent).isSome && st.placesKnown x &&
    (st.targetsOf st.nodes.length x).all fun t => t.root != root

/-- The name an act gives a reference value it forms. A read names one that a binding
holds. -/
def Act.forms? {σ : StateSetting} : Act σ → Option String
  | .form name .. | .formRange name .. | .refPart name .. | .slice name .. | .entries name .. => some name
  | _ => none

theorem Act.forms_makes {σ : StateSetting} {act : Act σ} {name : String} (h : act.forms? = some name) :
    act.makesReference? = some name := by
  cases act <;> first | exact h | cases h

/-- The references made that the acts after `act` may bind: none where the act can end one. -/
def State.nextMade {σ : StateSetting} (st : State σ) (made : List String) (act : Act σ) : List String :=
  if act.mayEnd then [] else (act.makesReference?.map (st.perform act).canon).toList ++ made

/-- The references formed that the acts after `act` may take a part of though a
consumption came between. The consumption of a binding whole leaves one of places outside
the binding where it is (`State.beside`), and any other act that can end a reference
leaves none listed. -/
def State.nextFormed {σ : StateSetting} (st : State σ) (formed : List String) (act : Act σ) : List String :=
  match act.consumes? with
  | some root => formed.filter (st.beside root)
  | none => if act.mayEnd then [] else (act.forms?.map (st.perform act).canon).toList ++ formed

/-- Whether each reference value the acts bind is one of `made`: those the acts before
made or read under a name, with no act since that can end one. A binding that already
holds the value does not do, for it may have ended, and nothing asks its validity of
an act that binds. What the acts take a part or a run of is one of `made`, one of `formed`,
which only consumptions of other bindings came after (`State.nextFormed`), or held by a
binding of the state, whose validity `ActTaken` asks (`referenceValid`, `rangeAt`,
`sliceAt`, `mapEntriesAt`). Of a reference no binding holds that says nothing, so a use of one that
ended would pass for a live one's. The write through one has a condition of its own
(`TemporaryResolves`), since an exchange writes one place before it writes through the
reference to the other [OP-11]. Each act is one that an edge has. -/
def State.temporariesKept {σ : StateSetting} (st : State σ) (made : List String) (acts : List (Act σ))
    (formed : List String := []) : Bool :=
  match acts with
  | [] => true
  | act :: acts =>
    let refers := fun (x : String) => ((st.tyOf (st.canon x)).bind σ.referent).isSome
    act.binds?.all (fun x => !refers x || made.contains (st.canon x)) &&
      act.divides.all (fun x => !refers x || !(st.holdersOf x).isEmpty || made.contains (st.canon x) ||
        formed.contains (st.canon x)) &&
      (st.bindsWhole act && st.edgeAct act) &&
      (st.perform act).temporariesKept (st.nextMade made act) acts (st.nextFormed formed act)

/-- A named reference uses the history and content of its binding.
A run's parent still held as a temporary (`rangeAt`) can instead have its
capture in the valuation alone. The live binding in the history must have captured
that base and those elements in order. -/
def validReferenceSource {σ : StateSetting} (st : State σ) (a : ArrivalAt σ)
    (memo : List (String × Option Held)) (ref : String) (allowTemporary : Bool) : Bool :=
  let x := st.canon ref
  let held := contentIn memo x
  let valid := fun root temporary => (a.place root).any fun p =>
    let stored := a.store.get? p
    σ.refValid a.history p.root && held.isSome &&
      if temporary && stored.isNone then
        (σ.rangeBinding a.history p.root).any fun (b, es, ks) => sameHeld (some (.range b es ks)) held
      else sameHeld stored held
  let sources := st.holdersOf ref
  if sources.isEmpty then valid ref allowTemporary else sources.any fun r => valid r.1 false

/-- Whether a valid binding holds the reference value: the binding from which
it was read, or the one its own name places. Equal target addresses do not
identify the binding. -/
def heldReferenceValid {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (v : SValuation)
    (ref : String) : Bool :=
  validReferenceSource st a (evalAll σ v st) ref false

/-- A valid reference that bindings hold is one a valid binding's place holds. -/
theorem heldReferenceValid_source {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {v : SValuation} {ref : String}
    (valid : heldReferenceValid st a v ref = true) (held : st.holdersOf ref ≠ []) :
    ∃ r ∈ st.holdersOf ref, ∃ p, a.place r.1 = some p ∧ σ.refValid a.history p.root = true ∧
      sameHeld (a.store.get? p) (contentIn (evalAll σ v st) (st.canon ref)) = true := by
  unfold heldReferenceValid validReferenceSource at valid
  have some_ : (st.holdersOf ref).isEmpty = false := by
    cases e : st.holdersOf ref with
    | nil => exact absurd e held
    | cons _ _ => rfl
  simp only [some_, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at valid
  obtain ⟨r, mem, found⟩ := List.any_eq_true.1 valid
  obtain ⟨p, at_, both⟩ := (Option.any_eq_true _ _).1 found
  rw [Bool.and_eq_true, Bool.and_eq_true] at both
  exact ⟨r, mem, p, at_, both.1.1, both.2⟩

/-- Whether an act formed the value `x` as a reference and no version of the
state, a past one included, has held it. A read of a variable names the value the
variable was given (`State.readVer`), so the node alone does not tell a temporary
from what a variable held before it was bound again. A join keeps the versions of
each of its inputs (`joinBase`). -/
def State.temporaryReference {σ : StateSetting} (st : State σ) (x : String) : Bool :=
  (match st.node? x with
    | some ⟨_, .val (.ref _), _⟩ => true
    | _ => false) &&
  st.nodes.all fun n => match n.kind with
    | .ver (.value y) | .ver (.write _ _ (.value y)) | .ver (.slots _ _ _ (.value y)) => y != x
    | _ => true

/-- Whether an access through a reference value may use it: a valid binding
holds it, or it is a temporary, as the run `v[lo..hi]` in `v[lo..hi][i]` is, which
no binding has held, so its content is all there is to ask for. The step that
forms a temporary uses it before any event that could end it [REF-1, REF-2]. -/
def referenceValid {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (v : SValuation)
    (ref : String) : Bool :=
  heldReferenceValid st a v ref ||
    (st.temporaryReference (st.canon ref) && ((a.place ref).bind a.store.get?).isNone &&
      (contentIn (evalAll σ v st) (st.canon ref)).isSome)

/-- The reference a root's paths are selected through at an arrival: one to the
place of an ordinary root, and what the parameter of a formal's referent
captured at entry, while that reference is valid. -/
def rootSource {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (root : String) : Option Held :=
  match st.formal? root with
  | none => (a.place root).map fun p => Held.ref p
  | some d => do
    let binding ← a.place d.parameter
    guard (σ.refValid a.history binding.root)
    a.capture d

/-- The key sets a reference formed of a root's place depends on: those of the
reference the root's paths are selected through, and none for an ordinary root,
which no reference leads to [REF-2]. -/
def rootKeys {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (root : String) : List Place :=
  ((rootSource st a root).map Held.selectors).getD []

/-- The place a run's selector applies to at an arrival: the root's, or the one
the path selects from what the root's paths are selected through. -/
def runBase (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ) (ver : String) (p : Place)
    (source : Held) (path : SPath) : Option Place :=
  if path.isEmpty then some p else
    (st.tyOf ver).bind fun t => selectedPlace σ a.store (contentIndex (evalAll σ v st)) t source path

/-- Source evidence for the new reference, checked before adding any
fact. The extent is compared with the length of the actual ordered capture.
Even a capture of the correct length fails if it names different slots. -/
def rangeAt (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ)
    (name root : String) (path : SPath) (ty : σ.Ty) (selector : Capture)
    (extent : Term) : Bool := Id.run do
  let some tc := σ.rangeCells | return false
  let some target := σ.referent ty | return false
  let some el := σ.element target | return false
  let some ver := st.rootVer root | return false
  let path := path.canonical st.canon
  let some baseTy := (st.tyOf ver).bind (fun t => pathTy σ t path) | return false
  let some cellEl := tc.elem baseTy | return false
  let some p := a.place root | return false
  let memo := evalAll σ v st
  let selector := selector.canonical st.canon
  if !selector.parent?.all (validReferenceSource st a memo · true) then return false
  let some source := rootSource st a root | return false
  let some b := runBase σ st v a ver p source path | return false
  let some h := selectionAt tc a.store b baseTy (contentIn memo) selector source.selectors
    | return false
  let some (.inr n) := derefStep h .len | return false
  let f := frameOf σ st memo a.entry a.store a.history
  return σ.sameTy cellEl el && captureTyped σ target selector.mode? a.store b h &&
    sameHeld (v.own name) (some h) &&
    evalInt σ.toRelSetting f extent == some (Int.ofNat n)

/-- A run taken of another that bindings hold is of one that a valid binding holds. -/
theorem rangeAt_parent {σ : StateSetting} {st : State σ} {v : SValuation} {a : ArrivalAt σ} {name root r : String}
    {path : SPath} {ty : σ.Ty} {selector : Capture} {extent : Term}
    (h : rangeAt σ st v a name root path ty selector extent = true) (parent : (selector.canonical st.canon).parent? = some (st.canon r))
    (same : st.canon (st.canon r) = st.canon r) (held : st.holdersOf r ≠ []) : heldReferenceValid st a v r = true := by
  have valid : validReferenceSource st a (evalAll σ v st) (st.canon r) true = true := by
    unfold rangeAt at h
    dsimp only [Id.run, pure, bind] at h
    split at h
    · split at h
      · split at h
        · split at h
          · split at h
            · split at h
              · split at h
                · split at h
                  · cases h
                  · next ok => simpa [parent] using ok
                · cases h
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  have holders : st.holdersOf (st.canon r) = st.holdersOf r := by
    unfold State.holdersOf
    rw [same]
  have some_ : (st.holdersOf r).isEmpty = false := by
    cases e : st.holdersOf r with
    | nil => exact absurd e held
    | cons _ _ => rfl
  unfold heldReferenceValid
  unfold validReferenceSource at valid ⊢
  simpa only [same, holders, some_, Bool.false_eq_true, ↓reduceIte] using valid

/-- Source evidence for a run taken of the one, or of the place, the reference
value `ref` refers to: the elements its offsets select there, in order, of the
type the new reference has, with the length the extent gives. The reference may
be a temporary of the statement (`referenceValid`), as the one to an element is in
`&part^[i][lo..hi]`. -/
def sliceAt (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ)
    (name ref : String) (mode : RangeMode) (lo hi : String) (ty : σ.Ty) (extent : Term) : Bool :=
  let memo := evalAll σ v st
  let run := σ.rangeCells.bind fun tc =>
    runPartOf tc a.store ((st.tyOf (st.canon ref)).bind σ.referent) mode (contentIn memo) (st.canon ref) (st.canon lo)
      (st.canon hi)
  match σ.referent ty, run with
  | some target, some (.range b es ks) =>
    referenceValid st a v ref && captureTyped σ target (some mode) a.store b (.range b es ks) &&
      sameHeld (v.own name) (some (.range b es ks)) &&
      evalInt σ.toRelSetting (frameOf σ st memo a.entry a.store a.history) extent == some (Int.ofNat es.length)
  | _, _ => false

/-- Source evidence for the entries a key set selects [PRE-1]: both references are
valid, and the run is that of the keys the set holds now, in the order of their
insertion, in the map the other refers to. It depends on the key sets both
references carry and on the set itself. Each entry has the element type, and the
extent gives the number of keys, which can be none. -/
def mapEntriesAt (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ)
    (name map set : String) (ty : σ.Ty) (extent : Term) : Bool :=
  let memo := evalAll σ v st
  match σ.referent ty, contentIn memo (st.canon map), contentIn memo (st.canon set) with
  | some target, some (.ref p ms), some (.ref q ss) =>
    ((ownedAt a.store q).bind Prelude.KeySet.ofOwned).any fun keys =>
      let run := (Sel.entries p keys).capture (ms ++ ss ++ [q])
      referenceValid st a v map && referenceValid st a v set &&
        captureTyped σ target (some .run) a.store p run && sameHeld (v.own name) (some run) &&
        evalInt σ.toRelSetting (frameOf σ st memo a.entry a.store a.history) extent ==
          some (Int.ofNat keys.keys.length)
  | _, _, _ => false

/-- Direct accesses below a private formal root use the validity of
its parameter at this arrival, independently of version reuse. -/
def formalValid {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (root : String) : Bool :=
  (st.formal? root).all fun d =>
    (a.place d.parameter).any fun p => σ.refValid a.history p.root

/-- What a read starts from: a value of the type, or the elements of a range,
each a value of the element type or none. -/
def ReadBase (σ : StateSetting) (ty : σ.Ty) (w : Option Owned) (projected : Bool) : Prop :=
  if projected then
    ∃ el a, σ.element ty = some el ∧ w = some a ∧ ∀ i x, a.at? [i] = some x → σ.typed x el = true
  else ∀ a, w = some a → σ.typed a ty = true

/-- Where a root's place holds a reference, whether its binding is valid at
this arrival [REF-2]. A read of the root copies that reference. Without this the
copy of one that has ended counts as valid where it is bound again. -/
def holderValid {σ : StateSetting} (a : ArrivalAt σ) (root : String) : Bool :=
  (a.place root).all fun p => (a.store.get? p).all fun h => h.targets.isNone || σ.refValid a.history p.root

/-- The source of a direct read outside a formal's known paths. The
original binding was valid on entry. L4 supplies the validity of the
reference at use and L3 the selected type. -/
def independentRead (σ : StateSetting) (st : State σ) (v : SValuation)
    (a : ArrivalAt σ) (name root : String) (path : SPath) : Bool :=
  let actual := (formalPlace σ st v a root path).bind a.store.get?
  formalValid st a root && (st.versionType root path).any fun ty =>
    actual.any (fun w => typedHeld σ w ty) && sameHeld (v.own name) actual

/-- Whether an event ends a reference that holds this [REF-2]: one of the
places it selects, or of the paths that support it (`RefSupport.endedBy`). -/
def Held.endedBy (h : Held) (ev : InvEv Place Root) : Bool :=
  (h.targets.getD []).any (invalidates machineRel ev) || h.support.endedBy ev

/-- The event of a write of the store at `p`: a consumption, or a write. -/
def WriteKind.event (p : Place) : WriteKind → InvEv Place Root
  | .consumed => .consume p
  | _ => .write p

/-- The references the roots of the state hold, but those `skip` leaves out,
are valid after the event `ev` exactly where they were before it and it ends
none of what they select [REF-2]. -/
def validAfter {σ : StateSetting} (st : State σ) (a a' : ArrivalAt σ) (skip : String → Place → Bool)
    (ev : InvEv Place Root) : Bool :=
  st.roots.all fun (r, _) => (a.place r).all fun q => skip r q ||
    (a.store.get? q).all fun held => held.targets.isNone ||
      σ.refValid a'.history q.root == (σ.refValid a.history q.root && !held.endedBy ev)

/-- Which references the arrival after a change of the store at `p`, which
left `h` there, counts as valid [REF-1, REF-2]: a reference put into a whole
root is valid; and one any other root of the state holds is valid exactly
where it was before and the event `ev` ends none of what it selects. Without
it the history after a write could be any, one that leaves out the write that
ended a reference or one under which none is valid
(`Fixtures/ReferenceCounterexamples.lean`). -/
def historyAfter {σ : StateSetting} (st : State σ) (a a' : ArrivalAt σ) (p : Place) (h : Option Held)
    (ev : InvEv Place Root) : Bool :=
  validAfter st a a' (fun _ q => q == p) ev &&
    (!p.path.isEmpty || h.all fun held => held.targets.isNone || σ.refValid a'.history p.root)

/-- The root in the store that a root of the state leaves with [REF-2]: its
binding, which its scope ends, or, of the state an atomic statement opened, the
object's, whose references from the statement's strand end when the statement
completes [SHARE-2]. It is the root of the store the place is, whichever that is: a
run may place a declaration at any that is fresh, and a reference to one that has left
selects no target. -/
def ArrivalAt.leaving {σ : StateSetting} (a : ArrivalAt σ) (root : String) : List Root :=
  match a.place root with
  | some ⟨r, []⟩ => [r]
  | _ => []

/-- The arrival after a root leaves the state counts as valid the references of
the other roots that its leaving (`ArrivalAt.leaving`) leaves valid. -/
def historyLeft {σ : StateSetting} (st : State σ) (a a' : ArrivalAt σ) (root : String) : Bool :=
  validAfter st a a' (fun r _ => r == root) (.scopeEnd (a.leaving root))

/-- The arrival after an act that ends no reference and binds none counts the
references the state's roots hold as valid where the one before it did. -/
def historyKept {σ : StateSetting} (st : State σ) (a a' : ArrivalAt σ) : Bool :=
  st.roots.all fun (r, _) => (a.place r).all fun q => (a.store.get? q).all fun held =>
    held.targets.isNone || σ.refValid a'.history q.root == σ.refValid a.history q.root

/-- The held value a reference's path begins from: the capture a range
formal's root indexes, or the root's own place. -/
def parentIn (memo : List (String × Option Held)) (proj : Option String) (p : Place) : Option Held :=
  match proj with
  | some r => contentIn memo r
  | none => some (.ref p)

/-- Whether a place lies at or below an element that a run holds. -/
def Held.holds : Held → Place → Bool
  | .range _ es _, q => es.any (·.covers q)
  | _, _ => false

theorem Held.holds_range {h : Held} {q : Place} (inside : h.holds q = true) :
    ∃ b es ks, h = .range b es ks ∧ (es.any fun x => x.covers q) = true := by
  cases h with
  | range b es ks => exact ⟨b, es, ks, rfl, inside⟩
  | _ => cases inside

/-- A number belongs to the map the known path selects, or, where the
selection was one a header's cover saved, to a map below that path. The path from a
range formal selects one of its elements, below which a map has its own table. With
no path the selection is the formal's own. -/
def numberAt (σ : StateSetting) (s : Store) (projected empty : Bool) (parent : Held)
    (mapTy : Option σ.Ty) (h : Held) (q m : Place) : Bool :=
  let holds := fun (w : EntriesWord) => w.held == h && (ownedAt s w.map).any w.inMap
  m.covers q && match projected && empty with
    | true => (EntriesWord.saved σ (some m) (some parent) mapTy h).any holds
    | false => (!projected || parent.holds q) && ((EntriesWord.saved σ (some m) none mapTy h).any holds ||
      match mapTy, ownedAt s m with
      | some ty, some v => (valuesBelow σ false v ty []).any fun (r, _, el) =>
          (EntriesWord.saved σ (some (m.below r)) none (some el) h).any holds
      | _, _ => false)

theorem numberAt_inside {σ : StateSetting} {s : Store} {parent h : Held} {mapTy : Option σ.Ty} {q m : Place}
    (number : numberAt σ s true false parent mapTy h q m = true) : parent.holds q = true := by
  unfold numberAt at number
  exact (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 number).2).1

/-- Resolve the captured path to physical storage. For a range, the
array is the one the path names, and each logical slot must be in it and in
the backing root or at or below a slot of the parent capture. The array holds
a value, but for a range formal's own run: the version of a range formal lists
the elements of its capture, and has a content whatever their array holds. An
array that one of those elements is or has is read as any other.
An ordinary path has the type and address given by its source. A path below an
element of a run has those of the element, the run its parent captured being
such a range.
No comparison with a generated read node is made here. -/
def targetAt (σ : StateSetting) (st : State σ) (v : SValuation)
    (s : Store) (t : RefTarget) (h : Held) (ty : σ.Ty) : Bool := Id.run do
  let some p := v.place t.root | return false
  let some ver := st.rootVer t.root | return false
  if !st.isVer ver then return false
  let some baseTy := st.tyOf ver | return false
  let memo := evalAll σ v st
  let some parent := parentIn memo (st.projectionOf t.root) p | return false
  let src := st.rangeSource t.root ""
  let known := if t.path.isEmpty then some p else selectedPlace σ s (contentIndex memo) baseTy parent t.path
  let runAt := fun (b : Place) (es : List Place) (ty : σ.Ty) =>
    decide es.Nodup && (σ.element ty).isSome &&
      known.any (t.capture.leadsTo · b) &&
      ((t.path.isEmpty && (st.projectionOf t.root).isSome) || (ownedAt s b).isSome) &&
      es.all fun q => b.covers q && (src.versionPath (some p) (some parent) q).isSome
  match h with
  | .ref q _ =>
    if t.capture == .plain then
      return (pathTy σ baseTy t.path).any (σ.sameTy ty) &&
        selectedPlace σ s (contentIndex memo) baseTy parent t.path == some q
    if t.capture.isSaved then
      if t.entriesLength then
        return !t.capture.isRun && σ.sameTy ty (σ.int 64 false) &&
          known.any (numberAt σ s (st.projectionOf t.root).isSome t.path.isEmpty parent (pathTy σ baseTy t.path) h q)
      return !t.capture.isRun && known.any (·.covers q) && (src.versionPath (some p) (some parent) q).isSome
    let .element source below := t.capture | return false
    let some sourceTy := (st.tyOf source).bind σ.referent | return false
    let some held := contentIn memo source | return false
    if t.entriesLength then
      return (src.number σ (some p) ((st.projectionOf t.root).bind (contentIn memo))
          (some held) (st.tyOf source) (some baseTy)
          (src.stored (some p) (some parent) s) below t.path).any (fun w => w.held == h) &&
        σ.sameTy ty (σ.int 64 false) &&
        known.any (numberAt σ s (st.projectionOf t.root).isSome t.path.isEmpty parent (pathTy σ baseTy t.path) h q)
    return (pathTy σ sourceTy below).any (σ.sameTy ty) &&
      selectedPlace σ s (contentIndex memo) sourceTy held below == some q &&
      match held with
      | .range b es _ => runAt b es sourceTy && b != q
      | .ref p' _ => known.any (·.covers p') && (src.versionPath (some p) (some parent) p').isSome
      | _ => false
  | .range b es _ => return t.capture.isRun && runAt b es ty
  | _ => return false

/-- The capture in the frame must agree with the unique active
path, including the choice of a backing root at a header. -/
def SelectedSource (σ : StateSetting) (st : State σ) (v : SValuation) (s : Store)
    (ref : String) (h : Held) (ty : σ.Ty) : Prop :=
  ∃ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] ∧
    targetAt σ st v s t h ty = true

/-- The elements of a run that a reference of the type `ref` names are slots of the
value, of the type `base`, that the run is taken of. Another place below that value can
hold one of the same type. -/
def TakesSlots (σ : StateSetting) (base ref : Option σ.Ty) (run : Option Held) : Prop :=
  ∃ ty el b es ks, base = some ty ∧ σ.element ty = some el ∧ (ref.bind σ.referent).bind σ.element = some el ∧
    run = some (.range b es ks) ∧ ∀ e ∈ es, ∃ k, e = b.below (σ.toRelSetting.slotPath ty k)

/-- What an arrival's store holds of a root, as the root's versions hold it:
an ordinary root's content, or what the store holds at the places a formal's
capture selects. -/
def rootContent {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (r : String) : Option Held :=
  match st.formal? r with
  | some d => ((a.capture d).bind (captureContents a.store)).map Held.owned
  | none => (a.place r).bind a.store.get?

/-- Whether the version a state has of a parameter's referent and the store have the same
tag at each value above each place held. A location that the places are later found by
steps through fields, elements and payloads, and only at a payload does the step itself
read the tag. The version of an ordinary root is what the store has. -/
def tagsAlike (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ) (root : String)
    (held : Option Held) : Bool :=
  let memo := evalAll σ v st
  let src : RangeSource := ⟨root, "", st.projectionOf root, []⟩
  let version := (st.rootVer root).bind (contentValue memo)
  let stored := ownedOf (rootContent st a root)
  (st.formal? root).isNone || (held.toList.flatMap heldPlaces).all fun e =>
    (src.versionPath (v.place root) (src.projection.bind (contentIn memo)) e).all fun q =>
      (List.range q.length).all fun i =>
        (version.bind (·.at? (q.take i))).bind Owned.tag? == (stored.bind (·.at? (q.take i))).bind Owned.tag?

/-- Whether the version a state has of a parameter's referent has each element of the run
among its parts, below values with the tags the store has (`tagsAlike`). The version can
be older than the store, and a run formed in the store can have slots it lacks
(`Fixtures/OlderVersionRuns.lean`). The version of an ordinary root is what the store has. -/
def runInVersion (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ) (root : String)
    (run : Option Held) : Bool :=
  let memo := evalAll σ v st
  let src : RangeSource := ⟨root, "", st.projectionOf root, []⟩
  ((st.formal? root).isNone || (run.toList.flatMap heldPlaces).all fun e =>
    ((st.rootVer root).bind (contentValue memo)).any fun y =>
      (src.versionPath (v.place root) (src.projection.bind (contentIn memo)) e).any fun q =>
        y.unmapped q && (y.at? q.dropLast).any fun s => q.getLast?.any fun k => decide (k < s.partCount)) &&
    tagsAlike σ st v a root run

/-- Each subscript on a path is a value of `u64` [OP-4]. The state gives a subscript no
type, and `contentIndex` takes an integer of any width, so the place the path selects does
not say it. `Fixtures/CountedSubscripts.lean` has a reference formed at another width. -/
def PathCounted (σ : StateSetting) (st : State σ) (v : SValuation) (path : SPath) : Prop :=
  ∀ x ∈ (path.canonical st.canon).subscripts, ∃ z, contentIn (evalAll σ v st) x = some (.owned (.int 64 false z)) ∧
    typedHeld σ (.owned (.int 64 false z)) (σ.int 64 false) = true

/-- The state's joins record each join input that a target's conditions name, where they
record the join at all. A read through a reference passes over an input that no record of
its join has (`State.readTargets`). -/
def InputsKept {σ : StateSetting} (st : State σ) (c : Cond) : Prop :=
  ∀ w ∈ c, (∀ e ∈ st.joins, e.2.1 ≠ w.join) ∨ ∃ e ∈ st.joins, e.2.1 = w.join ∧ w.input ∈ e.2.2

instance {σ : StateSetting} (st : State σ) (c : Cond) : Decidable (InputsKept st c) := by
  unfold InputsKept
  infer_instance

/-- A read through the reference finds the one target its paths select: the state
records the inputs under which it is selected. -/
def TargetKept (σ : StateSetting) (st : State σ) (v : SValuation) (ref : String) : Prop :=
  ∀ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] → InputsKept st t.cond

/-- A reference value that no binding of the state holds resolves in the store as one of
a binding does (`SelectedSource`), and a read through it finds its target
(`TargetKept`). A read of the length of selected entries asks no more: steps of types
lead to no such length, so `TemporaryResolves`, which a write asks, does not hold of a
reference to one. -/
def TemporarySelects (σ : StateSetting) (st : State σ) (v : SValuation) (s : Store) (ref : String) : Prop :=
  st.holdersOf ref = [] → ∀ h t ty, contentIn (evalAll σ v st) (st.canon ref) = some h →
    st.tyOf (st.canon ref) = some t → σ.referent t = some ty →
      SelectedSource σ st v s ref h ty ∧ TargetKept σ st v ref

/-- The places a reference with a target in the root `root` is taken from, each with its
type: that of the root, where no parameter's reference gives it, and each that a root with
a valid binding refers to, where its version has a known place and selects a target in
`root` too. -/
def rootSpots (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ) (root : String) :
    List (Place × σ.Ty) :=
  let memo := evalAll σ v st
  (match st.formal? root, a.place root, (st.rootVer root).bind st.tyOf with
    | none, some p, some ty => [(p, ty)]
    | _, _, _ => []) ++
  st.roots.flatMap fun (r, ver) =>
    match contentIn memo ver, (st.tyOf ver).bind σ.referent,
        (st.targetsOf st.nodes.length ver).filter (RefTarget.selected v memo) with
    | some h, some ty, [t] =>
      if ((a.place r).any fun p => σ.refValid a.history p.root) && st.placesKnown ver && t.root == root
      then h.typedPlaces ty else []
    | _, _, _ => []

/-- A reference value that no binding of the state holds resolves in the store as one of
a binding does (`SelectedSource`), its join inputs are recorded (`InputsKept`), and each
place it holds has a value and is one that steps of types lead to from a place it is taken
from (`rootSpots`). The target of a reference that a loop's header saved says only that it
lies somewhere below, so without the steps a write could pass that follows one of a whole
variant above the place. The steps lead to each slot of a window, with a value or without,
so they do not say that the place has one after a write of a shorter window. -/
def TemporaryResolves (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ) (ref : String) : Prop :=
  st.holdersOf ref = [] → ∀ h t ty, contentIn (evalAll σ v st) (st.canon ref) = some h →
    st.tyOf (st.canon ref) = some t → σ.referent t = some ty →
    ∃ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] ∧
      targetAt σ st v a.store t h ty = true ∧ InputsKept st t.cond ∧
      ∀ x ∈ h.typedPlaces ty, (ownedAt a.store x.1).isSome = true ∧
        ∃ u ∈ rootSpots σ st v a t.root, LedFrom σ a.store u.1 u.2 x.1 x.2

/-- The concrete effect of one act on an arrival, under the valuation of the
state before it: a write puts what it leaves at the place it names, or, for a
write through a reference, at the place of the path whose condition holds; a
binding's coming to exist puts its value at its root's new place, which is the
place the arrival had for the root where it had one, since a binding is at one
place throughout an activation; each write respects other bindings and the protected observations of other
formals. The resulting store has typed observations, and the history after it
counts as valid the references this change of the store leaves valid
(`historyAfter`). A write and the formation of a reference name the place the
store has at their path, as an access through a reference does (`leadsAlike`,
`throughPlace`). Above a place a reference is formed of, and above each element of a run
not taken of another run, the version of a parameter's referent has the store's tags
(`tagsAlike`); the length of selected entries, to which no path of the version leads
(`throughPlace`), is formed without. A new root has a store root to itself, whose whole content its
version gives. The elements a run is formed of are slots of what it is taken of
(`TakesSlots`), of the version of a parameter's referent too (`runInVersion`), which a path
of it leads to the same place in (`leadsAlike`); those of a run taken of another run are
elements of that one. The subscripts of the path a reference is formed with are values of
`u64` (`PathCounted`). What a write leaves is a value of the type
of the place it names (`LeavesTyped`). A write through a reference no binding holds, such as one of the
run of an element's place, asks that it resolves still and that steps of types lead to
a value there still (`TemporaryResolves`): `referenceValid` asks of it only that it has a content,
whatever was written since it was formed. A branch edge is taken where the
condition, a value of the truth type, holds that truth; a selection's arm
where its facts hold, and a counted binder's edge likewise, where the reads
`valuesFor` makes of the binder and the upper endpoint hold values
(`HeldAt`); a constant's read
where the store holds the constant at its root's place; the entry of an
atomic statement's block places the state's root where the object's state is
and gives its new version what the store holds there, the store agreeing
with the arrival before it outside that root, since other strands' statements
may have written the state since then, no parameter's referent being placed
under the object's store root (`ReferentsApart`) and no other root of the state
reading under it (`StoreRootApart`) unless the store there stays as it
was. Each ordinary root already at that place has the same type
(`SameStateType`), and the invariants the entry adds hold there,
which every edge that leaves a block on that object owes [REL-3], and the
references valid before it are valid after it (`historyKept`); a root's
leaving scope ends the references into it (`historyLeft`) and changes nothing
else; every other act changes nothing; each node
an act makes has a content, a value of its type, the step's row being
defined there; and the value a read names has a content of its type, an older
value it names again among them, the read being made there, of a root whose binding is
valid where it holds a reference (`holderValid`). -/
def ActTaken (σ : StateSetting) (st : State σ) (v : SValuation) (a a' : ArrivalAt σ) : Act σ → Prop
  | .write root place w ver =>
    ∃ p h, formalValid st a root = true ∧ placeUnder σ st v root place = some p ∧ WriteGives st (evalAll σ v st) h w ∧
      a.store.put p h = some a'.store ∧ a.sameBut a' ∧
      attributedWrite st a root p true = true ∧ PlaceApart st a root p ∧
      StoreTyped σ (st.perform (.write root place w ver)) a' ∧ historyAfter st a a' p h (w.event p) = true ∧
      leadsAlike σ st v a root place = true ∧ LeavesTyped σ (st.versionType root place) h
  | .through ref place w ver =>
    ∃ t p h, t ∈ st.targetsOf st.nodes.length ref ∧ t.selected v (evalAll σ v st) = true ∧
      (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] ∧
      referenceValid st a v ref = true ∧
      throughPlace σ st v a.store ref t place = some p ∧ WriteGives st (evalAll σ v st) h w ∧
      a.store.put p h = some a'.store ∧ a.sameBut a' ∧
      attributedWrite st a t.root p true = true ∧ PlaceApart st a t.root p ∧
      StoreTyped σ (st.perform (.through ref place w ver)) a' ∧ historyAfter st a a' p h (w.event p) = true ∧
      TemporaryResolves σ st v a ref ∧
      LeavesTyped σ (((st.tyOf (st.canon ref)).bind σ.referent).bind (pathTy σ · place)) h
  | .declare y root x ver =>
    ∃ p, a'.place root = some p ∧ a.store.put p (contentIn (evalAll σ v st) (st.canon x)) = some a'.store ∧
      a'.entry = a.entry ∧ a'.took = a.took ∧ (∀ r, r ≠ root → a'.place r = a.place r) ∧
      ConstantsKept σ.toRelSetting a.store a'.store ∧
      FreshPlacement st a p ∧ StoreTyped σ (st.perform (.declare y root x ver)) a' ∧
      historyAfter st a a' p (contentIn (evalAll σ v st) (st.canon x)) (.write p) = true ∧ p.path = [] ∧
      ∀ q, a.place root = some q → p = q
  | .branch c truth _ =>
    contentIn (evalAll σ v st) (st.canon c) = some (.owned (Owned.bool truth)) ∧
      st.tyOf (st.canon c) = some σ.truth ∧ a' = a
  | .arm s arms k site =>
    a' = a ∧ ∀ fact ∈ (st.perform (.arm s arms k site)).facts, st.facts.all (·.id != fact.id) →
      Holds σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history) fact.stated
  | .binder x upper inside site =>
    a' = a ∧ HeldAt σ st a [x, upper] ∧
    ∀ fact ∈ (st.perform (.binder x upper inside site)).facts, st.facts.all (·.id != fact.id) →
      Holds σ.toRelSetting
        (frameOf σ (st.perform (.binder x upper inside site))
          (evalAll σ v (st.perform (.binder x upper inside site))) a.entry a.store a.history) fact.stated
  | .constant name k =>
    a' = a ∧ NewNodesTaken σ st v (.constant name k) ∧
      ∃ p w ty folded, a.place (State.constRootName k) = some p ∧ a.store.get? p = some (.owned w) ∧
        v.base (State.constVersion k) = some w ∧ σ.constant k = some (ty, folded) ∧
        typedHeld σ (.owned w) ty = true ∧
        ∀ z, folded = some z → ∃ b s, w = .int b s z
  | .read name root path =>
    a' = a ∧ NewNodesTaken σ st v (.read name root path) ∧
      formalValid st a root = true ∧ holderValid a root = true ∧
      (st.versionRead root path || independentRead σ st v a name root path) = true ∧
      (contentIn (evalAll σ v (st.perform (.read name root path)))
        ((st.perform (.read name root path)).canon name)).isSome = true ∧
      ValueTyped (st.perform (.read name root path)) v name
  | .readThrough name ref path =>
    let next := st.readThrough name ref path
    a' = a ∧ NewNodesTaken σ st v (.readThrough name ref path) ∧ referenceValid st a v ref = true ∧
      -- The read combines routes to one origin. Check placement with the
      -- full conditions of the target that actually reached it.
      ∃ t p h, ((st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] ∧
        ∃ c, v.holds c = true ∧ st.selectedReadTargets ref v (evalAll σ v st) = [{ t with cond := c }]) ∧
        throughReadPlace σ st v a.store ref t path = some p ∧ a.store.get? p = some h ∧
        contentIn (evalAll σ v next) (next.canon name) = some h ∧ ValueTyped next v name
  | .measureAt name root path m =>
    let next := st.perform (.measureAt name root path m)
    a' = a ∧ NewNodesTaken σ st v (.measureAt name root path m) ∧ formalValid st a root = true ∧
      (st.versionRead root path || st.measureKnown root path m ||
        independentRead σ st v a (st.measuredName name) root path) = true ∧
      (contentIn (evalAll σ v next) (next.canon name)).isSome = true ∧
      MeasuredSourceTyped next v ((st.readMeasured (st.measuredName name) root path m).canon (st.measuredName name))
  | .lengthOf name ref =>
    let next := st.perform (.lengthOf name ref)
    a' = a ∧ NewNodesTaken σ st v (.lengthOf name ref) ∧ referenceValid st a v ref = true ∧
      (contentIn (evalAll σ v next) (next.canon name)).isSome = true
  | .form name root path ty extent =>
    a' = a ∧ NewNodesTaken σ st v (.form name root path ty extent) ∧
      formalValid st a root = true ∧ extentAt σ st v a root path ty extent = true ∧
      (extent.isNone || st.versionRead root path ||
        independentRead σ st v a (st.formationTarget name) root path) = true ∧
      (contentIn (evalAll σ v (st.perform (.form name root path ty extent))) name).map Held.selectors =
        some (rootKeys st a root) ∧
      tagsAlike σ st v a root ((placeUnder σ st v root path).map (.ref · [])) = true ∧ PathCounted σ st v path
  | .refPart name ref path ty =>
    a' = a ∧ NewNodesTaken σ st v (.refPart name ref path ty) ∧
      referenceValid st a v ref = true ∧
      ∃ t p, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] ∧
        throughReadPlace σ st v a.store ref t path = some p ∧
        (contentIn (evalAll σ v (st.perform (.refPart name ref path ty))) name).map Held.selectors =
          (contentIn (evalAll σ v st) (st.canon ref)).map Held.selectors ∧
        (throughPlace σ st v a.store ref t path = some p → tagsAlike σ st v a t.root (some (.ref p [])) = true) ∧
        PathCounted σ st v path
  | .slice name len ref mode lo hi ty e =>
    a' = a ∧ NewNodesTaken σ st v (.slice name len ref mode lo hi ty e) ∧
      sliceAt σ st v a name ref mode lo hi ty (st.canonTerm e) = true ∧
      ((∀ b es ks, contentIn (evalAll σ v st) (st.canon ref) ≠ some (.range b es ks)) →
        TakesSlots σ ((st.tyOf (st.canon ref)).bind σ.referent) (some ty) (v.own name) ∧
          ∀ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] →
            runInVersion σ st v a t.root (v.own name) = true)
  | .entries name len map set ty e =>
    a' = a ∧ NewNodesTaken σ st v (.entries name len map set ty e) ∧
      mapEntriesAt σ st v a name map set ty (st.canonTerm e) = true
  | .formRange name len root path ty sel e =>
    a' = a ∧ NewNodesTaken σ st v (.formRange name len root path ty sel e) ∧
      rangeAt σ st v a name root path ty sel (st.canonTerm e) = true ∧
      ((∀ r b es ks, (sel.canonical st.canon).parent? = some r →
          contentIn (evalAll σ v st) r ≠ some (.range b es ks)) →
        TakesSlots σ (st.versionType root path) (some ty) (v.own name) ∧
          leadsAlike σ st v a root path = true ∧ runInVersion σ st v a root (v.own name) = true) ∧
        PathCounted σ st v path
  | .atomic root ver ty site =>
    ∃ p, AtomicPlacement st a a' root p ∧
      a'.store.get? p = contentIn (evalAll σ v (st.perform (.atomic root ver ty site))) ver ∧
      a'.entry = a.entry ∧ a'.took = a.took ∧ (∀ r, r ≠ root → a'.place r = a.place r) ∧
      (∀ q : Place, q.root ≠ p.root → a'.store.get? q = a.store.get? q) ∧
      ConstantsKept σ.toRelSetting a.store a'.store ∧
      NewNodesTaken σ st v (.atomic root ver ty site) ∧
      StoreTyped σ (st.perform (.atomic root ver ty site)) a' ∧
      (∀ fact ∈ (st.perform (.atomic root ver ty site)).facts, st.facts.all (·.id != fact.id) →
        Holds σ.toRelSetting
          (frameOf σ (st.perform (.atomic root ver ty site))
            (evalAll σ v (st.perform (.atomic root ver ty site))) a'.entry a'.store a'.history) fact.stated) ∧
      historyKept st a a' = true ∧ p.path = [] ∧ SameStateType st a p ty
  | .measureThrough name ref path m =>
    let next := st.perform (.measureThrough name ref path m)
    a' = a ∧ NewNodesTaken σ st v (.measureThrough name ref path m) ∧ referenceValid st a v ref = true ∧
      (∃ t, st.selectedReadTargets ref v (evalAll σ v st) = [t]) ∧
      (contentIn (evalAll σ v next) (next.canon name)).isSome = true ∧
      MeasuredSourceTyped next v ((st.readMeasuredThrough (st.measuredName name) ref path m).canon (st.measuredName name))
  | .leave root =>
    a' = { a with history := a'.history } ∧ NewNodesTaken σ st v (.leave root) ∧ historyLeft st a a' root = true
  | act => a' = a ∧ NewNodesTaken σ st v act

/-- Old values, including the exact captures and all their operands,
keep their contents. Only the input state is evaluated here. -/
def KeepsInputs {σ : StateSetting} (st : State σ) (v w : SValuation) : Prop :=
  ∀ n ∈ st.nodes, contentIn (evalAll σ v st) n.name = contentIn (evalAll σ w st) n.name

/-- In addition to the old inputs, keep the values just produced under
the witness of ActTaken. A write can install the actual effect at its
fresh version and a declaration can place its new root. -/
def ActOutput {σ : StateSetting} (st : State σ) (act : Act σ) (v w : SValuation) : Prop :=
  KeepsInputs st v w ∧
    ∀ x, (st.perform act).isVal x = true →
      contentIn (evalAll σ v (st.perform act)) x = contentIn (evalAll σ w (st.perform act)) x

/-- The additional constraint on a witness reached along this path.
It records the input of the transfer, without presupposing coverage
of its output. -/
def FromAct {σ : StateSetting} (st : State σ) (act : Act σ) (a a' : ArrivalAt σ)
    (prior : SValuation → Prop) (w : SValuation) : Prop :=
  ∃ v, ∃ batch : List (String × Option Held), prior v ∧ CoversUnder σ st a v ∧
    (∀ n ∈ st.nodes, batch.lookup n.name = none) ∧
    ActTaken σ st (v.supply batch) a a' act ∧ ActOutput st act (v.supply batch) w

/-- The constraint after an act of which the run knows more: that the value `x`
the state then has is `h`. -/
def FromKnown {σ : StateSetting} (st : State σ) (act : Act σ) (a a' : ArrivalAt σ)
    (prior : SValuation → Prop) (x : String) (h : Held) (w : SValuation) : Prop :=
  FromAct st act a a' prior w ∧ contentIn (evalAll σ w (st.perform act)) x = some h

/-- Every compatible incoming witness can be prepared with fresh
inputs for this act. Its successor must respect that act's evidence.
The empty list passes on exactly the incoming constraint.

A run may know the content of a value its act makes (`known`), as a run past a
call knows the result the call returned (`FromCall`). An object's creation and
its share name the handle by a value of its own (`Act.own`), whose content the
act leaves open: without this constructor the acts after it would have to hold of
each handle, and the declaration of the root that holds the one the row made
holds of that one alone. -/
inductive ActsTaken (σ : StateSetting) : State σ → List (Act σ) → ArrivalAt σ → ArrivalAt σ →
    (SValuation → Prop) → (SValuation → Prop) → Prop
  | nil (st : State σ) (a : ArrivalAt σ) (prior : SValuation → Prop) :
      ActsTaken σ st [] a a prior prior
  | cons (st : State σ) (act : Act σ) (acts : List (Act σ)) (a a' a'' : ArrivalAt σ)
      (prior out : SValuation → Prop) :
      (∀ v, prior v → CoversUnder σ st a v → ∃ batch : List (String × Option Held),
        (∀ n ∈ st.nodes, batch.lookup n.name = none) ∧ ActTaken σ st (v.supply batch) a a' act) →
      ActsTaken σ (st.perform act) acts a' a'' (FromAct st act a a' prior) out →
      ActsTaken σ st (act :: acts) a a'' prior out
  | known (st : State σ) (act : Act σ) (acts : List (Act σ)) (a a' a'' : ArrivalAt σ)
      (prior : SValuation → Prop) (x : String) (h : Held) (out : SValuation → Prop) :
      (st.perform act).isVal x = true →
      (∀ v, prior v → CoversUnder σ st a v → ∃ batch : List (String × Option Held),
        (∀ n ∈ st.nodes, batch.lookup n.name = none) ∧ ActTaken σ st (v.supply batch) a a' act ∧
          contentIn (evalAll σ (v.supply batch) (st.perform act)) x = some h) →
      ActsTaken σ (st.perform act) acts a' a'' (FromKnown st act a a' prior x h) out →
      ActsTaken σ st (act :: acts) a a'' prior out

/-- The frame of a function's entry arrival: each parameter by its name,
holding what the arrival's store holds at its place. -/
def entryFrame (σ : StateSetting) (sig : EntrySig σ) (a : ArrivalAt σ) : RelFrame σ.toRelSetting :=
  { entry := a.entry, now := a.store, history := a.history,
    roots := sig.params.filterMap fun (x, ty, _) =>
      match a.place x with
      | some p => (a.store.get? p).map fun h => { name := x, root := p.root, held := h, ty }
      | none => none }

/-- EFF-5 compares declarations on the same argument before
substitution. In particular the spellings i and j are distinct
even when their arguments happen to hold the same integer. -/
abbrev DeclaredStep := Sum SStep SRowSelection

/-- The step a selection is in a declared path. A segment is written as an
element is, and two of them are compared by their positions as two elements
are. -/
def SRowSelection.declared : SRowSelection → List DeclaredStep
  | .whole => []
  | .segment i => [.inl (.index i)]
  | sel => [.inr sel]

def RowRegion.declared (r : RowRegion) : List DeclaredStep :=
  r.path.map Sum.inl ++ r.selection.declared ++ r.suffix.map Sum.inl

def DeclaredStep.fixedOverlap : DeclaredStep → DeclaredStep → Bool
  | .inl (.payload x _), .inl (.payload y _) => x != y
  | .inr (.page _), .inl (.index _) | .inr (.page _), .inr (.interval ..) => true
  | .inr (.window x), .inl (.index _) | .inr (.window x), .inr (.interval ..)
  | .inr (.window x), .inr (.page _) => x == "last" || x == "filled"
  | .inr (.window "next"), .inr (.window "free")
  | .inr (.window "last"), .inr (.window "filled") => true
  | _, _ => false

def overlapAtEveryPosition : List DeclaredStep → List DeclaredStep → Bool
  | x :: xs, y :: ys =>
    if x == y then overlapAtEveryPosition xs ys
    else DeclaredStep.fixedOverlap x y || DeclaredStep.fixedOverlap y x
  | _, _ => true

/-- A physical observation for *comparison only*. Support is a
traversal prefix. Replacing an ancestor can change the traversal,
but a write to a sibling of the selected field cannot. A descriptor is a word
the lookup of an element reads. -/
structure ComparedPart where
  argument : String
  place : Place
  writes : Bool
  support : Bool := false
  descriptor : Bool := false
  positionWord : Bool := false
  contractRead : Bool := false
  declared : Option RowRegion := none

/-- Two entries of one argument's row are compared by EFF-5's declared paths.
The words a lookup reads take no part in the comparison, of one argument or
of two: every entry is evaluated before any of them writes, and a measure
overlaps no slot [WIN-2], so a call may write a length and read or write an
element beside it. A measure an entry names, or a contract reads, is a part of
its own and is compared. -/
def ComparedPart.compatible (a b : ComparedPart) : Bool :=
  if !a.writes && !b.writes then true
  else if a.descriptor || b.descriptor then true
  else if a.argument == b.argument &&
      (a.contractRead || b.contractRead ||
        a.declared.any fun x => b.declared.any fun y => overlapAtEveryPosition x.declared y.declared)
    then true
  else if a.support then !b.place.covers a.place
  else if b.support then !a.place.covers b.place
  else !a.place.overlaps b.place

/-- The physical words of this step, before descending to its suffix.
For an index the typed slot support supplies the subscript's read flag.
A page uses the same subscript, even though its group comparison lists
additional words. See StepR.positionWords. -/
def positionDependency (σ : StateSetting) (ty : σ.Ty) (a : Owned) (q : LayoutQuery)
    (last : Bool) (p : Path) : Bool :=
  let ring := p == [Layout.head] || p == [Layout.cap]
  match q with
  | .slot _ => ring
  | .rowSlots (.page _) => ring && (σ.layoutSupport ty a (.slot 0)).contains p
  | .rowSlots (.window _) => ring
  | .rowSlots .all => p == [Layout.cap]
  | .segment _ | .rowSlots (.segment _) => p == [Layout.bounds]
  | .measure m => last && m == "len" && p == [Layout.cap]
  | _ => false

/-- Resolve the same path with just the position words of each typed
step. Removing comparison dependencies does not change slot resolution.
RowRegion paths have at most one measure, at the selection. -/
def positionPaths (σ : StateSetting) (idx : String → Option Int) (path : ObservationPath)
    (ty : σ.Ty) (data : Option Owned) (projected : Bool) : List Path :=
  let last := match path.getLast? with
    | some (.measure _) => true
    | _ => false
  let positions := { σ with
    measurePath := fun _ _ _ => none
    layoutSupport := fun t a q =>
      (σ.layoutSupport t a q).filter (positionDependency σ t a q last) }
  (observePath positions idx path [] ty data projected).filterMap fun part =>
    if part.descriptor then some part.path else none

/-- Row paths and the separate contract footprint, including entry
reads. Widening is confined to the physical comparison. Resolution
uses the actual pre-call arguments, even for a postcondition. -/
def comparisonParts (σ : StateSetting) (sig : EntrySig σ) (store : Store)
    (params : List (RootEntry σ.toRelSetting)) : Option (List ComparedPart) := do
  let st := entryRoots σ sig
  let memo := params.map fun e => (entryVerName e.name, some e.held)
  let groups ← st.known.mapM fun (_, d) => do
    let e ← params.find? fun x => x.name == d.parameter
    let ty ← σ.referent e.ty
    let eval := frozenIndex st store memo d
    let data := captureContents store e.held
    let projected := match e.held with | .range .. => true | _ => false
    let locate (path : ObservationPath) (row : Option RowRegion) (writes : Bool) :
        Option (List ComparedPart) := do
      let parts := observePath σ (fun x => eval (.name x)) path [] ty data projected
      guard (parts.all (·.typed))
      let words := if row.isSome then positionPaths σ (fun x => eval (.name x)) path ty data projected else []
      return parts.filterMap fun part =>
        (physicalObservation e.held part).map fun p =>
          ({ argument := d.parameter, place := p, writes := writes && !part.support,
             support := part.prefixOnly, descriptor := part.descriptor, positionWord := part.descriptor && words.contains part.path,
             contractRead := row.isNone,
             declared := row } : ComparedPart)
    let rows ← d.rows.mapM fun row => locate (row.region eval) (some row) (d.writes.contains row)
    let erased := { d with reads := [], writes := [] }
    let contracts ← (erased.regions σ eval true).mapM fun path => locate path none false
    return (rows ++ contracts).flatten
  return groups.flatten

/-- Whether this observation covers a supplied definition's access [SCOPE-3]. -/
def ComparedPart.permitsAccess (p : ComparedPart) (write : Bool) (q : Place) : Bool :=
  match p.declared with
  | none => false
  | some _ =>
    if p.support || p.contractRead then false
    else if p.descriptor then !write && p.positionWord && p.place == q
    else (!write || p.writes) && p.place.covers q

def ComparedPart.separated : List ComparedPart → Bool
  | [] => true
  | a :: rest => rest.all a.compatible && separated rest

/-- L6 supplies the by-value places and offset dependencies at the
argument evaluation. L4 supplies the physical separation for compared
pairs. The callee's reads of its contracts introduce no run-time access. -/
def comparedApart (σ : StateSetting) (sig : EntrySig σ) (store : Store)
    (params : List (RootEntry σ.toRelSetting)) (values : List ComparedPart := []) : Bool :=
  (comparisonParts σ sig store params).any fun refs =>
    ComparedPart.separated (refs ++ values)

-- spec REL-3 4a404f549b5621e9
/-- The type invariants REL-3 gives a function's entry as requirements hold
there, each in the entry frame as a requirement does: its clause with its
binder replaced by the parameter, or for a reference parameter by its
referent. A call owes them (`invariantsOwedAtCall`), and
`CallDerivedGivesInvariants` gives this from its derived obligations. -/
def InvariantsAtEntry (σ : StateSetting) (sig : EntrySig σ) (a : ArrivalAt σ) : Prop :=
  ∀ x c, (x, c, PlaceKind.requirement) ∈ invariantPositions σ.toRelSetting sig.ctx →
    ∀ ty isRef, (x, ty, isRef) ∈ sig.params →
      Holds σ.toRelSetting (entryFrame σ sig a)
        ((σ.carriedClause c).2.substMany
          [((σ.carriedClause c).1, if isRef then Term.deref (.name x) else .name x)])

/-- A read under a binder prefix is used at the tuples selected by
the prefix. Agreement for each endpoint is a separate, earlier use. -/
def underBinders (σ : RelSetting) (P : RelFrame σ → Prop) :
    RelFrame σ → List Binder → Prop
  | f, [] => P f
  | f, b :: bs =>
    ∀ lo hi, evalInt σ f b.lo = some lo → evalInt σ f b.hi = some hi →
      ∀ z, lo ≤ z → z < hi → underBinders σ P (f.bind b.var z) bs

/-- Each of the places holds a value of the element type of `ty`. A step takes
no value out of an element [OWN-1, WIN-3], so each element of a run a valid
reference names has one, as the one place of a reference to a single place
does. -/
def ElementsHeld (σ : StateSetting) (s : Store) (ty : σ.Ty) (es : List Place) : Prop :=
  ∃ el, σ.element ty = some el ∧ ∀ p ∈ es, ∃ w, ownedAt s p = some w ∧ typedHeld σ (.owned w) el = true

theorem ElementsHeld.element {σ : StateSetting} {s : Store} {ty : σ.Ty} {es : List Place}
    (h : ElementsHeld σ s ty es) : (σ.element ty).isSome = true := by
  obtain ⟨el, he, _⟩ := h
  rw [he]
  rfl

/-- What a place holds is an owned value wherever it holds anything. -/
theorem ElementsHeld.owned {σ : StateSetting} {s : Store} {ty : σ.Ty} {es : List Place}
    (h : ElementsHeld σ s ty es) : ∀ p ∈ es, (s.get? p).isSome = (ownedAt s p).isSome := by
  obtain ⟨_, _, h⟩ := h
  intro p hp
  obtain ⟨w, hw, _⟩ := h p hp
  unfold ownedAt at hw ⊢
  cases hg : s.get? p with
  | none => rfl
  | some x => cases x <;> simp_all

/-- A contract can use the count of the ordinary range it received.
The argument's binding and element type must still be identifiable, but
the count has no dependence on the stores or the validity history. -/
def ReadUse.CountAvailable (σ : StateSetting) (f : RelFrame σ.toRelSetting) (u : ReadUse) : Prop :=
  ∃ early e ty b es ks, u.selection = some early ∧
    u.term.directLength? = some (u.root, early) ∧
    f.lookup u.root = some e ∧ σ.referent e.ty = some ty ∧
    σ.capturesLength ty = true ∧ (σ.element ty).isSome = true ∧
    e.held = .range b es ks ∧ b.keyed = false ∧
    inTypeRange σ (.owned (.int 64 false (Int.ofNat es.length))) (σ.int 64 false) = true

theorem ReadUse.countAvailable_of_capture {σ : StateSetting} {f : RelFrame σ.toRelSetting} {u : ReadUse}
    {e : RootEntry σ.toRelSetting} {ty : σ.Ty} {early : Bool} {s : Store} {p : Place} {mode : RangeMode}
    (sel : u.selection = some early) (len : u.term.directLength? = some (u.root, early))
    (found : f.lookup u.root = some e) (ref : σ.referent e.ty = some ty)
    (captures : σ.capturesLength ty = true) (typed : captureTyped σ ty (some mode) s p e.held = true)
    (counted : ∀ b es ks, e.held = .range b es ks →
      inTypeRange σ (.owned (.int 64 false (Int.ofNat es.length))) (σ.int 64 false) = true) :
    u.CountAvailable σ f := by
  cases held : e.held with
  | owned | ref => simp [held, captureTyped] at typed
  | range b es ks =>
    have ordinary : σ.entryElement ty = none :=
      Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp captures).1).2
    simp only [held, captureTyped, ordinary, Option.isSome_none, Bool.and_eq_true,
      Option.any_eq_true, beq_iff_eq] at typed
    obtain ⟨⟨_, keyed⟩, el, elem, _⟩ := typed
    exact ⟨early, e, ty, b, es, ks, sel, len, found, ref, captures,
      by rw [elem]; rfl, held, keyed.symm, counted b es ks held⟩

theorem ReadUse.CountAvailable.value {σ : StateSetting} {f : RelFrame σ.toRelSetting} {u : ReadUse}
    (h : u.CountAvailable σ f) (free : List.lookup u.root f.bound = none) :
    ∃ n, f.retainedLength u.root = some n ∧
      inTypeRange σ (.owned (.int 64 false n)) (σ.int 64 false) = true := by
  obtain ⟨_, _, _, _, es, _, _, _, found, ref, _, _, held, ordinary, bound⟩ := h
  exact ⟨Int.ofNat es.length, RelFrame.retainedLength_of_range free found ref held ordinary, bound⟩

theorem ReadUse.CountAvailable.contract {σ : StateSetting} {f : RelFrame σ.toRelSetting} {u : ReadUse}
    (h : u.CountAvailable σ f) {c : Contract} (param : u.root ∈ c.params) (free : List.lookup u.root f.bound = none) :
    ∃ n, contractCount σ c f u.root = some n := by
  obtain ⟨n, value, _⟩ := h.value free
  obtain ⟨_, _, _, _, _, _, _, _, found, ref, captured, _⟩ := h
  refine ⟨n, ?_⟩
  unfold contractCount
  rw [found]
  simp [guard, param, ref, captured, value]

/-- L3 and L4 evidence for a read, before any rewriting. The
reference binding has a valid history, the appropriate store contains
its plain target or ordered selection, each element place of a range holds
a value of the element type (`ElementsHeld`), and each present terminal
selected under the source binders has the required type. A name read with no
referent selected reaches what the frame holds, which at a type with no
referent is an owned value [TYPE-12]. -/
def ReadUse.available (σ : StateSetting) (f : RelFrame σ.toRelSetting) (u : ReadUse) : Prop :=
  match u.selection with
  | none => readHolds σ.toRelSetting f (.name u.root) = true ∧
      ∀ e, f.lookup u.root = some e → σ.referent e.ty = none → ∃ w, e.held = .owned w
  | some atEntry =>
    let s := if atEntry then f.entry else f.now
    ∃ e ty w, f.lookup u.root = some e ∧ σ.refValid f.history e.root = true ∧
      σ.referent e.ty = some ty ∧ captureContents s e.held = some w ∧
      (match e.held with
       | .ref _ _ => typedHeld σ (.owned w) ty = true
       | .range b es _ => es.Nodup ∧ (∀ p ∈ es, b.covers p = true) ∧
           ElementsHeld σ s ty es ∧
          inTypeRange σ (.owned (.int 64 false (Int.ofNat es.length))) (σ.int 64 false) = true
       | _ => False) ∧
      underBinders σ.toRelSetting (fun env =>
        let path := u.term.observation fun t =>
          ((evalInt σ.toRelSetting env t).map ObservationStep.index).getD .missing
        (observePath σ (fun _ => none) path [] ty (some w)
          (match e.held with | .range .. => true | _ => false)).all
            (fun p => p.support || p.typed) = true) f u.scope

/-- Ordinary contracts share the point-read rule. For a count, the
formal must be free at this occurrence and its retained argument must
supply the extent. The two source conditions describe the different
name resolutions in an exit view and in a caller's continuation. -/
def ReadUse.ContractSource (σ : StateSetting) (c : Contract) (f : RelFrame σ.toRelSetting)
    (u : ReadUse) (physical selected : Prop) : Prop :=
  (u.available σ f ∧ physical) ∨
    (u.root ∈ c.params ∧ f.bound.lookup u.root = none ∧
      (∀ b ∈ u.scope, b.var ≠ u.root) ∧ u.CountAvailable σ f ∧ selected)

/-- An arrival at a function's entry: each parameter's place holds a value of
its type (`typedHeld`), each reference parameter's referent root is placed
where the reference's path names and holds a value of the referent type, the store
holds each named const as the setting folds it, and the requirements hold in
the entry frame, as a caller whose call's obligations were derived gives
them [REL-6], and so do the type invariants REL-3 gives as requirements,
apart from them (`InvariantsAtEntry`). The reads of the clauses the entry
state adds are available in that frame (`ReadUse.available`), as
`ReadsAvailable` asks at a local invariant and `CallReadSources` at a return.
For a clause that selects an element of a passed range this asks that the
range have no more elements than its length's type counts, so that the value
the state names for the length exists. In an execution that begins at the
program's start it is `RangesCounted`. -/
def EntryArrival (σ : StateSetting) (sig : EntrySig σ) (a : ArrivalAt σ) : Prop :=
  sig.formed = true ∧ a.entry = a.store ∧
  comparedApart σ sig a.entry (entryFrame σ sig a).roots = true ∧
  (∀ x ty isRef, (x, ty, isRef) ∈ sig.params → ∃ p h, a.place x = some p ∧ a.store.get? p = some h ∧
    typedHeld σ h ty = true ∧
    (isRef = false → ∃ w, h = .owned w) ∧
    (isRef = true → σ.refValid a.history p.root = true ∧
      ∃ q rty, a.place (referentName x) = some q ∧ σ.referent ty = some rty ∧
        captureTyped σ rty (sig.ranges.lookup x) a.entry q h = true)) ∧
  ConstantsInStore σ.toRelSetting (entryFrame σ sig a) ∧
  (∀ s ∈ sig.contract.requires, Holds σ.toRelSetting (entryFrame σ sig a) s) ∧
  InvariantsAtEntry σ sig a ∧
  ∀ u ∈ entryUses σ sig, u.available σ (entryFrame σ sig a)

/-- Physical sources for the names of a batch of clauses. The
activation-entry leg, when requested, uses its entry version. The
target is found from the *input* binding, before allocating reads.
A read at a position a named constant gives also needs the two stores to
agree on the constants: `State.observes` takes the constant's value at
entry for its value at the point. No step of an execution changes a constant
(`reaches_keeps_constants`), so every reachable arrival has that agreement. -/
def ReadSources (σ : StateSetting) (st : State σ) (v : SValuation)
    (a : ArrivalAt σ) (us : List ReadUse) : Prop :=
  let f := pointFrame σ st v a
  ∀ u ∈ us, ConstantsKept σ.toRelSetting a.entry a.store ∧ u.available σ f ∧
    ∀ atEntry, u.selection = some atEntry → ∀ r ver,
      st.names.lookup u.root = some r → st.rootVer r = some ver → st.readsTarget ver = true →
      ∃ e ty, f.lookup u.root = some e ∧ σ.referent e.ty = some ty ∧
        SelectedSource σ st v (if atEntry then a.entry else a.store) ver e.held ty

/-- Physical sources for reads in a frame a state describes under a
valuation: the formal referents have places, each read is available, and a
reference whose target the state records holds in the frame what the one
selected target names, in the store the read selects. A header's summary of a
rebound reference takes the reference's content as an input, so the facts of
the state alone do not say where the reference points. In the point frame of
an arrival the state covers this is `ReadSources` without its agreement of
the constants, which `ConstantsInStore` gives (`frameSources_of_covers`). -/
def FrameSources (σ : StateSetting) (st : State σ) (v : SValuation) (f : RelFrame σ.toRelSetting)
    (us : List ReadUse) : Prop :=
  (∀ r ∈ st.roots, (st.formal? r.1).isSome = true → (v.place r.1).isSome = true) ∧
  ∀ u ∈ us, u.available σ f ∧
    ∀ atEntry, u.selection = some atEntry → ∀ r ver,
      st.names.lookup u.root = some r → st.rootVer r = some ver → st.readsTarget ver = true →
      ∃ e ty, f.lookup u.root = some e ∧ σ.referent e.ty = some ty ∧
        SelectedSource σ st v (if atEntry then f.entry else f.now) ver e.held ty

/-- The exit view records a formal target using the reference held
at entry. A count needs that target for its extent, without a claim
on the contents of the final store. -/
def ExitFrameSources (σ : StateSetting) (c : Contract) (st : State σ) (v : SValuation)
    (f : RelFrame σ.toRelSetting) (us : List ReadUse) : Prop :=
  (∀ r ∈ st.roots, (st.formal? r.1).isSome = true → (v.place r.1).isSome = true) ∧
  ∀ u ∈ us, u.ContractSource σ c f True True ∧
    ∀ early, u.selection = some early → ∀ r ver,
      st.names.lookup u.root = some r → st.rootVer r = some ver → st.readsTarget ver = true →
      ∃ e ty, f.lookup u.root = some e ∧ σ.referent e.ty = some ty ∧
        ∀ store, SelectedSource σ st v store ver e.held ty

/-- A direct count through a valid reference to an ordinary range. Nothing is
said of what the range's elements hold in either store. -/
def ReadUse.Counted (σ : StateSetting) (f : RelFrame σ.toRelSetting) (u : ReadUse) : Prop :=
  u.CountAvailable σ f ∧ ∀ e, f.lookup u.root = some e → σ.refValid f.history e.root = true

/-- `FrameSources` where a use may also be a count that no store supplies. A
contract's clause has these sources in the frame of the return under a history
that has the counted arguments valid (`CountHistory`). -/
def CountedSources (σ : StateSetting) (st : State σ) (v : SValuation) (f : RelFrame σ.toRelSetting)
    (us : List ReadUse) : Prop :=
  (∀ r ∈ st.roots, (st.formal? r.1).isSome = true → (v.place r.1).isSome = true) ∧
  ∀ u ∈ us, (u.available σ f ∨ u.Counted σ f) ∧
    ∀ atEntry, u.selection = some atEntry → ∀ r ver,
      st.names.lookup u.root = some r → st.rootVer r = some ver → st.readsTarget ver = true →
      ∃ e ty, f.lookup u.root = some e ∧ σ.referent e.ty = some ty ∧
        SelectedSource σ st v (if atEntry then f.entry else f.now) ver e.held ty

theorem FrameSources.counted {σ : StateSetting} {st : State σ} {v : SValuation} {f : RelFrame σ.toRelSetting}
    {us : List ReadUse} (h : FrameSources σ st v f us) : CountedSources σ st v f us :=
  ⟨h.1, fun u hu => ⟨.inl (h.2 u hu).1, (h.2 u hu).2⟩⟩

theorem CountedSources.sub {σ : StateSetting} {st : State σ} {v : SValuation} {f : RelFrame σ.toRelSetting}
    {us vs : List ReadUse} (h : CountedSources σ st v f us) (sub : ∀ u ∈ vs, u ∈ us) : CountedSources σ st v f vs :=
  ⟨h.1, fun u hu => h.2 u (sub u hu)⟩

-- spec STATE-1 59f4085a10290ab4
/-- What part L8 asks of the one derivation (part L9): what it derives in a
state holds in each frame the state describes in which the obligation's
reads of roots reach what the frame holds (`frameReads`), each reference it
reads through points where the state records (`FrameSources`), and the stores
hold the named constants as the setting folds them (`ConstantsInStore`).
A consumed binding stays a name in scope whose root holds no value, so a
frame a state describes may lack a name an obligation reads, and a derivation
that takes a read's type range is sound only where the read holds a value.
Part L7's `DerivationSound` asks it of every described frame, which no such
derivation meets; `StateProof.derivesSound_derivationSound` gives it of the
derivation whose states pair a state with the reads held. -/
def DerivesSound (σ : StateSetting) (derives : State σ → Obligation → Bool) : Prop :=
  ∀ (st : State σ) (o : Obligation) (f : RelFrame σ.toRelSetting) (v : SValuation),
    derives st o = true → ModelsUnder σ st f v → frameReads σ f o.rootReads = true →
      FrameSources σ st v f o.readUses → ConstantsInStore σ.toRelSetting f →
      ObligationHolds σ.toRelSetting f o

/-- What an exit asks of the one derivation beside `DerivesSound`: a count in
the obligation, or in a question the derivation makes of its reads, needs the
reference and not the elements (`CountedSources`). -/
def DerivesCountedSound (σ : StateSetting) (derives : State σ → Obligation → Bool) : Prop :=
  ∀ (st : State σ) (o : Obligation) (f : RelFrame σ.toRelSetting) (v : SValuation),
    derives st o = true → ModelsUnder σ st f v → CountedSources σ st v f o.readUses →
      ConstantsInStore σ.toRelSetting f → ObligationHolds σ.toRelSetting f o

theorem DerivesCountedSound.sound {σ : StateSetting} {derives : State σ → Obligation → Bool}
    (h : DerivesCountedSound σ derives) : DerivesSound σ derives :=
  fun st o f v derived models _ sources folds => h st o f v derived models sources.counted folds

/-- An arrival's two stores hold each named constant as the setting folds it. -/
def StoresFold {σ : StateSetting} (a : ArrivalAt σ) : Prop :=
  ConstantsInStore σ.toRelSetting { entry := a.entry, now := a.store, history := a.history, roots := [] }

/-- Formation of a source relation and its reads are supplied by
the program's typing and realization, independently of derivability.
At a header use FromHeader, which keeps the entering nodes as well as
the current summary. A local invariant uses the incoming acts' constraint.
Coverage of the stored binding alone cannot identify its live path. -/
def ReadsAvailable (σ : StateSetting) (st : State σ) (a : ArrivalAt σ) (ss : List Stated)
    (realized : SValuation → Prop := fun _ => True) : Prop :=
  (∀ s ∈ ss, ∃ ctx k, statedFailure σ.toRelSetting ctx k s = none) ∧
  ∀ v, realized v → CoversUnder σ st a v → ReadSources σ st v a (ss.flatMap Stated.readUses)

/-- A referent read of a return clause takes its value from the path the
state selects: for the reference the call passes for the read's
parameter, where the state reads that reference's target, the frame's
binding of the parameter holds what that selected path gives in the
store the read selects. -/
def ReturnSelectionSource (σ : StateSetting) (st : State σ) (info : CallInfo σ)
    (v : SValuation) (f : RelFrame σ.toRelSetting) (u : ReadUse) : Prop :=
  ∀ atEntry, u.selection = some atEntry → ∀ r, info.refs.lookup u.root = some r →
    st.readsTarget r = true → ∃ e ty, f.lookup u.root = some e ∧ σ.referent e.ty = some ty ∧
      SelectedSource σ st v (if atEntry then f.entry else f.now) r e.held ty

/-- A captured count uses the selection already established at entry.
The post-call store need not contain any of its elements. -/
def ReturnReadSource (σ : StateSetting) (st : State σ) (info : CallInfo σ)
    (v : SValuation) (f : RelFrame σ.toRelSetting) (u : ReadUse) : Prop :=
  u.ContractSource σ info.contract f (ReturnSelectionSource σ st info v f u)
    (∀ r, info.refs.lookup u.root = some r → st.readsTarget r = true →
      ∃ e ty, f.lookup u.root = some e ∧ σ.referent e.ty = some ty ∧
        SelectedSource σ st v f.entry r e.held ty)

/-- Evidence obtained from the actual arguments at call entry. This
is independent of the validity of those arguments at the return. -/
def ReturnCounts (σ : StateSetting) (info : CallInfo σ) (f : RelFrame σ.toRelSetting) : Prop :=
  ∀ s tag, (s, tag) ∈ info.returnClauses → ∀ u ∈ s.readUses, info.capturedCount u = true →
    u.root ∈ info.contract.params ∧ u.CountAvailable σ f

/-- What the clauses of a concrete return read. The continuation reads the
referents of every clause, with their types' facts, before any route is
known, so what each reads is available and has a source whichever variant
the result holds. A subscript by a payload field the result does not have
selects nothing, which `ReadUse.available` admits. The source is the
argument supplied by the caller. The history is the callee's final history
even for a read of the pre-call store. -/
def CallReadSources (σ : StateSetting) (st : State σ) (info : CallInfo σ)
    (v : SValuation) (f : RelFrame σ.toRelSetting) : Prop :=
  ∀ s tag, (s, tag) ∈ info.returnClauses → ∀ u ∈ s.readUses,
    ReturnReadSource σ st info v f u

/-- The callee's argument comparison uses its signature and the
evaluated caller places. The value accesses also include any reads
on which a by-value actual's position depended. -/
def callCompared (σ : StateSetting) (st : State σ) (info : CallInfo σ) (v : SValuation)
    (s : Store) (params : List (RootEntry σ.toRelSetting)) : Bool :=
  let sig : EntrySig σ :=
    { fn := info.callee, contract := info.contract, ctx := info.ctx,
      params := info.ctx.params.map fun (x, ty) => (x, ty, (σ.referent ty).isSome) }
  let places := info.valueAccesses.mapM fun e =>
    (placeUnder σ st v e.root e.path).map fun p =>
      ({ argument := e.argument, place := p, writes := e.consumes } : ComparedPart)
  places.any fun ps => comparedApart σ sig s params ps

/-- A write below an aggregate preserves its shape, and one below a sparse
parent preserves its entry default. The frame
on disjoint places alone would allow a tag change with every field
unchanged. L4 supplies this for each proper prefix of the written place `w`
that no other place written through its root covers. A value under a written
place takes the shape the write leaves: a call can write a part of an element
and take the element. `written` holds the places of the whole call, each with
the root it is written through. -/
def ancestorsKept (written : List (String × Place)) (s t : Store) (w : String × Place) : Bool :=
  (List.range w.2.path.length).all fun i =>
    let p : Place := ⟨w.2.root, w.2.path.take i⟩
    (written.any fun x => x.1 == w.1 && x.2.covers p) || match s.get? p, t.get? p with
    | some (.owned (.agg h tag ps)), some (.owned (.agg k tag' qs)) =>
      h == k && tag == tag' && ps.length == qs.length
    | some (.owned (.keyed m)), some (.owned (.keyed n)) => decide (n.numbers = m.numbers)
    | _, _ => false

/-- The places a call's row writes, each with the root written, resolved in
the store before the call. A window part of a called function's row gives every
slot the function can reach under it (`CallInfo.actualWrite`), so they are the
places the call can have written, not only the ones it did. -/
def callPlaces (σ : StateSetting) (st : State σ) (info : CallInfo σ) (v : SValuation) (s : Store) :
    List (String × Place) :=
  (callWrites σ info st.canon).flatMap fun w =>
    ((st.targetsOf st.nodes.length w.1).filter (RefTarget.selected v (evalAll σ v st))).flatMap fun t =>
      ((rowPlaces σ st v s w.1 t w.2).getD []).map fun p => (t.root, p)

/-- Whether two contents are alike as far as one observed part reads them:
each value above the part has one shape in both, and so has the value the
part marks on the way to another, while a part observed for its value or as a
word of a layout has one value in both. Of the length an element is looked up
by, both admit the position or neither does. -/
def partAlike (w s : Option Owned) (part : ObservedPart) : Bool :=
  ((List.range part.path.length).all fun i => shapeAt w (part.path.take i) == shapeAt s (part.path.take i)) &&
    match part.lookup with
    | some (z, _) =>
      lengthAdmits (w.bind fun x => x.at? part.path) z == lengthAdmits (s.bind fun x => x.at? part.path) z
    | none =>
      if part.prefixOnly then shapeAt w part.path == shapeAt s part.path
      else decide ((w.bind fun x => x.at? part.path) = s.bind fun x => x.at? part.path)

/-- Whether a call shows nothing of a written referent on which its version
and the store differ. A written length can bring an element into view that no
observation read before the call, so that nothing said the two agreed there.
Each part observed after the call that lies at or below no place written
through the referent was alike in the version and the store before it. -/
def shownAlike (σ : StateSetting) (st : State σ) (v : SValuation) (a a' : ArrivalAt σ)
    (written : List (String × Place)) : Bool :=
  st.roots.all fun (r, ver) => (st.formal? r).all fun d => !(written.any (·.1 == r)) ||
    match a.capture d, st.tyOf ver with
    | some h, some ty =>
      (observed st d (a.inputs d) a.entry ty (captureContents a'.store h)).all fun part =>
        (physicalObservation h part).all fun z =>
          written.any (fun w => w.1 == r && w.2.covers z) ||
            partAlike (contentValue (evalAll σ v st) ver) (captureContents a.store h) part
    | _, _ => false

/-- Whether each element and segment the state looks up in a formal's referent
after a call is found where it was found before, or was not found then either.
A call may write the length by which another reference's element or segment is
looked up, which `protectedApart` passes over: what is read there lies below
the length at every point, or the call would bring it into view or take it
away. A length
the call writes through the same reference is what that reference's version has
after the call, so the lookup may change with it. -/
def lookupsKept {σ : StateSetting} (st : State σ) (a a' : ArrivalAt σ) (written : List (String × Place)) : Bool :=
  st.roots.all fun (r, ver) => (st.formal? r).all fun d =>
    match a.capture d, st.tyOf ver with
    | some h, some ty =>
      (observed st d (a.inputs d) a.entry ty (captureContents a'.store h)).all fun part =>
        part.lookup.isNone || (physicalObservation h part).all fun z =>
          written.any (fun w => w.1 == r && w.2.covers z) ||
            partAlike (captureContents a.store h) (captureContents a'.store h) part
    | _, _ => false

/-- An operand of a table row's call as the store `s` has it, with its type: a
value the parameter holds, or the window at the place its reference names. -/
def storeOperand (σ : StateSetting) (s : Store) (e : RootEntry σ.toRelSetting) : Option (σ.Ty × Owned) :=
  match e.held, σ.referent e.ty with
  | .ref p _, some ty => (ownedAt s p).map fun w => (ty, w)
  | .owned w, _ => some (e.ty, w)
  | _, _ => none

/-- What a table row gives at the operands the store `s` has. -/
def storeGives (σ : StateSetting) (op : String) (s : Store) (params : List (RootEntry σ.toRelSetting)) :
    Option (List Owned × Owned) :=
  (params.mapM (storeOperand σ s)).bind (σ.rowStored op)

/-- The places a call's reference parameters name, in order. -/
def windowPlaces {σ : StateSetting} (params : List (RootEntry σ.toRelSetting)) : List Place :=
  params.filterMap fun e =>
    match e.held with
    | .ref p _ => some p
    | _ => none

-- spec OP-17 f301ab36dc6c541e
/-- Whether a call of an operation table row ran as its cells say: where the
row gives a value at the operands the store before the call has, the store
after the call holds the windows it gives, each at its reference parameter's
place, and the call returned the result it gives. It speaks of the two stores
and the callee's parameters alone. A call of any other function is not
asked. -/
def rowExecuted (σ : StateSetting) (callee : String) (params : List (RootEntry σ.toRelSetting))
    (result : RootEntry σ.toRelSetting) (before after : Store) : Bool :=
  (σ.rowOp callee).all fun op => (storeGives σ op before params).all fun (ws, r) =>
    decide (ownedOf (some result.held) = some r) &&
      ((windowPlaces params).zip ws).all fun (p, w) => decide (ownedAt after p = some w)

/-- Whether the window `w'` that a table row gives at a version's operands is
the window `w` it gives at the store's, as far as the state observes the
root after the call: two aggregates of one shape, alike at each observed part
of the window (`partAlike`), and one value where a part above the window is
observed for its value. An ordinary root is observed whole. The call writes
some place of the root, as every row does of each window it is passed. -/
def windowAlike (σ : StateSetting) (st : State σ) (a a' : ArrivalAt σ) (written : List (String × Place))
    (root : String) (p : Place) (w' w : Owned) : Bool :=
  written.any (·.1 == root) && w'.shape.isSome && w'.shape == w.shape &&
    match st.formal? root with
    | none => decide (w' = w)
    | some d =>
      match a.capture d, (st.rootVer root).bind st.tyOf with
      | some h, some ty =>
        (observed st d (a.inputs d) a.entry ty (captureContents a'.store h)).all fun part =>
          (physicalObservation h part).all fun z =>
            if p.covers z then partAlike (some w') (some w) { part with path := z.path.drop p.path.length }
            else !z.covers p || part.prefixOnly || decide (w' = w)
      | _, _ => false

/-- Whether every value above the part at `s` is an aggregate that has the next part. -/
def aggregatesAbove (w : Option Owned) (s : Path) : Bool :=
  (List.range s.length).all fun i =>
    (w.bind (·.at? (s.take i))).any fun x => x.tag?.isSome && s[i]?.any fun k => decide (k < x.partCount)

/-- Whether the window a table row gives a version still leads to each place a reference
valid after the call holds below the window's place `p`: where the window of the version
before the call (`old`) and that of the store after it (`new`) both have the place,
so has the window given (`out`), each value above the place having the tag and the number
of parts of the one there in one of the two. So a slot beside the place is one still. A row may move an element that a valid reference refers to a part of, and the
element then at the slot is another in the version than in the store, where the state
observes neither (`windowAlike`). -/
def leadsBelow (σ : StateSetting) (st : State σ) (v : SValuation) (a' : ArrivalAt σ) (root : String) (p : Place)
    (old new out : Option Owned) : Bool :=
  let memo := evalAll σ v st
  st.roots.all fun (r, ver) =>
    !(st.placesKnown ver && ((a'.place r).any fun x => σ.refValid a'.history x.root) &&
      (st.targetsOf st.nodes.length ver).any fun t => t.root == root && t.selected v memo) ||
    ((contentIn memo ver).toList.flatMap heldPlaces).all fun e =>
      let s := e.path.drop p.path.length
      !p.covers e || !(aggregatesAbove old s && aggregatesAbove new s) ||
          aggregatesAbove out s && (List.range s.length).all fun i =>
            let head := fun (w : Option Owned) => (w.bind (·.at? (s.take i))).map fun x => (x.tag?, x.partCount)
            head out == head old || head out == head new

/-- Whether an operation table row gives at the operands of the state's
versions what it gives at the store's. A version agrees with the store only
where the state observes the root, so a row, which carries elements from one
place to another and to its result, could bring into view a part on which the
two differ. A row that changes less than its record writes gives each window at
the version's operands (`TableCall.lacks`). Another row is compared only where
it gives a value there: elsewhere the version keeps the value of its own, which
is the store's (`CallInputs`). The result is compared whole, since the continuation
gives its whole content, and a window where it is observed after the call
(`windowAlike`) and where a reference still valid leads below it (`leadsBelow`). The comparison is of the row's operands and what it gives,
and never of a root after the call. -/
def rowAgrees (σ : StateSetting) (st : State σ) (info : CallInfo σ) (v : SValuation) (a a' : ArrivalAt σ)
    (params : List (RootEntry σ.toRelSetting)) : Bool :=
  (σ.rowOp info.callee).all fun op =>
    let call := tableCall st info op
    let memo := evalAll σ v st
    (call.windows.all fun (k, t) => !call.lacks σ v memo st.tyOf k t) && (call.gives σ v memo st.tyOf).all fun (ws', r') =>
      (storeGives σ op a.store params).any fun (ws, r) =>
        decide (r' = r) && call.windows.all fun (k, t) => (t.place v memo).all fun (p, q) => (ws'[k]?).all fun w' =>
          decide ((windowPlaces params)[k]? = some p) &&
            (ws[k]?).any fun w => windowAlike σ st a a' (callPlaces σ st info v a.store) t.src.root p w' w &&
              leadsBelow σ st v a' t.src.root p ((contentValue memo t.before).bind (·.at? q)) (some w) (some w')

/-- Every substituted effect has one selected target. A change must
be under a resolved write, apart from what the other arguments' protected
observations read before the call and after it but for the length an element
is looked up by, each element is found as it was before the call
(`lookupsKept`), and the call shows no part of a written referent on which its
version and the store differed (`shownAlike`). The resulting store types those observations. A call of an
operation table row ran as the row's cells say (`rowExecuted`), and the row
gives at the versions' operands what it gives at the store's (`rowAgrees`). The return's
frame reads the store before the call as its entry store, where the state's
frame reads the activation's, so the two hold the same constants: no step of
an execution changes one (`reaches_keeps_constants`). -/
def CallReturned (σ : StateSetting) (st : State σ) (info : CallInfo σ) (v : SValuation)
    (a a' : ArrivalAt σ) (params : List (RootEntry σ.toRelSetting)) (result : RootEntry σ.toRelSetting) : Prop :=
  a.sameBut a' ∧ callCompared σ st info v a.store params = true ∧
  (∀ p, (∀ w ∈ callWrites σ info st.canon, ∀ t ∈ st.targetsOf st.nodes.length w.1,
      t.selected v (evalAll σ v st) = true →
      ∀ qs, rowPlaces σ st v a.store w.1 t w.2 = some qs → ∀ q ∈ qs, ¬ q.overlaps p) →
    a'.store.get? p = a.store.get? p) ∧
  (∀ w ∈ callWrites σ info st.canon, ∃ t qs,
    (st.targetsOf st.nodes.length w.1).filter (RefTarget.selected v (evalAll σ v st)) = [t] ∧
    rowPlaces σ st v a.store w.1 t w.2 = some qs ∧
    ∀ q ∈ qs, attributedWrite st a t.root q = true ∧ PlaceApart st a t.root q (atCall := true) ∧
      PlaceApart st a' t.root q (atCall := true) ∧
      ancestorsKept (callPlaces σ st info v a.store) a.store a'.store (t.root, q) = true) ∧
  shownAlike σ st v a a' (callPlaces σ st info v a.store) = true ∧
  lookupsKept st a a' (callPlaces σ st info v a.store) = true ∧
  CallReadSources σ st info v (returnFrame σ params result a.store a'.store a'.history) ∧
  StoreTyped σ st a' ∧ ConstantsKept σ.toRelSetting a.entry a.store ∧
  rowExecuted σ info.callee params result a.store a'.store = true ∧ rowAgrees σ st info v a a' params = true

/-- The roots of a callee's exit frame are the call's arguments: each
parameter passed by value holds its argument's value before the call, and
each reference parameter the caller's reference, each with its argument's
type. -/
def ReturnArgs (σ : StateSetting) (st : State σ) (info : CallInfo σ) (v : SValuation)
    (params : List (RootEntry σ.toRelSetting)) : Prop :=
  params.map (fun e => (e.name, e.ty)) = info.ctx.params ∧
  (info.contract.result :: params.map (·.name)).Nodup ∧
  ∀ e ∈ params, typedHeld σ e.held e.ty = true ∧
    ((∃ x w, info.values.lookup e.name = some x ∧ e.held = .owned w ∧
        contentIn (evalAll σ v st) (st.canon x) = some e.held ∧ st.tyOf (st.canon x) = some e.ty) ∨
      ∃ r rty, info.refs.lookup e.name = some r ∧ contentIn (evalAll σ v st) (st.canon r) = some e.held ∧
        st.tyOf (st.canon r) = some e.ty ∧ σ.referent e.ty = some rty ∧
        ((∃ p ks, e.held = .ref p ks) ∨ (∃ b es ks, e.held = .range b es ks)))

/-- The result's entry of a callee's exit frame: the contract's result
binder, of the call's result type, holding a value of it. -/
def ResultEntry (σ : StateSetting) (info : CallInfo σ) (result : RootEntry σ.toRelSetting) : Prop :=
  result.name = info.contract.result ∧ result.ty = info.resultTy ∧
    ∃ w, result.held = .owned w ∧ σ.typed w info.resultTy = true

-- spec REL-3 4a404f549b5621e9
/-- The type invariants REL-3 gives as postconditions hold in the frame of a
call's return, each as the continuation adds it: its clause with the binder
replaced by the result, or by a written reference parameter's referent at
the exit (`CallInfo.carriedPosts`). Each exit of the callee owes them
(`invariantsOwedAtExit`), and `ExitDerivedGivesInvariants` gives this from
its derived obligations. -/
def InvariantsAtReturn (σ : StateSetting) (info : CallInfo σ) (f : RelFrame σ.toRelSetting) : Prop :=
  ∀ s ∈ info.carriedPosts, Holds σ.toRelSetting f (s.withCounts (contractCount σ info.contract f))

/-- Whether a loop may give a root another binding: a change of the whole
root, or a reference root's summary. A change below the root keeps the
root's value present, so only these may empty or fill the root itself. -/
def HeaderInfo.replacesBinding (h : HeaderInfo) (r : String) : Bool :=
  h.writes.any (fun w => w.1 == r && w.2.whole) || h.summaries.any (·.1 == r)

/-- Whether a loop's header has a root: one of the entering state, or its
counted binder's. -/
def HeaderInfo.hasRoot {σ : StateSetting} (h : HeaderInfo) (entering : State σ) (r : String) : Prop :=
  (∃ ver, (r, ver) ∈ entering.roots) ∨ ∃ b, h.counted = some b ∧ b.root = r

-- spec STATE-5 220f88e98b3655f9
/-- An arrival at a loop's header in a later iteration has each root of the
header (`HeaderInfo.hasRoot`) where an earlier one has it: a root the body
opens may be elsewhere in each iteration, as the state of an atomic statement
is. A root of the entering state holds a value where the earlier arrival has
one, and the same reference, unless the loop replaces its binding
(`HeaderInfo.replacesBinding`): a write below a root needs its value and
leaves one. A summarized reference can be rebound as witnessed by
`SummaryHolds`. Of a referent the state observes nothing of, no presence is
asked: its version does not follow the store (`formalAgreement`), and a write
through another reference, which nothing compares with this one [EFF-5], may
take it away.

That the contents agree at every place the header does not list is no part of
this. The formation check of the header's list gives it of the versions
(`HeaderInfo.keptByNexts`), and the input's state covers the later arrival
(`StateProof/Header/Kept.lean`). -/
def UnwrittenKept (σ : StateSetting) (entering : State σ) (h : HeaderInfo) (a a' : ArrivalAt σ) : Prop :=
  (∀ r, h.hasRoot entering r → a'.place r = a.place r) ∧ a'.entry = a.entry ∧
  ConstantsKept σ.toRelSetting a.store a'.store ∧
  ∀ r ∈ entering.roots, ∀ p, a.place r.1 = some p →
    match entering.formal? r.1 with
    | some d =>
      ∃ ref ty, a.capture d = some ref ∧ entering.tyOf r.2 = some ty ∧
        ((captureContents a.store ref).isSome = (captureContents a'.store ref).isSome ∨
          h.replacesBinding r.1 = true ∨
          observedEach entering d (a.inputs d) a.entry ty (captureContents a'.store ref) = [])
    | none =>
      a.store.get? p = a'.store.get? p ∨ h.replacesBinding r.1 = true ∨
        ∃ o o', a.store.get? p = some (.owned o) ∧ a'.store.get? p = some (.owned o')

-- spec STATE-5 7249828fa74b2fcc
/-- A counted loop's binder at its header holds the lower endpoint's value on
entering the loop, and `b + 1`, the next root's value, on a next-header
input. -/
def BinderHolds (σ : StateSetting) (h : HeaderInfo) (entering : State σ) (a : ArrivalAt σ) (next : Bool) : Prop :=
  ∀ b ∈ h.counted, ∃ p q, a.place b.root = some p ∧
    (if next then a.place b.next else (entering.names.lookup b.lower).bind a.place) = some q ∧
    a.store.get? p = a.store.get? q

-- spec STATE-5 7249828fa74b2fcc
/-- A counted loop's binder at a next-header arrival holds the previous
header arrival's binder plus one, which was below the upper endpoint's
value, evaluated once before the loop; neither endpoint's root is one the
header lists as changed. -/
def NextBinder {σ : StateSetting} (entering : State σ) (h : HeaderInfo) (prev a : ArrivalAt σ) : Prop :=
  ∀ b ∈ h.counted, ∃ p bits sg z, prev.place b.root = some p ∧
    prev.store.get? p = some (.owned (.int bits sg z)) ∧ a.store.get? p = some (.owned (.int bits sg (z + 1))) ∧
    (∃ ru q bu su zu, entering.names.lookup b.upper = some ru ∧ prev.place ru = some q ∧
      prev.store.get? q = some (.owned (.int bu su zu)) ∧ z < zu) ∧
    ∀ w ∈ h.writes, some w.1 ≠ entering.names.lookup b.lower ∧ some w.1 ≠ entering.names.lookup b.upper

/-- An arrival keeps the input each join a state names took at an earlier
arrival, a join only the condition of a fact or of a node names among them
(`State.namesJoin`): a loop's later iteration does not change the edges
taken before the loop. -/
def TookKept {σ : StateSetting} (st : State σ) (prev a : ArrivalAt σ) : Prop :=
  ∀ j, st.namesJoin j = true → a.took j = prev.took j

/-- The holder keeps its reference even when REF-2 has ended its use.
Only a live holder must select a unique target and resolve it
in both the header versions and the current physical store. A saved
reference is the one the arrival brings, the holder's content, and lies at or
below the place its target's path gives (`targetAt`). -/
def summaryAgreement (σ : StateSetting) (st : State σ) (h : HeaderInfo) (v : SValuation)
    (a : ArrivalAt σ) : Bool :=
  let s := headerSummaries st h
  let memo := evalAll σ v s
  h.summaries.all fun (r, _) => Id.run do
    let name := h.summaryName r
    let some p := a.place r | return false
    let some actual := a.store.get? p | return false
    let some refTy := s.tyOf name | return false
    let some ty := σ.referent refTy | return false
    if !sameHeld (some actual) (contentIn memo name) then return false
    let selected := (s.targetsOf s.nodes.length name).filter (RefTarget.selected v memo)
    if !σ.refValid a.history p.root then
      return selected.isEmpty && (match actual with | .ref .. | .range .. => true | _ => false)
    let [t] := selected | return false
    let some key := t.choice | return false
    let some saved := contentIn memo key | return false
    if !saved.same actual then return false
    if !t.path.subscripts.all (fun x => match contentIn memo x with
      | some (.owned (.int 64 false z)) => typedHeld σ (.owned (.int 64 false z)) (σ.int 64 false)
      | _ => false) then return false
    if !targetAt σ s v a.store t actual ty then return false
    if t.capture != .plain then return true
    return sameHeld (some actual)
      (nodeContent σ v memo s.tyOf { name, kind := .val (.ref [t]), ty := refTy })

def SummaryHolds (σ : StateSetting) (st : State σ) (h : HeaderInfo) (v : SValuation) (a : ArrivalAt σ) : Prop :=
  summaryAgreement σ st h v a = true

/-- The targets the incoming state's reference of the holder `r` selects at
the arrival. -/
def incomingTargets {σ : StateSetting} (input : State σ) (v : SValuation) (r : String) : List RefTarget :=
  ((input.rootVer r).toList.flatMap (input.targetsVia v.holds input.nodes.length)).filter
    (RefTarget.selected v (evalAll σ v input))

/-- Read the incoming symbolic target before replacing any header
inputs. The choice of its location holds the reference the incoming state gives
the holder, and every other choice is cleared, a previous iteration's
included. Two formal roots can have the same place but different identities. -/
def HeaderInfo.withSummaries {σ : StateSetting} (h : HeaderInfo) (input : State σ)
    (a : ArrivalAt σ) (v : SValuation) : SValuation :=
  v.supply (h.summaries.flatMap fun (r, ls) =>
    let live := (a.place r).any fun p => σ.refValid a.history p.root
    let saved := (input.rootVer r).bind (contentIn (evalAll σ v input))
    let taken := if live then (incomingTargets input v r).map (fun t => (t.root, t.numbered)) else []
    (h.summaryName r, (a.place r).bind a.store.get?) ::
      ls.map fun l => (h.choiceName r l.root l.numbered, if taken == [(l.root, l.numbered)] then saved else none))

/-- The value each opaque subscript of a holder's location has at the
arrival: the one at the same position of the incoming target's path. -/
def HeaderInfo.indexValues {σ : StateSetting} (h : HeaderInfo) (input : State σ) (v : SValuation) (key : String) :
    Option Held :=
  h.summaries.findSome? fun (r, ls) => ls.findSome? fun l =>
    (incomingTargets input v r).findSome? fun t =>
      if t.root == l.root then
        (((h.indexPath r l.root l.path).subscripts.zip t.path.subscripts).lookup key).bind
          (contentIn (evalAll σ v input))
      else none

/-- What each root the header overlays holds at the arrival, by the name of
the header's version of it. -/
def HeaderInfo.rootValues {σ : StateSetting} (h : HeaderInfo) (st : State σ) (a : ArrivalAt σ) :
    List (String × Option Held) :=
  h.overlayRoots.filterMap fun r =>
    if (st.rootVer r).isNone then none else some (h.name ++ " " ++ r, rootContent st a r)

/-- The iteration supplies the written roots and the offsets of its
chosen paths. It cannot reassign entering operands or join decisions. -/
def HeaderInfo.atArrival {σ : StateSetting} (h : HeaderInfo) (st input : State σ) (a : ArrivalAt σ)
    (v : SValuation) (indices : String → Option Held) : SValuation :=
  (h.withSummaries input a v).supply (h.rootValues st a ++ h.indices.map fun key => (key, indices key))

/-- L4 witnesses the offsets afresh at each arrival. -/
def SummaryInputs (σ : StateSetting) (st input : State σ) (h : HeaderInfo) (v : SValuation)
    (a : ArrivalAt σ) : Prop :=
  ∃ indices, SummaryHolds σ st h (h.atArrival st input a v indices) a

/-- Publication keeps the exact incoming identity, including when two
descriptions name the same physical place. -/
def SummaryFrom (σ : StateSetting) (st input : State σ) (h : HeaderInfo) (v w : SValuation)
    (a : ArrivalAt σ) : Prop :=
  SummaryHolds σ st h w a ∧
    ∀ r ls, (r, ls) ∈ h.summaries → ∀ key ∈ h.choiceNames r ls,
      w.own key = (h.withSummaries input a v).own key

/-- A transfer may add new inputs, without reassigning any of the
values that were live before it. -/
def FromInput {σ : StateSetting} (st : State σ) (a : ArrivalAt σ)
    (prior : SValuation → Prop) (w : SValuation) : Prop :=
  ∃ v, prior v ∧ CoversUnder σ st a v ∧ KeepsInputs st v w

/-- The header starts from the entering state, even on a back edge.
Only the values from outside the loop are retained across iterations. The
header's version of each root it overlays takes what the store holds of the
root, the parts no observation reads among them: a call further on may show
such a part. -/
def FromHeader {σ : StateSetting} (entering input : State σ) (h : HeaderInfo)
    (a : ArrivalAt σ) (prior : SValuation → Prop) (w : SValuation) : Prop :=
  ∃ v, prior v ∧ CoversUnder σ input a v ∧ KeepsInputs entering v w ∧
    SummaryFrom σ entering input h v w a ∧ ∀ x ∈ h.rootValues entering a, w.own x.1 = x.2

/-- The input of each version a call's writes make is what the store holds of
the written root after the call. -/
def CallInputs {σ : StateSetting} (st : State σ) (info : CallInfo σ) (a' : ArrivalAt σ) (w : SValuation) : Prop :=
  ∀ n ∈ (callWritten σ st info).nodes, st.has n.name = false →
    ∀ old before src row, n.kind = .ver (.region old before src row) → w.own n.name = rootContent st a' src.root

/-- A returning call preserves the caller's inputs, including argument
temporaries and the captured indices of waiting bindings. The versions its
writes make take their inputs from the store after it (`CallInputs`). -/
def FromCall {σ : StateSetting} (st : State σ) (info : CallInfo σ) (a a' : ArrivalAt σ)
    (result : Held) (prior : SValuation → Prop) (w : SValuation) : Prop :=
  FromInput st a prior w ∧ contentIn (evalAll σ w (callContinuation σ st info)) info.result = some result ∧
    CallInputs st info a' w

/-- The union of nodes can introduce a constant's base version from
an untaken arm without introducing its root. Supply those fresh keys
from the actual store before the union makes them old inputs. -/
def SValuation.prepareConstants {σ : StateSetting} (v : SValuation) (input : State σ)
    (a : ArrivalAt σ) : SValuation :=
  { v with base := fun x =>
      if !x.startsWith (State.constVersion "") || input.has x then v.base x
      else
        let k := String.ofList (x.toList.drop (State.constVersion "").length)
        if (σ.constant k).isSome then (a.place (State.constRootName k)).bind (ownedAt a.store)
        else v.base x }

/-- The valuation carried from a selected input to the join. -/
def SValuation.atJoin {σ : StateSetting} (v : SValuation) (input : State σ)
    (a : ArrivalAt σ) (j : String) (i : Nat) : SValuation :=
  { v.prepareConstants input a with took := fun x => if x == j then some i else v.took x }

/-- The places at which a state reads an arrival's store through its roots: an
ordinary root's place, whose whole content its version gives, and the places
of a formal referent's capture, which its agreement reads (`formalAgreement`).
The capture is the content the valuation gives it, so it stays known where
the reference parameter's own root has left scope [STATE-1, STATE-6]. -/
def coverPlaces (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ) : List Place :=
  let memo := evalAll σ v st
  st.roots.flatMap fun r =>
    match st.formal? r.1 with
    | none => (a.place r.1).toList
    | some d => ((contentIn memo d.capture).map heldPlaces).getD []

/-- Whether the store of arrival `a'` agrees with that of `a` at each place
the state reads through its roots under the valuation (`coverPlaces`). The
facts and carried forms of a well-formed state are stable: they select no
referent, so of a store they read only named constants, and they never read
the history. -/
def untouchedB (σ : StateSetting) (st : State σ) (v : SValuation) (a a' : ArrivalAt σ) : Bool :=
  (coverPlaces σ st v a).all fun q => sameHeld (a.store.get? q) (a'.store.get? q)

/-- A step of another source leaves what the state at a point reads of an
arrival there as it was: `untouchedB`, and every named constant. -/
def Untouched (σ : StateSetting) (st : State σ) (v : SValuation) (a a' : ArrivalAt σ) : Prop :=
  untouchedB σ st v a a' = true ∧ ConstantsKept σ.toRelSetting a.store a'.store

/-- A call's return, from the point that makes the call to its continuation:
what `SymRun.continuation` asks beside the run at the call. The arguments are
evaluated at `a1`, under the valuations `args`, and `a2` is the arrival the call
leaves, before the acts that take its result. The contract uses one
history for all valuations. The subsequent acts use the history of
the actual continuation at `a2`. The two are one for a callee with an operation
row, which runs no body that could transfer. -/
inductive SymReturn {C P : Type} {σ : StateSetting} [BEq P] [SymCode C P σ] (c : C) (derives : State σ → Obligation → Bool) :
    P → ArrivalAt σ → (SValuation → Prop) → ArrivalAt σ → (SValuation → Prop) → ArrivalAt σ →
      P → ArrivalAt σ → (SValuation → Prop) → Prop
  | mk (q p : P) (before after : List (Act σ)) (info : CallInfo σ) (st : State σ) (a a1 a2 a' : ArrivalAt σ)
      (prior args out : SValuation → Prop) (params : List (RootEntry σ.toRelSetting))
      (result : RootEntry σ.toRelSetting) (history : σ.History) :
      SymCode.into c q = .continuation p before info after → stateAt c derives p = some st →
      ActsTaken σ st before a a1 prior args →
      (∀ v, args v → CoversUnder σ (st.applyAll before) a1 v →
        CallReturned σ (st.applyAll before) info v a1 { a2 with history } params result ∧
        ReturnArgs σ (st.applyAll before) info v params) → ResultEntry σ info result →
      PostconditionsAtReturn σ info (returnFrame σ params result a1.store a2.store history) →
      InvariantsAtReturn σ info (returnFrame σ params result a1.store a2.store history) →
      ActsTaken σ (callContinuation σ (st.applyAll before) info) after a2 a'
        (FromCall (st.applyAll before) info a1 a2 result.held args) out →
      (∀ op, σ.rowOp info.callee = some op → history = a2.history) →
      SymReturn c derives p a prior a1 args a2 q a' out

/-- The arrivals of a symbolic code's points, as its edges and the acts on
them carry an arrival from one point to the next: the entry of a function;
a step's edge; a join's input `i`, which records that the join took it; the
header's entering edge and each next-header input; a call's return; and a
local invariant's point, which makes no step. Where a transfer reads names
in scope for clauses it adds, the reads hold values at the arrival
(`ReadsHeld`): a header's endpoints and invariants, in the state each batch
is derived in, and a local invariant's relation. A header's invariants also
read through references that point where each batch's state records
(`ReadSources`), as `ReadsAvailable` asks at a local invariant.

Each transfer is a step of the run's own activation alone. Between two of
them other sources step: other strands, and the host producing an outcome
(`stepAt`). Such steps keep the run at its point with the same inputs
(`others`). They leave the activation's entry, its roots' places and the
edges its joins took as they were, and they leave untouched what the state
at the point reads (`Untouched`). A run may pass through arrivals no machine
holds: the activation's own acts applied to the store before them. It then
reaches the machine's arrival by `others`. That is how a wait ends, and how a
call ends when other strands interleave with it.

`good` is what the run keeps of each arrival at a loop's header and at a local
invariant. A relation there is stated of the values the point reads, and the
transfers alone do not say that each has its type. A run of a program keeps
that the state at the point covers the arrival (`Reader.Seen`), from which
every arrival of the run is covered (`runsCovered`). One that keeps
`fun _ _ _ => True` says no more than its transfers do. -/
inductive SymRun {C P : Type} (σ : StateSetting) [BEq P] [SymCode C P σ] (c : C)
    (derives : State σ → Obligation → Bool) (good : P → ArrivalAt σ → (SValuation → Prop) → Prop) :
    P → ArrivalAt σ → (SValuation → Prop) → Prop
  | entry (p : P) (sig : EntrySig σ) (a : ArrivalAt σ) :
      SymCode.into c p = .entry sig → EntryArrival σ sig a → SymRun σ c derives good p a (fun _ => True)
  | step (p q : P) (acts : List (Act σ)) (st : State σ) (a a' : ArrivalAt σ)
      (prior out : SValuation → Prop) :
      SymCode.into c q = .step p acts → stateAt c derives p = some st → SymRun σ c derives good p a prior →
      ActsTaken σ st acts a a' prior out → SymRun σ c derives good q a' out
  | join (q : P) (j : String) (fork : P) (inputs : List (P × List (Act σ))) (i : Nat) (p : P)
      (acts : List (Act σ)) (st : State σ) (a a' : ArrivalAt σ) (prior out : SValuation → Prop) :
      SymCode.into c q = .join j fork inputs → inputs[i]? = some (p, acts) → stateAt c derives p = some st →
      SymRun σ c derives good p a prior → ActsTaken σ st acts a a' prior out →
      SymRun σ c derives good q { a' with took := fun x => if x == j then some i else a'.took x }
        (fun w => ∃ v, out v ∧ CoversUnder σ (st.applyAll acts) a' v ∧ w = v.atJoin (st.applyAll acts) a' j i)
  | headerEnter (q p : P) (acts : List (Act σ)) (h : HeaderInfo) (st : State σ) (a a' : ArrivalAt σ)
      (prior out : SValuation → Prop) :
      SymCode.into c q = .header p acts h → stateAt c derives p = some st → SymRun σ c derives good p a prior →
      ActsTaken σ st acts a a' prior out → BinderHolds σ h (st.applyAll acts) a' false →
      (∀ v, out v → CoversUnder σ (st.applyAll acts) a' v →
        SummaryInputs σ (st.applyAll acts) (st.applyAll acts) h v a') →
      (headerValues σ derives (st.applyAll acts) h).bindingsApart (h.stated.flatMap Stated.names).eraseDups = true →
      ReadsAvailable σ (headerValues σ derives (st.applyAll acts) h) a' h.stated
        (FromHeader (st.applyAll acts) (st.applyAll acts) h a' out) →
      ReadsHeld σ (st.applyAll acts) a' ((st.applyAll acts).valueReads h.endpoints) →
      ReadsHeld σ (baseBatchState (st.applyAll acts) h) a'
        ((baseBatchState (st.applyAll acts) h).readsFor h.stated) →
      (∀ v, out v → CoversUnder σ (st.applyAll acts) a' v →
        ReadSources σ (baseBatchState (st.applyAll acts) h) v a' (h.stated.flatMap Stated.readUses)) →
      good q a' (FromHeader (st.applyAll acts) (st.applyAll acts) h a' out) →
      SymRun σ c derives good q a' (FromHeader (st.applyAll acts) (st.applyAll acts) h a' out)
  | headerNext (q p e : P) (acts eacts : List (Act σ)) (h : HeaderInfo) (st est : State σ)
      (prev a a' : ArrivalAt σ) (last prior out : SValuation → Prop) :
      SymCode.into c q = .header e eacts h → (p, acts) ∈ SymCode.nextInputs c q →
      stateAt c derives e = some est → stateAt c derives p = some st → SymRun σ c derives good q prev last →
      SymRun σ c derives good p a prior → ActsTaken σ st acts a a' prior out →
      UnwrittenKept σ (est.applyAll eacts) h prev a' →
      BinderHolds σ h (est.applyAll eacts) a' true → NextBinder (est.applyAll eacts) h prev a' →
      TookKept (est.applyAll eacts) prev a' →
      ReadsAvailable σ (headerValues σ derives (est.applyAll eacts) h) a' h.stated
        (FromHeader (est.applyAll eacts) (st.applyAll acts) h a' out) →
      (∀ v, out v → CoversUnder σ (st.applyAll acts) a' v →
        SummaryInputs σ (est.applyAll eacts) (st.applyAll acts) h v a' ∧
        ∃ u, last u ∧ CoversUnder σ (header σ derives (est.applyAll eacts) h) prev u ∧
          KeepsInputs (est.applyAll eacts) u v) →
      ReadsHeld σ (nextBatchState (st.applyAll acts) h) a'
        ((nextBatchState (st.applyAll acts) h).readsFor h.stated ++
          (nextBatchState (st.applyAll acts) h).valueReads h.endpoints) →
      (∀ v, out v → CoversUnder σ (st.applyAll acts) a' v →
        ReadSources σ (nextBatchState (st.applyAll acts) h) v a' (h.stated.flatMap Stated.readUses)) →
      good q a' (FromHeader (est.applyAll eacts) (st.applyAll acts) h a' out) →
      SymRun σ c derives good q a' (FromHeader (est.applyAll eacts) (st.applyAll acts) h a' out)
  | continuation (q p : P) (a a1 a2 a' : ArrivalAt σ) (prior args out : SValuation → Prop) :
      SymRun σ c derives good p a prior → SymReturn c derives p a prior a1 args a2 q a' out →
      SymRun σ c derives good q a' out
  | invariant (q p : P) (acts : List (Act σ)) (inv : LocalInvariant) (site : String) (st : State σ)
      (a a' : ArrivalAt σ) (prior out : SValuation → Prop) :
      SymCode.into c q = .invariant p acts inv site → stateAt c derives p = some st →
      SymRun σ c derives good p a prior → ActsTaken σ st acts a a' prior out →
      (st.applyAll acts).bindingsApart (Stated.rel inv.rel).names = true →
      ReadsAvailable σ (st.applyAll acts) a' [.rel inv.rel] out →
      ReadsHeld σ (st.applyAll acts) a' ((st.applyAll acts).readsFor [.rel inv.rel]) →
      good q a' (FromInput (st.applyAll acts) a' out) →
      SymRun σ c derives good q a' (FromInput (st.applyAll acts) a' out)
  | others (p : P) (a a' : ArrivalAt σ) (inputs : SValuation → Prop) :
      SymRun σ c derives good p a inputs → a'.entry = a.entry → a'.place = a.place → a'.took = a.took →
      (∀ st, stateAt c derives p = some st → ∀ v, inputs v → CoversUnder σ st a v →
        Untouched σ st v a a') →
      SymRun σ c derives good p a' inputs

/-- A run that keeps more of its headers and invariants is one that keeps less. -/
theorem SymRun.weaken {C P : Type} {σ : StateSetting} [BEq P] [SymCode C P σ] {c : C}
    {derives : State σ → Obligation → Bool} {good less : P → ArrivalAt σ → (SValuation → Prop) → Prop}
    (weaker : ∀ p a inputs, good p a inputs → less p a inputs) {p : P} {a : ArrivalAt σ} {inputs : SValuation → Prop}
    (run : SymRun σ c derives good p a inputs) : SymRun σ c derives less p a inputs := by
  induction run with
  | entry p sig a into arrival => exact .entry p sig a into arrival
  | step p q acts st a a' prior out into state _ taken ih =>
    exact .step p q acts st a a' prior out into state ih taken
  | join q j fork inputs i p acts st a a' prior out into input state _ taken ih =>
    exact .join q j fork inputs i p acts st a a' prior out into input state ih taken
  | headerEnter q p acts h st a a' prior out into state _ taken binder sums apart available ends reads sources has ih =>
    exact .headerEnter q p acts h st a a' prior out into state ih taken binder sums apart available ends reads sources
      (weaker _ _ _ has)
  | headerNext q p e acts eacts h st est prev a a' last prior out into next stateE state _ _ taken unwritten binder
      counts took available sums held sources has ihPrev ih =>
    exact .headerNext q p e acts eacts h st est prev a a' last prior out into next stateE state ihPrev ih taken
      unwritten binder counts took available sums held sources (weaker _ _ _ has)
  | continuation q p a a1 a2 b before args after _ back ih =>
    exact .continuation q p a a1 a2 b before args after ih back
  | invariant q p acts inv site st a a' prior out into state _ taken apart available held has ih =>
    exact .invariant q p acts inv site st a a' prior out into state ih taken apart available held (weaker _ _ _ has)
  | others p a a' inputs _ entry place took untouched ih =>
    exact .others p a a' inputs ih entry place took untouched

/-- The machines of an execution from the start, newest first, each a step
the inputs allow from the one after it: a strand's, or the host's production
of an outcome or termination of the execution (`stepAt`). -/
def Execution {C P : Type} [Code C P] (c : C) (env : Env) : List (Machine P) → Prop
  | [] => False
  | [m] => m = Machine.start c
  | m' :: m :: rest => (∃ src, stepAt c env m src = some m') ∧ Execution c env (m :: rest)

/-- A strand's step extends an execution. -/
theorem Execution.cons_strand {C P : Type} [Code C P] {c : C} {env : Env} {m m' : Machine P}
    {rest : List (Machine P)} {s : StrandId} (hs : stepBy c env m s = some m')
    (ex : Execution c env (m :: rest)) : Execution c env (m' :: m :: rest) :=
  show (∃ src, stepAt c env m src = some m') ∧ Execution c env (m :: rest) from ⟨⟨.strand s, hs⟩, ex⟩

/-- A truth row applied to truth values. -/
def TruthRow.apply : TruthRow → List Bool → Option Bool
  | .bnot, [a] => some (!a)
  | .band, [a, b] => some (a && b)
  | .bor, [a, b] => some (a || b)
  | .bxor, [a, b] => some (a != b)
  | _, _ => none

/-- What a frame needs for a constant expression to fold to the value it has
there (`ConstantsFoldExactly`): its stores hold each named const the setting
folds at the folded value (`ConstantsInStore`), and no bound variable or root
of it has a const's name. -/
def ConstantsRead (σ : RelSetting) (f : RelFrame σ) : Prop :=
  ConstantsInStore σ f ∧ ∀ x, (σ.constant x).isSome = true → List.lookup x f.bound = none ∧ f.lookup x = none

/-- An operation table row leaves each window it is passed as it was, but at
the places its record's effect row writes there [OP-17, EFF-1]. Where the row
does not write the window whole, the window stays an aggregate of its variant
and number of parts; each word a lookup reads, in the window or in a content of
its variant and number of parts, that the row does not write holds what it
held, and so does each part a step reaches before and after; and an offset
below both lengths reaches a part in both. It speaks of what a step reaches,
for the slots no offset selects are no fact of a state (L5, L6). -/
def RowKeeps (σ : StateSetting) : Prop :=
  ∀ (fn op x : String) (os : List (σ.Ty × Owned)) (ws : List Owned) (r a b : Owned) (k i : Nat)
    (ty : σ.Ty),
  σ.rowOp fn = some op → σ.rowStored op os = some (ws, r) → (σ.rowRefs fn)[k]? = some (x, i) →
  os[i]? = some (ty, a) → ws[k]? = some b →
  (∀ row ∈ σ.writesOf fn x, row ≠ { path := [], selection := .whole, suffix := [] }) →
  (a.tag?.isSome = true ∧ a.tag? = b.tag? ∧ a.partCount = b.partCount) ∧
  (∀ (c : Owned) (q : LayoutQuery), c.tag? = a.tag? → c.partCount = a.partCount → ∀ d ∈ layoutPaths σ ty c q,
    rowsSpare σ (σ.writesOf fn x) ty a d = true → a.at? d = b.at? d) ∧
  (∀ (s : ObservationStep) (p q : Path) (el el' : σ.Ty), s.part σ a ty = some (p, el) →
    s.part σ b ty = some (q, el') → rowsSpare σ (σ.writesOf fn x) ty a p = true → a.at? p = b.at? q) ∧
  ∀ (z n n' : Int), (σ.element ty).isSome = true → σ.measure ty "len" a = some n → σ.measure ty "len" b = some n' →
    0 ≤ z → z < n → z < n' → (σ.slot ty a z).isSome = true ∧ (σ.slot ty b z).isSome = true

/-- An operation table row changes, of each window it is passed, the places its
record lists as changed (`rowChanges`) and nothing else [STATE-3, OP-17]: the
window after the row is the one before with those places taken from it. The row
reads the words of a window as numbers and stores them in their own type, so a
row that answers where a word is no value of its type changes more. -/
def RowChanges (σ : StateSetting) : Prop :=
  ∀ (fn op x : String) (os : List (σ.Ty × Owned)) (ws : List Owned) (r a b : Owned) (k i : Nat) (ty : σ.Ty),
  σ.rowOp fn = some op → σ.rowStored op os = some (ws, r) → (σ.rowRefs fn)[k]? = some (x, i) →
  os[i]? = some (ty, a) → ws[k]? = some b → headerOverlay σ false a b ty (σ.changesOf fn x) = b

/-- What the formation of a run needs of the storage's value: its three words
are there, the measure `len` is the length's word, and the type is no run of
segments, whose subscript selects more than an element [REF-4, TYPE-12]. -/
def RangeWords (σ : StateSetting) : Prop :=
  ∀ (tc : TypeCells σ.Ty) (ty el : σ.Ty) (w : Owned), σ.rangeCells = some tc → tc.rangeKind ty ≠ none →
    σ.element ty = some el → σ.typed w ty = true →
    tc.segmented ty = false ∧ ∃ n h c : Nat, w.at? [Layout.len] = some (.int 64 false n) ∧ w.at? [Layout.head] = some (.int 64 false h) ∧
      w.at? [Layout.cap] = some (.int 64 false c) ∧ σ.measure ty "len" w = some (n : Int)

/-- What finding a place needs of the numbers it counts by [TYPE-12, STATE-5]. -/
structure CountWords (σ : StateSetting) : Prop where
  counts : ∀ (z : Int) (ty : σ.Ty), σ.typed (.int 64 false z) ty = true → 0 ≤ z
  whole : ∀ z : Int, inRange 64 false z = true → σ.typed (.int 64 false z) (σ.int 64 false) = true
  unmeasured : ∀ (b : Nat) (g : Bool) (z : Int) (ty : σ.Ty) (m : String), σ.typed (.int b g z) ty = true →
    σ.measure ty m (.int b g z) = none
  slotted : ∀ (ty : σ.Ty) (w : Owned) (z : Int) (k : Nat), σ.slot ty w z = some k → (σ.element ty).isSome = true

/-- Whether a relation reads an operand's value at the value's own type: the term
has a type the value is of, or is the literal the value is. A literal's term
carries its width, which its value does too. -/
def ReadTyped (σ : StateSetting) (f : RelFrame σ.toRelSetting) (t : Term) (w : Owned) : Prop :=
  ∃ ty, σ.typed w ty = true ∧
    (typeOf σ.toRelSetting f.tyOf t = some ty ∨ ∃ b s z, t = .lit b s z ∧ w = .int b s z)

namespace StateProof.WindowChanges

/-- What a setting gives of a window type the machine's layout stores: its
slots and measures lie where `WindowLayout.machine` puts them. -/
structure MachineWindow (σ : StateSetting) (t : σ.Ty) : Prop where
  slots : σ.slotsPath t = [Layout.slots]
  element : (σ.element t).isSome = true
  len : ∀ w, σ.measurePath t w "len" = some [Layout.len]
  cap : ∀ w, σ.measurePath t w "cap" = some [Layout.cap]

end StateProof.WindowChanges

/-- What a window holds at an offset: the part of the slot TYPE-12's map gives it. -/
def StateSetting.elementAt (σ : StateSetting) (ty : σ.Ty) (w : Owned) (z : Int) : Option Owned :=
  (ObservationStep.part σ w ty (.index z)).bind fun e => w.at? e.1

/-- `elems` lists what a value of the type holds at each offset below its length. -/
def ElementsRead (σ : StateSetting) (ty : σ.Ty) (elems : Owned → List Owned) : Prop :=
  ∀ w : Owned, σ.typed w ty = true → σ.measure ty "len" w = some ((elems w).length : Int) ∧
    ∀ i : Nat, i < (elems w).length → σ.elementAt ty w i = (elems w)[i]?

/-- What the rows give that place or take one element at an end of a window [OP-17].
The domain of each follows from the two measured lengths at a return. For a placement
the capacity must also be preserved, as a word or as the measure a postcondition
compares. A placement adds its element at its end, a take hands over the one there,
and every other element stays in its order. -/
structure EndRows (σ : StateSetting) : Prop where
  layout : ∀ (ty e : σ.Ty), σ.endAdmits false ty (some e) = true →
    StateProof.WindowChanges.MachineWindow σ ty
  take : ∀ (front : Bool) (ty : σ.Ty) (a b : Owned), σ.endAdmits front ty none = true →
    σ.typed a ty = true → σ.typed b ty = true →
    (∀ n m : Nat, σ.measure ty "len" a = some (n : Int) →
      σ.measure ty "len" b = some (m : Int) → 0 < n) →
    ∃ m after r, σ.measure ty "len" b = some m ∧
      σ.rowStored (endRow front false) [(ty, a)] = some ([after], r)
  place : ∀ (front : Bool) (ty e : σ.Ty) (a x b : Owned), σ.endAdmits front ty (some e) = true →
    σ.typed a ty = true → σ.typed x e = true → σ.typed b ty = true →
    (a.at? [Layout.cap] = b.at? [Layout.cap] ∨ σ.measure ty "cap" a = σ.measure ty "cap" b) →
    (∀ n m : Nat, σ.measure ty "len" a = some (n : Int) →
      σ.measure ty "len" b = some (m : Int) → ∀ c : Nat, m ≤ c → n < c) →
    ∃ m after, σ.measure ty "len" b = some m ∧
      σ.rowStored (endRow front true) [(ty, a), (e, x)] = some ([after], .unit)
  elements : ∃ elems : σ.Ty → Owned → List Owned,
    (∀ (front : Bool) (ty e : σ.Ty) (a x b u : Owned),
      σ.rowStored (endRow front true) [(ty, a), (e, x)] = some ([b], u) →
      ElementsRead σ ty (elems ty) ∧ elems ty b = if front then x :: elems ty a else elems ty a ++ [x]) ∧
    ∀ (front : Bool) (ty : σ.Ty) (a b r : Owned),
      σ.rowStored (endRow front false) [(ty, a)] = some ([b], r) →
      ElementsRead σ ty (elems ty) ∧ elems ty a = if front then r :: elems ty b else elems ty b ++ [r]

/-- Every type reached without subscripts is covered by the comparison. -/
def EqualityDomain (σ : StateSetting) (ty : σ.Ty) : Prop :=
  ∀ (q : SPath) (u : σ.Ty), q.subscripts = [] → pathTy σ ty q = some u → σ.equalityNode u = true

/-- Agreement is required at each active payload and field, starting at the root. -/
def EqualityReads (σ : StateSetting) (ty : σ.Ty) (a b : Owned) : Prop :=
  ∀ (q : SPath) (p : Path) (u : σ.Ty) (x y : Owned), q.subscripts = [] →
    walkPath σ (fun _ => none) a ty q = some (p, u) → a.at? p = some x → b.at? p = some y →
    ((σ.variants u).isSome = true → x.tag? = y.tag?) ∧
    ((σ.range u).isSome = true → (Val.ofOwned x).asInt = (Val.ofOwned y).asInt)

def EqualValues (σ : StateSetting) : Prop :=
  ∀ (ty : σ.Ty) (a b : Owned), σ.typed a ty = true → σ.typed b ty = true →
    EqualityDomain σ ty → EqualityReads σ ty a b → eqValue a b = true

/-- What part L8 takes from the parts that define its setting, each owed by
the part named: the theory step is sound, `theorySup` its least bound, and a
recorded supremum holds where the relations it was computed from hold, each
in every frame that reads the named consts as they fold (`ConstantsRead`),
since the theory step computes with the folded values (L9); a row's result facts hold of its Result value where its
Domain admits the operands, a comparison, truth or query row's Result value
is the truth of what it states, and its result facts, like a measure's, name
only its operands and its result (L5, L3); the truth type's variants are
`False` and `True`, numbered as the machine's truth values (L13); a value of
a type lies in its range and holds one of its variants, a range's least value
is at most its greatest, a type's variants are distinct names, a part of a
value is a value of the part's type, and one replaced by another of that type
leaves a value of the whole's, a measure's facts hold of the value it
measures, an integer type, a referent's type and a part's type have no
referent, a type with elements has the
measure `len`, outside which a subscript selects no slot, a measure lies where
the type says, the length bears on a subscript, of an element or a segment, only by
whether it admits the position,
a measure lies in a word inside its value, the parts of a value lie apart from one another and
from the words that give its layout, each step names a part of its own, a
value of a type holds a value at each part its steps name and has each
measure of its type, a type with elements has neither fields nor payload
fields, two values of an equality type that hold the same variants and
integers are equal, a lookup reads only the words the setting says it may, the words of a
layout lie beside the slots, a type a run is formed of has an element's slot at
its offset, no step of a type leads through a map, an element keeps its slot while the words its slot is found from
hold what they did, a window's parts hold no element but their own, and a named
const's bounds hold its folded value (L3); an operation table row changes in a
window only what its record's effect row writes there (L5, L6);
`sameTy` is
equality (L3); and a named const's name is a name the program writes, which
holds none of the characters a transfer puts in each name it makes, a space,
`#`, `?`, `^` or `&`, so no node a transfer makes has a const's name (L3). -/
structure StateLaws (σ : StateSetting) : Prop where
  theory_sound : ∀ (fs : List Rel) (f : RelFrame σ.toRelSetting), ConstantsRead σ.toRelSetting f →
    σ.theoryContra fs = true → ¬ ∀ r ∈ fs, evalRel σ.toRelSetting f r = some true
  theory_sup : TheorySup σ
  sup_holds : ∀ (fs : List Rel) (F : Term) (c : Int) (f : RelFrame σ.toRelSetting), ConstantsRead σ.toRelSetting f →
    σ.theorySup fs F = some c → (∀ r ∈ fs, evalRel σ.toRelSetting f r = some true) →
    evalRel σ.toRelSetting f (.cmp .le F (.lit 128 true c)) = some true
  row_facts : ∀ (r : String) (args : List Term) (res : Term) (ws : List Owned) (z : Owned)
      (f : RelFrame σ.toRelSetting),
    σ.apply r ws = some z → args.mapM (fun t => evalVal σ.toRelSetting f t) = some (ws.map Val.ofOwned) →
    evalVal σ.toRelSetting f res = some (Val.ofOwned z) →
    ∀ rel ∈ σ.rowFacts r args res, evalRel σ.toRelSetting f rel = some true
  row_commutes : ∀ (r : String) (x y : Owned), σ.commutes r = true → σ.apply r [y, x] = σ.apply r [x, y]
  row_cmp : ∀ (r : String) (op : Cmp) (x y z : Owned) (a b : Term) (f : RelFrame σ.toRelSetting),
    σ.rowCmp r = some op → σ.apply r [x, y] = some z →
    (∃ ty, σ.typed x ty = true ∧ σ.typed y ty = true) →
    evalVal σ.toRelSetting f a = some (Val.ofOwned x) → evalVal σ.toRelSetting f b = some (Val.ofOwned y) →
    ∃ t, evalRel σ.toRelSetting f (.cmp op a b) = some t ∧ z = Owned.bool t
  row_truth : ∀ (r : String) (k : TruthRow) (ws : List Owned) (z : Owned),
    σ.rowTruth r = some k → σ.apply r ws = some z →
    ∃ bs t, ws = bs.map Owned.bool ∧ k.apply bs = some t ∧ z = Owned.bool t
  row_query : ∀ (r : String) (ws : List Owned) (z : Owned) (args : Terms) (f : RelFrame σ.toRelSetting),
    σ.rowQuery r = true → σ.apply r ws = some z → evalVals σ.toRelSetting f args = some (ws.map Val.ofOwned) →
    (∀ p ∈ args.toList.zip ws, ReadTyped σ f p.1 p.2) →
    ∃ t, evalRel σ.toRelSetting f (.bare (.row r [] args)) = some t ∧ z = Owned.bool t
  /-- A relation over a row reads the value the state's row gives of the same
  operands, each at the type of its value [OP-17] (L5). -/
  row_value : ∀ (r q : String) (tys : List String) (ws : List Owned) (z : Owned) (args : Terms)
      (f : RelFrame σ.toRelSetting), σ.rowKey r = some (q, tys) → σ.apply r ws = some z →
    evalVals σ.toRelSetting f args = some (ws.map Val.ofOwned) →
    (∀ p ∈ args.toList.zip ws, ReadTyped σ f p.1 p.2) →
    evalVal σ.toRelSetting f (.row q tys args) = some (Val.ofOwned z) := by exact fun _ _ _ _ _ _ _ h => nomatch h
  /-- A value of a float type is a float of its width [TYPE-12] (L3). -/
  float_values : ∀ (w : Owned) (ty : σ.Ty) (n : Nat), σ.typed w ty = true → σ.floatOf ty = some n →
    ∃ b, w = .float n b := by exact fun _ _ _ _ h => nomatch h
  truth_variants : σ.variants σ.truth = some ["False", "True"]
  row_facts_names : ∀ (r : String) (args : List Term) (res : Term), ∀ rel ∈ σ.rowFacts r args res,
    ∀ x ∈ rel.names, x ∈ args.flatMap Term.names ∨ x ∈ res.names
  measure_facts_names : ∀ (ty : σ.Ty) (m : String) (x y : Term), ∀ rel ∈ σ.fullMeasureFacts ty m x y,
    ∀ z ∈ rel.names, z ∈ x.names ∨ z ∈ y.names
  /-- A measure's facts read the measure and other measures of the same value, and
  no part of the value beside them. -/
  measure_facts_uses : ∀ (ty : σ.Ty) (m : String) (x y : Term), ∀ rel ∈ σ.fullMeasureFacts ty m x y,
    ∀ bs, ∀ u ∈ rel.readUses bs, u ∈ y.readUses bs ∨ ∃ k, u ∈ (Term.measure x k).readUses bs
  row_facts_stable : ∀ (r : String) (args : List Term) (res : Term),
    args.all Term.stable = true → res.stable = true → ∀ rel ∈ σ.rowFacts r args res, rel.stable = true
  measure_facts_stable : ∀ (ty : σ.Ty) (m : String) (x y : Term),
    x.stable = true → y.stable = true → ∀ rel ∈ σ.fullMeasureFacts ty m x y, rel.stable = true
  ranges : ∀ (w : Owned) (ty : σ.Ty) (lo hi : Int), σ.typed w ty = true → σ.range ty = some (lo, hi) →
    ∃ b s z, w = .int b s z ∧ lo ≤ z ∧ z ≤ hi
  variants : ∀ (w : Owned) (ty : σ.Ty) (vs : List String), σ.typed w ty = true → σ.variants ty = some vs →
    ∃ hp t ps, w = .agg hp t ps ∧ t < vs.length
  parts : ∀ (idx : String → Option Int) (w : Owned) (ty : σ.Ty) (path : SPath) (q : Path) (ty' : σ.Ty)
      (w' : Owned),
    σ.typed w ty = true → walkPath σ idx w ty path = some (q, ty') → w.at? q = some w' → σ.typed w' ty' = true
  /-- A value's type says of each part only that it is of the part's type, so a
  value with a part replaced by another of that type is of its type still
  [TYPE-12] (L3). The part is any that steps of the type lead to, a slot no offset
  selects included, for a reference may refer to an element that a later length
  leaves out. Without it a write through one reference to a part of what another
  refers to could leave no value of the type there (`Fixtures/ReferentTypes.lean`,
  `Fixtures/ReplacedSlots.lean`). -/
  part_replaced : ∀ (w w' w'' : Owned) (ty ty' : σ.Ty) (q : Path),
    σ.typed w ty = true → TypeLeads σ (tagsIn w) ty q ty' → (w.at? q).isSome = true → σ.typed w' ty' = true →
    w.setAt q (some w') = some w'' → σ.typed w'' ty = true
  /-- A map has its entries as its only parts [TYPE-12] (L3). A setting that
  names no entries meets it. -/
  entry_alone : ∀ (ty el : σ.Ty), σ.entry ty = some el → σ.element ty = none ∧ (∀ f, σ.field ty f = none) ∧
      ∀ vn f, σ.payloadField ty vn f = none := by exact fun _ _ h => nomatch h
  literal_measures : ∀ (ty : σ.Ty) (m : String) (x y : Term) (f : RelFrame σ.toRelSetting) (w : Owned) (z : Int),
    evalVal σ.toRelSetting f x = some (Val.ofOwned w) → σ.measure ty m w = some z →
    evalVal σ.toRelSetting f y = some (.int z) →
    ∀ rel ∈ σ.measureFacts ty m x y, evalRel σ.toRelSetting f rel = some true
  measures : ∀ (ty : σ.Ty) (m : String) (x y : Term) (f : RelFrame σ.toRelSetting) (w : Owned) (z : Int),
    evalVal σ.toRelSetting f x = some (Val.ofOwned w) → σ.measure ty m w = some z →
    evalVal σ.toRelSetting f y = some (.int z) → σ.typed w ty = true →
    (∀ k v, σ.measure ty k w = some v → evalVal σ.toRelSetting f (.measure x k) = some (.int v)) →
    ∀ rel ∈ σ.fullMeasureFacts ty m x y, evalRel σ.toRelSetting f rel = some true
  const_bounds : ∀ (k : String) (lo hi : Int), σ.constBounds k = some (lo, hi) →
    ∃ ty z, σ.constant k = some (ty, some z) ∧ lo ≤ z ∧ z ≤ hi
  range_ordered : ∀ (ty : σ.Ty) (lo hi : Int), σ.range ty = some (lo, hi) → lo ≤ hi
  variants_distinct : ∀ (ty : σ.Ty) (vs : List String), σ.variants ty = some vs → vs.Nodup
  /-- L3 lists every storage word that can change a layout lookup
  under a write within the aggregate. This includes the dependence
  of the list of addresses itself. -/
  layout_stable : ∀ (ty : σ.Ty) (a b : Owned) (q : LayoutQuery),
    a.tag? = b.tag? → a.partCount = b.partCount →
    (∀ p ∈ layoutPaths σ ty a q, a.at? p = b.at? p) → SameLayout σ ty a b q
  /-- The type says where each measure of a value lies (L3). -/
  measure_path : ∀ (ty : σ.Ty) (m : String) (a b : Owned), σ.measurePath ty a m = σ.measurePath ty b m
  /-- The length bears on the lookup of an element only by whether it admits
  the position: the slot of a position below it is told by the other words,
  a circular buffer's start and capacity [WIN-1] (L3). -/
  slot_admitted : ∀ (ty : σ.Ty) (a b : Owned) (z : Int), a.tag? = b.tag? → a.partCount = b.partCount →
    (∀ p, σ.measurePath ty a "len" = some p → lengthAdmits (a.at? p) z = lengthAdmits (b.at? p) z) →
    (∀ p ∈ layoutPaths σ ty a (.slot z), σ.measurePath ty a "len" ≠ some p → a.at? p = b.at? p) →
    SameLayout σ ty a b (.slot z)
  /-- So does the count of the segments on the lookup of a segment: the slots
  of a position below it are told by the boundaries [OP-13] (L3). -/
  segment_admitted : ∀ (ty : σ.Ty) (a b : Owned) (z : Int), a.tag? = b.tag? → a.partCount = b.partCount →
    (∀ p, σ.measurePath ty a "len" = some p → lengthAdmits (a.at? p) z = lengthAdmits (b.at? p) z) →
    (∀ p ∈ layoutPaths σ ty a (.segment z), σ.measurePath ty a "len" ≠ some p → a.at? p = b.at? p) →
    SameLayout σ ty a b (.segment z)
  /-- L3 lays the parts of a value out apart from one another and from the
  words a lookup reads, so a write of a part changes no other part and
  no layout; and it gives a type with elements neither fields nor payload
  fields, so a step into such a value is an index (`layoutApart`). -/
  layout_apart : ∀ (a : Owned) (ty : σ.Ty) (s t : ObservationStep) (q : LayoutQuery), layoutApart σ a ty s t q = true
  /-- L3 puts no word of the layout in a slot a row's selector names, so a
  write of the slot, `next` of a window for one, changes no lookup
  (`slotsApart`). -/
  slots_apart : ∀ (a : Owned) (ty : σ.Ty) (sel : SRowSelection) (idx : String → Option Int) (q : LayoutQuery),
    slotsApart σ a ty sel idx q = true
  /-- L3 lists every field and every payload field of a type among the steps
  to its parts, so a walk by those steps misses no part a write below an
  unknown tail may change [STATE-5]. -/
  steps_fields : ∀ (ty : σ.Ty) (f : String) (i : Nat) (el : σ.Ty), σ.field ty f = some (i, el) →
    (.field f, el) ∈ σ.partSteps ty
  steps_payloads : ∀ (ty : σ.Ty) (vn f : String) (i : Nat) (el : σ.Ty), σ.payloadField ty vn f = some (i, el) →
    (.payload vn f, el) ∈ σ.partSteps ty
  /-- L3 stores a measure in a word inside its value and never as the whole
  value, so a call that writes only a measure leaves the value one of its
  type's range. -/
  measure_inside : ∀ (ty : σ.Ty) (a : Owned) (m : String), σ.measurePath ty a m ≠ some []
  /-- The words that find a slot or a measure lie apart from a measure's word
  where the setting says that the lookup does not read it (L3). -/
  lookup_reads : ∀ (ty : σ.Ty) (a : Owned) (k : Option String) (z : Int) (m : String) (p : Path),
    σ.lookupReads ty k m = false → σ.measurePath ty a m = some p →
    ∀ d ∈ layoutPaths σ ty a (.lookup z k), pathsApart p d = true
  /-- In a type with elements, the words that find a slot or a measure lie
  beside the slot sequence, so no element is one (L3). -/
  slots_beside : ∀ (ty el : σ.Ty) (a : Owned) (k : Option String) (z : Int), σ.element ty = some el →
    ∀ d ∈ layoutPaths σ ty a (.lookup z k), pathsApart (σ.slotsPath ty) d = true
  /-- L3 keeps each word a lookup reads, and the slot sequence, directly in the
  value they are of, or the value is its own slot sequence. -/
  layout_flat : ∀ (ty : σ.Ty) (a : Owned) (q : LayoutQuery),
    (∀ d ∈ layoutPaths σ ty a q, d.length ≤ 1) ∧ (σ.slotsPath ty).length ≤ 1
  /-- A value stored in another keeps its slots beside their descriptor. Only
  the private projection is its own slot sequence, and no part is of its type
  (L3). -/
  part_slots : ∀ (ty el : σ.Ty), ((∃ f i, σ.field ty f = some (i, el)) ∨
    (∃ vn f i, σ.payloadField ty vn f = some (i, el)) ∨ σ.element ty = some el) →
    (σ.element el).isSome = true → σ.slotsPath el ≠ []
  /-- A value of a type is no map, and where its type has elements no step to a slot
  goes through one: a map keeps its pairs behind the table's own operations, and no
  type with elements has a map's parts [TYPE-12] (L3). So a path of a type's steps
  passes sequences only, whose lengths bound its indices. -/
  parts_unmapped : ∀ (ty : σ.Ty) (w : Owned), σ.typed w ty = true → (∀ m, w ≠ .keyed m) ∧
    ∀ (el : σ.Ty) (k : Nat), σ.element ty = some el → w.unmapped (σ.toRelSetting.slotPath ty k) = true
  /-- A type of selected entries declares no field, so its `len` is only the measure
  that counts them [MSR-1, PRE-1] (L3). -/
  entries_no_field : ∀ (ty el : σ.Ty) (f : String), σ.entryElement ty = some el → σ.field ty f = none
  /-- A selector admitted on a range uses the ordered capture and
  positions. The elements it names cannot depend on the selected values. -/
  projection_row_slots : ∀ (ty el : σ.Ty) (a b : Owned) (sel : SRowSelection) idx,
    σ.element ty = some el → a.partCount = b.partCount →
    σ.rowSlots (σ.projectionTy ty) a sel idx = σ.rowSlots (σ.projectionTy ty) b sel idx
  /-- L3 supplies a logical slot map for the private projection of
  an element sequence. No fact about the base's layout follows. -/
  projection_slots : ∀ (ty el : σ.Ty), σ.element ty = some el →
    σ.element (σ.projectionTy ty) = some el ∧ σ.range (σ.projectionTy ty) = none ∧
    σ.variants (σ.projectionTy ty) = none ∧
    ∀ (ps : Parts) (z : Int),
      (σ.slot (σ.projectionTy ty) (.agg false 0 ps) z).map (σ.toRelSetting.slotPath (σ.projectionTy ty)) =
        if 0 ≤ z ∧ z.toNat < ps.length then some [z.toNat] else none
  /-- Some history answers as another does and also has one more binding valid.
  A contract's captured count is explained by such a history: it changes the
  answer for that binding, and neither a store nor what a root holds. -/
  validity_extends : ∀ (h : σ.History) (r : Root), ∃ h' : σ.History, σ.refValid h' r = true ∧
    ∀ r', σ.refValid h r' = true → σ.refValid h' r' = true
  /-- A reference type has no owned value: what a binding of it holds is a
  reference or a run (L3). -/
  referent_no_value : ∀ (ty u : σ.Ty) (w : Owned), σ.referent ty = some u → σ.typed w ty = false
  /-- An integer type, a range clause's bound variable's among them, has no
  referent (L3). -/
  int_no_referent : ∀ (b : Nat) (s : Bool), σ.referent (σ.int b s) = none
  /-- What a reference refers to is no reference [REF-1] (L3). -/
  referent_not_reference : ∀ (ty u : σ.Ty), σ.referent ty = some u → σ.referent u = none
  /-- Nor is a part of a value: no field, payload field or element has a type
  of references [REF-1] (L3). -/
  part_plain : ∀ (ty el : σ.Ty), ((∃ f i, σ.field ty f = some (i, el)) ∨
    (∃ vn f i, σ.payloadField ty vn f = some (i, el)) ∨ σ.element ty = some el) → σ.referent el = none
  /-- Nor has it elements, so a measure, which is a `u64`, is no place a run
  is taken of [OP-15, REF-4] (L3). -/
  int_no_element : ∀ (b : Nat) (s : Bool), σ.element (σ.int b s) = none
  /-- Nor fields, so a measure is nothing a statement takes apart (L3). -/
  int_no_field : ∀ (b : Nat) (s : Bool) (f : String), σ.field (σ.int b s) f = none
  /-- Nor variants, so no arm binds a payload of it (L3). -/
  int_no_payload : ∀ (b : Nat) (s : Bool) (v f : String), σ.payloadField (σ.int b s) v f = none
  /-- A type with a referent is a reference's, which has neither a least and a
  greatest value nor variants, so a reference is a value of it as it stands
  [TYPE-12, REF-1] (L3). -/
  referent_plain : ∀ (ty u : σ.Ty), σ.referent ty = some u → σ.range ty = none ∧ σ.variants ty = none
  /-- L3 gives every type with elements, the referent of a range among
  them, the measure `len` a range's element count is read as. -/
  element_len : ∀ (ty el : σ.Ty), σ.element ty = some el → σ.hasMeasure ty "len" = true
  /-- A subscript outside the measure `len` selects no slot, and finding
  that reads what the measure reads (L3). A position a formal widens is
  compared at the offsets below the length alone. The value may have slots
  past its length, which only a row names (`rowSlots`). -/
  slot_outside : ∀ (ty el : σ.Ty) (a : Owned) (z : Int), σ.element ty = some el →
    (∀ n, σ.measure ty "len" a = some n → ¬ (0 ≤ z ∧ z < n)) →
    σ.slot ty a z = none ∧ σ.layoutSupport ty a (.slot z) = σ.layoutSupport ty a (.measure "len")
  /-- L3 gives each step into a value a part of its own, so two fields, two
  payload fields of a variant or two offsets never name one part. A write at
  one offset then leaves the element at every other as it was [STATE-3]. -/
  parts_distinct : ∀ (ty : σ.Ty) (a : Owned) (s t : ObservationStep) (p : Path) (el el' : σ.Ty),
    s.part σ a ty = some (p, el) → t.part σ a ty = some (p, el') → s = t
  /-- A value of a type holds a value at each part a step reaches: its
  declared fields, the fields of the variant it holds, and the element of
  each slot an offset selects [TYPE-12] (L3). -/
  part_present : ∀ (ty el : σ.Ty) (a : Owned) (s : ObservationStep) (p : Path),
    σ.typed a ty = true → s.part σ a ty = some (p, el) → (a.at? p).isSome = true
  /-- A part a step reaches in a value of a type is a part of an aggregate: of
  the value itself, or of the storage that holds its slots [TYPE-12] (L3). -/
  part_inside : ∀ (ty el : σ.Ty) (a : Owned) (s : ObservationStep) (p : Path),
    σ.typed a ty = true → s.part σ a ty = some (p, el) → a.partAt p = true
  /-- What a value of a type holds in a slot is one of the type's elements, whether
  or not an offset selects the slot: a row's selector may name one that none does,
  as `next` of a window [TYPE-12, WIN-2] (L3). -/
  slots_typed : ∀ (ty el : σ.Ty) (a c : Owned) (k : Nat), σ.typed a ty = true → σ.element ty = some el →
    a.at? (σ.toRelSetting.slotPath ty k) = some c → σ.typed c el = true
  /-- A value found in a map's entry slot has the entry type [TYPE-12].
  This says nothing about which slots are present. -/
  entries_typed : ∀ (ty el : σ.Ty) (a c : Owned) (k : Nat), σ.typed a ty = true → σ.entry ty = some el →
    a.at? (σ.toRelSetting.slotPath ty k) = some c → σ.typed c el = true
  /-- In a value of a type whose subscript selects one element, each offset
  below the measure `len` selects a slot [TYPE-12] (L3). The `len` of a run of
  segments counts segments, each of which may be empty. -/
  slot_inside : ∀ (ty el : σ.Ty) (a : Owned) (z n : Int), σ.typed a ty = true → σ.element ty = some el →
    σ.selectsElement ty = true →
    σ.measure ty "len" a = some n → 0 ≤ z → z < n → (σ.slot ty a z).isSome = true
  /-- A type a run is formed of has its slots at the part `Layout.slots`, where
  L4's selection steps find them. Only `Array`, `Slots` and `Paged` form ranges,
  and the subscript cell of each is `offset`: the slot of an offset is that
  offset, in every value and in the cell L4 reads [TYPE-12, WIN-1, REF-4] (L3).
  The first half speaks of a type that has a value: the type of the run a range
  refers to forms ranges too, as a part of a run is one, and is no storage's
  type; its elements are its parts (`projection_slots`). -/
  run_slots : ∀ (tc : TypeCells σ.Ty) (ty : σ.Ty), σ.rangeCells = some tc →
    (tc.rangeKind ty ≠ none ∨ 0 < tc.pageSize ty ∨ tc.segmented ty = true →
      (∃ a, σ.typed a ty = true) → σ.slotsPath ty = [Layout.slots]) ∧
    (tc.rangeKind ty ≠ none →
      (∀ (a : Owned) (z : Int) (i : Nat), σ.slot ty a z = some i → Int.ofNat i = z) ∧
        ∀ h c j, (tc.subscript ty).slot h c j = j)
  /-- Successive segment extents in one descriptor do not overlap [REF-4]. -/
  segment_order : ∀ (tc : TypeCells σ.Ty) (ty : σ.Ty), σ.rangeCells = some tc →
    ∀ w i j a b c d, i < j → tc.segmentExtent ty w i = some (a, b) →
      tc.segmentExtent ty w j = some (c, d) → b ≤ c
  /-- Page and segment selectors use storage offsets directly [REF-4]. -/
  descriptor_slots : ∀ (tc : TypeCells σ.Ty) (ty : σ.Ty), σ.rangeCells = some tc →
    0 < tc.pageSize ty ∨ tc.segmented ty = true → ∀ h c j, (tc.subscript ty).slot h c j = j
  /-- The slot of an offset below the length is found from the offset and the
  words `layoutSupport` lists: a ring's start and capacity, and nothing for
  another type [TYPE-12, WIN-1]. So where two contents hold the same in those
  words, the offsets that select a slot in both select one slot exactly where
  they are equal, whatever the two lengths are (L3). -/
  slots_aligned : ∀ (ty : σ.Ty) (a b : Owned) (i z : Int) (p q : Nat),
    a.tag? = b.tag? → a.partCount = b.partCount →
    (∀ d ∈ σ.layoutSupport ty a (.slot i), a.at? d = b.at? d) →
    σ.slot ty a i = some p → σ.slot ty b z = some q → (p = q ↔ i = z)
  /-- The words an offset's slot is found from do not include the length, whose
  word only bounds the offsets, so a write of the length moves no element
  [WIN-1] (L3). -/
  support_beside_len : ∀ (ty : σ.Ty) (a : Owned) (z : Int) (p : Path), σ.measurePath ty a "len" = some p →
    ∀ d ∈ σ.layoutSupport ty a (.slot z), pathsApart p d = true
  /-- An offset below the lengths of two contents that hold the same in the words
  its slot is found from selects one slot in both: beyond bounding the offsets,
  the length finds no element [WIN-1] (L3). -/
  slot_within_both : ∀ (ty : σ.Ty) (a b : Owned) (z n n' : Int), a.tag? = b.tag? → a.partCount = b.partCount →
    (∀ d ∈ σ.layoutSupport ty a (.slot z), a.at? d = b.at? d) →
    σ.measure ty "len" a = some n → σ.measure ty "len" b = some n' → z < n → z < n' →
    σ.slot ty a z = σ.slot ty b z
  /-- The parts of a window a row names hold no element but their own: `next`
  and `free` lie past the length, and `last` is the slot of the greatest offset
  [WIN-2] (L3, L6). -/
  window_parts : ∀ (ty : σ.Ty) (a : Owned) (part : String) (idx : String → Option Int) (ks : List Nat)
      (z n : Int) (k : Nat),
    σ.rowSlots ty a (.window part) idx = some ks → σ.measure ty "len" a = some n →
    σ.slot ty a z = some k → k ∈ ks →
    part ≠ "next" ∧ part ≠ "free" ∧ (part = "last" → z = n - 1)
  end_rows : EndRows σ
  row_keeps : RowKeeps σ
  row_changes : RowChanges σ
  /-- A measure or extent retained by the value filter fits the unsigned
  word that holds it [MSR-1, TYPE-12] (L3). -/
  count_range : ∀ z : Int, inTypeRange σ (.owned (.int 64 false z)) (σ.int 64 false) = true →
    inRange 64 false z = true
  /-- A storage a run is formed of has its three words, and `len` is the length's
  [REF-4, TYPE-12] (L3). -/
  range_words : RangeWords σ
  /-- A `u64` is a number that counts, and only elements have slots to count
  [TYPE-12, STATE-5] (L3). -/
  count_words : CountWords σ
  /-- A value of a type has each measure of the type, a value of the
  measure's type [MSR-1, TYPE-12] (L3). -/
  measure_present : ∀ (ty : σ.Ty) (m : String) (a : Owned), σ.typed a ty = true → σ.hasMeasure ty m = true →
    ∃ z, σ.measure ty m a = some z ∧ inTypeRange σ (.owned (.int 64 false z)) (σ.int 64 false) = true
  /-- On a complete structural comparison, agreement at the integer and
  variant nodes reached in the values gives value equality [OP-16]. -/
  equal_values : EqualValues σ
  same_ty : ∀ a b : σ.Ty, σ.sameTy a b = true → a = b
  same_ty_refl : ∀ a : σ.Ty, σ.sameTy a a = true
  const_names : ∀ x, (σ.constant x).isSome = true → ∀ c ∈ x.toList, c ∉ [' ', '#', '?', '^', '&']

/-- A history in which every binding `f` has valid is valid, and so is each
argument whose count a contract may read. A clause read under it has the
meaning its counted form has in `f` (`StateProof/ReadMap/Counts.lean`). -/
def CountHistory (σ : StateSetting) (c : Contract) (f : RelFrame σ.toRelSetting) (h : σ.History) : Prop :=
  (∀ r, σ.refValid f.history r = true → σ.refValid h r = true) ∧
  ∀ x e n, f.lookup x = some e → contractCount σ c f x = some n → σ.refValid h e.root = true

theorem countHistory_exists {σ : StateSetting} (laws : StateLaws σ) (c : Contract) (f : RelFrame σ.toRelSetting) :
    ∃ h, CountHistory σ c f h := by
  have all : ∀ (rs : List Root) (h0 : σ.History), ∃ h : σ.History,
      (∀ r, σ.refValid h0 r = true → σ.refValid h r = true) ∧ ∀ r ∈ rs, σ.refValid h r = true := by
    intro rs
    induction rs with
    | nil => exact fun h0 => ⟨h0, fun _ h => h, fun _ hr => absurd hr List.not_mem_nil⟩
    | cons r rs ih =>
      intro h0
      obtain ⟨h1, now, kept⟩ := laws.validity_extends h0 r
      obtain ⟨h, old, new⟩ := ih h1
      refine ⟨h, fun x hx => old x (kept x hx), fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact old _ now
      · exact new x hx
  obtain ⟨h, old, new⟩ := all (f.roots.map (·.root)) f.history
  exact ⟨h, old, fun x e _ found _ =>
    new _ (List.mem_map_of_mem (f := fun e : RootEntry σ.toRelSetting => e.root) (List.mem_of_find?_eq_some found))⟩

theorem contractCount_spec {σ : StateSetting} {c : Contract} {f : RelFrame σ.toRelSetting} {x : String} {n : Int}
    (h : contractCount σ c f x = some n) :
    List.lookup x f.bound = none ∧ ∃ e ty b es ks, f.lookup x = some e ∧ σ.referent e.ty = some ty ∧
      σ.capturesLength ty = true ∧ e.held = .range b es ks ∧ b.keyed = false ∧ n = Int.ofNat es.length := by
  unfold contractCount RelFrame.retainedLength at h
  have made : ∀ {p : Prop} [Decidable p] {u : Unit}, (guard p : Option Unit) = some u → p := by
    intro p _ u h
    by_cases hp : p
    · exact hp
    · simp [guard, hp] at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, e, look, ty, refers, _, captured, _, free, e', look', _, _, h⟩ := h
  obtain rfl : e = e' := Option.some.inj (look.symm.trans look')
  refine ⟨Option.isNone_iff_eq_none.1 (made free), e, ty, ?_⟩
  split at h
  · next b es ks held =>
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_, plain, count⟩ := h
    exact ⟨b, es, ks, look, refers, made captured, held, by simpa using made plain, (Option.some.inj count).symm⟩
  · cases h

/-- A symbolic code's order lists no point twice, lists each point after the
points its state is computed from, includes the entries and is closed
under every outgoing edge. A join reachable on one arm therefore has
states for all its arms. Over a code whose points are not a
finite list, this is no decision; `SymCode.orderedOn` decides it over a list
of points that holds every point of the code. -/
def SymCode.Ordered {C P : Type} {σ : StateSetting} [BEq P] [SymCode C P σ] (c : C) : Prop :=
  (SymCode.order c).Nodup ∧
  (∀ pre p post, SymCode.order c = pre ++ p :: post → ∀ d ∈ (SymCode.into c p).deps, d ∈ pre) ∧
  ∀ p, ((SymCode.into c p).deps = [] ∨
    ∃ d ∈ (SymCode.into c p).incoming, d ∈ SymCode.order c) → p ∈ SymCode.order c

/-- `SymCode.Ordered` decided over a list of points that holds every point
of the code. -/
def SymCode.orderedOn {C P : Type} {σ : StateSetting} [BEq P] [SymCode C P σ] (c : C) (pts : List P) : Bool :=
  let order := SymCode.order c
  noRepeat order &&
    (order.zipIdx.all fun (p, i) => (SymCode.into c p).deps.all fun d => (order.take i).contains d) &&
    pts.all fun p =>
      let i := SymCode.into c p
      !(i.deps.isEmpty || i.incoming.any order.contains) || order.contains p

/-- Whether a next-header input keeps the version of each root of a reference's
type that the header neither summarizes nor overlays, with no root such a
version's targets name that the entering state does not have. So a reference the
loop does not bind again has in each iteration the targets it entered with
[STATE-5], and a target among the bindings of the body has left scope with
them, which ends the reference [REF-2]. -/
def HeaderInfo.keptBy {σ : StateSetting} (h : HeaderInfo) (entering input : State σ) : Bool :=
  entering.roots.all fun (r, ver) => ((entering.tyOf ver).bind σ.referent).isNone ||
    h.summaries.any (·.1 == r) || h.overlayRoots.contains r ||
    (input.rootVer r == some ver && (entering.targetsOf entering.nodes.length ver).all fun t =>
      (input.rootVer t.root).isNone || (entering.rootVer t.root).isSome)

/-- Every location of an incoming reference, including alternatives a particular
write does not select. A saved reference carries its location. -/
def State.allLocations {σ : StateSetting} (st : State σ) (x : String) : List HeaderLoc :=
  (st.locationsIn (fun _ => true) (fun _ l => some l) (st.nodes.length + 1) x []).1

/-- Whether a header's summaries describe what an input brings [REF-1]: each
summarized root has a version there whose places are known and read through
the targets, a location of the header describes each of those targets, and the
locations of its root take in each location the reference has there
(`HeaderLoc.takesIn`). The
version of a range formal holds the entries and not their number, so a cover
there describes no length of the formal itself, but it does those of maps below
the elements. That number has a location of its own (`HeaderLoc.numbered`),
which describes it alone. A target
has only the path to what it was taken of, so the first does not give the
second. The summaries are settled over the states of an earlier pass, under a
derivation that derives nothing, so this asks both of the states the header is
formed from. -/
def HeaderInfo.describesInput {σ : StateSetting} (h : HeaderInfo) (input : State σ) : Bool :=
  h.summaries.all fun (r, ls) => (input.rootVer r).any fun ver =>
    input.placesKnown ver && input.readsTarget ver &&
      ((input.targetsOf input.nodes.length ver).all fun t => ls.any fun l =>
        l.describes t && ((!l.cover || !t.entriesLength || (input.projectionOf t.root).isNone ||
          !t.path.isEmpty) && l.numbered == t.numbered)) &&
      (input.allLocations ver).all fun d => ls.any (·.takesIn d) &&
        ls.all fun l => l.root != d.root || l.numbered || l.takesIn d

/-- Whether the counted binder's root is its own: no name the invariants read
but the binder's names it in the state on entering the loop. The binder is a
binding of the loop [STATE-5], whose name is no name in scope before it
[TYPE-6], so a binding from outside the loop has a root of its own. The
header gives the binder's root another version than that state may have of it,
which would change what such a name reads. Its type is the lower endpoint's, an
integer's, so it refers to nothing and no invariant reads through it. -/
def HeaderInfo.binderOwn {σ : StateSetting} (h : HeaderInfo) (entering : State σ) (names : List String) : Bool :=
  h.counted.all fun b => (names.all fun y => y == b.name || entering.names.lookup y != some b.root) &&
    (((entering.names.lookup b.lower).bind (entering.versionType · [])).bind σ.referent).isNone

/-- Whether a state has the root of each reference parameter's referent it
knows: such a referent is a root from the function's entry [STATE-6] to its
end [STATE-3]. -/
def State.knownRooted {σ : StateSetting} (st : State σ) : Bool :=
  st.known.all fun x => (st.rootVer x.1).isSome

/-- Whether a state has each root of another. -/
def State.hasRootsOf {σ : StateSetting} (st T : State σ) : Bool :=
  T.roots.all fun x => (st.rootVer x.1).isSome

/-- Whether a next-header input's version of a counted loop's binder is the
update's sum over the value the header gave the binder, with the operands in
either order, since a sum the body has already made stands for the update's
[STATE-3], and the input still has
the fact that this value is below the upper endpoint's; and whether the header
lists the binder whole and neither endpoint. The body can write neither the
binder nor an endpoint, so each iteration adds one to the binder of the one
before it (`NextBinder`). No rule of the specification asks this check: a loop
that fails it is one the model does not judge. -/
def HeaderInfo.countsIn {σ : StateSetting} (h : HeaderInfo) (entering input : State σ) : Bool :=
  let one := fun x => match input.node? x with
    | some ⟨_, .val (.lit (.int _ _ z)), _⟩ => z == 1
    | _ => false
  h.counted.all fun b =>
    (match (input.rootVer b.root).bind input.node? with
      | some ⟨_, .ver (.value sum), _⟩ => match input.node? sum with
        | some ⟨_, .val (.row row [x, y]), _⟩ =>
          row == "+" && (x == b.value && one y || y == b.value && one x)
        | _ => false
      | _ => false) &&
    ((((input.names.lookup b.upper).bind input.rootVer).bind input.valueOf).any fun u =>
      input.facts.any fun f => f.plain && match f.stated with
        | .rel (.cmp .lt (.name x) t) => x == b.value && t == input.termOf u
        | _ => false) &&
    (h.writes.any fun w => w.1 == b.root && w.2.whole) &&
    h.writes.all fun w => entering.names.lookup b.lower != some w.1 && entering.names.lookup b.upper != some w.1

/-- Whether two states have the same roots. -/
def State.sameRoots {σ : StateSetting} (st T : State σ) : Bool := st.hasRootsOf T && T.hasRootsOf st

/-- Whether no root is at a version that writes a value to a whole older one: a
value written to a whole root is that root's version itself (`State.write`),
and a write through a reference makes such versions only for the root's own
version to choose among [STATE-3]. -/
def State.wholeValues {σ : StateSetting} (st : State σ) : Bool :=
  st.roots.all fun x => (st.node? x.2).all fun n =>
    match n.kind with
    | .ver (.write _ [] (.value _)) => false
    | _ => true

/-- Whether each next-header input keeps what the header takes from the
entering state: its nodes, and the version of each formal's referent the loop
does not write [STATE-5]; and that the entering state has the root of each such
referent, so that both read the referents through the same parameters.
A counted loop's entering state has the binder's root, which its preheader
declares, so the header has no root an arrival comes without. A whole value
a root has as the loop is entered is its version's own (`State.wholeValues`),
which a further iteration does not show again. The header
lists every write an input's versions show (`HeaderInfo.unlisted`) so it
can keep the entering content elsewhere, and each part it lists of a
parameter's referent is one the function's row declares to write
(`HeaderInfo.partsDeclared`) [EFF-2]. Each input counts one further
(`HeaderInfo.countsIn`). -/
def HeaderInfo.keptByNexts {σ : StateSetting} (h : HeaderInfo) (entering : State σ) (nexts : List (State σ)) :
    Bool :=
  entering.knownRooted && (h.counted.all (fun b => (entering.rootVer b.root).isSome) &&
      (entering.wholeValues && h.partsDeclared entering)) &&
    nexts.all fun s =>
    h.countsIn entering s &&
      entering.roots.all (fun x => h.overlayRoots.contains x.1 || !(entering.known.any (·.1 == x.1)) ||
        s.roots.contains x) &&
      State.listSame SNode.same (s.nodes.drop (s.nodes.length - entering.nodes.length)) entering.nodes &&
      (h.unlisted entering s).isEmpty

/-- Whether the transfer into a point is formed in the states it is computed
from: each act in the state the acts before it leave, a join's inputs, each
with the referents' roots (`State.knownRooted`) and the same roots as the join,
which an input left out as contradictory (`joinRemaining`) has too, since every
way to a point has one scope there, a loop's
header with its next-header inputs' states and what they keep of the entering state
(`HeaderInfo.keptByNexts`, `HeaderInfo.keptBy`) and the references its
summaries describe there (`HeaderInfo.describesInput`), and a call. A further
iteration reads the endpoints a counted loop took as it was entered, and what
the invariants read, the counter apart, so the names that read them stand for
the same roots there. -/
def Into.formedIn {σ : StateSetting} {P : Type} (derives : State σ → Obligation → Bool)
    (lookup : P → Option (State σ)) (nexts : List (State σ)) :
    Into σ P → Bool
  | .entry sig => sig.formed
  | .step p acts => ((lookup p).map (·.actsFormed acts)).getD true
  | .join j f ins =>
    ins.all (fun (p, acts) => ((lookup p).map (·.actsFormed acts)).getD true) &&
      match lookup f, ins.mapM (fun (p, acts) => (lookup p).map (·.applyAll acts)) with
      | some fs, some sts =>
        joinFormed j fs sts && sts.all (·.knownRooted) && sts.all (·.sameRoots (Kernel.join σ j fs sts))
      | _, _ => true
  | .header e acts h =>
    let names := (h.stated.flatMap Stated.names).eraseDups
    let reads := h.stated.flatMap Stated.readNames
    ((lookup e).map fun st => st.actsFormed acts && h.formedIn (st.applyAll acts) nexts &&
      (headerValues σ derives (st.applyAll acts) h).bindingsApart names &&
      ((headerValues σ derives (st.applyAll acts) h :: st.applyAll acts :: nexts).all (·.namedPlacesKnown reads) &&
        (nexts.all fun s => s.namedPlacesKnown h.endpoints &&
          (h.endpoints ++ reads.filter fun y => ((h.counted.map (·.name)) != some y)).all fun y =>
            s.names.lookup y == (st.applyAll acts).names.lookup y) &&
        (h.binderOwn (st.applyAll acts) names && (nexts.all (h.keptBy (st.applyAll acts)) &&
          (st.applyAll acts :: nexts).all h.describesInput)) &&
        h.keptByNexts (st.applyAll acts) nexts)).getD true
  | .continuation p before info after =>
    ((lookup p).map fun st =>
      st.actsFormed before && info.formedIn (st.applyAll before) &&
        (callContinuation σ (st.applyAll before) info).actsFormed after).getD true
  | .invariant p acts inv _ => ((lookup p).map fun st =>
    st.actsFormed acts && (st.applyAll acts).bindingsApart (Stated.rel inv.rel).names &&
      (st.applyAll acts).namedPlacesKnown (Stated.rel inv.rel).readNames).getD true

/-- The edges into a point whose acts a state of the table takes, each with its source. -/
def Into.edges {σ : StateSetting} {P : Type} : Into σ P → List (P × List (Act σ))
  | .entry _ => []
  | .step p acts | .header p acts _ | .continuation p acts _ _ | .invariant p acts _ _ => [(p, acts)]
  | .join _ _ ins => ins

/-- The reference values an edge into a point makes are used before an act can end
them (`State.temporariesKept`), on the way to the point, on a back edge and after a
call, where the one the call returned is new. -/
def SymCode.temporariesKept {C P : Type} {σ : StateSetting} [BEq P] [SymCode C P σ] (c : C)
    (lookup : P → Option (State σ)) (p : P) : Bool :=
  let into : Into σ P := SymCode.into c p
  ((into.edges ++ SymCode.nextInputs c p).all fun (q, acts) => (lookup q).all (·.temporariesKept [] acts)) &&
    match into with
    | .continuation q before info after => (lookup q).all fun st =>
      let next := callContinuation σ (st.applyAll before) info
      next.temporariesKept [next.canon info.result] after
    | _ => true

/-- A back edge contributes its own acts before the input to a header.
It is checked with the completed table, outside the forward order. The state at the point
has the parameters its referents' captures are read of (`State.formalsRooted`), so what it
reads of a referent's place is the same at any arrival there. -/
def SymCode.formedAt {C P : Type} {σ : StateSetting} [BEq P] [SymCode C P σ] (c : C)
    (derives : State σ → Obligation → Bool) (lookup : P → Option (State σ)) (p : P) : Bool :=
  let edges := SymCode.nextInputs c p
  ((edges.all fun (q, acts) => (lookup q).all (·.actsFormed acts)) &&
      (SymCode.temporariesKept c lookup p && (lookup p).all (·.formalsRooted))) &&
    Into.formedIn derives lookup (edges.filterMap fun (q, acts) => (lookup q).map (·.applyAll acts))
      (SymCode.into c p)

/-- A symbolic code is formed: its order is (`SymCode.Ordered`), and the
transfer into each point it lists is formed in the states before it, a
header's with its next-header inputs' states, and uses no reference its acts
could have ended (`SymCode.temporariesKept`). -/
def CodeFormed {C P : Type} (σ : StateSetting) [BEq P] [SymCode C P σ] (c : C)
    (derives : State σ → Obligation → Bool) : Prop :=
  SymCode.Ordered c ∧ ∀ p ∈ SymCode.order c,
    SymCode.formedAt c derives (stateAt c derives) p = true

end Kernel
