module

public import Whitefoot.StateListed
public import Whitefoot.TypeSteps
public import Whitefoot.Interpreter
public import Whitefoot.Interface.Relations

/-! # Symbolic transfers and the local evidence of an action (part L8) -/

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

/-- The ordinary part test stops at sparse storage. For an Entries
capture, check the selected slot in the backing version and restart
the ordinary test below that slot. A terminal slot may still have its
default value. This checks an address, not the replacement value. -/
def RangeSource.entryPart (src : RangeSource) (σ : StateSetting) (idx : String → Option Int)
    (base : Option Place) (parent capture : Option Held) (ty : Option σ.Ty)
    (path : SPath) (w : Owned) (q : Path) : Bool :=
  match capture, path, ty.bind σ.referent with
  | some (.range _ es _), .index x :: rest, some view =>
    (σ.entryElement view).any fun el =>
      (σ.element view).any (σ.sameTy el) &&
      (idx x).any fun (z : Int) => decide (0 ≤ z) &&
        es[z.toNat]?.any fun p =>
          (src.versionPath base parent p).any fun slot =>
            match w.at? slot.dropLast with
            | some (.keyed s) =>
              decide (s.numbers = .map false) && !slot.isEmpty &&
                q.take slot.length == slot &&
                (if rest.isEmpty then q == slot
                 else (w.at? slot).any fun entry => entry.partAt (q.drop slot.length))
            | _ => false
  | _, _, _ => false

/-- Match a range offset with the path in the version used by
the transfer. A projected formal starts with a logical slot. Captured
entries of a map use their physical slots, including absent keys. -/
def rangeAddress (σ : StateSetting) (st : State σ) (v : SValuation)
    (src : RangeSource) (path : SPath) : Option (Place × Path) :=
  let memo := evalAll σ v st
  let ver := (st.rootVer src.root).bind (contentValue memo)
  (src.address σ (contentIndex memo) (v.place src.root) (src.projection.bind (contentIn memo))
    (contentIn memo src.ref) (st.tyOf src.ref) ver path).bind fun r =>
      if ver.any (fun w => w.partAt r.2 || (src.projection != some src.ref && src.entryPart σ (contentIndex memo) (v.place src.root)
          (src.projection.bind (contentIn memo)) (contentIn memo src.ref) (st.tyOf src.ref) path w r.2))
      then some r else none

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

/-- A whole sparse entry can hold only replacements its representation
can encode. Match the terminal slot with the store before using the
machine write as evidence for the version write. Interior fields have
ordinary aggregate parents and do not require this comparison. -/
def slotBacked (ver : Option Owned) (s : Store) (p : Place) (q : Path) : Bool :=
  match ver.bind (·.at? q.dropLast) with
  | some (.keyed slots) =>
    q.getLast? == p.path.getLast? &&
    match s.root? p.root with
    | some (.owned w) =>
      match w.at? p.path.dropLast with
      | some (.keyed actual) => decide (slots.numbers = actual.numbers)
      | _ => false
    | _ => false
  | _ => true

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
    else (rangeAddress σ st v (st.rangeSource t.root (t.capture.source r)) (t.capture.below ++ path)).bind fun a =>
      if slotBacked ((st.rootVer t.root).bind (contentValue memo)) s a.1 a.2 then some a.1 else none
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
        ordinaryParents (captureContents a.store h) (observedEach st d (a.inputs d) a.entry ty (captureContents a.store h)) &&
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

/-- Whether each reference value the acts bind is one of `made`: those the acts before
made or read under a name, with no act since that can end one. A binding that already
holds the value does not do, for it may have ended, and nothing asks its validity of
an act that binds. What the acts take a part or a run of is one of `made` or held by a
binding of the state, whose validity `ActTaken` asks (`referenceValid`, `rangeAt`,
`sliceAt`, `mapEntriesAt`). Of a reference no binding holds that says nothing, so a use of one that
ended would pass for a live one's. The write through one has a condition of its own
(`TemporaryResolves`), since an exchange writes one place before it writes through the
reference to the other [OP-11]. Each act is one that an edge has. -/
def State.temporariesKept {σ : StateSetting} (st : State σ) (made : List String) : List (Act σ) → Bool
  | [] => true
  | act :: acts =>
    let next := st.perform act
    let refers := fun (x : String) => ((st.tyOf (st.canon x)).bind σ.referent).isSome
    act.binds?.all (fun x => !refers x || made.contains (st.canon x)) &&
      act.divides.all (fun x => !refers x || !(st.holdersOf x).isEmpty || made.contains (st.canon x)) &&
      (st.bindsWhole act && st.edgeAct act) &&
      next.temporariesKept (if act.mayEnd then [] else (act.makesReference?.map next.canon).toList ++ made) acts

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
no binding has held, so its content is all there is to ask for. What the store has at
a place of the same name is no part of the reference. The step that
forms a temporary uses it before any event that could end it [REF-1, REF-2]. -/
def referenceValid {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (v : SValuation)
    (ref : String) : Bool :=
  heldReferenceValid st a v ref ||
    (st.temporaryReference (st.canon ref) && (contentIn (evalAll σ v st) (st.canon ref)).isSome)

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
references carry and on the set itself. The store has a value at the map's place,
also where the set has no key. Each entry has the element type, and the extent
gives the number of keys, which can be none. -/
def mapEntriesAt (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ)
    (name map set : String) (ty : σ.Ty) (extent : Term) : Bool :=
  let memo := evalAll σ v st
  match σ.referent ty, contentIn memo (st.canon map), contentIn memo (st.canon set) with
  | some target, some (.ref p ms), some (.ref q ss) =>
    (ownedAt a.store p).isSome && ((ownedAt a.store q).bind Prelude.KeySet.ofOwned).any fun keys =>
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

/-- Whether a change of the store at `p`, which leaves nothing there where
`gone`, leaves every place the reference selects: the change is above none of
them, nor above the run they are elements of. It may be of a value one of its
selectors reads, which ends the reference and moves no target. -/
def Held.spared (p : Place) (gone : Bool) (h : Held) : Bool :=
  (match h with
    | .range b _ _ => !p.covers b.toPlace
    | _ => true) &&
  (heldPlaces h).all fun x => !p.covers x || (p == x && !gone)

/-- Whether the binding `r` holds a reference that is valid before a change of the store
at `p` and that the change spares. -/
def sparedBinding {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (p : Place) (gone : Bool) (r : String) : Bool :=
  (st.formal? r).isNone && (a.place r).any fun q => σ.refValid a.history q.root && (a.store.get? q).any (Held.spared p gone)

/-- Whether what the arrival after a change of the store saves (`ArrivalAt.saved`) is of
references that were valid before the change and that the change spares. -/
def markKept {σ : StateSetting} (st : State σ) (a a' : ArrivalAt σ) (p : Place) (h : Option Held) : Bool :=
  a'.saved.all fun (xs, rs) => rs == st.roots.map (·.1) && xs.all fun x =>
    st.roots.any fun (r, ver) => ver == x && sparedBinding st a p h.isNone r

/-- The versions the first write of an exchange at `p` saves: that of each binding whose
reference is valid before it and is spared. -/
def sparedVersions {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (p : Place) : List String :=
  (st.roots.filter fun r => sparedBinding st a p false r.1).map (·.2)

/-- The arrival `b` after the first write of an exchange, which saves all of them. -/
abbrev markedAt {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (p : Place) (b : ArrivalAt σ) : ArrivalAt σ :=
  { b with saved := some (sparedVersions st a p, st.roots.map (·.1)) }

/-- An arrival that saves nothing makes no claim. -/
theorem markKept_none {σ : StateSetting} {st : State σ} {a a' : ArrivalAt σ} {p : Place} {h : Option Held}
    (none_ : a'.saved = none) : markKept st a a' p h = true := by
  unfold markKept
  rw [none_]
  rfl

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

theorem Held.holds_range {h : Held} {q : Place} (inside : h.holds q = true) :
    ∃ b es ks, h = .range b es ks ∧ (es.any fun x => x.covers q) = true := by
  cases h with
  | range b es ks => exact ⟨b, es, ks, rfl, inside⟩
  | _ => cases inside

/-- A number belongs to the map the known path selects, or to one below the place
that path names, as where the selection was taken below a reference a header saved.
The path from a range formal selects one of its elements, below which a map has its own
table. With no path the selection is the formal's own, or one of a map at or below one of
its elements, which a name of the part of the run can select after its subscript has left
the path. The place of the number says which map it is, and only a map has the table that
the store is asked for there. -/
def numberAt (σ : StateSetting) (s : Store) (projected empty : Bool) (parent : Held)
    (mapTy : Option σ.Ty) (h : Held) (q m : Place) : Bool :=
  let holds := fun (w : EntriesWord) => w.held == h && (ownedAt s w.map).any w.inMap
  m.covers q &&
    ((projected && empty && (EntriesWord.saved σ (some m) (some parent) mapTy h).any holds) ||
      (EntriesWord.ofHeld h).any fun w => holds w && m.covers w.map && (!projected || parent.holds w.map))

/-- Resolve the captured path to physical storage. For a range, the
array is the one the path names, and each logical slot must be in it and in
the backing root or at or below a slot of the parent capture. The array holds
a value, but for a range formal's own run: the version of a range formal lists
the elements of its capture, and has a content whatever their array holds. An
array that one of those elements is or has is read as any other.
An ordinary path has the type and address given by its source. A path below an
element of a run has those of the element, the run its parent captured being
such a range. The length of selected entries is what its source holds, or that of
the selection its source holds, and the map it is of is one that the path leads to
(`numberAt`).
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
      return (if below.isEmpty then held == h else (EntriesWord.ofView σ sourceTy held below).any (·.held == h)) &&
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

/-- Whether the version a state has of a parameter's referent and the store have a value of
one kind above each place held: one tag, or a map's table with one rule for the entries it
does not store. A location that the places are later found by
steps through fields, elements, entries and payloads, and only at a payload does the step itself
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
        decide ((version.bind (·.at? (q.take i))).bind Owned.kind? = (stored.bind (·.at? (q.take i))).bind Owned.kind?)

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

/-- The places the version `ver` refers to, each with its type, where its reference stands
(`stands`), the version has a known place and it selects a target in the root of `target`.
No step leads on from a length of selected entries, so a reference to one is no such
place. Nor is one that may be a length, as a loop's header saved it, for a target a write
can go through: a reference taken from it may be a length as well
(`RefTarget.writable`). -/
def versionSpots (σ : StateSetting) (st : State σ) (v : SValuation) (memo : List (String × Option Held)) (target : RefTarget)
    (stands : Bool) (ver : String) : List (Place × σ.Ty) :=
  match contentIn memo ver, (st.tyOf ver).bind σ.referent,
      (st.targetsOf st.nodes.length ver).filter (RefTarget.selected v memo) with
  | some h, some ty, [t] =>
    if stands && st.placesKnown ver && t.root == target.root && (!t.entriesLength && (t.writable || !target.writable))
    then h.typedPlaces ty else []
  | _, _, _ => []

/-- The places a reference with the target `target` is taken from, each with its
type: that of the root, where no parameter's reference gives it, and each that a root with
a valid binding refers to (`versionSpots`). -/
def rootSpots (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ) (target : RefTarget) :
    List (Place × σ.Ty) :=
  let memo := evalAll σ v st
  (match st.formal? target.root, a.place target.root, (st.rootVer target.root).bind st.tyOf with
    | none, some p, some ty => [(p, ty)]
    | _, _, _ => []) ++
  st.roots.flatMap fun (r, ver) =>
    versionSpots σ st v memo target ((a.place r).any fun p => σ.refValid a.history p.root) ver

/-- The places that the versions the first write of an exchange saved refer to, each with
its type, where it holds a value of the type still [OP-11]. They are places a reference is
taken from as those of a valid binding are (`versionSpots`), though the first write may
have ended the binding's reference. Once a root the state had at that write has left,
there are none. -/
def savedSpots (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ) (target : RefTarget) :
    List (Place × σ.Ty) :=
  match a.saved with
  | some (xs, rs) =>
    if rs.all fun r => (st.rootVer r).isSome then
      (xs.flatMap (versionSpots σ st v (evalAll σ v st) target true)).filter fun u =>
        (ownedAt a.store u.1).any fun w => typedHeld σ (.owned w) u.2
    else []
  | none => []

theorem savedSpots_none {σ : StateSetting} {st : State σ} {v : SValuation} {a : ArrivalAt σ} (none_ : a.saved = none)
    (target : RefTarget) : savedSpots σ st v a target = [] := by
  unfold savedSpots
  rw [none_]

/-- A start that the first write of an exchange saved, with what selects it. -/
theorem mem_savedSpots {σ : StateSetting} {st : State σ} {v : SValuation} {a : ArrivalAt σ} {target : RefTarget}
    {u : Place × σ.Ty} : u ∈ savedSpots σ st v a target ↔
      ∃ xs rs x h tr ty t, a.saved = some (xs, rs) ∧ (∀ r ∈ rs, (st.rootVer r).isSome = true) ∧ x ∈ xs ∧
        contentIn (evalAll σ v st) x = some h ∧ st.tyOf x = some tr ∧ σ.referent tr = some ty ∧
        st.placesKnown x = true ∧
        (st.targetsOf st.nodes.length x).filter (RefTarget.selected v (evalAll σ v st)) = [t] ∧ t.root = target.root ∧
        (!t.entriesLength && (t.writable || !target.writable)) = true ∧ u ∈ h.typedPlaces ty ∧
        ∃ w, ownedAt a.store u.1 = some w ∧ typedHeld σ (.owned w) u.2 = true := by
  unfold savedSpots
  constructor
  · intro mem
    cases mark : a.saved with
    | none =>
      rw [mark] at mem
      cases mem
    | some saved =>
      obtain ⟨xs, rs⟩ := saved
      rw [mark] at mem
      dsimp only at mem
      split at mem
      · next all =>
        obtain ⟨mem, there⟩ := List.mem_filter.1 mem
        obtain ⟨x, among, mem⟩ := List.mem_flatMap.1 mem
        unfold versionSpots at mem
        split at mem
        · next h ty t content typed one =>
          split at mem
          · next ok =>
            obtain ⟨ok, marks⟩ := Bool.and_eq_true_iff.1 ok
            obtain ⟨ok, root⟩ := Bool.and_eq_true_iff.1 ok
            obtain ⟨tr, typed, refers⟩ := Option.bind_eq_some_iff.1 typed
            exact ⟨xs, rs, x, h, tr, ty, t, rfl, fun r at_ => List.all_eq_true.1 all r at_, among, content, typed,
              refers, (Bool.and_eq_true_iff.1 ok).2, one, eq_of_beq root, marks, mem, (Option.any_eq_true _ _).1 there⟩
          · cases mem
        · cases mem
      · cases mem
  · rintro ⟨xs, rs, x, h, tr, ty, t, mark, all, among, content, typed, refers, known, one, root, marks, mem, there⟩
    rw [mark]
    dsimp only
    rw [ite_eq_left (List.all_eq_true.2 all)]
    refine List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨x, among, ?_⟩, (Option.any_eq_true _ _).2 there⟩
    unfold versionSpots
    rw [content, typed, Option.bind_some, refers, one]
    dsimp only
    rw [ite_eq_left (Bool.and_eq_true_iff.2
      ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨rfl, known⟩, beq_iff_eq.2 root⟩, marks⟩)]
    exact mem

/-- A reference value that no binding of the state holds resolves in the store as one of
a binding does (`SelectedSource`), its join inputs are recorded (`InputsKept`), and each
place it holds has a value and is one that steps of types lead to from a place it is taken
from, which `spots` gives of its target. The target of a reference that a loop's header saved says only that it
lies somewhere below, so without the steps a write could pass that follows one of a whole
variant above the place. The steps lead to each slot of a window, with a value or without,
so they do not say that the place has one after a write of a shorter window. -/
def ResolvesFrom (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ)
    (spots : RefTarget → List (Place × σ.Ty)) (ref : String) : Prop :=
  st.holdersOf ref = [] → ∀ h t ty, contentIn (evalAll σ v st) (st.canon ref) = some h →
    st.tyOf (st.canon ref) = some t → σ.referent t = some ty →
    ∃ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] ∧
      targetAt σ st v a.store t h ty = true ∧ InputsKept st t.cond ∧
      ∀ x ∈ h.typedPlaces ty, (ownedAt a.store x.1).isSome = true ∧
        ∃ u ∈ spots t, LedFrom σ a.store u.1 u.2 x.1 x.2

/-- What an ordinary use of a reference that no binding holds asks (`ResolvesFrom`): it is
taken from a root or from what a valid binding refers to (`rootSpots`). -/
def TemporaryResolves (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ) (ref : String) : Prop :=
  ResolvesFrom σ st v a (rootSpots σ st v a) ref

/-- What the store asks of a write through a reference that no binding holds: it may also
be taken from what the first write of an exchange saved (`savedSpots`). This gives no
permission to write: every write but the second of an exchange asks `TemporaryResolves`
beside it (`ExchangeOrigin.Ordinary`). -/
def WriteResolves (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ) (ref : String) : Prop :=
  ResolvesFrom σ st v a (fun t => rootSpots σ st v a t ++ savedSpots σ st v a t) ref

theorem TemporaryResolves.write {σ : StateSetting} {st : State σ} {v : SValuation} {a : ArrivalAt σ} {ref : String}
    (h : TemporaryResolves σ st v a ref) : WriteResolves σ st v a ref := by
  intro unheld g t ty content typed refers
  obtain ⟨target, one, at_, kept, places⟩ := h unheld g t ty content typed refers
  refine ⟨target, one, at_, kept, fun x mem => ?_⟩
  obtain ⟨there, u, spot, way⟩ := places x mem
  exact ⟨there, u, List.mem_append_left _ spot, way⟩

/-- At an arrival that saves nothing the two ask the same. -/
theorem writeResolves_iff {σ : StateSetting} {st : State σ} {v : SValuation} {a : ArrivalAt σ} {ref : String}
    (none_ : a.saved = none) : WriteResolves σ st v a ref ↔ TemporaryResolves σ st v a ref := by
  refine ⟨fun h => ?_, TemporaryResolves.write⟩
  intro unheld g t ty content typed refers
  obtain ⟨target, one, at_, kept, places⟩ := h unheld g t ty content typed refers
  refine ⟨target, one, at_, kept, fun x mem => ?_⟩
  obtain ⟨there, u, spot, way⟩ := places x mem
  rw [savedSpots_none none_, List.append_nil] at spot
  exact ⟨there, u, spot, way⟩

/-- Each of the places holds a value of the element type of `ty`. A step takes
no value out of an element [OWN-1, WIN-3], so each element of a run a valid
reference names has one, as the one place of a reference to a single place
does. -/
def ElementsHeld (σ : StateSetting) (s : Store) (ty : σ.Ty) (es : List Place) : Prop :=
  ∃ el, σ.element ty = some el ∧ ∀ p ∈ es, ∃ w, ownedAt s p = some w ∧ typedHeld σ (.owned w) el = true

/-- What a reference holds refers to values of the type `ty` in the store: the
part of `ReadUse.available` that says nothing of a path below it. -/
def ReferentThere (σ : StateSetting) (s : Store) (ty : σ.Ty) (h : Held) : Prop :=
  ∃ w, captureContents s h = some w ∧
    match h with
    | .ref _ _ => typedHeld σ (.owned w) ty = true
    | .range b es _ => es.Nodup ∧ (∀ p ∈ es, b.covers p = true) ∧ ElementsHeld σ s ty es
    | _ => False

/-- What the second write of an exchange keeps of a reference that the first
write ended [OP-11]: the arrival saved a version with its targets and its content, and
the places it selects still hold values. This gives no permission to write.
`ExchangeOrigin.Permit` does. -/
def SavedTarget {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (v : SValuation) (ref : String) : Prop :=
  (∃ xs rs x, a.saved = some (xs, rs) ∧ x ∈ xs ∧ (∀ r ∈ rs, (st.rootVer r).isSome = true) ∧
    st.targetsOf st.nodes.length (st.canon ref) = st.targetsOf st.nodes.length x ∧
    st.placesKnown (st.canon ref) = st.placesKnown x ∧ st.tyOf (st.canon ref) = st.tyOf x ∧
    contentIn (evalAll σ v st) (st.canon ref) = contentIn (evalAll σ v st) x) ∧
    ∀ h rty, contentIn (evalAll σ v st) (st.canon ref) = some h →
      (st.tyOf (st.canon ref)).bind σ.referent = some rty → ReferentThere σ a.store rty h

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
a value there still (`WriteResolves`): `referenceValid` asks of it only that it has a content,
whatever was written since it was formed. Only the second write of an exchange may go
through a reference that has ended (`SavedTarget`), or one taken from it: every other one is valid
and taken from valid ones where a run takes it (`ExchangeOrigin.Ordinary`). A branch edge is taken where the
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
      leadsAlike σ st v a root place = true ∧ LeavesTyped σ (st.versionType root place) h ∧
      markKept st a a' p h = true ∧ (w = .effect → a'.saved = none)
  | .through ref place w ver =>
    ∃ t p h, t ∈ st.targetsOf st.nodes.length ref ∧ t.selected v (evalAll σ v st) = true ∧
      (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] ∧
      (referenceValid st a v ref = true ∨ SavedTarget st a v ref) ∧
      throughPlace σ st v a.store ref t place = some p ∧ WriteGives st (evalAll σ v st) h w ∧
      a.store.put p h = some a'.store ∧ a.sameBut a' ∧
      attributedWrite st a t.root p true = true ∧ PlaceApart st a t.root p ∧
      StoreTyped σ (st.perform (.through ref place w ver)) a' ∧ historyAfter st a a' p h (w.event p) = true ∧
      WriteResolves σ st v a ref ∧
      LeavesTyped σ (((st.tyOf (st.canon ref)).bind σ.referent).bind (pathTy σ · place)) h ∧
      markKept st a a' p h = true ∧ (w = .effect → a'.saved = none)
  | .declare y root x ver =>
    ∃ p, a'.place root = some p ∧ a.store.put p (contentIn (evalAll σ v st) (st.canon x)) = some a'.store ∧
      a'.entry = a.entry ∧ a'.took = a.took ∧ (∀ r, r ≠ root → a'.place r = a.place r) ∧
      ConstantsKept σ.toRelSetting a.store a'.store ∧
      FreshPlacement st a p ∧ StoreTyped σ (st.perform (.declare y root x ver)) a' ∧
      historyAfter st a a' p (contentIn (evalAll σ v st) (st.canon x)) (.write p) = true ∧ p.path = [] ∧
      (∀ q, a.place root = some q → p = q) ∧ a'.saved = none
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
      historyKept st a a' = true ∧ p.path = [] ∧ SameStateType st a p ty ∧ a'.saved = none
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

end Kernel
