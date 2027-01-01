module

public import Whitefoot.DescribeProof.Expressions.DescriptorCuts
public import Whitefoot.DescribeProof.Expressions.PlaceCuts
public import Whitefoot.DescribeProof.Expressions.RunSnapshots
public import Whitefoot.DescribeProof.HeldReferences.Access

/-!
# What the step for places takes from other works (part L8, #2200)

Each structure or definition here but the cuts is one premise of `places_next`, of the shape
its owner concludes. `research/investigations/spec-redesign/S5-PREMISES/2200.md` names the
owners. All speak of the frame's edge and row alone, at a cut within the acts of a place or
after them, where only acts of operands (`EmptiesAll`) are left of the place's:

- `StandCut`: any such cut;
- `ThroughCut`: one where the reference the place goes through has been given;
- `MadeCut`: one where it has been given, of which nothing is asked of what comes later. A
  walk that stops at a subscript past a run has not come to the act that uses the place;
- `GivenCut`: the one right after the act that gives it. A later subscript may take a
  binding, which ends what is known of a run no binding holds. `through_known` carries what
  was found over it.

A reference can refer to the readonly number of the entries a map's key set selects
(`HoldsNumber`). No location of storage names it, so the premises about where a target lies
speak of other references (`AddressesAlike.address`, `TargetsWithin`), and of these
`TargetsNumbers` does.

No premise says that a walk goes on, that a place is found, or that the place found is the
one the acts name.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend

section Premises

variable (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId)
  (f : Frame SourcePt) (fn : SourceFn) (rd : ActReads (R.setting src)) (q : SPos) (written : Tree → Tree)

/-- A cut `st` of the frame's edge where the acts `after` of operands lead on to the row's own
cut, and `later` is what the edge does after them. -/
structure StandCut (after later : List (Act (R.setting src))) (st : State (R.setting src))
    (c : ArrivalAt (R.setting src)) (out : SValuation → Prop) : Prop where
  edge : OnEdge R src m prior s f (after ++ later) st c out
  empties : EmptiesAll rd.names after
  row : ∃ c' out' recorded, ActsTaken (R.setting src) st after c c' out out' ∧
    InRow R src m prior s f recorded later (st.applyAll after) c' out'

/-- A cut among the acts of the place `p`, that they reach as `at_`, where the reference `ref`
it goes through has been given and a later act uses the place. Acts `ops` of operands may
follow the place's own, as the endpoints of a run follow its base. `between` is what has
been taken since the reference was given, of either, and `after` is what is left of both. -/
structure ThroughCut (p : Tree) (at_ : PlaceAt) (ref : String) (after later : List (Act (R.setting src)))
    (st : State (R.setting src)) (c : ArrivalAt (R.setting src)) (out : SValuation → Prop) : Prop where
  is : p.prod = "place"
  walked : WalkedOn R src f fn rd q written p
  through : at_.through = some ref
  acts : ∃ name fuel made between rest ops st0 b held, placeActs rd name fuel p = some (made ++ rest, at_) ∧
    ActsMake made ref ∧ EmptiesAll rd.names ops ∧ rest ++ ops = between ++ after ∧
      OnEdge R src m prior s f ((made ++ between) ++ (after ++ later)) st0 b held ∧
        NamesPlaced rd.names f.readAct st0 b held ∧ ActsTaken (R.setting src) st0 (made ++ between) b c held out ∧
          st = st0.applyAll (made ++ between)
  use : at_.InUse (st.applyAll after) later
  stands : StandCut R src m prior s f rd after later st c out

/-- A cut among the acts of the place `p`, or after them, where the reference `ref` it goes
through has been given. -/
structure MadeCut (p : Tree) (at_ : PlaceAt) (ref : String) (after later : List (Act (R.setting src)))
    (st : State (R.setting src)) (c : ArrivalAt (R.setting src)) (out : SValuation → Prop) : Prop where
  is : p.prod = "place"
  walked : WalkedOn R src f fn rd q written p
  through : at_.through = some ref
  acts : ∃ name fuel done st0 b held, placeActs rd name fuel p = some (done ++ after, at_) ∧ ActsMake done ref ∧
    OnEdge R src m prior s f (done ++ (after ++ later)) st0 b held ∧ NamesPlaced rd.names f.readAct st0 b held ∧
      ActsTaken (R.setting src) st0 done b c held out ∧ st = st0.applyAll done

/-- The cut right after the act that gives the reference. -/
structure GivenCut (p : Tree) (at_ : PlaceAt) (ref : String) (after later : List (Act (R.setting src)))
    (st : State (R.setting src)) (c : ArrivalAt (R.setting src)) (out : SValuation → Prop) : Prop where
  cut : ThroughCut R src m prior s f fn rd q written p at_ ref after later st c out
  last : ∃ name fuel init act rest ops, placeActs rd name fuel p = some ((init ++ [act]) ++ rest, at_) ∧
    mainName act = some ref ∧ EmptiesAll rd.names ops ∧ rest ++ ops = after ∧ ∃ st0 b held,
      OnEdge R src m prior s f ((init ++ [act]) ++ (after ++ later)) st0 b held ∧
      NamesPlaced rd.names f.readAct st0 b held ∧
      ActsTaken (R.setting src) st0 (init ++ [act]) b c held out ∧ st = st0.applyAll (init ++ [act])

/-- What a reference holds is the readonly number `w` of a map's selected entries, which has
its place in the map's own table [PRE-1, MSR-1]. -/
def HoldsNumber (s : Store) (h : Held) (w : EntriesWord) : Prop :=
  h = w.held ∧ (ownedAt s w.map).any w.inMap = true

/-- What is known of a run that a place is the whole of, where the place's reference `ref`
holds it. A binding holds the reference, or it is a temporary of the same statement. The
run is one that a parameter of a type of runs can capture, so its elements lie apart and
its base says whether they are entries a key set selects. An empty run has no element to
show that its storage is there, so that is said of the root its base is in, but for the
run a parameter was passed. -/
structure RunStands {σ : StateSetting} (st : State σ) (v : SValuation) (s : Store) (ref : String) (rb : RunBase)
    (es ks : List Place) : Prop where
  named : st.holdersOf ref ≠ [] ∨ st.temporaryReference (st.canon ref) = true
  captured : ∀ ty, (st.tyOf (st.canon ref)).bind σ.referent = some ty →
    ∃ mode, captureTyped σ ty (some mode) s rb.toPlace (.range rb es ks) = true
  there : ∀ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] → t.path ≠ [] →
    (s.root? rb.toPlace.root).isSome = true

/-- A reference a place in use goes through may be used and refers to values of its type,
and where it is given it selects one target, whose input at a join is kept. So does what a
parameter captured where a later act goes to its referent (#2161). A place that is all its
reference refers to, as the target of an assignment is, can be one the source types
nowhere, so that such a reference's type is one of references is asked here (`refers`).
A subrange is taken of the whole of what its base's reference holds (`runs`, #2259). -/
structure ReferencesLive : Prop where
  refers : ∀ {p at_ ref after later st c out}, ThroughCut R src m prior s f fn rd q written p at_ ref after later st c out →
    at_.path = [] → ∀ v, out v → CoversUnder (R.setting src) st c v → ∀ h refTy,
      contentIn (evalAll (R.setting src) v st) (st.canon ref) = some h → st.tyOf (st.canon ref) = some refTy →
        ∃ ty, (R.setting src).referent refTy = some ty
  valid : ∀ {p at_ ref after later st c out}, ThroughCut R src m prior s f fn rd q written p at_ ref after later st c out →
    ∀ v, out v → CoversUnder (R.setting src) st c v → referenceValid st c v ref = true
  typed : ∀ {p at_ ref after later st c out}, ThroughCut R src m prior s f fn rd q written p at_ ref after later st c out →
    ∀ v, out v → CoversUnder (R.setting src) st c v → ∀ h refTy ty,
      contentIn (evalAll (R.setting src) v st) (st.canon ref) = some h → st.tyOf (st.canon ref) = some refTy →
        (R.setting src).referent refTy = some ty → ReferentThere (R.setting src) c.store ty h
  selected : ∀ {p at_ ref after later st c out}, GivenCut R src m prior s f fn rd q written p at_ ref after later st c out →
    ∀ v, out v → CoversUnder (R.setting src) st c v → ∀ h refTy ty,
      contentIn (evalAll (R.setting src) v st) (st.canon ref) = some h → st.tyOf (st.canon ref) = some refTy →
        (R.setting src).referent refTy = some ty →
          SelectedSource (R.setting src) st v c.store ref h ty ∧ TargetKept (R.setting src) st v ref
  runs : ∀ {p at_ ref after later st c out}, ThroughCut R src m prior s f fn rd q written p at_ ref after later st c out →
    at_.path = [] → ∀ v, out v → CoversUnder (R.setting src) st c v → ∀ rb es ks,
      contentIn (evalAll (R.setting src) v st) (st.canon ref) = some (.range rb es ks) →
        RunStands st v c.store ref rb es ks
  passed : ∀ {after later st c out act r path d}, StandCut R src m prior s f rd after later st c out → act ∈ later →
    act.place? = some ⟨.root r, path⟩ → st.formal? r = some d → ∀ v, out v → CoversUnder (R.setting src) st c v →
      ∀ h ty, c.capture d = some h → (st.rootVer r).bind st.tyOf = some ty → ReferentThere (R.setting src) c.store ty h

/-- Below a parameter's referent, the way of its version and the way of its capture lead to
one place (#2191): for the referent a later act goes to (`root`) or a reference in use is
known to refer to the whole of (`known`), for the plain target of a reference (`through`), and for the run or the saved reference another target is measured from
(`address`), but not where the place is a number of selected entries. Each speaks of a value that is there, at the steps `front` a place starts with. -/
structure AddressesAlike : Prop where
  root : ∀ {after later st c out act r front more d}, StandCut R src m prior s f rd after later st c out → act ∈ later →
    act.place? = some ⟨.root r, front ++ more⟩ → st.formal? r = some d → ∀ v, out v → CoversUnder (R.setting src) st c v →
      (∀ y ∈ SPath.subscripts front, OffsetTyped st v y) → ∀ p u, formalPlace (R.setting src) st v c r front = some p →
        ownedAt c.store p = some u → placeUnder (R.setting src) st v r front = some p
  known : ∀ {p at_ ref after later st c out r d},
    ThroughCut R src m prior s f fn rd q written p at_ ref after later st c out →
    at_.root = some r → st.formal? r = some d → ∀ v, out v → CoversUnder (R.setting src) st c v →
      (∀ y ∈ SPath.subscripts at_.path, OffsetTyped st v y) → ∀ p' u,
        formalPlace (R.setting src) st v c r at_.path = some p' → ownedAt c.store p' = some u →
          placeUnder (R.setting src) st v r at_.path = some p'
  through : ∀ {p at_ ref after later st c out front more},
    ThroughCut R src m prior s f fn rd q written p at_ ref after later st c out → at_.path = front ++ more →
    ∀ v, out v → CoversUnder (R.setting src) st c v → ∀ h refTy ty t p u,
      contentIn (evalAll (R.setting src) v st) (st.canon ref) = some h → st.tyOf (st.canon ref) = some refTy →
        (R.setting src).referent refTy = some ty →
          (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll (R.setting src) v st)) = [t] →
            t.capture = .plain → (st.formal? t.root).isSome = true →
              selectedPlace (R.setting src) c.store (contentIndex (evalAll (R.setting src) v st)) ty h
                  (front.canonical st.canon) = some p → ownedAt c.store p = some u →
                leadsAlike (R.setting src) st v c t.root (t.path ++ front) = true
  address : ∀ {p at_ ref after later st c out front more},
    ThroughCut R src m prior s f fn rd q written p at_ ref after later st c out → at_.path = front ++ more →
    ∀ v, out v → CoversUnder (R.setting src) st c v → ∀ h refTy ty t p u,
      contentIn (evalAll (R.setting src) v st) (st.canon ref) = some h → st.tyOf (st.canon ref) = some refTy →
        (R.setting src).referent refTy = some ty →
          (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll (R.setting src) v st)) = [t] →
            t.capture ≠ .plain → (at_.path = [] → ∀ w, ¬ HoldsNumber c.store h w) →
              selectedPlace (R.setting src) c.store (contentIndex (evalAll (R.setting src) v st)) ty h
                  (front.canonical st.canon) = some p → ownedAt c.store p = some u →
                (rangeAddress (R.setting src) st v (st.rangeSource t.root (t.capture.source (st.canon ref)))
                  (t.capture.below ++ front.canonical st.canon)).map Prod.fst = some p

/-- Two references hold one place, or one list of elements. -/
def SamePlaces : Held → Held → Prop
  | .ref p _, .ref p' _ => p = p'
  | .range _ es _, .range _ es' _ => es = es'
  | _, _ => False

/-- Where the acts know the root a reference refers to the whole of (#2193), the reference
holds that root's place, or what the parameter whose referent it is captured (#2191). -/
def KnownRootsHeld : Prop :=
  ∀ {p at_ ref after later st c out r}, ThroughCut R src m prior s f fn rd q written p at_ ref after later st c out →
    at_.root = some r → ∀ v, out v → CoversUnder (R.setting src) st c v → ∀ h refTy ty,
      contentIn (evalAll (R.setting src) v st) (st.canon ref) = some h → st.tyOf (st.canon ref) = some refTy →
        (R.setting src).referent refTy = some ty →
          (st.rootVer r).bind st.tyOf = some ty ∧
            (st.formal? r = none → ∃ p ks, h = .ref p ks ∧ v.place r = some p) ∧
              ∀ d, st.formal? r = some d → ∃ h', c.capture d = some h' ∧ SamePlaces h h'

/-- Each parameter's referent has what the parameter captured at entry (#2195). -/
def CapturesKept : Prop :=
  ∀ {after later st c out}, StandCut R src m prior s f rd after later st c out →
    ∀ v, out v → CoversUnder (R.setting src) st c v → ∀ r d, (st.rootVer r).isSome = true → st.formal? r = some d →
      c.capture d = contentIn (evalAll (R.setting src) v st) d.capture

/-- Where a later act goes to a parameter's referent, the parameter may be used and the
referent's version has a value of its type (#2199). -/
def ParametersHeld : Prop :=
  ∀ {after later st c out act r path}, StandCut R src m prior s f rd after later st c out → act ∈ later →
    act.place? = some ⟨.root r, path⟩ → (st.formal? r).isSome = true → ∀ v, out v → CoversUnder (R.setting src) st c v →
      formalValid st c r = true ∧ VersionTyped st v r

/-- At each cut the version of a parameter's referent has a value of its type, with each
element the parameter captured (#2272, `ReferentVersions.versions_held`). -/
def VersionsHeld : Prop :=
  ∀ {acts st c out}, OnEdge R src m prior s f acts st c out → ∀ v, out v → CoversUnder (R.setting src) st c v →
    ∀ r d, st.formal? r = some d → SliceVersion st v r d

/-- Where a later act goes to a place through a reference, a parameter's referent that the
reference's selected target lies below has a value of its type (#2263). -/
def TargetsTyped : Prop :=
  ∀ {p at_ ref after later st c out}, ThroughCut R src m prior s f fn rd q written p at_ ref after later st c out →
    (∃ act ∈ later, ∃ path, act.place? = some ⟨.through ref, path⟩) →
      ∀ v, out v → CoversUnder (R.setting src) st c v → ∀ t,
        (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll (R.setting src) v st)) = [t] →
          (st.formal? t.root).isSome = true → VersionTyped st v t.root

/-- Where a reference is given, what it refers to lies within the places its selected target
names, unless that names the one place itself or the place is a number of selected entries
(#2256). -/
def TargetsWithin : Prop :=
  ∀ {p at_ ref after later st c out}, GivenCut R src m prior s f fn rd q written p at_ ref after later st c out →
    ∀ v, out v → CoversUnder (R.setting src) st c v → ∀ h t,
      contentIn (evalAll (R.setting src) v st) (st.canon ref) = some h →
        (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll (R.setting src) v st)) = [t] →
          t.capture ≠ .plain → (at_.path = [] → ∀ w, ¬ HoldsNumber c.store h w) →
            heldWithin (R.setting src) st v t (t.capture.source (st.canon ref)) = true

/-- Where a reference to a number of selected entries is given and no step follows it, its
target is of one of two kinds (#2259). It names the storage the number is in, as the target
of a parameter that was passed the number does. Or it is marked as one that may name such a
number, and the version of its root gives the same number that the reference holds
(`NumberAt`); the acts then know no root of the reference. -/
def TargetsNumbers : Prop :=
  ∀ {p at_ ref after later st c out}, GivenCut R src m prior s f fn rd q written p at_ ref after later st c out →
    at_.path = [] → ∀ v, out v → CoversUnder (R.setting src) st c v → ∀ h w t,
      contentIn (evalAll (R.setting src) v st) (st.canon ref) = some h → HoldsNumber c.store h w →
        (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll (R.setting src) v st)) = [t] →
          t.capture ≠ .plain →
            (heldWithin (R.setting src) st v t (t.capture.source (st.canon ref)) = true ∧
              (rangeAddress (R.setting src) st v (st.rangeSource t.root (t.capture.source (st.canon ref)))
                t.capture.below).map Prod.fst = some w.place) ∨
            (at_.root = none ∧ t.writable = false ∧
              (t.capture.isRun = false → t.capture.isSaved = false → t.projection = st.projectionOf t.root) ∧
                ∃ ver, NumberAt st v c.store ref t [] ver w)

/-- The target of an actual range at the producing cut (#2161). -/
def RunTargets : Prop :=
  ∀ {p at_ ref after later st c out}, MadeCut R src m prior s f fn rd q written p at_ ref after later st c out →
    ∀ v, out v → CoversUnder (R.setting src) st c v → ∀ rb es ks,
      contentIn (evalAll (R.setting src) v st) (st.canon ref) = some (.range rb es ks) →
        ∃ t ∈ st.targetsOf st.nodes.length ref, t.capture.isRun = true

/-- The acts that form a run of storage name what the run is taken of and the run made, after
its base and its endpoints (#2272). Of a run that a reference holds this is proved
(`RunActsOf.of_run`), of a place reached with no reference (`RunActsOf.of_root`), and of one
that a reference leads to where the acts know it below a root, an ordinary one
(`RunActsOf.of_known`) or a parameter's referent (`RunActsOf.of_formal`). -/
def RunsNamed : Prop :=
  ∀ {name fuel run e bs at1 ls lo us hi ty made form later st b c0 c held out0 out above h z u},
    RunActsOf rd name fuel run e bs at1 ls lo us hi ty made form → borrowedRun e = some run →
    (q, written e) ∈ typedExprs fn → RowOrigin R src f fn rd q written e → e.prod = "expr" →
    OnEdge R src m prior s f (bs ++ ((ls ++ us) ++ (form ++ later))) st b held →
    NamesPlaced rd.names f.readAct st b held → ActsTaken (R.setting src) st bs b c0 held out0 →
    (above = run.base.kids.drop 1 ∨ above = reachedSteps (run.base.kids.drop 1)) →
    (∀ v, out0 v → CoversUnder (R.setting src) (st.applyAll bs) c0 v →
      BaseSays (R.params src) (R.source src) f.readAct at1 above (st.applyAll bs) c0 v h) →
    (∃ recorded, InRow R src m prior s f recorded ((ls ++ us) ++ (form ++ later)) (st.applyAll bs) c0 out0) →
    ActsTaken (R.setting src) (st.applyAll bs) (ls ++ us) c0 c out0 out →
    (∃ recorded, InRow R src m prior s f recorded (form ++ later) ((st.applyAll bs).applyAll (ls ++ us)) c out) →
    EndsStand rd run lo hi z u ((st.applyAll bs).applyAll (ls ++ us)) c out →
    (∃ v, out v ∧ CoversUnder (R.setting src) ((st.applyAll bs).applyAll (ls ++ us)) c v) →
    (∀ rb es ks, h ≠ .range rb es ks) → at1.through ≠ none →
    ¬ (made.parent = none ∧ ∃ r, at1.root = some r) →
    NamedOf ((st.applyAll bs).applyAll (ls ++ us)) form lo hi c out h ∧
      ∀ r, z.toNat ≤ u.toNat → RunMade ((R.params src).subscript (R.source src) run.step) c.store z u h r →
        RunFormed ((st.applyAll bs).applyAll (ls ++ us)) form name r c out

/-- A reference whose length the row's next act reads may be used (#2161). -/
def LengthsValid : Prop :=
  ∀ {recorded name ref later st c out}, InRow R src m prior s f recorded (.lengthOf name ref :: later) st c out →
    ∀ v, out v → CoversUnder (R.setting src) st c v → ∀ rb es ks,
      contentIn (evalAll (R.setting src) v st) (st.canon ref) = some (.range rb es ks) → referenceValid st c v ref = true

/-- The elements of a run whose length is read are no more than a length counts, as those of
each run a store holds are at a machine reached (`RangesCounted`). -/
def LengthsCounted : Prop :=
  ∀ {recorded name ref later st c out}, InRow R src m prior s f recorded (.lengthOf name ref :: later) st c out →
    ∀ v, out v → CoversUnder (R.setting src) st c v → ∀ rb es ks,
      contentIn (evalAll (R.setting src) v st) (st.canon ref) = some (.range rb es ks) → (Held.range rb es ks).counted

/-- Where the length of what a reference to selected entries of a map refers to is read, the
map stores the number of those entries (#2259). -/
def EntriesCounted : Prop :=
  ∀ {recorded name ref later st c out}, InRow R src m prior s f recorded (.lengthOf name ref :: later) st c out →
    ∀ v, out v → CoversUnder (R.setting src) st c v → ∀ p es ks,
      contentIn (evalAll (R.setting src) v st) (st.canon ref) = some (.range ⟨p, true⟩ es ks) →
        ∀ u, c.store.get? (p.below [Layout.lengths, es.length]) = some u → u = .owned (.int 64 false (Int.ofNat es.length))

/-- A binding of its own whose constant measure is read has not been moved from [OWN-17].
The row reads no place for such a measure, so no access of the row says it. -/
def MeasuredRootsHeld : Prop :=
  ∀ {p b z at_ later st c out r}, measured? (R.params src) (R.source src) p = some (b, .constant z) →
    (q, written (placeExpr p)) ∈ typedExprs fn → FoundCut R src m prior s f fn rd q written b at_ later st c out →
    at_.through = none → at_.root = some r → at_.InUse st later →
    ∀ v, out v → CoversUnder (R.setting src) st c v → ∃ w, ownedAt c.store (Place.binding f.readAct r) = some w

/-- A binding of its own whose storage a run is formed of has not been moved from [OWN-17].
The row reads no place where the storage is an array, whose slots are its offsets, so no
access of the row says it (#2259). -/
def DividedRootsHeld : Prop :=
  ∀ {recorded name len root path ty mode lo hi e later st c out},
    InRow R src m prior s f recorded (.formRange name len root path ty (.interval mode lo hi none) e :: later) st c out →
      st.formal? root = none → ∀ v, out v → CoversUnder (R.setting src) st c v →
        ∃ p w, v.place root = some p ∧ ownedAt c.store p = some w

/-- Only the unique target at this valuation needs the property. -/
def SelectedAt {σ : StateSetting} (T : State σ) (w : SValuation) (source : String)
    (P : RefTarget → Prop) : Prop :=
  ∀ t, (T.targetsOf T.nodes.length source).filter (RefTarget.selected w (evalAll σ w T)) = [t] → P t

/-- For a run the part check types the offset and suffix directly.
A plain or element target extends an existing path. Its projection must
agree with the root and the suffix must start at the source type. -/
def PartSourceFits {σ : StateSetting} (S : State σ) (source : String) (path : SPath)
    (result : σ.Ty) (t : RefTarget) : Prop :=
  t.capture.isRun = true ∨
    t.projection = S.projectionOf t.root ∧
    ∀ base ty, (S.tyOf (S.canon source)).bind σ.referent = some base →
      σ.referent result = some ty → pathTy σ base path = some ty

/-- Classify the producer independently of whether its own parent
has a holder. Each divided operand is checked at the shorter prefix. -/
def RunPartSource {σ : StateSetting} (S : State σ) (act : Act σ) (w : SValuation) : Prop :=
  ∃ name parent path result, act = .refPart name parent path result ∧
    HeldReferences.PartOrdinary S parent path ∧
    SelectedAt (S.perform act) w parent (PartSourceFits S parent path result)

def IntervalSourceAct {σ : StateSetting} (act : Act σ) (name : String) : Prop :=
  ∃ len root path result mode lo hi parent e,
    act = .formRange name len root path result (.interval mode lo hi parent) e

def SliceSourceAct {σ : StateSetting} (act : Act σ) (name : String) : Prop :=
  ∃ len ref mode lo hi tr e, act = .slice name len ref mode lo hi tr e

/-- The range case of a slice needs a target witnessing its type.
This fact follows from the base cut independently of any holder. -/
def SliceRuns {σ : StateSetting} (st : State σ) (a : ArrivalAt σ)
    (inputs : SValuation → Prop) (ref : String) : Prop :=
  ∀ v, inputs v → CoversUnder σ st a v → ∀ b es ks,
    contentIn (evalAll σ v st) (st.canon ref) = some (.range b es ks) →
      ∃ t ∈ st.targetsOf st.nodes.length ref, t.capture.isRun = true

/-- Match the canonical operand to an actual covered producer, retaining
the arrival at its input for the next step back. -/
def ParentProducer {σ : StateSetting} (S : State σ) (init : List (Act σ))
    (a c : ArrivalAt σ) (inputs : SValuation → Prop) (ref : String)
    (pre : List (Act σ)) (producer : Act σ) (name : String) (b : ArrivalAt σ) (v : SValuation) : Prop :=
  ∃ since mid, init = pre ++ producer :: since ∧ mainName producer = some name ∧
    ((S.applyAll pre).perform producer).canon name = (S.applyAll init).canon ref ∧
    ActsTaken σ S pre a b inputs mid ∧ FromAct (S.applyAll pre) producer b c mid v ∧
    CoversUnder σ ((S.applyAll pre).perform producer) c v ∧
    ((S.applyAll pre).perform producer).holdersOf name = [] ∧
    ∀ root rest, S.formal? root = none → init ≠ .read ref root [] :: rest

/-- Only an unsupported producer, a missing source name, or a pending
source of an earlier division needs an external path argument. -/
inductive PendingParent {σ : StateSetting} (S : State σ) :
    List (Act σ) → ArrivalAt σ → ArrivalAt σ → (SValuation → Prop) → String → Prop where
  | unsupported {init a c inputs ref pre act name b v}
      (atCut : ParentProducer S init a c inputs ref pre act name b v)
      (interval : ¬ IntervalSourceAct act name) (slice : ¬ SliceSourceAct act name)
      (part : ¬ RunPartSource (S.applyAll pre) act v) : PendingParent S init a c inputs ref
  | missing {init a c inputs ref pre act name b v source}
      (atCut : ParentProducer S init a c inputs ref pre act name b v)
      (parent : source ∈ act.divides) (empty : (S.applyAll pre).holdersOf source = [])
      (absent : ¬ ActsMake pre source) : PendingParent S init a c inputs ref
  | earlier {init a c inputs ref pre act name b v source}
      (atCut : ParentProducer S init a c inputs ref pre act name b v)
      (parent : source ∈ act.divides) (empty : (S.applyAll pre).holdersOf source = [])
      (pending : PendingParent S pre a b inputs source) : PendingParent S init a c inputs ref

/-- A division of the reference read at the start cannot need an
unheld producer. This includes aliases of an earlier value. -/
theorem read_resolved {σ : StateSetting} {S : State σ} {init : List (Act σ)}
    {a c : ArrivalAt σ} {inputs : SValuation → Prop} {ref root : String} {rest : List (Act σ)}
    (plain : S.formal? root = none) (first : init = .read ref root [] :: rest) :
    ¬ PendingParent S init a c inputs ref := by
  intro pending
  cases pending with
  | unsupported atCut _ _ _ | missing atCut _ _ _ | earlier atCut _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, notRead⟩ := atCut
    exact notRead root rest plain first

/-- As for a root interval, a temporary source can be traced locally
when every matching producer has a path proof. -/
def BoundSlice {σ : StateSetting} (S : State σ) (init : List (Act σ))
    (a c : ArrivalAt σ) (inputs : SValuation → Prop) (act : Act σ) : Prop :=
  ∃ name len ref mode lo hi tr e,
    act = .slice name len ref mode lo hi tr e ∧
    ((S.applyAll init).holdersOf ref ≠ [] ∨ ¬ PendingParent S init a c inputs ref)

/-- The last act before division projected the storage from a reference.
A temporary source is traced in the strictly shorter prefix before
the projection. This quiet act leaves the arrival unchanged. -/
def ProjectedSlice {σ : StateSetting} (S : State σ) (init : List (Act σ))
    (a c : ArrivalAt σ) (inputs : SValuation → Prop) (act : Act σ) (w : SValuation) : Prop :=
  ∃ pre parent source path partTy len result mode lo hi resultTy e,
    init = pre ++ [Act.refPart parent source path partTy] ∧
    act = .slice result len parent mode lo hi resultTy e ∧
    ((S.applyAll pre).holdersOf source ≠ [] ∨
      ¬ PendingParent S pre a c inputs source) ∧
    HeldReferences.PartOrdinary (S.applyAll pre) source path ∧
    SelectedAt ((S.applyAll init).perform act) w source (PartSourceFits (S.applyAll pre) source path partTy)

/-- At production only, the version of the selected root and a typed path
from one of its spots to each element. GivenCut carries the actual row.
Bound intervals and slices are proved in the caller. #2272 supplies the remaining
run sources and #2259 the other sources. -/
def SpotStarts : Prop :=
  ∀ {p at_ ref after later st c out}, GivenCut R src m prior s f fn rd q written p at_ ref after later st c out →
    ∀ v, out v → CoversUnder (R.setting src) st c v →
    (∃ name fuel init act rest ops st0 b held a inputs,
      placeActs rd name fuel p = some ((init ++ [act]) ++ rest, at_) ∧
      mainName act = some ref ∧ EmptiesAll rd.names ops ∧ rest ++ ops = after ∧ ¬ IntervalSourceAct act ref ∧
      ¬ BoundSlice st0 init b a held act ∧
      ¬ ProjectedSlice st0 init b a held act v ∧
      ActsTaken (R.setting src) st0 init b a held inputs ∧
      OnEdge R src m prior s f (act :: (after ++ later)) (st0.applyAll init) a inputs ∧
      ActsTaken (R.setting src) (st0.applyAll init) [act] a c inputs out ∧
      st = (st0.applyAll init).perform act) →
    ∀ h tr ty,
    contentIn (evalAll (R.setting src) v st) (st.canon ref) = some h →
    st.tyOf (st.canon ref) = some tr → (R.setting src).referent tr = some ty →
    (at_.path = [] → ∀ w, ¬ NumberRef (R.setting src) st v c.store ref w) →
    ∀ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll (R.setting src) v st)) = [t] →
    ∀ x ∈ h.typedPlaces ty, ∃ ver base, st.rootVer t.root = some ver ∧ st.tyOf ver = some base ∧
      ∃ u ∈ rootSpots (R.setting src) st v c t.root, LedFrom (R.setting src) c.store u.1 u.2 x.1 x.2

/-- #2259 keeps an anchor for the path. Its holder can change. The new
anchor need only lead to the old one, never all the way to the element. -/
def SpotLinks : Prop :=
  ∀ {p at_ ref between after later S a mid c out},
    GivenCut R src m prior s f fn rd q written p at_ ref (between ++ after) later S a mid →
    ThroughCut R src m prior s f fn rd q written p at_ ref after later (S.applyAll between) c out →
    ActsTaken (R.setting src) S between a c mid out →
    ∀ v w, mid v → CoversUnder (R.setting src) S a v → out w →
    CoversUnder (R.setting src) (S.applyAll between) c w →
    AfterTaken f.readAct S (S.applyAll between) a.store c.store v w →
    (S.applyAll between).holdersOf ref = [] →
    ∀ h tr ty, contentIn (evalAll (R.setting src) v S) (S.canon ref) = some h →
    S.tyOf (S.canon ref) = some tr → (R.setting src).referent tr = some ty →
    ∀ t, (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll (R.setting src) v S)) = [t] →
    ∀ ver base, S.rootVer t.root = some ver → S.tyOf ver = some base →
    ∀ x ∈ h.typedPlaces ty, (ownedAt c.store x.1).isSome = true →
    ∀ u ∈ rootSpots (R.setting src) S v a t.root, LedFrom (R.setting src) a.store u.1 u.2 x.1 x.2 →
    ∃ y ∈ rootSpots (R.setting src) (S.applyAll between) w c t.root,
      LedFrom (R.setting src) c.store y.1 y.2 u.1 u.2

/-- The premises about references that places in use go through, one for each owner. -/
structure ThroughPremises : Prop where
  starts : SpotStarts R src m prior s f fn rd q written
  links : SpotLinks R src m prior s f fn rd q written
  live : ReferencesLive R src m prior s f fn rd q written
  alike : AddressesAlike R src m prior s f fn rd q written
  known : KnownRootsHeld R src m prior s f fn rd q written
  captures : CapturesKept R src m prior s f rd
  parameters : ParametersHeld R src m prior s f rd
  targets : TargetsTyped R src m prior s f fn rd q written
  within : TargetsWithin R src m prior s f fn rd q written
  numbers : TargetsNumbers R src m prior s f fn rd q written

/-- The premises of the step for places. Each field is one owner's, or a law of the source's
cells. -/
structure PlacesPremises : Prop where
  settles : PayloadsSettled R src f rd
  through : ThroughPremises R src m prior s f fn rd q written
  held : RunTargets R src m prior s f fn rd q written
  descriptors : ∀ {env start} {received : EntryStart.Formed start} {Q E} {K : Walking (R.setting src) Q f.readAct E},
    OperandPremises env start received m prior s f K fn rd q written →
    ∀ {n}, AtomsTo K fn rd q written n → DescriptorCuts K fn rd q written (n+1)
  versions : VersionsHeld R src m prior s f
  runs : RunsNamed R src m prior s f fn rd q written
  valid : LengthsValid R src m prior s f
  entries : EntriesCounted R src m prior s f
  there : MeasuredRootsHeld R src m prior s f fn rd q written
  divided : DividedRootsHeld R src m prior s f

end Premises

section Given

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree} {p : Tree} {at_ : PlaceAt} {ref : String} {after later : List (Act (R.setting src))}
  {st : State (R.setting src)} {c : ArrivalAt (R.setting src)} {out : SValuation → Prop}

/-- The operand may no longer have a live holder. Its canonical node
and the complete list of alternatives still come from the producing cut. -/
theorem RunTargets.carried (targets : RunTargets R src m prior s f fn rd q written)
    (cut : MadeCut R src m prior s f fn rd q written p at_ ref after later st c out)
    {T : State (R.setting src)} {v w : SValuation} (holds : out v)
    (covers : CoversUnder (R.setting src) st c v) (kept : Carried st T v w)
    (known : Known st ref) (has_ : st.has (st.canon ref) = true)
    {rb : RunBase} {es ks : List Place}
    (value : contentIn (evalAll (R.setting src) w T) (T.canon ref) = some (.range rb es ks)) :
    ∃ t ∈ T.targetsOf T.nodes.length ref, t.capture.isRun = true := by
  rw [kept.names ref known, kept.content has_] at value
  rw [targets_carried kept known has_]
  exact targets cut v holds covers rb es ks value

/-- Apply #2161 before the endpoint operands, even when only the
content at the slice is available. The cut supplies the name's type
independently of the later valuation. -/
theorem RunTargets.after_operands (targets : RunTargets R src m prior s f fn rd q written)
    (given : OperandPremises env start received m prior s f K fn rd q written)
    (cut : MadeCut R src m prior s f fn rd q written p at_ ref [] (after ++ later) st c out)
    {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    (taken : ActsTaken (R.setting src) st after c a out inputs) (empty : EmptiesAll rd.names after) :
    ∀ v, inputs v → CoversUnder (R.setting src) (st.applyAll after) a v → ∀ rb es ks,
      contentIn (evalAll (R.setting src) v (st.applyAll after)) ((st.applyAll after).canon ref) =
        some (.range rb es ks) →
      ∃ t ∈ (st.applyAll after).targetsOf (st.applyAll after).nodes.length ref, t.capture.isRun = true := by
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨name, fuel, done, S, b, held, found, makes, edge, placed, first, rfl⟩ := cut.acts
  have quiet : Formed.Rootless done := fun x mem =>
    Formed.place_rootless found x (List.mem_append_left _ mem)
  obtain ⟨wf, formed⟩ := edge.formed prem.accepts prem.reads prem.laws
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  obtain ⟨_, typed⟩ := made_typed prem.laws wf formed.1 quiet makes
  have here : OnEdge R src m prior s f (after ++ later) (S.applyAll done) c out :=
    onEdge_after edge first
  have final := (placed.after first quiet).after taken (fun x mem => (empty x mem).1)
  intro v holds covers rb es ks value
  obtain ⟨_, _, _, _, _, u, hu, cu, _, kept⟩ := operands_after given here taken empty final holds covers
  exact targets.carried cut hu cu kept.carried (ActsMake.known prem.laws wf formed.1 makes)
    (has_of_tyOf typed) value

/-- No act up to a cut binds a root: each is of the place or of an operand after it. -/
theorem cut_rootless {name : String} {fuel : Nat} {made rest ops between : List (Act (R.setting src))}
    (found : placeActs rd name fuel p = some (made ++ rest, at_)) (empties : EmptiesAll rd.names ops)
    (same : rest ++ ops = between ++ after) : Formed.Rootless (made ++ between) := by
  intro x mem
  rcases List.mem_append.1 mem with left | right
  · exact Formed.place_rootless found x (List.mem_append_left _ left)
  · have inside : x ∈ rest ++ ops := by
      rw [same]
      exact List.mem_append_left _ right
    rcases List.mem_append.1 inside with left | right
    · exact Formed.place_rootless found x (List.mem_append_right _ left)
    · exact (empties x right).1

/-- The names in scope are placed at each cut of a place's acts. -/
theorem ThroughCut.placed (cut : ThroughCut R src m prior s f fn rd q written p at_ ref after later st c out) :
    NamesPlaced rd.names f.readAct st c out := by
  obtain ⟨name, fuel, made, between, rest, ops, st0, b, held, found, _, empties, same, _, placed, taken, rfl⟩ := cut.acts
  exact placed.after taken (cut_rootless found empties same)

/-- The reference has a type there. -/
theorem ThroughCut.typed (given : OperandPremises env start received m prior s f K fn rd q written)
    (cut : ThroughCut R src m prior s f fn rd q written p at_ ref after later st c out) :
    ∃ ty, st.tyOf (st.canon ref) = some ty := by
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨name, fuel, made, between, rest, ops, st0, b, held, found, makes, empties, same, edge, _, _, rfl⟩ := cut.acts
  obtain ⟨wf, formed⟩ := edge.formed prem.accepts prem.reads prem.laws
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  exact made_typed prem.laws wf formed.1 (cut_rootless found empties same) makes.left

/-- The cut where the reference was given, and the acts of operands from it. -/
theorem ThroughCut.given (cut : ThroughCut R src m prior s f fn rd q written p at_ ref after later st c out) :
    ∃ between st1 c1 mid, GivenCut R src m prior s f fn rd q written p at_ ref (between ++ after) later st1 c1 mid ∧
      st = st1.applyAll between ∧ ActsTaken (R.setting src) st1 between c1 c mid out := by
  obtain ⟨name, fuel, made, since, rest, ops, st0, b, held, found, ⟨act, mem, main⟩, empties, same, edge, placed, taken,
    rfl⟩ := cut.acts
  obtain ⟨init, tail, rfl⟩ := List.append_of_mem mem
  have front : init ++ act :: tail = (init ++ [act]) ++ tail := by simp
  have whole : (init ++ act :: tail) ++ since = (init ++ [act]) ++ (tail ++ since) := by simp
  rw [whole] at edge taken
  rw [front, List.append_assoc] at found
  obtain ⟨c1, mid, first, second⟩ := taken_split (init ++ [act]) taken
  have left : (tail ++ rest) ++ ops = (tail ++ since) ++ after := by
    rw [List.append_assoc, same, List.append_assoc]
  have edge' : OnEdge R src m prior s f ((init ++ [act]) ++ (((tail ++ since) ++ after) ++ later)) st0 b held := by
    simpa only [List.append_assoc] using edge
  have leads : (st0.applyAll (init ++ [act])).applyAll ((tail ++ since) ++ after) =
      (st0.applyAll ((init ++ act :: tail) ++ since)).applyAll after := by
    rw [State.applyAll_append, ← State.applyAll_append _ (init ++ [act]), ← whole]
  refine ⟨tail ++ since, st0.applyAll (init ++ [act]), c1, mid, ⟨⟨cut.is, cut.walked, cut.through, ⟨name, fuel,
    init ++ [act], [], tail ++ rest, ops, st0, b, held, found, ⟨act, List.mem_append_right _ (List.mem_singleton_self _), main⟩,
    empties, left, by rw [List.append_nil]; exact edge', placed, by rw [List.append_nil]; exact first,
    by rw [List.append_nil]⟩, ?_, ⟨onEdge_after edge' first, fun x inside => ?_, ?_⟩⟩,
      ⟨name, fuel, init, act, tail ++ rest, ops, found, main, empties, left, st0, b, held, edge', placed, first, rfl⟩⟩,
      ?_, second⟩
  · rw [leads]
    exact cut.use
  · rw [← left] at inside
    rcases List.mem_append.1 inside with own | other
    · exact (operands_empty rd fuel).place _ _ _ found x (List.mem_append_right _ own)
    · exact empties x other
  · obtain ⟨c', out', recorded, more, row⟩ := cut.stands.row
    refine ⟨c', out', recorded, second.append ?_, by rw [leads]; exact row⟩
    rw [← State.applyAll_append, ← whole]
    exact more
  · rw [whole, State.applyAll_append]

/-- Split the actual generating prefix at its final act. The batch and
the output agreement come from the same execution, including when the
row records extra knowledge of the result. -/
theorem GivenCut.producer (given : OperandPremises env start received m prior s f K fn rd q written)
    (cut : GivenCut R src m prior s f fn rd q written p at_ ref after later st c out)
    {w : SValuation} (holds : out w) :
    ∃ name fuel init act rest ops st0 b held a inputs,
      placeActs rd name fuel p = some ((init ++ [act]) ++ rest, at_) ∧ mainName act = some ref ∧
      EmptiesAll rd.names ops ∧ rest ++ ops = after ∧
      OnEdge R src m prior s f ((init ++ [act]) ++ (after ++ later)) st0 b held ∧
      NamesPlaced rd.names f.readAct st0 b held ∧
      ActsTaken (R.setting src) st0 init b a held inputs ∧
      OnEdge R src m prior s f (act :: (after ++ later)) (st0.applyAll init) a inputs ∧
      (st0.applyAll init).WellFormed = true ∧ act.formedIn (st0.applyAll init) = true ∧
      ActsTaken (R.setting src) (st0.applyAll init) [act] a c inputs out ∧
      FromAct (st0.applyAll init) act a c inputs w ∧ st = (st0.applyAll init).perform act := by
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨name, fuel, init, act, rest, ops, found, main, empties, left, st0, b, held, edge, placed, taken, same⟩ :=
    cut.last
  obtain ⟨a, inputs, before, last⟩ := taken_split init taken
  have full := edge
  rw [List.append_assoc] at edge
  have here := onEdge_after edge before
  obtain ⟨wf, formed⟩ := here.formed prem.accepts prem.reads prem.laws
  change (st0.applyAll init).actsFormed (act :: (after ++ later)) = true at formed
  rw [State.actsFormed, Bool.and_eq_true] at formed
  rw [State.applyAll_append] at same
  exact ⟨name, fuel, init, act, rest, ops, st0, b, held, a, inputs, found, main, empties, left, full, placed, before, here,
    wf, formed.1, last, from_one last w holds, same⟩

/-- A cut where a place was found is one where the reference it goes through has been given. -/
theorem FoundCut.through (cut : FoundCut R src m prior s f fn rd q written p at_ later st c out)
    (goes : at_.through = some ref) (use : at_.InUse st later) :
    ThroughCut R src m prior s f fn rd q written p at_ ref [] later st c out := by
  obtain ⟨name, fuel, acts, st0, b, held, found, edge, placed, taken, rfl⟩ := cut.acts
  obtain ⟨recorded, row⟩ := cut.row
  exact ⟨cut.is, cut.walked, goes, ⟨name, fuel, acts, [], [], [], st0, b, held, by rw [List.append_nil]; exact found,
    (place_made found).2 _ goes, EmptiesAll.nil, rfl, by rw [List.append_nil]; exact edge, placed,
    by rw [List.append_nil]; exact taken, by rw [List.append_nil]⟩, use,
    ⟨onEdge_after edge taken, fun _ mem => (by cases mem), c, out, recorded, .nil _ _ _, row⟩⟩

/-- Where no step follows the reference, the cut where a place was found is the one right
after the act that gives it. -/
theorem FoundCut.whole (cut : FoundCut R src m prior s f fn rd q written p at_ later st c out)
    (goes : at_.through = some ref) (use : at_.InUse st later) (empty : at_.path = []) :
    GivenCut R src m prior s f fn rd q written p at_ ref [] later st c out := by
  refine ⟨cut.through goes use, ?_⟩
  obtain ⟨name, fuel, acts, st0, b, held, found, edge, placed, taken, same⟩ := cut.acts
  obtain ⟨init, last, rfl, main⟩ := place_last found empty goes
  exact ⟨name, fuel, init, last, [], [], by rw [List.append_nil]; exact found, main, EmptiesAll.nil, rfl,
    st0, b, held, edge, placed, taken, same⟩

end Given

end DescribeProof
end Kernel
