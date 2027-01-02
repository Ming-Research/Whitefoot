module

public import Whitefoot.RowActsStatements.Common
public import Whitefoot.DescribeStatements.References

@[expose] public section


namespace Kernel

/-! ## Writes (#2010) -/

/-- What a write of the function's own has beside its place and its content. A
write at a root is of a binding of the function's own, and the parameters'
referents are written through references alone. A consumption takes a whole
binding: a part is moved by a write of what is left. A write through a
reference leaves a value, and the reference is valid and resolves in the store
[REF-2], which is what the walk that found the place says of it
(`PlaceAt.Is`). A value written, or given to a new binding, is one of its
type (`ValueTyped`), as its evaluation says. -/
def WriteStands {σ : StateSetting} (st : State σ) (v : SValuation) (a : ArrivalAt σ) : Act σ → Prop
  | .write root path w _ =>
    referentBinding root = none ∧ (w = .consumed → path = []) ∧ ∀ x, w = .value x → ValueTyped st v x
  | .through ref _ w _ =>
    w ≠ .consumed ∧ referenceValid st a v ref = true ∧ TemporaryResolves σ st v a ref ∧
      ∀ x, w = .value x → ValueTyped st v x
  | .declare _ _ x _ => ValueTyped st v x
  | _ => True

/-- Whether an act is a write of the function's own, at a place or through a
reference. -/
def Act.writes {σ : StateSetting} : Act σ → Bool
  | .write .. | .through .. => true
  | _ => false

/-- Whether an act changes the store and says what it leaves there: a write of
a value, a consumption, or a binding's coming to exist. An effect stands for
whatever a call leaves [EFF-1], and no act of the function's own is one. -/
def Act.changesStore {σ : StateSetting} : Act σ → Bool
  | .write _ _ w _ | .through _ _ w _ => decide (w ≠ .effect)
  | .declare .. => true
  | _ => false

/-- Where the versions of the reference parameters' referents follow the store
before an act on an edge of the frame's point, they follow it after the act,
whichever arrival it is taken into. An expression writes too, as an exchange
of two places and a move do, so this is of every act and not of a statement's
own write alone. -/
def FollowsAfter (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) (act : Act (R.setting src)) : Prop :=
  ∀ st a held, OnEdge R src m prior s f [act] st a held →
    ∀ a1 out, ActsTaken (R.setting src) st [act] a a1 held out →
      (∀ v, held v → CoversUnder (R.setting src) st a v → versionsFollow (R.setting src) st v a = true) →
      ∀ v, out v → CoversUnder (R.setting src) (st.perform act) a1 v →
        versionsFollow (R.setting src) (st.perform act) v a1 = true

/-- The records of a change of the store that leaves `h` at the place `p`: of a
write, or of a consumption where it leaves nothing. -/
def changeRecords (p : Place) : Option Held → List RowEvent
  | some v => RowEvent.ofWrite { kind := .write, place := p } p v
  | none => [.access { kind := .consume, place := p } none]

/-- The row `start`, executed from the store `initial`, makes the change of the
store that leaves `h` at the place `p` next after the records `acc`, and leaves
the store `t`. Or it completed with the store `t`, and its strand owes the
consumption at `p` next (`RowReleases`). The row's access is of the act's kind:
a row that writes a place again where the act that consumed it is still to come
does not make that act. -/
def RowMakes {P : Type} (r : StrandReach) (start : Row P) (initial : Store) (acc : List RowEvent) (p : Place)
    (h : Option Held) (t : Store) : Prop :=
  (∃ row s x next, RowPrefix r start initial row s acc ∧ RowAdvance r row s x (changeRecords p h) next t) ∨
  RowReleases r start initial acc p ∧ h = none ∧ ∃ events c, execRow r start initial [] = .ok t events c

/-- Each reference the store `t` holds at a root of the state, `s` holds
there. -/
def KeepsReferences {σ : StateSetting} (st : State σ) (act : ActId) (s t : Store) : Prop :=
  ∀ r ∈ st.roots, ∀ h : Held, t.root? (.binding act r.1) = some h → h.targets.isNone = false →
    s.root? (.binding act r.1) = some h

/-- The places a root's version stands for, each with its type: the root's own, or
where the root is a parameter's referent those the parameter's reference selects. -/
def rootPlaces {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (root : String) : List (Place × σ.Ty) :=
  match (st.rootVer root).bind st.tyOf with
  | none => []
  | some ty =>
    match st.formal? root with
    | none => ((a.place root).map fun p => (p, ty)).toList
    | some d => ((a.capture d).map (Held.typedPlaces ty)).getD []

/-- The information about a reference and its enclosing storage used
to type a write. It can come from a row or from a returned call. -/
def TargetStorage {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (v : SValuation)
    (ref root : String) : Prop :=
  ∀ h rty, contentIn (evalAll σ v st) (st.canon ref) = some h →
    (st.tyOf (st.canon ref)).bind σ.referent = some rty →
    ReferentThere σ a.store rty h ∧
    (∀ x ∈ h.typedPlaces rty, ∃ u ∈ rootPlaces st a root, ∃ q, x.1 = u.1.below q ∧
      TypeLeads σ (tagsAt a.store u.1) u.2 q x.2) ∧
    ∀ d c ty, st.formal? root = some d → a.capture d = some c → (st.rootVer root).bind st.tyOf = some ty →
      ReferentThere σ a.store ty c

namespace ExchangeOrigin

variable {σ : StateSetting}

/-- A right place must still resolve to the captured physical location.
In particular, any temporary must still resolve in the current store.
This check by itself never grants permission for a write. -/
structure Destination (st : State σ) (a : ArrivalAt σ) (v : SValuation)
    (ref : String) (path : SPath) (q : Place) : Prop where
  address : ∃ t, (st.targetsOf st.nodes.length ref).filter
    (RefTarget.selected v (evalAll σ v st)) = [t] ∧ throughPlace σ st v a.store ref t path = some q
  resolves : WriteResolves σ st v a ref

/-- What the second write needs of the store between the writes: the target it selects there,
the storage of that target, and that the reference is valid there or that the arrival saved it
from before the first write ended it. A captured address alone gives none of these. -/
structure Resolved (st : State σ) (a : ArrivalAt σ) (v : SValuation)
    (ref : String) (path : SPath) (q : Place) : Prop where
  destination : Destination st a v ref path q
  storage : ∀ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] →
    TargetStorage st a v ref t.root
  stands : referenceValid st a v ref = true ∨ SavedTarget st a v ref

end ExchangeOrigin

/-- The second write of an exchange is taken from the arrival between the writes, by the
record of the reads and the first write (`ExchangeOrigin.Pending`), into the store with its
change and every root's place as before it. -/
def FinishWrites (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f strand, Ready m s f → m.strand? s = some strand →
    ∀ (site : ExchangeOrigin.Site (R.setting src)) a held (_ : ExchangeOrigin.Pending site a held) acc,
    InRow R src m prior s f acc [site.last] site.written a held → site.last.WritesTyped site.written →
    (∀ v, held v → CoversUnder (R.setting src) site.written a v →
      ((site.written.tyOf (site.written.canon site.ref)).bind (R.setting src).referent).bind
      (pathTy (R.setting src) · site.right.path) = some site.ty) →
    (∀ v, held v → CoversUnder (R.setting src) site.written a v →
      ExchangeOrigin.Resolved site.written a v site.ref site.right.path site.q) →
    (∀ v, held v → CoversUnder (R.setting src) site.written a v →
      contentIn (evalAll (R.setting src) v site.written) (site.written.canon (site.name ++ " operand 0")) =
        some (.owned site.x) ∧ ValueTyped site.written v (site.name ++ " operand 0")) →
    ∀ t store, RowMakes strand.reach (Code.rowAt (R.code src) f.point f.act) m.store acc site.q (some (.owned site.x)) t →
    KeepsReferences (site.written.perform site.last) f.readAct t store →
    a.store.put site.q (some (.owned site.x)) = some store →
    ∃ a1 out, ActsTaken (R.setting src) site.written [site.last] a a1 held out ∧
      a1.store = store ∧ a1.place = a.place ∧
      ValidOn m s f.readAct acc (changeRecords site.q (some (.owned site.x))) site.written a
        (site.written.perform site.last) a1

/-- The writes of a row.

- `takes`: where the act names the place `p` and leaves `h` there, and the row,
  after the records `acc`, makes that change next or completed and left the
  release to its strand (`RowMakes`), the act
  is taken into the store with that change and every root's place as before it,
  the one a declaration makes among them, so the bindings after it are still
  where the row writes them. So the write is attributed to the
  function's row, and is apart from what another root reads (`PlaceApart`); a
  binding's place is fresh (`FreshPlacement`), whichever row makes it; and
  what the store then holds is typed (`StoreTyped`), as the value written has
  its place's type (`Act.WritesTyped`). Where the row makes that change
  (`RowMakes`), and its store has the references the arrival's has after it
  (`KeepsReferences`), the arrival has the validity its records leave
  (`ValidOn`).
- `follows`: the versions follow the store after each act that changes it
  (`Act.changesStore`). `FormsTakeActs` owes the same of the acts that do not.
- `finish`: the second write of an exchange. -/
structure WritesTake (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  takes : ∀ s f strand, Ready m s f → m.strand? s = some strand →
    ∀ act st a held acc, InRow R src m prior s f acc [act] st a held → act.WritesTyped st →
    ∀ p h store, (∀ v, held v → CoversUnder (R.setting src) st a v →
        WrittenAt st v a p h act ∧ WriteStands st v a act) →
      (act.writes = true → ∃ t, RowMakes strand.reach (Code.rowAt (R.code src) f.point f.act) m.store acc p h t) →
      a.store.put p h = some store →
      ∃ a1 out, ActsTaken (R.setting src) st [act] a a1 held out ∧ a1.store = store ∧ a1.place = a.place ∧
        ∀ t, RowMakes strand.reach (Code.rowAt (R.code src) f.point f.act) m.store acc p h t →
          KeepsReferences (st.perform act) f.readAct t store →
          ValidOn m s f.readAct acc (changeRecords p h) st a (st.perform act) a1
  follows : ∀ s f, Ready m s f → ∀ act, act.changesStore = true → FollowsAfter R src m prior s f act
  finish : FinishWrites R src m prior

end Kernel
