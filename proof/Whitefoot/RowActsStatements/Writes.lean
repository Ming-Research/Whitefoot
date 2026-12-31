module

public import Whitefoot.RowActsStatements.Common

@[expose] public section


namespace Kernel

/-! ## Writes (#2010) -/

/-- The place and the content of one write of the function's own, or of the
binding a declaration makes, as the act gives them. The binding's root is its own
and stands for no referent, and what it is given is a value. -/
def WrittenAt {σ : StateSetting} (st : State σ) (v : SValuation) (a : ArrivalAt σ) (p : Place) (h : Option Held) :
    Act σ → Prop
  | .write root path w _ => placeUnder σ st v root path = some p ∧ WriteGives st (evalAll σ v st) h w
  | .through ref path w _ =>
    (∃ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] ∧
      throughPlace σ st v a.store ref t path = some p) ∧ WriteGives st (evalAll σ v st) h w
  | .declare _ root x _ =>
    referentBinding root = none ∧ a.place root = some p ∧ h = contentIn (evalAll σ v st) (st.canon x) ∧
      h.isSome = true
  | _ => False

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

/-- Whether what an act writes has the type of the place it is written at, in
the state before the act: that of the path in the root's version, or in the
referent of the reference it goes through. A consumption leaves nothing there,
and a declaration makes a root of its value's own type. Forming the act asks
this of a whole root alone (`Act.formedIn`), so the rest is the source's typing
of the statement. An effect stands for whatever a call leaves [EFF-1], which
has no type here; no act of the function's own is one. -/
def Act.WritesTyped {σ : StateSetting} (st : State σ) : Act σ → Prop
  | .write root path (.value x) _ => ∀ ty, st.versionType root path = some ty → st.tyOf (st.canon x) = some ty
  | .through ref path (.value x) _ =>
    ∀ ty, ((st.tyOf (st.canon ref)).bind σ.referent).bind (pathTy σ · path) = some ty →
      st.tyOf (st.canon x) = some ty
  | .write _ _ .effect _ | .through _ _ .effect _ => False
  | _ => True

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
  (`Act.changesStore`). `FormsTakeActs` owes the same of the acts that do not. -/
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

end Kernel
