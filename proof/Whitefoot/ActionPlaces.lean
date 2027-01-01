module

public import Whitefoot.StateTranslation

/-! # Place and write judgments shared by ordinary and exchange actions -/

@[expose] public section

namespace Kernel

variable {σ : StateSetting}

/-- A place as the acts reach it is the storage `p`: the root's path selects
it, and so does the one target the reference has, whichever the code knows. A
place reached through no reference is of a binding of the function's own, and
the reference another is reached through is valid at the arrival and resolves
in its store [REF-2]. The walk that found the place says so of the reference:
it read the binding, or an act of the walk made the value. -/
def PlaceAt.Is (q : PlaceAt) (st : State σ) (a : ArrivalAt σ) (v : SValuation) (p : Place) : Prop :=
  (∀ r, q.root = some r → placeUnder σ st v r q.path = some p ∧ (q.through = none → referentBinding r = none)) ∧
    ∀ ref, q.through = some ref → (∃ t,
      (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] ∧
        throughPlace σ st v a.store ref t q.path = some p) ∧
      referenceValid st a v ref = true ∧ TemporaryResolves σ st v a ref

/-! ## The complete values of two stores -/

mutual
/-- Whether a value has every part, no part of it consumed. A map's entry that
was consumed has a cell with no payload (`Sparse`), and a mark's copy has
entries that hold no value from the start. -/
def Owned.complete : Owned → Bool
  | .agg _ _ ps => Parts.complete ps
  | .keyed s => Sparse.complete s
  | _ => true

def Parts.complete : Parts → Bool
  | .nil => true
  | .vacant _ => false
  | .full v r => Owned.complete v && Parts.complete r

def Sparse.complete : Sparse → Bool
  | .nil numbers => decide (numbers ≠ .filled .hole)
  | .cell _ ps r => (ps.length != 0 && Parts.complete ps) && Sparse.complete r
end

/-- The same of what a place holds. A reference has no parts. -/
def Held.complete : Held → Bool
  | .owned v => v.complete
  | _ => true

/-- Whether what a place holds has no parts: a scalar, a handle or a
reference. A consumption below a place leaves none there. -/
def Held.isLeaf : Held → Bool
  | .owned (.agg ..) | .owned (.keyed _) => false
  | _ => true

/-- What the store `t` of an arrival has of the store `s` a row reads. The
other direction is not said: `s` may lack what a row has consumed and an act
has not (`DescribeProof/Complete.lean`).

- `kept`: each complete value `s` holds at a place, `t` holds there.
- `references`: each reference `t` holds at a root, `s` holds there. A row takes
  owned values alone, so it leaves the binding of a reference as it was.
- `leaves`: where both hold something at a place and `t` holds a value of no
  parts or a reference, they hold the same. A walk from the arrival goes on by
  the index or the reference it finds in `t`, and the row by what it finds in
  `s`: without this, `s` could hold a value with a part missing where `t` holds
  an index, and the two would go on to different places.
- `tags`: where both hold an owned value at a place, the two have one tag. A row
  takes parts of a value and leaves its tag, so a payload's place has one type in
  both stores, even below a value with a part missing. -/
structure KeepsComplete (s t : Store) : Prop where
  kept : ∀ p h, s.get? p = some h → h.complete = true → t.get? p = some h
  references : ∀ r h, t.root? r = some h → h.targets.isNone = false → s.root? r = some h
  leaves : ∀ p h h', s.get? p = some h → t.get? p = some h' → h'.isLeaf = true → h = h'
  tags : ∀ p x y, s.get? p = some (.owned x) → t.get? p = some (.owned y) → x.tag? = y.tag?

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

end Kernel
