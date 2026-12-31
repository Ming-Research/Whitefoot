module

public import Whitefoot.ConcurrencyProof.VariedStore
public import Whitefoot.ConcurrencyProof.StorePut

/-! # Positions that agree while cells and temporaries vary

In order the varying position can be a proper part of a root. In isolation
the whole copy root is private, including the shape and defaults of its sparse
entries. Only the payload reads and writes use the individual copy positions.
-/

@[expose] public section


namespace Kernel
namespace Varied

variable {W : Place → Prop} {s t u v : Store} {p q : Place}

def Separate (W : Place → Prop) (p : Place) : Prop := ∀ q, W q → q.overlaps p = false

def Outside (W : Place → Prop) (s t : Store) : Prop :=
  ∀ p, Separate W p → StorePut.Agrees s t p

theorem Outside.symm (h : Outside W s t) : Outside W t s :=
  fun p hp => ⟨StorePut.agrees_symm (h p hp).1, (h p hp).2.symm⟩

theorem Outside.trans (h : Outside W s t) (g : Outside W t u) : Outside W s u :=
  fun p hp => (h p hp).compose (g p hp)

theorem Outside.lookup (h : Outside W s t) (hp : Separate W p) :
    s.get? p = t.get? p := (h p hp).1.2 p (ov_covers_refl p)

theorem Outside.defined (h : Outside W s t) (a : Access) (hs : List ObjId) (hp : Separate W a.place) :
    a.defined s hs = a.defined t hs := by
  unfold Access.defined Store.holds
  rw [(h _ hp).1.1, h.lookup hp]

theorem Outside.changed {w : Option Held} (hp : W p) (put : s.put p w = some u) :
    Outside W s u := fun _ hq => StorePut.Agrees.apart put (hq _ hp)

theorem Outside.varied {a b : Option Held} (h : Outside W s t) (hp : W p)
    (left : s.put p a = some u) (right : t.put p b = some v) : Outside W u v :=
  (Outside.changed hp left).symm.trans (h.trans (Outside.changed hp right))

/-- A common write may rebuild an ancestor of a varied field. Agreement at
every separate place survives that rebuild, even below the written place. -/
theorem Outside.write {a : Option Held} (h : Outside W s t) (hp : Separate W p)
    (live : s.placeExists p = true) (left : s.put p a = some u) :
    ∃ v, t.put p a = some v ∧ Outside W u v ∧
      ∀ q, W q → StorePut.Agrees s u q ∧ StorePut.Agrees t v q := by
  obtain ⟨v, right⟩ := (h.symm _ hp).putDefined live left
  have room := (h _ hp).1.1.symm.trans live
  refine ⟨v, right, fun q hq => (h q hq).put left right live room, fun q hq => ?_⟩
  have apart : p.overlaps q = false := by
    rw [Place.overlaps, Bool.or_comm]
    exact hp q hq
  exact ⟨StorePut.Agrees.apart left apart, StorePut.Agrees.apart right apart⟩

/-- The complete Held value includes the key sets of a reference. -/
def Known (r : StrandReach) (xs : List (Place × Held)) (s : Store) : Prop :=
  ∀ x ∈ xs, let q := x.1.redirectBy r.redirect
    ({ kind := .read, place := q } : Access).defined s r.holding = true ∧ s.get? q = some x.2

theorem Outside.known {r : StrandReach} {xs : List (Place × Held)} (h : Outside W s t)
    (sep : ∀ x ∈ xs, Separate W (x.1.redirectBy r.redirect)) (base : Known r xs s) :
    Known r xs t := by
  intro x hx
  obtain ⟨ok, val⟩ := base x hx
  exact ⟨(h.defined { kind := .read, place := x.1.redirectBy r.redirect } r.holding (sep x hx)).symm.trans ok,
    (h.lookup (sep x hx)).symm.trans val⟩

/-- Accept the prefix execution theorem at the point of selection. A second
selection after evaluating an operand requires evidence at that later store. -/
theorem Outside.select {P : Type} {r : StrandReach} {xs : List (Place × Held)}
    {row tail : Row P} (h : Outside W s t)
    (sep : ∀ x ∈ xs, Separate W (x.1.redirectBy r.redirect)) (base : Known r xs s)
    (run : ∀ store, Known r xs store → ∀ acc, execRow r row store acc =
      execRow r tail store (acc ++ xs.map fun x =>
        .access { kind := .read, place := x.1.redirectBy r.redirect } none)) (acc : List RowEvent) :
    let events := acc ++ xs.map fun x =>
      RowEvent.access { kind := .read, place := x.1.redirectBy r.redirect } none
    execRow r row s acc = execRow r tail s events ∧ execRow r row t acc = execRow r tail t events :=
  ⟨run s base acc, run t (h.known sep base) acc⟩

end Varied

theorem MemberSite.CopyStarts.put {P : Type} {b : MemberSite P} {T : CellDomain}
    {y : StrandId} {s : Store} (start : b.CopyStarts T y s) {x : CellPart} (part : x.In b.cells)
    (w : Owned) : ∃ t, s.put (x.copy (y, 0)) (some (.owned w)) = some t := by
  rcases (start.2 x part).2.2 with whole | ⟨exists_, payload⟩
  · unfold CellPart.copy
    rw [whole]
    exact ⟨_, Store.put_root _ _ _⟩
  · apply StorePut.putDefined (x := some w) exists_
    intro v _
    simp [Store.takesAt, payload]

end Kernel
