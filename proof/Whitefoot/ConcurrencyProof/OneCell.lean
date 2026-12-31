module

public import Whitefoot.ConcurrencyLemmas
public import Whitefoot.OwnProofs.Overlap
public import Whitefoot.StateProof.Edges

/-!
# Sites whose cells are one place each

A site may list a cell that stands for elements of an array
(`Cell.elements`). Where it lists none, the machine and the statements about
its joins say what they say of one place for each cell: `x.In cells` ranges
over the cells themselves (`CellPart.in_one`), so a statement over every part
is the statement over every cell, and the definitions below that name a copy,
a redirection or a join's reductions are those of one place.
-/

@[expose] public section


namespace Kernel

/-- Every cell is one place. -/
def OnePlaceCells (cells : List Cell) : Prop := ∀ c ∈ cells, c.elements = none

namespace OneCell

variable {C P Q : Type}

theorem places {c : Cell} (one : c.elements = none) : c.places = { toPlace := c.cell } := by
  unfold Cell.places
  rw [one]

/-- The copy starts as the cell's family says. -/
theorem initialCopy {c : Cell} (one : c.elements = none) : c.initialCopy = c.family.initialCopy := by
  unfold Cell.initialCopy
  rw [one]

/-- The part's copy is the member's copy. -/
theorem copy (c : Cell) (i : Nat) (act : ActId) : (c.part i).copy act = copyPlace act i := rfl

/-- The parts of a site's cells are the cells. -/
theorem _root_.Kernel.CellPart.in_one {cells : List Cell} (one : OnePlaceCells cells) {x : CellPart} :
    x.In cells ↔ ∃ (i : Nat) (c : Cell), cells[i]? = some c ∧ x = c.part i := by
  constructor
  · rintro ⟨c, at_, _, fam, part⟩
    refine ⟨x.index, c, at_, ?_⟩
    rw [places (one c (List.mem_of_getElem? at_)), CellPlaces.part_place] at part
    obtain ⟨index, sub, cell, family⟩ := x
    obtain ⟨rfl, rfl⟩ := part
    subst fam
    rfl
  · rintro ⟨i, c, at_, rfl⟩
    exact Cell.part_in at_ (one c (List.mem_of_getElem? at_))

/-- What a join may combine is every cell. -/
theorem uses [Code C P] {b : MemberSite P} (one : OnePlaceCells b.cells) {c : C} {env : Env} {x : CellPart} :
    b.Uses c env x ↔ x.In b.cells := by
  refine ⟨And.left, fun h => ⟨h, .inl ?_⟩⟩
  obtain ⟨_, _, _, rfl⟩ := (CellPart.in_one one).mp h
  rfl

/-! ## The machine -/

/-- A redirection keeps the suffix below the copy of the first cell that covers
the place. -/
theorem redirectBy (l : List (Place × Place)) (p : Place) :
    p.redirectBy (l.map fun x => ({ toPlace := x.1 }, x.2)) =
      match l.find? (fun x => x.1.covers p) with
      | some (c, copy) => ⟨copy.root, copy.path ++ p.path.drop c.path.length⟩
      | none => p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    unfold Place.redirectBy at ih ⊢
    rw [List.map_cons, List.find?_cons, List.find?_cons]
    dsimp only
    rw [CellPlaces.covers_place]
    cases hit : x.1.covers p with
    | false => exact ih
    | true => simp [CellPlaces.below, hit]

theorem familyReads {acts : List ActId} : ∀ {cells : List Cell} {i : Nat}, OnePlaceCells cells →
    Kernel.familyReads acts i cells = []
  | [], _, _ => rfl
  | c :: cells, i, one => by
    rw [Kernel.familyReads, one c List.mem_cons_self, familyReads fun d h => one d (List.mem_cons_of_mem _ h)]
    rfl

theorem joinedParts {s t : Store} {acts : List ActId} : ∀ {cells : List Cell} {i : Nat}, OnePlaceCells cells →
    Kernel.joinedParts s acts i cells = Kernel.joinedParts t acts i cells
  | [], _, _ => rfl
  | c :: cells, i, one => by
    have here : c.joined s acts i = c.joined t acts i := by
      unfold Cell.joined
      rw [one c List.mem_cons_self]
    rw [Kernel.joinedParts, Kernel.joinedParts, here, joinedParts fun d h => one d (List.mem_cons_of_mem _ h)]

/-- A join reduces into each cell in turn, at the store the one before left. -/
theorem reduceCells {m : Machine P} {s : StrandId} {r : StrandReach} {acts : List ActId} {i : Nat} {c : Cell}
    {cells : List Cell} (one : OnePlaceCells (c :: cells)) :
    Kernel.reduceCells m s r acts i (c :: cells) =
      match reduceCell m s r acts (c.part i) with
      | .ok n => Kernel.reduceCells n s r acts (i + 1) cells
      | .error e => .error e := by
  have rest : OnePlaceCells cells := fun d h => one d (List.mem_cons_of_mem _ h)
  have here : c.joined m.store acts i = [c.part i] := by
    unfold Cell.joined
    rw [one c List.mem_cons_self]
  unfold Kernel.reduceCells
  rw [familyReads one, Machine.emit_nil, Kernel.joinedParts, here, List.singleton_append, reduceParts]
  cases reduceCell m s r acts (c.part i) with
  | error e => rfl
  | ok n =>
    dsimp only
    rw [familyReads rest, Machine.emit_nil, joinedParts (s := m.store) (t := n.store) rest]

/-! ## The statements -/

theorem copyAccess (c : Cell) (r : StrandReach) (y : StrandId) (i : Nat) (p : Place) :
    c.copyAccess r y i p =
      (!p.overlaps (c.cell.redirectBy r.redirect) &&
        (p.root != (copyPlace (y, 0) i).root ||
          (Place.mk c.cell.root (c.cell.path ++ p.path)).redirectBy r.redirect ==
            ⟨(c.cell.redirectBy r.redirect).root, (c.cell.redirectBy r.redirect).path ++ p.path⟩)) := by
  have cover : (!((c.part i).copy (y, 0)).covers p) = (p.root != (copyPlace (y, 0) i).root) := by
    rw [copy]
    by_cases same : p.root = (copyPlace (y, 0) i).root
    · have : (copyPlace (y, 0) i).covers p = true := ov_covers_iff.mpr ⟨same, List.nil_prefix⟩
      rw [this, same]
      simp
    · cases hit : (copyPlace (y, 0) i).covers p with
      | true => exact absurd (ov_covers_iff.mp hit).1 same
      | false => simp [same]
  unfold Cell.copyAccess CellPart.copyAccess
  dsimp only
  rw [cover]
  simp only [Cell.part, List.length_nil, List.drop_zero]

/-- What a site asks of its targets, cell by cell. -/
theorem targets [Code C P] {b : MemberSite P} (one : OnePlaceCells b.cells) {c : C} {env : Env} {V : Views Q}
    {den : Denotes Q} {T : CellDomain} :
    b.Targets c env V den T ↔
      b.cells.Pairwise (fun x z => (b.starter.reached x.cell).overlaps (b.starter.reached z.cell) = false) ∧
      ∀ (i : Nat) cl, b.cells[i]? = some cl →
        (match cl.family with
         | .mark v => T (cl.part i) v ∧
           (b.store.get? (b.starter.reached cl.cell) = none ∨
             ∃ w, b.store.get? (b.starter.reached cl.cell) = some (.owned w) ∧ T (cl.part i) w)
         | .op _ _ => True) ∧
        ∀ a ∈ cl.reductionAccesses b.starter.reach,
          LocalTo [b.before.store] b.frame.act b.starter.reach.redirect a.place ∧
          a.defined b.store (if a.writes then b.starter.writes else b.starter.reach.holding) = true ∧
          EnclosingCover V den b.before b.frame.origin a := by
  unfold MemberSite.Targets
  refine and_congr ⟨fun h => List.pairwise_iff_getElem.mpr fun i j hi hj less => ?_, fun h x z hx hz ne => ?_⟩
    ⟨fun h i cl at_ => ?_, fun h x hx => ?_⟩
  · refine h (b.cells[i].part i) (b.cells[j].part j)
      ((uses one).mpr (Cell.part_in (List.getElem?_eq_getElem hi) (one _ (List.getElem_mem hi))))
      ((uses one).mpr (Cell.part_in (List.getElem?_eq_getElem hj) (one _ (List.getElem_mem hj)))) fun eq => ?_
    have := congrArg CellPart.index eq
    exact absurd this (Nat.ne_of_lt less)
  · obtain ⟨i, cl, at_, rfl⟩ := (CellPart.in_one one).mp ((uses one).mp hx)
    obtain ⟨j, cl', at', rfl⟩ := (CellPart.in_one one).mp ((uses one).mp hz)
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp at_
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp at'
    rcases Nat.lt_trichotomy i j with less | rfl | more
    · exact List.pairwise_iff_getElem.mp h i j hi hj less
    · exact absurd rfl ne
    · rw [StateProof.overlaps_comm]
      exact List.pairwise_iff_getElem.mp h j i hj hi more
  · have mem := List.mem_of_getElem? at_
    exact h (cl.part i) ((uses one).mpr (Cell.part_in at_ (one cl mem)))
  · obtain ⟨i, cl, at_, rfl⟩ := (CellPart.in_one one).mp ((uses one).mp hx)
    exact h i cl at_

/-! ## A map's entries -/

/-- An entry of a map's component reads and stores what it does without a filled
default. -/
theorem unpack_map (b : Bool) (i : Nat) (w : Option Parts) :
    Sparse.unpack (.map b) i w =
      match w with
      | none => some (if b then .int 64 false i else .agg false 0 .nil)
      | some .nil => none
      | some ps => some (.agg false 1 ps) := by
  rcases w with _ | ps
  · rfl
  · cases ps <;> rfl

theorem pack_map (b : Bool) (i : Nat) (v : Owned) :
    Sparse.pack (.map b) i (some v) =
      match v with
      | .agg false 1 (.full w rest) => some (some (.full w rest))
      | .agg false 1 (.vacant rest) => some (some (.vacant rest))
      | v => if v = (if b then .int 64 false i else .agg false 0 .nil) then some none else none := by
  cases v with
  | agg h t ps =>
    cases h with
    | true => rfl
    | false =>
      rcases t with _ | _ | t
      · rfl
      · cases ps <;> rfl
      · rfl
  | _ => rfl

end OneCell
end Kernel
