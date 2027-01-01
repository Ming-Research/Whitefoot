module

public import Whitefoot.CallProof.Walks
public import Whitefoot.OwnProofs.Overlap
public import Whitefoot.StateProof.Entry
public import Whitefoot.StateProof.Writes.Observations
public import Whitefoot.StateProof.PlacesSeen

/-!
# A write under one parameter's entry and what another parameter observes

`RowApartOn` says that what one parameter's row entry selects now is apart from
what another's selects. This file takes it to a place under the written entry and
the other parameter's path (`away_of_rowApart`), at the machine that runs the
row, of its store alone, and of no comparison made when the call began. A
call's writes lie under its entries in the same way as the function's own.
`AwayMidRow.lean` takes it on to the parts a state observes.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace UnderRow

open Writes PlacesAgree RegionReads PlacesSeen

variable {σ : StateSetting} {T : Type} [DecidableEq T] {tc : TypeCells T} {val : Valuation}
  {Fit : T → Owned → Prop} {idx : String → Option Int}

/-! ## What the entries say of the paths -/

/-- The place `q` overlaps nothing the steps select now from `x`, and covers
the storage of no beginning of them. -/
def Away (tc : TypeCells T) (val : Valuation) (st : Store) (q : Place) (x : Sel) (ts : List (StepR T)) : Prop :=
  (∀ y, SelectsNow tc val st x ts y → ∀ e ∈ y.places, q.overlaps e = false) ∧
    ∀ k w, StandsFrom tc val st x (ts.take k) (.one w) → q.covers w = false

theorem stands_of {st : Store} {act : ActId} {r : SRoot} {x y : Sel} {ts : List (StepR T)}
    (root : rootSel st act r = some x) (nd : .deref ∉ ts) (h : StandsFrom tc val st x ts y) :
    (⟨r, ts⟩ : RPlace T).Stands tc val st act y :=
  CallProof.stands_of_steps nd root (ViewsProof.stepsFrom_of_held h.1 h.2)

theorem selects_of {st : Store} {act : ActId} {r : SRoot} {x y : Sel} {ts : List (StepR T)}
    (root : rootSel st act r = some x) (nd : .deref ∉ ts) (h : SelectsNow tc val st x ts y) :
    (⟨r, ts⟩ : RPlace T).Stands tc val st act y ∨ (⟨r, ts⟩ : RPlace T).StandsBelow tc val st act y := by
  rcases h with h | ⟨front, t, lo, hi, z, rfl, h, hy⟩
  · exact Or.inl (stands_of root nd h)
  · exact Or.inr ⟨front, t, lo, hi, z, rfl,
      stands_of root (fun hm => nd (List.mem_append.2 (Or.inl hm))) h, hy⟩

/-- The row's entries of two parameters hold their paths apart, one of the two
being written. -/
theorem rowApart_of {K : Type} [TypeSys T] [ContractReads K] {self : Boundary T K} {o : OverlapAt T} {x y : String}
    {ps ts : List (StepR T)} {c c' : CodePath} {b : Bool} (ne : x ≠ y) (hc : (true, c) ∈ comparedCovers self)
    (hc' : (b, c') ∈ comparedCovers self) (hr : o.resolve c = some (.path ⟨.refParam x, ps⟩))
    (hr' : o.resolve c' = some (.path ⟨.refParam y, ts⟩)) (nd : .deref ∉ ps) (nd' : .deref ∉ ts) :
    rowApart self o ⟨.refParam x, ps⟩ ⟨.refParam y, ts⟩ = true := by
  have covers : ∀ {c : CodePath} {p : RPlace T}, o.resolve c = some (.path p) → o.covers c p = true := by
    intro c p h
    unfold OverlapAt.covers
    rw [h]
    refine Bool.and_eq_true_iff.2 ⟨decide_eq_true (Nat.le_refl _), ?_⟩
    rw [ViewsProof.take_whole, judge_self]
    rfl
  have plain : ∀ {r : SRoot} {qs : List (StepR T)}, .deref ∉ qs → (⟨r, qs⟩ : RPlace T).hasDeref = false :=
    fun h => CallProof.deref_of.2 h
  have one : (comparedCovers self).any (fun (w, c) => (!true || w) && o.covers c ⟨.refParam x, ps⟩) = true :=
    List.any_eq_true.2 ⟨_, hc, by simp only [covers hr, Bool.not_true, Bool.false_or, Bool.and_self]⟩
  have two : (comparedCovers self).any (fun (w, c) => (!false || w) && o.covers c ⟨.refParam y, ts⟩) = true :=
    List.any_eq_true.2 ⟨_, hc', by simp only [covers hr', Bool.not_false, Bool.true_or, Bool.and_self]⟩
  show (!(⟨.refParam x, ps⟩ : RPlace T).hasDeref && !(⟨.refParam y, ts⟩ : RPlace T).hasDeref &&
    (x != y &&
      (((comparedCovers self).any (fun (w, c) => (!true || w) && o.covers c ⟨.refParam x, ps⟩) &&
        (comparedCovers self).any (fun (w, c) => (!false || w) && o.covers c ⟨.refParam y, ts⟩)) || _))) = true
  rw [plain nd, plain nd', one, two, bne_iff_ne.2 ne]
  rfl

theorem everyKept {a b : SRoot} : RootsKept (fun _ => True) a b := fun _ _ _ _ => ⟨trivial, trivial⟩

/-- A place under what one parameter's written entry selects now is away from
the path of another parameter's entry, each path read as a call reaches it or
not. -/
theorem away_of_rowApart {K : Type} [TypeSys T] [ContractReads K] {self : Boundary T K} {o : OverlapAt T} {st : Store}
    {act : ActId} (whole : RowApartOn (fun _ => True) self o val st act) (below : RowRangesApartOn self o val st act)
    {P : RPlace T} {y : String} {ts : List (StepR T)} (apart : rowApart self o P ⟨.refParam y, ts⟩ = true)
    {ps us : List (StepR T)} (hp : StepsReached P.steps ps) (hu : StepsReached ts us)
    {X x : Sel} (hX : (⟨P.root, ps⟩ : RPlace T).Stands o.tc val st act X ∨
      (⟨P.root, ps⟩ : RPlace T).StandsBelow o.tc val st act X) {q : Place} (hq : q ∈ X.places)
    (root : rootSel st act (.refParam y) = some x) (nd : .deref ∉ us) (nf : q.root.isFrozen = false) : Away o.tc val st q x us := by
  refine ⟨fun Y hY e he => ?_, fun k w hw => ?_⟩
  · have hY := selects_of root nd hY
    have h : X.Apart Y := by
      rcases hX with hX | hX
      · rcases hY with hY | hY
        · exact (whole P _ _ _ Y everyKept (Or.inl apart) hp hu hY).1 X hX
        · exact ((below _ P _ _ Y (Or.inr apart) hu hp hY).1 X (Or.inl hX)).swap
      · exact (below P _ _ _ X (Or.inl apart) hp hu hX).1 Y hY
    exact ov_unfrozen nf (h.1 q (Sel.places_reach hq) e (Sel.places_reach he))
  · have hw := stands_of (act := act) root (fun hm => nd (List.mem_of_mem_take hm)) hw
    have h : X.clears (.one w) := by
      rcases hX with hX | hX
      · exact (whole _ P _ _ X everyKept (Or.inr apart) hu hp hX).2 k _ hw
      · exact (below P _ _ _ X (Or.inl apart) hp hu hX).2 k _ hw
    refine Bool.eq_false_iff.2 fun hc => ?_
    specialize h ((ov_frozen_covers hc).trans nf)
    exact Bool.eq_false_iff.1 (Bool.or_eq_false_iff.1 h).1
      (List.any_eq_true.2 ⟨q, hq, hc⟩)

/-! ## What a state observes of the other parameter -/

/-- An observation of what a reference holds goes the way of chapter 9's
steps from the selection it holds. -/
def SeenFrom (σ : StateSetting) (tc : TypeCells T) (Fit : T → Owned → Prop) (idx : String → Option Int)
    (val : Valuation) (ty : σ.Ty) (o : ObservationPath) (ts : List (StepR T)) : Held → Prop
  | .ref _ _ => Seen σ tc Fit idx val ty o ts
  | .range b _ _ => RunSeen σ tc Fit idx val ty o ts ∧ ∀ c l h, ts = [.range c l h] → b.keyed = false
  | .owned _ => False

end UnderRow
end StateProof
end Kernel
