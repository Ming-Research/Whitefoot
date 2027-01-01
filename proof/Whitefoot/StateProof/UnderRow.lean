module

public import Whitefoot.CallProof.Walks
public import Whitefoot.OwnProofs.Overlap
public import Whitefoot.StateProof.Entry
public import Whitefoot.StateProof.Writes.Observations
public import Whitefoot.StateProof.PlacesSeen

/-!
# A write under one parameter's entry and what another parameter observes

`RowRangesApartOn` says that what one parameter's row entry selects now, in whatever
slot it goes on below a window's `last` or `next`, is apart from what another's
selects. This file takes it to a place under the written entry and the other
parameter's path (`away_of_rowApart`), at the machine that runs the row, of its
store alone, and of no comparison made when the call began. A call's writes lie
under its entries in the same way as the function's own.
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

/-- The place covers the storage of no beginning of the steps, in whatever slot they go on
below a window's `last` or `next`. -/
def OffPath (tc : TypeCells T) (val : Valuation) (st : Store) (q : Place) (x : Sel) (ts : List (StepR T)) : Prop :=
  ∀ k w, WalkNow tc val st (!(ts.drop k).isEmpty) x (ts.take k) (.one w) → q.covers w = false

/-- The place `q` overlaps nothing the steps select now from `x`, as a whole path or as the
beginning of a longer one, and covers the storage of no beginning of them. -/
def Away (tc : TypeCells T) (val : Valuation) (st : Store) (q : Place) (x : Sel) (ts : List (StepR T)) : Prop :=
  (∀ m y, WalkNow tc val st m x ts y → ∀ e ∈ y.places, q.overlaps e = false) ∧ OffPath tc val st q x ts

omit [DecidableEq T] in
theorem walks_of {st : Store} {act : ActId} {r : SRoot} {more : Bool} {x y : Sel} {ts : List (StepR T)}
    (root : rootSel st act r = some x) (nd : .deref ∉ ts) (h : WalkNow tc val st more x ts y) :
    (⟨r, ts⟩ : RPlace T).WalksTo tc val st act more y := ⟨nd, x, root, h⟩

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

omit [DecidableEq T] in
/-- A place one of two paths selects during a call is away from the other, where what the
two select is apart. -/
theorem away_of_walks {st : Store} {act : ActId} {P : RPlace T} {r : SRoot} {us : List (StepR T)}
    (one : WalksApart tc val st act P ⟨r, us⟩) (two : WalksApart tc val st act ⟨r, us⟩ P) {m : Bool} {X x : Sel}
    (hX : P.WalksTo tc val st act m X) {q : Place} (hq : q ∈ X.places) (root : rootSel st act r = some x)
    (nd : .deref ∉ us) : Away tc val st q x us := by
  have whole : ∀ m' Y, WalkNow tc val st m' x us Y → ∀ e ∈ Y.places, q.overlaps e = false := by
    intro m' Y hY e he
    have h : X.Apart Y := (one m' Y (walks_of root nd hY)).1 m X hX
    exact h.1 q (Sel.places_reach hq) e (Sel.places_reach he)
  refine ⟨whole, fun k w hw => ?_⟩
  by_cases short : k < us.length
  · have flag : (!(us.drop k).isEmpty) = true := by
      cases d : us.drop k with
      | nil => exact absurd (List.drop_eq_nil_iff.1 d) (Nat.not_le.2 short)
      | cons => rfl
    rw [flag] at hw
    have h : X.clears (.one w) :=
      (two m X hX).2 k (.one w) short (walks_of root (fun hm => nd (List.mem_of_mem_take hm)) hw)
    exact Bool.eq_false_iff.2 fun hc => Bool.eq_false_iff.1 (Bool.or_eq_false_iff.1 h).1
      (List.any_eq_true.2 ⟨q, hq, hc⟩)
  · rw [List.take_of_length_le (Nat.not_lt.1 short)] at hw
    exact (Bool.or_eq_false_iff.1 (whole _ _ hw w (List.mem_singleton.2 rfl))).1

/-- A place under what one parameter's written entry selects now is away from
the path of another parameter's entry, each path read as a call reaches it or
not. -/
theorem away_of_rowApart {K : Type} [TypeSys T] [ContractReads K] {self : Boundary T K} {o : OverlapAt T} {st : Store}
    {act : ActId} (below : RowRangesApartOn self o val st act)
    {P : RPlace T} {y : String} {ts : List (StepR T)} (apart : rowApart self o P ⟨.refParam y, ts⟩ = true)
    {ps us : List (StepR T)} (hp : StepsReached P.steps ps) (hu : StepsReached ts us)
    {m : Bool} {X x : Sel} (hX : (⟨P.root, ps⟩ : RPlace T).WalksTo o.tc val st act m X) {q : Place} (hq : q ∈ X.places)
    (root : rootSel st act (.refParam y) = some x) (nd : .deref ∉ us) : Away o.tc val st q x us :=
  away_of_walks (below.during P ⟨.refParam y, ts⟩ ps us (Or.inl apart) hp hu)
    (below.during ⟨.refParam y, ts⟩ P us ps (Or.inr apart) hu hp) hX hq root nd

/-! ## What a state observes of the other parameter -/

/-- An observation of what a reference holds goes the way of chapter 9's
steps from the selection it holds. -/
def SeenFrom (σ : StateSetting) (tc : TypeCells T) (Fit : T → Owned → Prop) (idx : String → Option Int)
    (val : Valuation) (ty : σ.Ty) (o : ObservationPath) (ts : List (StepR T)) : Held → Prop
  | .ref _ _ => Seen σ tc Fit idx val ty o ts
  | .range b _ _ => RunSeen σ tc Fit idx val ty o ts ∧ ∀ c l h rest, ts = .range c l h :: rest → b.keyed = false
  | .owned _ => False

end UnderRow
end StateProof
end Kernel
