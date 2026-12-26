import Whitefoot.CallProof.Walks
import Whitefoot.StateProof.OwnWrite
import Whitefoot.StateProof.PlacesSeen

/-!
# A write under one parameter's entry and what another parameter observes

`RowApartOn` says that what one parameter's row entry selects now is apart from
what another's selects. This file takes it to the places a state observes of
the other parameter's referent (`protectedApart_of`): a place under the written
entry overlaps none of them and covers no support of them. It is said at the
machine that runs the row, of its store alone, and of no comparison made when
the call began.

A call's own writes lie under its entries in the same way, so
`away_of_rowApart` and `observed_away` serve them too. The words a lookup reads
need `InsideAPart`, which a function's own writes have.
-/

namespace Kernel
namespace StateProof
namespace UnderRow

open Writes PlacesAgree RegionReads PlacesSeen OwnWrite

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
theorem rowApart_of {K : Type} [ContractReads K] {self : Boundary T K} {o : OverlapAt T} {x y : String}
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

/-- A place under what one parameter's written entry selects now is away from
the path of another parameter's entry. -/
theorem away_of_rowApart {K : Type} [ContractReads K] {self : Boundary T K} {o : OverlapAt T} {st : Store}
    {act : ActId} (whole : RowApartOn self o val st act) (below : RowRangesApartOn self o val st act)
    {P : RPlace T} {y : String} {ts : List (StepR T)} (apart : rowApart self o P ⟨.refParam y, ts⟩ = true)
    {X x : Sel} (hX : P.Stands o.tc val st act X ∨ P.StandsBelow o.tc val st act X) {q : Place} (hq : q ∈ X.places)
    (root : rootSel st act (.refParam y) = some x) (nd : .deref ∉ ts) : Away o.tc val st q x ts := by
  refine ⟨fun Y hY e he => ?_, fun k w hw => ?_⟩
  · have hY := selects_of root nd hY
    have h : X.Apart Y := by
      rcases hX with hX | hX
      · rcases hY with hY | hY
        · exact (whole P _ Y (Or.inl apart) hY).1 X hX
        · exact ((below _ P Y (Or.inr apart) hY).1 X (Or.inl hX)).swap
      · exact (below P _ X (Or.inl apart) hX).1 Y hY
    exact h.1 q (Sel.places_reach hq) e (Sel.places_reach he)
  · have hw := stands_of (act := act) root (fun hm => nd (List.mem_of_mem_take hm)) hw
    have h : X.clears (.one w) := by
      rcases hX with hX | hX
      · exact (whole _ P X (Or.inr apart) hX).2 k _ hw
      · exact (below P _ X (Or.inl apart) hX).2 k _ hw
    exact Bool.eq_false_iff.2 fun hc => Bool.eq_false_iff.1 (Bool.or_eq_false_iff.1 h).1
      (List.any_eq_true.2 ⟨q, hq, hc⟩)

/-! ## What a state observes of the other parameter -/

/-- An observation of what a reference holds goes the way of chapter 9's
steps from the selection it holds. -/
def SeenFrom (σ : StateSetting) (tc : TypeCells T) (Fit : T → Owned → Prop) (idx : String → Option Int)
    (val : Valuation) (ty : σ.Ty) (o : ObservationPath) (ts : List (StepR T)) : Held → Prop
  | .ref _ _ => Seen σ tc Fit idx val ty o ts
  | .range b _ _ => RunSeen σ tc Fit idx val ty o ts ∧ ∀ c l h, ts = [.range c l h] → b.keyed = false
  | .owned _ => False

/-- A place away from each path the state observes of a parameter covers none
of the places observed, words of a layout apart, and overlaps none that is no
support. -/
theorem observed_away {st : State σ} {a : ArrivalAt σ} {d : FormalReads} {ty : σ.Ty} {h : Held} {x : Sel} {q : Place}
    (sel : h.sel? = some x) (hmode : heldRange h = d.mode.isSome)
    (paths : ∀ o ∈ d.regions σ (frozenIndex st a.entry (a.inputs d) d) false, ∃ ts,
      SeenFrom σ tc Fit (fun n => frozenIndex st a.entry (a.inputs d) d (.name n)) val ty o ts h ∧
        FitsAlong tc val a.store Fit x ts ∧ Away tc val a.store q x ts) :
    ∀ y ∈ observed st d (a.inputs d) a.entry ty (captureContents a.store h), y.descriptor = false →
      y.typed = true → ∀ z, physicalObservation h y = some z →
        q.covers z = false ∧ (y.support = false → q.overlaps z = false) := by
  intro y hy hd ht z hz
  obtain ⟨L, hL, hy⟩ := List.mem_flatten.1 (show y ∈ (observedEach st d (a.inputs d) a.entry ty
    (captureContents a.store h)).flatten from hy)
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hL
  obtain ⟨ts, seen, fits, away⟩ := paths o ho
  cases h with
  | owned => cases sel
  | ref p ks =>
    cases sel
    rw [← show false = d.mode.isSome from hmode] at hy
    obtain ⟨r, hr, lies⟩ := seen_held seen (base := []) fits y hy hd ht
    have e : z = p.below r := by
      have hz' : some (⟨p.root, p.path ++ y.path⟩ : Place) = some z := hz
      rw [hr, List.nil_append] at hz'
      exact (Option.some.inj hz').symm
    rw [e]
    exact lies.on.away away.1 away.2
  | range b es ks =>
    cases sel
    rw [← show true = d.mode.isSome from hmode] at hy
    exact (PlacesSeen.run_held seen.1 seen.2 fits y hy hd ht z hz).on.away away.1 away.2

/-- A write under a place away from what the state observes of a parameter
leaves the parameter protected. -/
theorem protectedApart_of (laws : StateLaws σ) {st : State σ} {a : ArrivalAt σ} {d : FormalReads} {ver : String}
    {ty : σ.Ty} {h : Held} {p q : Place} (capture : a.capture d = some h) (hty : st.tyOf ver = some ty)
    (hmode : heldRange h = d.mode.isSome)
    (typed : ∀ y ∈ observed st d (a.inputs d) a.entry ty (captureContents a.store h), y.typed = true)
    (away : ∀ y ∈ observed st d (a.inputs d) a.entry ty (captureContents a.store h), y.descriptor = false →
      y.typed = true → ∀ z, physicalObservation h y = some z →
        q.covers z = false ∧ (y.support = false → q.overlaps z = false))
    (under : q.covers p = true) (inside : InsideAPart a d ty h p) : protectedApart st a d ver p = true := by
  unfold protectedApart
  rw [capture, hty]
  refine List.all_eq_true.2 fun y hy => ?_
  rw [typed y hy, Bool.true_and, Bool.false_and, Bool.false_or]
  cases hz : physicalObservation h y with
  | none => rfl
  | some z =>
    show (if y.prefixOnly then !p.covers z else !z.overlaps p) = true
    cases hd : y.descriptor with
    | true =>
      have words := word_apart laws (fun y hy hd z hz => (away y hy hd (typed y hy) z hz).1) under hmode inside
        y hy hd z hz
      simp only [ObservedPart.prefixOnly, hd, words, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        Bool.not_false]
    | false =>
      obtain ⟨one, two⟩ := away y hy hd (typed y hy) z hz
      cases hs : y.support with
      | true =>
        have h1 : p.covers z = false := Bool.eq_false_iff.2 fun hc =>
          Bool.eq_false_iff.1 one (ov_covers_trans under hc)
        simp only [ObservedPart.prefixOnly, hd, hs, h1, Bool.not_false, Bool.and_self, ↓reduceIte]
      | false =>
        have h1 : z.overlaps p = false := by
          rw [overlaps_comm]
          exact ov_apart_of_covers (two hs) under (ov_covers_refl z)
        simp only [ObservedPart.prefixOnly, hs, h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false]

end UnderRow
end StateProof
end Kernel
