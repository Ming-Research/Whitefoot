import Whitefoot.ConcurrencyProof.Redirects
import Whitefoot.LaunchViews

/-! # Places a member reaches through its starter's redirects [PAR-1, WAIT-2] -/

namespace Kernel.Physical

open JoinProtection

variable {Q P C : Type} {r : List (CellPlaces × Place)} {p q x y : Place}

/-- A declaration can name a record while only a field is redirected.
Retain both the declaration's selection and the descendant in the copy. -/
inductive Image (r : List (CellPlaces × Place)) (allow : Prop) (p : Place) : Place → Prop
  | plain (outside : p.outsideCopies = true) : Image r allow p p
  | copy (allowed : allow) (ok : Redirects r) (d : Place) (below : p.covers d = true)
      (outside : d.outsideCopies = true) (inside : (d.redirectBy r).outsideCopies = false) :
      Image r allow p (d.redirectBy r)

theorem Image.apart {a b : Prop} (left : Image r a p x) (right : Image r b q y)
    (sep : p.overlaps q = false) : x.overlaps y = false := by
  cases left with
  | plain hp =>
    cases right with
    | plain => exact sep
    | copy _ _ _ _ _ hy => exact ov_overlaps_of_root (differentRoots hp hy)
  | copy _ ok d sub hd hx =>
    cases right with
    | plain hq => exact ov_overlaps_of_root (differentRoots hq hx).symm
    | copy _ _ e sub' he _ =>
      have apart := ov_apart_of_covers sep sub sub'
      apply Bool.eq_false_iff.mpr
      intro hit
      apply Bool.eq_false_iff.mp apart
      rcases Bool.or_eq_true_iff.mp hit with h | h
      · exact Bool.or_eq_true_iff.mpr (.inl (original ok hd he h))
      · exact Bool.or_eq_true_iff.mpr (.inr (original ok he hd h))

/-- All entries sharing a cell key must still name just the cell.
Position words are separate from the selected places. -/
def Ordinary (v : SiteView Q) (k : Nat) (q : Q) : Prop :=
  ∀ u ∈ (v.member k).accesses, u.place = some q → u.use.cell? = none

def reading (v : SiteView Q) (r : List (CellPlaces × Place)) (D : PlaceReading Q) : PlaceReading Q where
  place k key x := ∃ p, D k key p ∧ Image r (Ordinary v k key) p x
  words k key w := ∃ p, D.words k key p ∧ Image r True p w
  found k key x w := ∃ p q, D.found k key p q ∧ Image r (Ordinary v k key) p x ∧ Image r True q w

theorem cell {v : SiteView Q} {k i : Nat} {key : Q} {u : FootAccess Q} {D : PlaceReading Q}
    (mem : u ∈ (v.member k).accesses) (place : u.place = some key) (acc : u.use.cell? = some i)
    (h : reading v r D k key x) : D k key x := by
  obtain ⟨_, sel, image⟩ := h
  cases image with
  | plain => exact sel
  | copy allowed => exact absurd (allowed u mem place) (by simp [acc])

variable [Code C P] {c : C} {env : Env} {m : Machine P} {J : Judges Q} {V : Views Q}
  {views : P → SiteView Q} {D : Machine P → Frame P → PlaceReading Q}
  {redirect : Machine P → Frame P → List (CellPlaces × Place)}

def atLaunch (views : P → SiteView Q) (redirect : Machine P → Frame P → List (CellPlaces × Place))
    (D : Machine P → Frame P → PlaceReading Q) (s : Machine P) (f : Frame P) : PlaceReading Q :=
  reading (views f.point) (redirect s f) (D s f)

/-- Proof irrelevance identifies the chosen launch for both members. -/
theorem separate (h : SeparationSound J V (denotesAt c env D m)) :
    SeparationSound J V (denotesAt c env (atLaunch views redirect D) m) := by
  intro o n k l a b x y ne left right sep
  obtain ⟨hx, p, px, ix⟩ := left
  obtain ⟨hy, q, qy, iy⟩ := right
  exact ix.apart iy (h o n k l a b p q ne ⟨hx, px⟩ ⟨hy, qy⟩ sep)

theorem words (h : PositionReadsApart J V (denotesAt c env D m)) :
    PositionReadsApart J V (denotesAt c env (atLaunch views redirect D) m) := by
  constructor
  · intro o n k l a b w y ne left right write sep
    obtain ⟨hw, p, pw, iw⟩ := left
    obtain ⟨hy, q, qy, iy⟩ := right
    exact iw.apart iy (h.1 o n k l a b p q ne ⟨hw, pw⟩ ⟨hy, qy⟩ write sep)
  · intro o n k a x w found
    obtain ⟨hf, p, q, joint, ix, iw⟩ := found
    exact ix.apart iw (h.2 o n k a p q ⟨hf, joint⟩)

end Kernel.Physical
