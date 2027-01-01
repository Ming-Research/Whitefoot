module

public import Whitefoot.ConcurrencyProof.Redirects
public import Whitefoot.LaunchViews
public import Whitefoot.RowCover

/-! # Places a member reaches through its starter's redirects [PAR-1, WAIT-2] -/

@[expose] public section


namespace Kernel.Physical

open JoinProtection

variable {Q P C : Type} {r : List (CellPlaces × Place)} {p q x y : Place}

/-- A declaration can name a record while only a field is redirected.
Retain both the declaration's selection and the descendant in the copy. -/
inductive Image (r : List (CellPlaces × Place)) (allow : Prop) (p : Place) : Place → Prop
  | plain (outside : ¬ CopyRoot p.root) : Image r allow p p
  | copy (allowed : allow) (ok : Redirects r) (d : Place) (below : p.covers d = true)
      (outside : d.outsideCopies = true) (inside : CopyRoot (d.redirectBy r).root)
      (ordinary : d.root.isFrozen = false) : Image r allow p (d.redirectBy r)

theorem Image.apart {a b : Prop} (left : Image r a p x) (right : Image r b q y)
    (sep : p.overlaps q = false) : x.overlaps y = false := by
  cases left with
  | plain hp =>
    cases right with
    | plain => exact sep
    | copy _ _ _ _ _ hy _ => exact ov_overlaps_of_root (fun eq => hp (eq.symm ▸ hy))
  | copy _ ok d sub hd hx _ =>
    cases right with
    | plain hq => exact ov_overlaps_of_root (fun eq => hq (eq ▸ hx))
    | copy _ _ e sub' he _ _ =>
      have apart := ov_apart_of_covers sep sub sub'
      apply Bool.eq_false_iff.mpr
      intro hit
      apply Bool.eq_false_iff.mp apart
      rcases Bool.or_eq_true_iff.mp hit with h | h
      · exact Bool.or_eq_true_iff.mpr (.inl (original ok hd he h))
      · exact Bool.or_eq_true_iff.mpr (.inr (original ok he hd h))

/-- Redirects copy storage belonging to a binding. A frozen value can
therefore only have a plain image, even when two paths read it. -/
theorem Image.clear {a b : Prop} (left : Image r a p x) (right : Image r b q y)
    (sep : p.clashes q = false) : x.clashes y = false := by
  refine ov_outside_of fun nf => left.apart right (ov_unfrozen ?_ sep)
  cases left with
  | plain => exact nf
  | copy _ _ _ sub _ _ ordinary => exact (ov_frozen_covers sub).symm.trans ordinary

/-- All entries sharing a cell key must still name just the cell.
Position words are separate from the selected places. -/
def Ordinary (v : SiteView Q) (count k : Nat) (q : Q) : Prop :=
  ∀ u ∈ (v.member k).accesses, u.place = some q → ∀ i, u.use.cell? = some i → count ≤ i

def reading (v : SiteView Q) (count : Nat) (r : List (CellPlaces × Place)) (D : PlaceReading Q) : PlaceReading Q where
  place k key x := ∃ p, D k key p ∧ Image r (Ordinary v count k key) p x
  words k key w := ∃ p, D.words k key p ∧ Image r True p w
  found k key x w := ∃ p q, D.found k key p q ∧ Image r (Ordinary v count k key) p x ∧ Image r True q w

theorem cell {v : SiteView Q} {count k i : Nat} (active : i < count) {key : Q} {u : FootAccess Q} {D : PlaceReading Q}
    (mem : u ∈ (v.member k).accesses) (place : u.place = some key) (acc : u.use.cell? = some i)
    (h : reading v count r D k key x) : D k key x := by
  obtain ⟨_, sel, image⟩ := h
  cases image with
  | plain => exact sel
  | copy allowed => exact (Nat.not_le_of_lt active (allowed u mem place i acc)).elim

/-- A position read on an accumulating entry uses a value and word
obtained together. The value is a source place, never a numbered copy. -/
def PlainJoint (D : PlaceReading Q) (k : Nat) : Prop :=
  ∀ key x w, D k key x → D.found k key x w → ¬ CopyRoot x.root

/-- Transport a particular access, preserving its use and mode. For
a redirected access take the image of the reached descendant. -/
theorem transport {v : SiteView Q} {count k : Nat} {D : PlaceReading Q}
    {u : FootAccess Q} {a b : Access}
    (joint : PlainJoint D k) (mode : a.writes = b.writes)
    (lift : ∀ key t, u.place = some key → D k key t → t.covers a.place = true →
      ∃ y, Image r (Ordinary v count k key) t y ∧ y.covers b.place = true)
    (word : ∀ t, t.covers a.place = true → ∃ y, Image r True t y ∧ y.covers b.place = true)
    (src : u.Covers D k a) : u.Covers (reading v count r D) k b := by
  obtain ⟨ext, writes, access⟩ := src
  refine ⟨ext, fun h => writes (mode.trans h), ?_⟩
  rcases access with unresolved | ⟨key, t, place, sel, sub⟩ | ⟨read, key, t, place, sel, sub, use⟩
  · exact .inl unresolved
  · obtain ⟨y, image, cov⟩ := lift key t place sel sub
    exact .inr (.inl ⟨key, y, place, ⟨t, sel, image⟩, cov⟩)
  · obtain ⟨y, image, cov⟩ := word t sub
    refine .inr (.inr ⟨mode.symm.trans read, key, y, place, ⟨t, sel, image⟩, cov, ?_⟩)
    rcases use with ordinary | ⟨x, selected, found⟩
    · exact .inl ordinary
    · have plain := joint key x t selected found
      exact .inr ⟨x, ⟨x, selected, .plain plain⟩, ⟨x, t, found, .plain plain, image⟩⟩

theorem unchanged {v : SiteView Q} {count k : Nat} {D : PlaceReading Q}
    {u : FootAccess Q} {a : Access} (joint : PlainJoint D k) (plain : ¬ CopyRoot a.place.root)
    (src : u.Covers D k a) : u.Covers (reading v count r D) k a := by
  have keep (t : Place) (sub : t.covers a.place = true) : ¬ CopyRoot t.root := by
    rw [← (ov_covers_iff.mp sub).1]
    exact plain
  exact transport joint rfl (fun _ t _ _ sub => ⟨t, .plain (keep t sub), sub⟩)
    (fun t sub => ⟨t, .plain (keep t sub), sub⟩) src

theorem redirected {v : SiteView Q} {count k : Nat} {D : PlaceReading Q}
    {u : FootAccess Q} {a b : Access} (joint : PlainJoint D k)
    (mode : a.writes = b.writes) (valid : Redirects r) (ordinary : a.place.root.isFrozen = false)
    (outside : a.place.outsideCopies = true)
    (hit : b.place = a.place.redirectBy r) (inside : CopyRoot b.place.root)
    (miss : ∀ key t, u.place = some key → D k key t → t.covers a.place = true → Ordinary v count k key)
    (src : u.Covers D k a) : u.Covers (reading v count r D) k b := by
  rw [hit] at inside
  have same : (a.place.redirectBy r).covers b.place = true := by rw [← hit]; exact ov_covers_refl _
  exact transport joint mode
    (fun key t named sel sub => ⟨_, .copy (miss key t named sel sub) valid _ sub outside inside ordinary, same⟩)
    (fun _ sub => ⟨_, .copy trivial valid _ sub outside inside ordinary, same⟩) src

variable [Code C P] {c : C} {env : Env} {m : Machine P} {J : Judges Q} {V : Views Q}
  {views : P → SiteView Q} {count : P → Nat} {D : Machine P → Frame P → PlaceReading Q}
  {redirect : Machine P → Frame P → List (CellPlaces × Place)}

def atLaunch (views : P → SiteView Q) (count : P → Nat) (redirect : Machine P → Frame P → List (CellPlaces × Place))
    (D : Machine P → Frame P → PlaceReading Q) (s : Machine P) (f : Frame P) : PlaceReading Q :=
  reading (views f.point) (count f.point) (redirect s f) (D s f)

/-- Proof irrelevance identifies the chosen launch for both members. -/
theorem separate (h : SeparationSound J V (denotesAt c env D m)) :
    SeparationSound J V (denotesAt c env (atLaunch views count redirect D) m) := by
  intro o n k l a b x y ne left right sep
  obtain ⟨hx, p, px, ix⟩ := left
  obtain ⟨hy, q, qy, iy⟩ := right
  exact ix.clear iy (h o n k l a b p q ne ⟨hx, px⟩ ⟨hy, qy⟩ sep)

theorem words (h : PositionReadsApart J V (denotesAt c env D m)) :
    PositionReadsApart J V (denotesAt c env (atLaunch views count redirect D) m) := by
  constructor
  · intro o n k l a b w y ne left right write sep
    obtain ⟨hw, p, pw, iw⟩ := left
    obtain ⟨hy, q, qy, iy⟩ := right
    exact iw.clear iy (h.1 o n k l a b p q ne ⟨hw, pw⟩ ⟨hy, qy⟩ write sep)
  · intro o n k a x w found
    obtain ⟨hf, p, q, joint, ix, iw⟩ := found
    exact ix.clear iw (h.2 o n k a p q ⟨hf, joint⟩)

end Kernel.Physical
