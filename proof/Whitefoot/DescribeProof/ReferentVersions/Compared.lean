module

public import Whitefoot.DescribeProof.ReferentVersions.Agreement
public import Whitefoot.StateProof.CallWrites.Places
public import Whitefoot.DescribeProof.ReferencesSelect.WalksKept

/-!
# What the caller's version agrees on before a call

A cut in the enclosing row supplies the entire value below it. Only
strict ancestors of the cut still need shape evidence. For a projected
parameter the cut is an ordinal in the original capture, even when the
argument was formed by slicing that capture again.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof.CallWrites

variable {s : Store} {e : RowEntry} {h : Held} {v : Option Owned}
  {cut : Path} {z : Place}

/-- The same suffix in the version and in the physical capture. -/
theorem AgreesAt.below (agree : AgreesAt s e h v) (path : CutPath e h cut z)
    {q : Path} (under : cut <+: q) :
    v.bind (·.at? q) = (captureContents s h).bind (·.at? q) := by
  obtain ⟨tail, rfl⟩ := under
  rw [at_append, at_append (captureContents s h), agree _ _ path, agrees_entry s e h _ _ path]

/-- Prefix shapes for a write or a later observation. -/
theorem AgreesAt.shapes (agree : AgreesAt s e h v) (path : CutPath e h cut z)
    (above : ∀ y : Path, y <+: cut → y ≠ cut → shapeAt v y = shapeAt (captureContents s h) y)
    {q : Path} (under : cut <+: q) :
    ∀ y : Path, y <+: q → shapeAt v y = shapeAt (captureContents s h) y := by
  intro y pre
  by_cases below : cut <+: y
  · exact congrArg (Option.map Owned.shape) (agree.below path below)
  exact above y ((List.prefix_or_prefix_of_prefix pre under).resolve_right below)
    (fun eq => below (eq ▸ List.prefix_refl _))

/-- The argument uses only the store at evaluation. No returned store
or validity of a postcondition is needed. -/
theorem AgreesAt.alike (agree : AgreesAt s e h v) (path : CutPath e h cut z)
    (above : ∀ y : Path, y <+: cut → y ≠ cut → shapeAt v y = shapeAt (captureContents s h) y)
    {part : ObservedPart} (under : cut <+: part.path) :
    Alike v (captureContents s h) part := by
  have value := agree.below path under
  exact ⟨fun y pre _ => agree.shapes path above under y pre, fun _ _ => value,
    fun i _ _ => congrArg (fun a => lengthAdmits a i) value⟩

open StateProof StateProof.Writes

/-- The part at each cut agrees, and the paths to it have the same
aggregate shapes. Sibling values may differ. -/
structure ComparedAt (s : Store) (e : RowEntry) (h : Held) (v : Option Owned) : Prop where
  values : AgreesAt s e h v
  above : ∀ r p, CutPath e h r p → ∀ y : Path, y <+: r → y ≠ r →
    shapeAt v y = shapeAt (captureContents s h) y

theorem ComparedAt.entry (s : Store) (e : RowEntry) (h : Held) :
    ComparedAt s e h (captureContents s h) :=
  ⟨agrees_entry s e h, fun _ _ _ _ _ _ => rfl⟩

theorem ComparedAt.alike (before : ComparedAt s e h v) (path : CutPath e h cut z)
    {part : ObservedPart} (under : cut <+: part.path) :
    Alike v (captureContents s h) part :=
  before.values.alike path (before.above _ _ path) under

variable {t : Store} {p : Place} {c : Option Held} {q y : Path} {a b a' b' u : Option Owned}

private theorem shape_outside (edit : Put q u a a') (off : ¬ q <+: y) :
    shapeAt a' y = shapeAt a y := by
  rcases edit with ⟨rfl, _⟩ | ⟨_, _, rfl, rfl, _, set⟩
  · exact absurd List.nil_prefix off
  exact DescribeProof.ReferencesSelect.shape_put set off

private theorem shape_paired (left : Put q u a a') (right : Put q u b b')
    (same : shapeAt a y = shapeAt b y) : shapeAt a' y = shapeAt b' y := by
  by_cases under : q <+: y
  · obtain ⟨tail, rfl⟩ := under
    unfold shapeAt
    rw [at_append, at_append b', (FollowsProof.put_at left).1, (FollowsProof.put_at right).1]
  rw [shape_outside left under, shape_outside right under, same]

private theorem projected_prefix {i : Nat} (pre : y <+: [i]) (ne : y ≠ [i]) : y = [] := by
  cases y with
  | nil => rfl
  | cons j ys => exact False.elim (ne (by simpa using List.prefix_iff_eq_take.mp pre))

/-- A disjoint store write may change an ancestor's other children.
It cannot replace the ancestor itself. -/
theorem ComparedAt.beside (before : ComparedAt s e h v) (put : s.put p c = some t)
    (apart : ∀ r z, CutPath e h r z → p.overlaps z = false) : ComparedAt t e h v := by
  refine ⟨before.values.beside put apart, ?_⟩
  intro r z path y pre ne
  rw [before.above r z path y pre ne]
  have off := apart r z path
  cases h with
  | owned => exact False.elim path
  | range base es ks =>
    obtain ⟨_, i, rfl, _⟩ := path
    rw [projected_prefix pre ne]
    exact shape_placeless s t (c := .range base es ks) (x := []) rfl
  | ref base ks =>
    obtain ⟨_, rfl⟩ := path
    change shapeAt (ownedAt s base) y = shapeAt (ownedAt t base) y
    have clear : p.covers (base.below r) = false := (Bool.or_eq_false_iff.mp off).1
    cases inside : base.covers p with
    | false =>
      have disjoint : p.overlaps base = false := by
        unfold Place.overlaps
        rw [inside, Bool.or_false]
        cases hc : p.covers base with
        | false => rfl
        | true => exact absurd (ov_covers_trans hc (ov_covers_below base r)) (by rw [clear]; decide)
      rw [ownedAt_eq, ownedAt_eq, get?_put_apart put disjoint]
    | true =>
      obtain ⟨q, rfl⟩ := covers_split inside
      have edit := written_put (store_written (r := base.root) (path := base.path) (q := q) put)
      rw [← ownedAt_eq, ← ownedAt_eq] at edit
      refine (shape_outside (y := y) edit ?_).symm
      intro under
      have cov : (base.below q).covers (base.below r) = true :=
        ov_covers_iff.mpr ⟨rfl, (List.prefix_append_right_inj base.path).mpr (under.trans pre)⟩
      exact Bool.false_ne_true (clear.symm.trans cov)

/-- A paired edit can replace a whole ancestor. In that case both
new subtrees come from the same write. -/
theorem ComparedAt.own (before : ComparedAt s e h v) (put : s.put p c = some t)
    (loc : h.placeBelow q = some p) (edit : Put q (ownedOf c) v a')
    (distinct : ∀ b es ks, h = .range b es ks → placesApart es = true) : ComparedAt t e h a' := by
  refine ⟨before.values.own put loc edit distinct, ?_⟩
  intro r z path y pre ne
  have same := before.above r z path y pre ne
  cases h with
  | owned => exact False.elim path
  | ref base ks =>
    have eq : base.below q = p := Option.some.inj loc
    subst p
    have store := written_put (store_written (r := base.root) (path := base.path) (q := q) put)
    rw [← ownedAt_eq, ← ownedAt_eq] at store
    exact shape_paired edit store same
  | range base es ks =>
    obtain ⟨_, i, rfl, _⟩ := path
    have empty := projected_prefix pre ne
    subst y
    cases q with
    | nil => cases loc
    | cons j tail =>
      rw [shape_outside (y := []) edit (by simp), same]
      exact shape_placeless s t (c := .range base es ks) (x := []) rfl

end Kernel.ReferentVersions
